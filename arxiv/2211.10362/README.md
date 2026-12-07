# Formalization of `arXiv:2211.10362v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Matteo Capaldo and Paul Mella, *"Damping analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the platform vibrations"*, `arXiv:2211.10362v1` (`main.tex`).

All four items below are repairable algebraic or sign-convention discrepancies in the compiled preprint. For each item, the formalization proves a counterexample against the literal printed formula on a physical above-rated operating point under standard Lean axioms and establishes the exact amended identity together with all downstream results.

---

### Note 1: Missing Positive Factor $N_g h_t / (J_r J_t)$ in $N_{3,1}(s)$ and $N_{2,1}(s)$

- **Location**: `main.tex:464` (Eq. (6b)) and `main.tex:540` (display for $N_{2,1}(s)$), in `arXiv:2211.10362v1`.
- **Note**: With $N(s) = \mathrm{adj}(s I - A) B$ defined at `main.tex:422`, the actual $(3, 1)$ and $(2, 1)$ entries of $N(s)$ (0-indexed `(2, 0)` and `(1, 0)`) are the polynomials displayed at `main.tex:464` and `main.tex:540` multiplied by the overall factor $\frac{N_g h_t}{J_r J_t}$. Thus the literal displayed formulas for $N_{3,1}(s)$ and $N_{2,1}(s)$ omit $\frac{N_g h_t}{J_r J_t}$ and disagree with the entries of $N(s)$ whenever $\frac{N_g h_t}{J_r J_t} \ne 1$.
- **Counterexamples**:
  - `Papers.arxiv_2211_10362.paperN31Poly_ne_exact_counterexample`
  - `Papers.arxiv_2211_10362.paperN21Poly_ne_exact_counterexample`
- **Repairs & Downstream Impact**:
  - Exact formulas: `Papers.arxiv_2211_10362.phiBetaNumerPoly_eq`, `Papers.arxiv_2211_10362.phiBetaNumerPoly_eq_scale_paperN31Poly`, `Papers.arxiv_2211_10362.omegaBetaNumerPoly_eq`, and `Papers.arxiv_2211_10362.omegaBetaNumerPoly_eq_scale_paperN21Poly`.
  - Because $\frac{N_g h_t}{J_r J_t} > 0$ at every physical operating point, the complex roots—and hence both NMPZ criteria `eq:cond_nmpz` (`main.tex:473`) and `eq:cond_nmpz2` (`main.tex:547`)—are completely unaffected (`phiBetaNumerPoly_hasPositiveRealPartRoot_iff_paperN31Poly`, `omegaBetaNumerPoly_hasPositiveRealPartRoot_iff_paperN21Poly`).

---

### Note 2: Algebraic Slips in the Coupled Characteristic Polynomial Eq. (10)

- **Location**: `main.tex:695-697` (Eq. (10)), in `arXiv:2211.10362v1`.
- **Note**: Expanding $\chi_A(s) = \det(s I - A)$ for the matrix $A$ in `eq4Matrix` (`main.tex:392-398`) yields
  $$\chi_A(s) = \chi_{\mathrm{rot}}(s)\chi_{\mathrm{plt}}(s) + \frac{N_g h_t}{J_r J_t} s \left(\frac{\partial F_a}{\partial \beta}(k_P s + k_I) + \frac{\partial F_a}{\partial \omega} s\right) \left(h_t \frac{\partial \tau_a}{\partial v} - k_\beta \frac{\partial \tau_a}{\partial \beta} + k_{\tau_g} N_g\right).$$
  The printed Eq. (10) (`main.tex:695-697`) has four algebraic slips in the coupling term:
  1. it omits the term $\frac{\partial F_a}{\partial \omega} s \cdot h_t \frac{\partial \tau_a}{\partial v}$,
  2. it omits the factor $s$ multiplying $\frac{\partial F_a}{\partial \omega}$,
  3. it inserts a spurious factor $\frac{J_r}{N_g}$ in front of $\frac{\partial F_a}{\partial \beta}(k_P s + k_I)$ in the second term, and
  4. it writes $+k_\beta \frac{\partial \tau_a}{\partial \beta}$ instead of $-k_\beta \frac{\partial \tau_a}{\partial \beta}$.
- **Counterexample**: `Papers.arxiv_2211_10362.paperChiACoupled_ne_fowtCharPoly_counterexample`.
- **Repair & Downstream Impact**:
  - Exact identity: `Papers.arxiv_2211_10362.fowtCharPoly_eq_exact_coupled`, with the decoupling corollary `Papers.arxiv_2211_10362.fowtCharPoly_eq_mul_of_coupling_zero`.
  - The decoupled polynomials $\chi_{\mathrm{rot}}(s)$ and $\chi_{\mathrm{plt}}(s)$ in Eq. (10b) (`main.tex:705-706`) are exact, and no downstream derivation relies on the printed coupling term of Eq. (10).

---

### Note 3: Omitted Factor $N_g / J_r$ in $G_{\mathrm{rot}}(s)$ (Eq. (9)) and $N_g$ in Eq. (1'')

- **Location**: `main.tex:745` (Eq. (1'')) and `main.tex:757-758` (Eq. (9)), in `arXiv:2211.10362v1`.
- **Note**:
  1. Eq. (1'') (`main.tex:745`) prints $-\tau_g$ in place of $-N_g \tau_g$ from Eq. (1') (`main.tex:266`); in the subsequent PI-only derivation $\tau_g = 0$.
  2. Taking the Laplace transform of Eq. (1'') with $\tau_g = 0$ and $\dot{\beta} = k_P \dot{\omega} + k_I \omega$ yields
     $$G_{\mathrm{rot}}(s) = \frac{\frac{N_g}{J_r} \frac{\partial \tau_a}{\partial v} s}{\chi_{\mathrm{rot}}(s)}, \qquad G_{\mathrm{rot}}(j\nu) = \frac{1}{1 + \frac{j}{2\zeta_{\mathrm{rot}}}\left(\frac{\nu}{\nu_{\mathrm{rot}}} - \frac{\nu_{\mathrm{rot}}}{\nu}\right)} \cdot \frac{-\frac{\partial \tau_a}{\partial v}}{\frac{\partial \tau_a}{\partial \omega} + \frac{\partial \tau_a}{\partial \beta} k_P}.$$
     The printed Eq. (9) (`main.tex:757-758`) omits the numerator factor $\frac{N_g}{J_r}$ in both lines, so it disagrees with the exact Laplace transfer function whenever $N_g \ne J_r$.
- **Counterexamples**:
  - `Papers.arxiv_2211_10362.rotorTransferPaper_ne_exact_of_ng_ne_jr`
  - `Papers.arxiv_2211_10362.rotorTransferPaper_ne_exact_counterexample`
- **Repairs & Downstream Impact**:
  - Exact Laplace derivation and repaired band-pass frequency response: `Papers.arxiv_2211_10362.laplace_rotor_decoupled_eq`, `Papers.arxiv_2211_10362.laplace_rotor_decoupled_transfer_eq`, and `Papers.arxiv_2211_10362.rotorTransferExact_freq_response`.
  - The denominator $\chi_{\mathrm{rot}}(s)$, cutoff frequency $\nu_{\mathrm{rot}}$, damping ratio $\zeta_{\mathrm{rot}}$ (`eq:PI_tuning`, `main.tex:764`), and ROSCO PI tuning formulas (`main.tex:774`) are unaffected and exact (`rosco_abs_kI_eq`, `rosco_abs_kP_eq`, `rosco_pi_inversion`).

---

### Note 4: Sign Reversal in Prose Claims on $k_\beta$

- **Location**: `main.tex:861-862` (and repeated at `main.tex:1127, 1237`), in `arXiv:2211.10362v1`.
- **Note**: In Section 1.5, the prose states that the $\zeta_{\mathrm{plt}}$-fixed gain `k_b_strategy` (`main.tex:858`) is a **negative** number whereas the ROSCO decoupling gain (`main.tex:864`) is a **positive** value. However, under the paper's own state-space sign convention ($\beta_{\mathrm{comp}} = +k_\beta \dot{\phi}$ in Eq. `eq:cont_mod_compb` and `eq4Matrix`) and above-rated aerodynamic derivative signs ($\partial_v \tau_a > 0$, $\partial_\beta \tau_a < 0$, $\partial_\beta F_a < 0$, $h_t > 0$):
  1. For $\zeta_{\mathrm{plt}} > \zeta_{\mathrm{plt,natural}} = \frac{D_t + h_t^2 \partial_v F_a}{2\sqrt{K_t J_t}}$, both the numerator $D_t + h_t^2 \partial_v F_a - 2\sqrt{K_t J_t}\zeta_{\mathrm{plt}}$ and the denominator $h_t \partial_\beta F_a$ of Eq. `k_b_strategy` are strictly negative, so $k_\beta > 0$ (strictly **positive**).
  2. In the ROSCO decoupling formula $k_\beta = h_t \frac{\partial \tau_a}{\partial v} / \frac{\partial \tau_a}{\partial \beta}$ (`main.tex:864`), the numerator is positive and the denominator is negative, so $k_\beta < 0$ (strictly **negative**).
  (The opposite signs quoted in the prose and Table `tab:k_beta` correspond to ROSCO's opposite feedback-sign convention $\beta_{\mathrm{comp}} = -k_\beta \dot{\phi}$.)
- **Counterexamples & Exact Sign Theorems**:
  - `Papers.arxiv_2211_10362.zetaFixedKBeta_pos`
  - `Papers.arxiv_2211_10362.zetaFixedKBeta_table1Baseline_pos_counterexample`
  - `Papers.arxiv_2211_10362.roscoDecouplingKBeta_neg`
  - `Papers.arxiv_2211_10362.roscoDecouplingKBeta_table1Baseline_neg_counterexample`
- **Downstream Impact**: All algebraic formulas in Section 1.5—including `k_b_strategy` (`main.tex:858`), the ROSCO decoupling gain (`main.tex:864`), the coupling entry $A_{2,4}$ (`main.tex:907`), and the monotonicity/derivative result $\frac{\partial}{\partial \zeta_{\mathrm{plt}}} |A_{2,4}| > 0$ (`main.tex:924`)—are internally consistent and proved verbatim on the paper's equations (`zetaPlt_zetaFixedController`, `closedLoopMatrix_1_3_eq_zero_of_rosco`, `hasDerivAt_abs_couplingA24`, `hasDerivAt_abs_couplingA24_zero_kTaug`).

## Source & Attribution

- **Title**: *Damping analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the platform vibrations*
- **Author(s)**: Matteo Capaldo, Paul Mella
- **Copyright**: Copyright © 2022 Matteo Capaldo, Paul Mella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10362 (`arXiv:2211.10362v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the analytical mathematical framework of Capaldo and Mella (`arXiv:2211.10362v1`, `main.tex`), covering:

1. **Section 1.1–1.2 (`StateSpace.lean`)**: the linearized two-degree-of-freedom floating offshore wind turbine (FOWT) equations Eqs. (1')–(2'), the 4D state-space system $\dot{x} = A_0 x + B_c u_c + B_d u_d$ (Eq. (3)), the multi-SISO pitch/torque controller $K_0$, the closed-loop state matrix $A = A_0 + B_c K_0$ (Eq. (4)), and the complex Laplace-domain transfer equations $\chi_A(s) \underline{X}(s) = N(s) \underline{U}(s)$ (Eq. (5)) and $\underline{X}(s) = G(s) \underline{U}(s)$, bridged to `Matrix.sisoDenomPoly`, `Matrix.sisoNumerPoly`, `Matrix.sisoTransferFun`, and `LaplaceTransform.complexLaplace`.
2. **Section 1.3 (`NonMinimumPhaseZeros.lean`)**: the exact SISO numerator polynomials $N_{3,1}(s)$ ($\beta \to \phi$) and $N_{2,1}(s)$ ($\beta \to \omega$), necessary and sufficient right-half-plane root criteria (`eq:cond_nmpz` and `eq:cond_nmpz2`), connections to finite invariant zeros (`Matrix.IsFiniteInvariantZero`), independence of $\phi$-NMPZ from controller gains, Stockhouse generator-torque compensation (`ktau_g`) eliminating $\omega$-NMPZ at $m_{\tau_g} = 1$, and exact numerical verification of the operating points in Tables 1–3.
3. **Section 1.4 (`DampingAnalysis.lean`)**: the exact coupled characteristic polynomial factorization $\chi_A(s) = \chi_{\mathrm{rot}}(s) \chi_{\mathrm{plt}}(s) + \text{coupling}$ (repairing Eq. (10)), the decoupled rotor second-order band-pass filter $G_{\mathrm{rot}}$ (repairing Eq. (9)), the PI natural frequency $\nu_{\mathrm{rot}}$, damping ratio $\zeta_{\mathrm{rot}}$, and ROSCO PI gain tuning formulas, and the decoupled platform low-pass filter $G_{\mathrm{plt}}$, natural frequency $\nu_{\mathrm{plt}}$, and damping ratio $\zeta_{\mathrm{plt}}$ (`eq:plt_dyn`, `eq:plt_dyn_param`).
4. **Section 1.5 & Section 2 analytical identities (`PlatformDampingStrategy.lean`)**: the $\zeta_{\mathrm{plt}}$-fixed artificial damping gain `k_b_strategy` (preserving $\nu_{\mathrm{plt}}$ while imposing $\zeta_{\mathrm{plt}}$), the ROSCO first-order decoupling gain (`main.tex:864`) and its exact sign comparison with `k_b_strategy`, Bode low-pass amplitude monotonicity in $\zeta$, resonance quality factors $Q = 1/(2\zeta)$ ($Q = 5$ at $\zeta = 0.1$ and $Q = 2$ at $\zeta = 0.25$), the damped angular frequency band $I_{\mathrm{damped}} = [\nu_{\mathrm{plt}}/\sqrt{2}, \sqrt{2}\nu_{\mathrm{plt}}]$, and the first-order rotor-platform coupling derivative $\partial |A_{2,4}| / \partial \zeta_{\mathrm{plt}} > 0$ (`main.tex:924`; two-sided derivative holds whenever $k_{\tau_g} = 0$ or either inequality in `fig:inequalities` is strict, and right derivative / strict monotonicity hold on the entire half-line $[\zeta_{\mathrm{plt,natural}}, \infty)$).

Section 2 of the paper (`main.tex:932-1215`) otherwise consists of aero-hydro-servo-elastic OpenFAST v2.4.0 / TurbSim numerical time-domain simulations, rainflow fatigue cycle counting, histograms, and empirical simulation tables for the UMaine IEA 15 MW FOWT; those numerical simulation experiments are empirical evaluations rather than analytical theorems, while every analytical formula and parameter check appearing in Section 2 (quality factors $Q = 5, 2$, reference strategy $k_\beta = 0$, $I_{\mathrm{damped}}$, and the $k_{\tau_g} = 0$ specialization) is formalized.

## Module Map

All declarations are exported via `Papers/arxiv-2211.10362.lean` inside `namespace Papers.arxiv_2211_10362`:

- `Papers/arxiv-2211.10362/StateSpace.lean` — `FowtLinearization`, `PitchController`, `openLoopMatrix`, `controlInputMatrix`, `disturbanceInputMatrix`, `gainMatrix`, `closedLoopMatrix`, `combinedInputMatrix`, `closedLoopMatrix_eq_explicit`, `openLoopODE_iff_coupledODEs`, `closedLoopODE_iff_feedback`, `fowtCharPoly`, `fowtNumerMatrix`, `fowtTransferMatrix`, `fowtNumerMatrix_entry_eq_sisoNumerPoly`, `fowtTransferMatrix_entry_eq_sisoTransferFun`, `laplace_closedLoop_charPoly_eq`, `laplace_closedLoop_transfer_eq`, `table1BaselinePoint_isPhysical_and_aboveRated`.
- `Papers/arxiv-2211.10362/NonMinimumPhaseZeros.lean` — `HasPositiveRealPartRoot`, `phiBetaNumerPoly`, `phiBetaNumerPoly_eq`, `phiBetaNumerPoly_indep_controller`, `PhiNmpzCond`, `phiBetaNumerPoly_hasPositiveRealPartRoot_iff`, `phiNmpzZero_isFiniteInvariantZero`, `omegaBetaNumerPoly`, `omegaBetaNumerPoly_eq`, `omegaBetaNumerPoly_indep_beta_gains`, `OmegaNmpzCond`, `omegaBetaNumerPoly_hasPositiveRealPartRoot_iff`, `stockhouseKTaug`, `not_omegaNmpzCond_of_stockhouseKTaug_one`, Tables 1–3 verifications, and Note 1 counterexamples (`paperN31Poly_ne_exact_counterexample`, `paperN21Poly_ne_exact_counterexample`).
- `Papers/arxiv-2211.10362/DampingAnalysis.lean` — `chiRot`, `chiPlt`, `fowtCharPoly_eq_exact_coupled`, `fowtCharPoly_eq_mul_of_coupling_zero`, `paperChiACoupled_ne_fowtCharPoly_counterexample`, `nuRot`, `zetaRot`, `chiRot_eq_standard_form`, `rotorTransferExact`, `laplace_rotor_decoupled_eq`, `rotorTransferExact_freq_response`, `rotorTransferPaper_ne_exact_counterexample`, `rosco_abs_kI_eq`, `rosco_abs_kP_eq`, `rosco_pi_inversion`, `platformMatrix`, `platformTransferMatrix`, `laplace_platform_decoupled_eq`, `nuPlt`, `zetaPlt`, `chiPlt_eq_standard_form`, `platformTransferMatrix_row0_freq_response`.
- `Papers/arxiv-2211.10362/PlatformDampingStrategy.lean` — `zetaPltNatural`, `zetaFixedKBeta`, `zetaFixedController`, `zetaPlt_eq_iff_kBeta_eq_zetaFixed`, `roscoDecouplingKBeta`, `closedLoopMatrix_1_3_eq_zero_of_rosco`, `fowtCharPoly_decouples_of_rosco`, `zetaFixedKBeta_pos`, `roscoDecouplingKBeta_neg`, `zetaFixedKBeta_table1Baseline_pos_counterexample`, `roscoDecouplingKBeta_table1Baseline_neg_counterexample`, `lowPassNormalized`, `norm_sq_lowPassNormalized`, `norm_lowPassNormalized_strictAnti_zeta`, `qualityFactor`, `qualityFactor_test_cases`, `dampedFreqInterval`, `firstOrderRotorODE`, `couplingA24`, `hasDerivAt_abs_couplingA24`, `hasDerivAt_abs_couplingA24_zero_kTaug`, `hasDerivWithinAt_abs_couplingA24_Ici`, `strictMonoOn_abs_couplingA24`.
