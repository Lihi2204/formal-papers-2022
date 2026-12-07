# RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-$m$ Channels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wilson de Souza Junior** and **Taufik Abrão**, *"RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-$m$ Channels"*, `arXiv:2204.01900v2` (2022).

## Formalization Notes

This document records localized typographical and algebraic statement discrepancies identified in the compiled LaTeX source `main_v2b.tex` of Wilson de Souza Junior and Taufik Abrão, *"RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-$m$ Channels"* (`arXiv:2204.01900v2`), together with their compiling counterexamples and amended theorems in `namespace Papers.arxiv_2204_01900`.

---

### 1. Lemma 1 (Eqs. (24)–(25), `main_v2b.tex:340–350`) and Remark 1 (Eq. (26), `main_v2b.tex:364–371`)

- **Compiled source**:
  1. In Appendix A Eq. (41) (`main_v2b.tex:729`), the approximated second moment of the logistic variable $Y$ is derived as
     $$\mathbb{E}[Y^2] \approx \frac{(1 + e^{ab})^{k_1 - 2}}{\bigl(1 + e^{ab}(1 - 2 a P_t \rho \beta_{ss}\beta_{s1}\theta_1)\bigr)^{k_1}} = \frac{(1 + e^{ab})^{k_1 - 2}}{\bigl(1 + e^{ab}(1 - 2\zeta)\bigr)^{k_1}}.$$
     However, when substituting Eq. (41) into Eqs. (42)–(43) to state Eqs. (24) and (25) (`main_v2b.tex:344, 348`), the factor of $2$ multiplying $\zeta$ in $(1 - 2\zeta)$ was omitted, writing $(1 + e^{ab}(1 - \zeta))^{k_1}$ instead.
  2. In Lemma 1 (`main_v2b.tex:341`), the Gamma scale parameter of $P_H$ is written $\frac{P_{th}}{1 - (1 + e^{ab})^{-1}}\theta_{P_H}$ with unscaled $\theta_{P_H}$ in Eq. (25), whereas Remark 1 Eq. (26) (`main_v2b.tex:367–369`) writes $\bar{P}_H = k_{P_H}\theta_{P_H} = \frac{P_{th}}{1 - (1 + e^{ab})^{-1}}\bigl(\frac{(1+e^{ab})^{k_1-1}}{(1+e^{ab}(1-\zeta))^{k_1}} - \frac{1}{1+e^{ab}}\bigr)$ and Appendix B (`main_v2b.tex:762`) and Section IV treat $\theta_{P_H}$ directly as the scaled Gamma scale parameter of $P_H$.
- **Discrepancy and counterexample**:
  - Without the factor $2$ from Eq. (41), for every $k_1 > 0$ and $\zeta > 0$ with $1 + e^{ab}(1 - \zeta) > 0$, one has $\frac{1 + e^{ab}}{1 + e^{ab}(1 - \zeta)} > 1$ and hence
    $$\frac{(1 + e^{ab})^{k_1 - 2}}{\bigl(1 + e^{ab}(1 - \zeta)\bigr)^{k_1}} - \frac{(1 + e^{ab})^{2k_1 - 2}}{\bigl(1 + e^{ab}(1 - \zeta)\bigr)^{2k_1}} < 0,$$
    so both printed expressions $k_{P_H}$ and $\theta_{P_H}$ in Eqs. (24)–(25) are strictly negative and do not define a Gamma probability measure (`harvestedPowerShapeSource_neg`, `harvestedPowerScaleSource_neg`, and the Table I parameter benchmark `erratum_lemma_PH_source_neg_tableI` in `HarvestedPower.lean`). Likewise, leaving $\theta_{P_H}$ unscaled breaks the equality $k_{P_H}\theta_{P_H} = \bar{P}_H$ in Eq. (26) whenever $\frac{P_{th}}{1 - (1 + e^{ab})^{-1}} \neq 1$ (`erratum_remark_meanPH_unscaled_ne` in `HarvestedPower.lean`).
- **Formalization**:
  - `harvestedPowerShape` and `harvestedPowerScaleUnscaled` retain $(1 + e^{ab}(1 - 2\zeta))^{k_1}$ from Appendix A Eq. (41), and `harvestedPowerScale` incorporates the circuit prefactor $\frac{P_{th}}{1 - (1 + e^{ab})^{-1}}$, ensuring $k_{P_H} > 0$, $\theta_{P_H} > 0$, exact mean and variance matching for the Appendix A surrogate (`lemma_harvestedPower_moment_match`), and $\bar{P}_H = k_{P_H}\theta_{P_H}$ (`meanHarvestedPower_eq_mul`, `integral_id_gammaMeasure_harvestedPower`).

---

### 2. Theorem 1 (`main_v2b.tex:385–408` and Appendix B Eq. (47), `main_v2b.tex:774–780`)

- **Compiled source**:
  1. Line 386 states that if $\alpha_2 < \alpha_1 \gamma_{th2}$ or $\frac{k_1 \theta_1 \beta_{ss}\beta_{s1}}{\xi_1} < \omega k_{P_H}\theta_{P_H}$, then $P_{\mathrm{out}}^{D_1} = 1$.
  2. In Eq. (29) (`main_v2b.tex:399, 403`) and Appendix B (`main_v2b.tex:778`), the second term is printed with first-power numerator factor $\xi_\ell \omega k_{P_H}\theta_{P_H}$ divided by $(\xi_\ell \omega k_{P_H}\theta_{P_H} + \theta_1 \beta_{ss}\beta_{s1})^{k_1}$ (and row 1 of Eq. (29) writes $\xi_\ell$ in the first term and $\xi_1$ in the second while omitting the boundary $\xi_1 = \xi_2$).
- **Discrepancy and counterexample**:
  1. Because the cascaded power gain $Z = \beta_{ss}\beta_{s1} X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1 \beta_{ss}\beta_{s1})$ is supported on all of $(0, \infty)$ while self-interference is almost surely finite, $\Pr(\mathrm{SINR}_{D_1}^{x_2} \ge \gamma_{th2},\, \mathrm{SINR}_{D_1}^{x_1} \ge \gamma_{th}) > 0$ and therefore $P_{\mathrm{out}}^{D_1} < 1$ even when $\frac{k_1 \theta_1 \beta_{ss}\beta_{s1}}{\xi_1} < \omega k_{P_H}\theta_{P_H}$ (proved for both the Appendix B Exponential self-interference model and the exact non-linear EH model in `erratum_theo_OPD1_spurious_mean_cond` in `OutageD1.lean`).
  2. Evaluating the Appendix B integral
     $$\frac{e^{\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}}}{\Gamma(k_1)(\theta_1\beta_{ss}\beta_{s1})^{k_1}} \int_{\xi_\ell \sigma^2}^\infty z^{k_1 - 1} \exp\!\left(-z\left(\frac{1}{\theta_1\beta_{ss}\beta_{s1}} + \frac{1}{\xi_\ell \omega k_{P_H}\theta_{P_H}}\right)\right) \mathrm{d}z$$
     cancels $(\theta_1\beta_{ss}\beta_{s1})^{k_1}$ and leaves $(\xi_\ell \omega k_{P_H}\theta_{P_H})^{k_1}$ in the numerator rather than $(\xi_\ell \omega k_{P_H}\theta_{P_H})^1$. For $k_1 \neq 1$, the printed first-power expression is not scale-invariant and can exceed $1$ (`erratum_theo_OPD1_missing_exponent` and `erratum_theo_OPD1_missing_exponent_outage` in `OutageD1.lean`).
- **Formalization**:
  - `gammaExpOutageTerm` and `outageProbD1CoopFormula` restore the exponent $(\xi_\ell \omega k_{P_H}\theta_{P_H})^{k_1}$ for $\xi_\ell = \max(\xi_1, \xi_2)$ across all $\alpha_2 > \alpha_1 \gamma_{th2}$ (including $\xi_1 = \xi_2$), yielding the exact Gamma–Exponential outage probability (`prob_gamma_lt_xi_mul_exp_add`, `outageProbD1_cooperative`, `outageProbD1_cooperative_system`).

---

### 3. Theorem 2 (`main_v2b.tex:428–436` and Appendix C Eq. (54), `main_v2b.tex:839–846`)

- **Compiled source**:
  - Theorem 2 (`main_v2b.tex:429`) and Appendix C Eq. (54) (`main_v2b.tex:841`) define
    $$I = 1 - e^{+\frac{\sigma^2 \gamma_{th2}}{k_{P_H}\theta_{P_H}\beta_{12}}} - e^{-\frac{\sigma^2 \gamma_{th2}}{P_t\beta_{ss}\beta_{s2}N(\alpha_2 - \alpha_1\gamma_{th2})}} \frac{e^{\frac{\sigma^2\gamma_{th2}}{P_t\beta_{ss}\beta_{s2}N(\alpha_2 - \alpha_1\gamma_{th2})} - \frac{\gamma_{th2}\sigma^2}{\beta_{12}k_{P_H}\theta_{P_H}}} - 1}{\frac{\beta_{12}k_{P_H}\theta_{P_H}}{P_t\beta_{ss}\beta_{s2}N(\alpha_2 - \alpha_1\gamma_{th2})} - 1},$$
    omitting the minus sign in the exponent of $F_{\overline{W}}(\gamma_{th2}) = 1 - e^{-\frac{\sigma^2\gamma_{th2}}{k_{P_H}\theta_{P_H}\beta_{12}}}$ from Eq. (52) (`main_v2b.tex:824`), while $\chi$ in line 429 also inherits the missing $k_1$ exponent from Eq. (29).
- **Discrepancy and counterexample**:
  - Because $\frac{\sigma^2 \gamma_{th2}}{k_{P_H}\theta_{P_H}\beta_{12}} > 0$, $1 - e^{+\frac{\sigma^2 \gamma_{th2}}{k_{P_H}\theta_{P_H}\beta_{12}}} < 0$, causing the printed expression for $I$ to take strictly negative values despite representing a probability integral (`erratum_theo_PoutD2_source_I_neg` in `OutageD2.lean`).
- **Formalization**:
  - `mrcOutageIntegralApprox` restores $1 - e^{-\frac{\sigma^2 \gamma_{th2}}{k_{P_H}\theta_{P_H}\beta_{12}}}$ (with continuous L'Hôpital value at the equal-rate point) and `chiParam` uses the repaired `gammaExpOutageTerm`, matching the linearized integral Eq. (53) (`linearized_integral_eq_mrcOutageIntegralApprox`) and providing a rigorous upper bound on the exact cooperative outage probability (`mrcOutageIntegralExact_le_approx`, `outageProbD2_cooperative_le`).

---

### 4. Theorem 3 and Eq. (32) (`main_v2b.tex:446–457` vs. `main_v2b.tex:464`)

- **Compiled source**:
  - In the proof of Theorem 3 (`main_v2b.tex:464`), the expectation $\mathbb{E}[(|h_{SI}|^2 P_H + \sigma^2)^{-1}]$ is derived via Gradshteyn & Ryzhik 3.352.4 as
    $$\frac{-e^{+\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}}\,\mathrm{Ei}\!\left(-\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}\right)}{\omega k_{P_H}\theta_{P_H}},$$
    whereas the displayed inequality Eq. (32) (`main_v2b.tex:451`) prints a negative exponent $e^{-\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}}$.
- **Discrepancy and counterexample**:
  - With the negative exponent $e^{-\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}}$, the displayed right-hand side of Eq. (32) decays as $O(e^{-2\sigma^2/(\omega k_{P_H}\theta_{P_H})})$ rather than $O((\sigma^2)^{-1})$ and falls strictly below the true ergodic rate $\mathbb{E}[\log_2(1 + \mathrm{SINR}_{D_1}^{x_1})]$ on genuine Gamma channel and Exponential self-interference random variables (`erratum_theo_ERD1_source_not_upper_bound` in `ErgodicRate.lean`).
- **Formalization**:
  - `ergodicRateD1UpperBound` uses the positive exponent $e^{+\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}}$ derived in `main_v2b.tex:464`, establishing the Jensen upper bound `ergodicRateD1_le` (and end-to-end system corollary `ergodicRateD1_system_le`).

---

### 5. Section II-A.2 Received Signal at $D_2$ (Eq. (7), `main_v2b.tex:254`)

- **Compiled source**:
  - In Section II-A.2 (`main_v2b.tex:254`), the direct RIS-cascade term in the received signal $y_2(t)$ at $D_2$ is written with channel coefficient $h_1$ instead of $h_2$, whereas the subsequent SINR formula in Section II-B (Eq. (12), `main_v2b.tex:285`) uses $|h_2|^2$.
- **Formalization**:
  - In `receivedSignalD2` (`SystemModel.lean`), the direct-link channel argument is parameterized explicitly as `h2 : ℂ`, matching Eq. (12).

## Source & Attribution

- **Title**: *RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-m Channels*
- **Author(s)**: Wilson de Souza Junior, Taufik Abrao
- **Copyright**: Copyright © 2022 Wilson de Souza Junior, Taufik Abrao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01900 (`arXiv:2204.01900v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2204_01900/` reside in `namespace Papers.arxiv_2204_01900` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or conditional conjecture hypotheses.

- **Exact physical and probabilistic results**:
  - Lossless diagonal RIS phase-shift matrix unitarity, coherent RIS phase cancellation for the cell-center user $D_1$, and exact cascaded channel gain identities (`SystemModel.lean`).
  - Boshkovska non-linear energy-harvesting (EH) circuit properties: zero-power and zero-splitting baselines, nonnegativity, monotonicity, strict saturation bound $P_H < P_{th}$, and exact saturation limit $\lim_{P_t \to \infty} P_H(P_t |h_1|^2) = P_{th}$ (`SystemModel.lean`).
  - Exact Nakagami-$m$ mean/variance identities, Rayleigh-to-Exponential squaring law for $X_2^2$, and exact first/second-moment matching of the Gamma channel approximations for $X_1$ and $X_1^2$ (`SystemModel.lean`).
  - Exact degenerate power-allocation outage formulas ($P_{\mathrm{out}}^{D_1} = 1$ and $P_{\mathrm{out}}^{D_2} = 1$ when $\alpha_2 \le \alpha_1 \gamma_{th2}$), exact non-cooperative / zero-self-interference outage closed forms (Eq. (28) and the $\rho = 0$ and $\omega = 0$ branches of Eq. (31)), non-cooperative Device 2 ergodic rate bound (`ergodicRateD2_no_relay_le`), and the exact high-SNR asymptotic ergodic rate limit $\lim_{P_t \to \infty} \mathbb{E}[R_2(P_t)] = R_2^\infty$ (Corollary 1, Eq. (36), proved via dominated convergence in `ErgodicRate.lean`).
- **Analytical moment-matching and surrogate derivations**:
  - In Sections III-B and IV (and Appendices A–C), the source derives closed-form analytical expressions by replacing the logistic EH factor with a first-order small-$\zeta$ exponential surrogate (Lemma 1, Appendix A), modeling harvested power and self-interference / cooperative relay products via Gamma and Exponential laws (Theorems 1–4, Eqs. (29), (31), (32), and (34)), and dropping $+\alpha_1 y$ in the cooperative MRC outage denominator (Eq. (53)). The formalization captures both the exact integrals (`expectation_ehLogistic_eq_integral_Ioi`, `mrcOutageIntegralExact`, `outageProbD2_cooperative_exact_eq`, `outageProbD2_cooperative_no_si_exact_eq`) and the exact moment-matching / convolution / Jensen evaluations on those statistical models, proving in particular that the repaired Appendix C linearized formula furnishes a rigorous upper bound on the exact cooperative MRC outage integral (`mrcOutageIntegralExact_le_approx`, `outageProbD2_cooperative_le`, `outageProbD2_cooperative_no_si_le`).
- **Statement discrepancies and Section V simulations**:
  - Localized typographical/algebraic discrepancies between the appendix derivations and displayed equations in `arXiv:2204.01900v2` are documented in `## Formalization Notes` alongside compiling counterexamples and amended statements.
  - Section V consists of numerical Monte-Carlo simulation plots rather than mathematical theorems; the Table I parameter regime is instantiated in `joint_nonvacuity_outage_tableI` and `joint_nonvacuity_ergodicRate_tableI` to verify joint satisfiability of all hypotheses.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2204_01900.lean` | Top-level umbrella re-exporting all five formalization modules. |
| `Papers/arxiv_2204_01900/SystemModel.lean` | Section II RIS/NOMA/FD-SWIPT signal model, non-linear EH circuit, SINR expressions, and Section III-A Nakagami-$m$, Rayleigh, Gamma, and Exponential channel statistics. |
| `Papers/arxiv_2204_01900/HarvestedPower.lean` | Section III-B and Appendix A harvested-power Gamma moment matching (Lemma 1), mean harvested power (Remark 1, Eq. (26)), and Lemma 1 / Remark 1 discrepancy counterexamples. |
| `Papers/arxiv_2204_01900/OutageD1.lean` | Section IV-A and Appendix B outage probability of $D_1$ (Theorem 1), Gamma–Exponential convolution identity, end-to-end system corollary, and Theorem 1 counterexamples. |
| `Papers/arxiv_2204_01900/OutageD2.lean` | Section IV-B and Appendix C outage probability of $D_2$ (Theorem 2), exact and linearized cooperative MRC outage integrals (for both $\omega > 0$ and $\omega = 0$), Theorem 2 counterexample, and Table I joint outage non-vacuity. |
| `Papers/arxiv_2204_01900/ErgodicRate.lean` | Section IV-C and Section IV-D Jensen upper bounds on $D_1$ and $D_2$ ergodic rates (Theorem 3 / Eq. (32) and Theorem 4 / Eq. (34), including zero-SI and non-cooperative specializations), high-SNR asymptotic limit $R_2^\infty$ (Corollary 1 / Eq. (36)), Theorem 3 counterexample, and Table I joint ergodic-rate non-vacuity. |
| `PaperLib/Analysis/SpecialFunctions/ExpLogIntegral/LaplaceTransforms.lean` | Reusable Laplace and Stieltjes–Laplace integral identities for $E_1$, $\mathrm{Ei}$, and $\Gamma(s, x)$ (Gradshteyn & Ryzhik 3.352.4, 3.383.10, and 4.337.2). |
