# Formalization of `arXiv:2204.06157v1`: A New Rate Splitting Strategy for Uplink CR-NOMA Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongwu Liu, Zhiquan Bai, Hongjiang Lei, Gaofeng Pan, Kyeong Jin Kim, and Theodoros A. Tsiftsis, *"A New Rate Splitting Strategy for Uplink CR-NOMA Systems"*, [`arXiv:2204.06157v1`](https://arxiv.org/abs/2204.06157) (`cs.IT` / `math.IT`, source file `RS_CR_NOMA-arxiv.tex`).

## Source & Attribution

- **Title**: *A New Rate Splitting Strategy for Uplink CR-NOMA Systems*
- **Author(s)**: Hongwu Liu, Zhiquan Bai, Hongjiang Lei, Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis
- **Copyright**: Copyright © 2022 Hongwu Liu, Zhiquan Bai, Hongjiang Lei, Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06157 (`arXiv:2204.06157v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2204_06157` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections II–IV and Appendix)**:
  - Complex circularly symmetric Gaussian fading vectors (`TauCeti.Probability.properComplexGaussianMeasure 0 1`), independent unit-rate exponential channel gains (`ProbabilityTheory.expMeasure 1`), primary interference threshold $\tau$, SIC decoding order $x_{11} \to x_0 \to x_{12}$, adaptive RS power allocation $\alpha$, primary QoS preservation and exact OMA outage equivalence ($R_0 < \hat R_0 \iff R_0^{\mathrm{OMA}} < \hat R_0$), and Case II rate optimality.
  - Case I–III outage probability derivations (Appendix A hidden constraints and Fubini double-integral reduction, Theorems 1 and 2, Corollary 1, primary outage probability $1 - e^{-\eta_0}$, and strict $(0, 1)$ bounds).
  - High-SNR asymptotics ($P_0 = \kappa P, P_1 = P \to \infty$ and $P_0 = P_1 = P \to \infty$), diversity order $1$ for all $\hat R_0, \hat R_1 > 0$, QoS-SIC error floor for $\varepsilon_0 \varepsilon_1 > 1$, and high-SNR convergence $\Delta P_{\mathrm{out}}^{(\mathrm{II})} \to 0$ (Remarks 1–3).
  - Benchmark comparison against QoS-SIC and NH-SIC (Section IV, Eqs. (12)–(14), conditional Case II outages via `ProbabilityTheory.cond`, Remarks 3–4, and numerical Examples 1–2).
  - Four repairable formula discrepancies in the source preprint (`RS_CR_NOMA-arxiv.tex:254, 290, 303-312, 344`) are repaired and formally disproved in `Papers.arxiv_2204_06157.Errata`; see [Formalization Notes](#formalization-notes).
- **Non-theorem source sections**: Section V (`Simulation Results`, `Fig. 1`–`Fig. 3`) consists of numerical simulation curves confirming the analytical formulas, and Section VI (`Conclusions`) is a prose summary.
- **Notation convention in Section IV**: Line 299 denotes QoS-SIC and NH-SIC Case II rates by $\tilde R^{(\mathrm{II})}$ and $\bar R^{(\mathrm{II})}$, whereas lines 302–312 denote their outage probabilities by $\bar P_{\mathrm{out}}^{(\mathrm{II})}$ and $\tilde P_{\mathrm{out}}^{(\mathrm{II})}$. The Lean formalization uses explicit `QoSSIC` and `NHSIC` suffixes to keep both sets of declarations unambiguous.

## Module Map

| Module | File | Contents |
| :--- | :--- | :--- |
| Root export | [`Papers/arxiv_2204_06157.lean`](Papers/arxiv_2204_06157/) | Public re-export of all modules |
| System model & RS strategy | [`Papers/arxiv_2204_06157/SystemModel.lean`](Papers/arxiv_2204_06157/SystemModel.lean) | Channel gains, `τ`, SINRs, rates, `rsAlpha`, optimality (Sec. II) |
| Outage events | [`Papers/arxiv_2204_06157/OutageEvents.lean`](Papers/arxiv_2204_06157/OutageEvents.lean) | RS, QoS-SIC, NH-SIC events, partitions, measurability (Secs. III–IV) |
| Closed-form expressions | [`Papers/arxiv_2204_06157/OutageExpressions.lean`](Papers/arxiv_2204_06157/OutageExpressions.lean) | `muRepaired`, `muLiteral`, closed-form outage expressions (Secs. III–IV) |
| Exponential integrals | [`Papers/arxiv_2204_06157/ExponentialIntegrals.lean`](Papers/arxiv_2204_06157/ExponentialIntegrals.lean) | Slice measures and bivariate Fubini strip formulas |
| Outage probability | [`Papers/arxiv_2204_06157/OutageProbability.lean`](Papers/arxiv_2204_06157/OutageProbability.lean) | Appendix A, Theorems 1–2, Corollary 1, `(0, 1)` bounds (Sec. III) |
| High-SNR asymptotics | [`Papers/arxiv_2204_06157/HighSNRAsymptotics.lean`](Papers/arxiv_2204_06157/HighSNRAsymptotics.lean) | Remarks 1–3, diversity gain `1`, QoS-SIC floor (Secs. III–IV) |
| Benchmark comparison | [`Papers/arxiv_2204_06157/BenchmarkComparison.lean`](Papers/arxiv_2204_06157/BenchmarkComparison.lean) | QoS-SIC/NH-SIC closed forms, `ΔP_out^(II)`, `cond`, Examples 1–2 (Sec. IV) |
| Source discrepancy disproofs | [`Papers/arxiv_2204_06157/Errata.lean`](Papers/arxiv_2204_06157/Errata.lean) | Standard-Lean-axioms disproofs of the 4 localized discrepancies |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2204_06157
```

## Formalization Notes

This note records four localized, repairable formula discrepancies encountered when formalizing Hongwu Liu, Zhiquan Bai, Hongjiang Lei, Gaofeng Pan, Kyeong Jin Kim, and Theodoros A. Tsiftsis, *"A New Rate Splitting Strategy for Uplink CR-NOMA Systems"*, [`arXiv:2204.06157v1`](https://arxiv.org/abs/2204.06157) (`RS_CR_NOMA-arxiv.tex`). In each case, the repaired formula is proved unconditionally in `Papers/arxiv_2204_06157/`, and the printed expression is formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2204_06157/Errata.lean). All standing assumptions are jointly inhabited on the canonical complex Gaussian channel model (`Papers.arxiv_2204_06157.exists_nondegenerate_errata_witness`).

### 1. Singular Branch Condition of $\mu(\nu)$ in Theorem 1 and Corollary 1

- **Source location**: `RS_CR_NOMA-arxiv.tex:254` (Theorem 1, Eq. (8), defining $\mu(\nu)$ as used in Eq. (7)); also used at `RS_CR_NOMA-arxiv.tex:249` and Corollary 1 (`RS_CR_NOMA-arxiv.tex:280`, Eq. (11)).
- **Printed statement**:
  $$\mu(\nu) = \begin{cases} \eta_0 \varepsilon_1, & \text{if } \nu = 0, \\ \dfrac{e^{-\eta_0(\nu+1)} - e^{-\eta_0(\nu+1)(1+\varepsilon_1)}}{\nu+1}, & \text{otherwise.} \end{cases}$$
- **Discrepancy**: From the Appendix double integral (`RS_CR_NOMA-arxiv.tex:406`, Eq. (18)), $\mu(\nu)$ represents $\int_{\eta_0}^{\eta_0(1+\varepsilon_1)} e^{-(\nu+1)y}\,dy$. Its removable singularity occurs at $\nu + 1 = 0$, i.e. $\nu = -1$ (which arises in $\mu(-P_0 / P_1)$ whenever $P_0 = P_1$, as in Remark 1 and Fig. 1(a)), not at $\nu = 0$. Consequently, the `otherwise` branch leaves $\nu = -1$ with an unguarded $0 / 0$ denominator $\nu + 1 = 0$ (returning `0` under Lean's totalized division convention instead of $\eta_0 \varepsilon_1$), while at $\nu = 0$ the first branch returns $\eta_0 \varepsilon_1$ instead of $e^{-\eta_0} - e^{-\eta_0(1+\varepsilon_1)}$.
- **Repair and Lean verification**:
  - Repaired definition `Papers.arxiv_2204_06157.muRepaired` places the branch at `ν = -1` and agrees with `∫ y in η₀..(η₀ * (1 + ε₁)), Real.exp (-((ν + 1) * y))` for all `ν : ℝ` (`muRepaired_eq_intervalIntegral`).
  - For $P_0 \neq P_1$, the printed and repaired expressions agree (`pOutIILiteralExpr_eq_pOutIIExpr_of_ne`).
  - Disproofs under standard Lean axioms: `muLiteral_zero_ne_integral`, `muLiteral_neg_one_ne_integral`, `pOutIILiteralExpr_ne_outageProbII`, and `pOutLiteralExpr_ne_outageProbRS`; repaired theorems: `outageProbII_eq_pOutIIExpr` and `outageProbRS_eq_pOutExpr`.

### 2. High-SNR Quadratic Asymptotics for $P_{\mathrm{out}}^{(\mathrm{II})}$ and $P_{\mathrm{out}}^{(\mathrm{III})}$ in Remark 1

- **Source location**: `RS_CR_NOMA-arxiv.tex:290` (Remark 1, $P_0 = P_1 = P \to \infty$).
- **Printed statement**: $P_{\mathrm{out}}^{(\mathrm{II})} \approx \dfrac{\varepsilon_0 \varepsilon_1 (1 + \varepsilon_0)(1 + \varepsilon_1)}{P_1^2}$ and $P_{\mathrm{out}}^{(\mathrm{III})} \approx \dfrac{\varepsilon_0 \varepsilon_1 (1 + \varepsilon_0)}{P_1^2}$.
- **Discrepancy**: Taylor expansion of the exact formulas in Theorems 1 and 2 to order $P^{-2}$ yields:
  $$P_{\mathrm{out}}^{(\mathrm{II})} \sim \frac{\varepsilon_0 \varepsilon_1^2 (1 + \varepsilon_0)}{2 P^2}, \qquad P_{\mathrm{out}}^{(\mathrm{III})} \sim \frac{\varepsilon_0 \varepsilon_1 (1 + \varepsilon_0 / 2)}{P^2}.$$
  Since $\frac{\varepsilon_1}{2(1 + \varepsilon_1)} < \frac{1}{2} < 1$ and $\frac{1 + \varepsilon_0/2}{1 + \varepsilon_0} < 1$ for all $\hat R_0, \hat R_1 > 0$, neither printed expression is asymptotically equivalent to the corresponding outage probability. (The Remark 1 leading-order claim $P_{\mathrm{out}} \approx \eta_1$ and Remark 2 diversity gain $1$ remain unaffected because both terms are $o(P^{-1})$.)
- **Repair and Lean verification**:
  - Repaired asymptotics (for general ratio $P_0 = \kappa P, P_1 = P$ and diagonal $P_0 = P_1 = P$): `pOutIIExpr_isEquivalent`, `pOutIIExpr_diag_isEquivalent`, `pOutIIIExpr_isEquivalent`, `pOutIIIExpr_diag_isEquivalent`, and probability-level `outageProbII_isEquivalent`, `outageProbIII_isEquivalent`.
  - Disproofs under standard Lean axioms: `not_isEquivalent_pOutII_remark1Printed`, `not_isEquivalent_outageProbII_remark1Printed`, `not_isEquivalent_pOutIII_remark1Printed`, and `not_isEquivalent_outageProbIII_remark1Printed`.

### 3. QoS-SIC Case II Outage Formulas (Eq. (12) and High-SNR Regime $\varepsilon_0 \varepsilon_1 \ge 1$)

- **Source location**: `RS_CR_NOMA-arxiv.tex:303-305` (Eq. (12)) and `RS_CR_NOMA-arxiv.tex:312`.
- **Printed statements**:
  1. For $\varepsilon_0 \varepsilon_1 < 1$, line 303 evaluates the Case II expectation over $g_0 > B$ with $B = \dfrac{\eta_0(1+\varepsilon_1)}{1 - \varepsilon_0\varepsilon_1}$, and line 305 evaluates the integral on $(B, \infty)$ as
     $$\frac{e^{\frac{1}{P_1} - \left(\frac{1}{P_1\eta_0}+1\right)B}}{\frac{1}{P_1\eta_0}+1} - \frac{e^{-\eta_1 - (P_0\eta_1+1)B}}{P_0\eta_1+1}.$$
  2. For $\varepsilon_0 \varepsilon_1 \ge 1$, line 312 states $\bar P_{\mathrm{out}}^{(\mathrm{II})} = \dfrac{P_0 P_1 (\varepsilon_0 \varepsilon_1 - 1)}{(P_0 \varepsilon_1 + P_1)(P_0 + \varepsilon_0 P_1)}$.
- **Discrepancies**:
  1. When $\varepsilon_0 \varepsilon_1 < 1$, the lower bound $\frac{P_0 \varepsilon_0^{-1} g_0 - 1}{P_1}$ is strictly less than the upper bound $\frac{\varepsilon_1(1 + P_0 g_0)}{P_1}$ if and only if $g_0 < B$ (combined with Case II's $\tau > 0$ condition $g_0 > \eta_0$, giving $\eta_0 < g_0 < B$). For $g_0 > B$, the inner $g_1$-interval is empty; integrating over $(B, \infty)$ produces a strictly negative value at every valid choice of $(P_0, P_1, \hat R_0, \hat R_1)$ with $\varepsilon_0 \varepsilon_1 < 1$.
  2. When $\varepsilon_0 \varepsilon_1 \ge 1$, the true Case II region has $g_0 > \eta_0$, and the exact finite-SNR outage probability is $\frac{P_1 \varepsilon_0 e^{-\eta_0}}{P_0 + \varepsilon_0 P_1} - \frac{P_1 e^{-\eta_1(1+\varepsilon_0)-\eta_0}}{P_0 \varepsilon_1 + P_1}$. The expression on line 312 is its high-SNR limit as $P_0 = \kappa P, P_1 = P \to \infty$ rather than the finite-SNR value (in particular, at $\varepsilon_0 \varepsilon_1 = 1$ it evaluates to $0$, whereas the finite-SNR probability is strictly positive).
- **Repair and Lean verification**:
  - Repaired finite-SNR closed forms: `outageProbIIQoSSIC_eq_below` (`pOutIIQoSSICBelowExpr`) and `outageProbIIQoSSIC_eq_above` (`pOutIIQoSSICAboveExpr`), plus high-SNR convergence `tendsto_pOutIIQoSSICAboveExpr` / `tendsto_outageProbQoSSIC_above` and diversity-zero proofs `diversityGain_pOutIIQoSSICAboveExpr_zero` / `diversityGain_outageProbQoSSIC_zero`.
  - Disproofs under standard Lean axioms: `qosSIC_above_B_empty`, `pOutIIQoSSICLiteralExpr_neg`, `pOutIIQoSSICLiteralExpr_ne_outageProbIIQoSSIC`, and `pOutIIQoSSICAsympExpr_ne_outageProbIIQoSSIC_of_prod_eq_one`.

### 4. Numerical Typo in Example 2 ($\tilde R^{(\mathrm{II})}$ Denominator)

- **Source location**: `RS_CR_NOMA-arxiv.tex:344` (Example 2).
- **Printed statement**: For $g_0 = g_1 = 10$, $P_0 = 10$, $P_1 = 20$, and $\varepsilon_0 = 3$, the text prints $\tilde R^{(\mathrm{II})} = \log_2\left(1 + \frac{200}{201}\right) \approx 1.575$ BPCU (and repeats $\frac{200}{201}$ inside $\bar R^{(\mathrm{II})} = \max\{\log_2(1 + \frac{200}{201}), \log_2(1 + \frac{97}{3})\} \approx 5.059$).
- **Discrepancy**: Here $P_0 g_0 + 1 = 10 \cdot 10 + 1 = 101$ rather than $201$. Moreover, $\log_2(1 + \frac{200}{201}) < 1$, whereas the true value $\log_2(1 + \frac{200}{101})$ lies in $(1.575, 1.576)$, matching the reported decimal approximation $\approx 1.575$ BPCU.
- **Repair and Lean verification**:
  - Exact evaluation and decimal enclosure: `example2_rates` in `BenchmarkComparison.lean`.
  - Disproof under standard Lean axioms: `example2_printed_rate_lt_one_and_ne` in `Errata.lean`.
