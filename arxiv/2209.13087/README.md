# Formalization of *Several improved adaptive mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law* (`arXiv:2209.13087v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized statement discrepancies, verified counterexamples, and sharp parameter regimes for
Shuijiang Tang, *"Several improved adaptive mapped weighted essentially non-oscillatory scheme for
hyperbolic conservation law"* (`arXiv:2209.13087v1`, `template.tex`).
Every counterexample theorem below is formally proved in `Papers/arxiv_2209_13087/Errata.lean`
and `Papers/arxiv_2209_13087/Convergence.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and every corresponding downstream scheme theorem in the
formalization is proved under the sharp amended hypotheses.

### 1. Smoothness Indicator Asymptotic Branches — Eq. (8) (`template.tex:161–166`)

- **Note**: Eq. (8) (`template.tex:161–166`) writes the branch summary as
  $\beta_k = f'^2_j (1 + O(\Delta x)^2)$ when $f' \neq 0$ (omitting the $(\Delta x)^2$ factor
  present in Eq. (7), `template.tex:152–157`) and
  $\beta_k = \frac{13}{12} f''_j (\Delta x)^4 (1 + O(\Delta x))$ when $f' = 0$ (omitting the
  square on $f''_j$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_13087.errata_eq8_noncrit_refuted` (`Errata.lean`): for $f(y) = y$ at
    $x = 0$, $f'(0) = 1$ and $\beta_0 = h^2$, so $\beta_0 / f'(0)^2 \to 0 \neq 1$ as $h \to 0$
    and $\beta_0 - f'(0)^2$ is not $o(1)$.
  - `Papers.arxiv_2209_13087.errata_eq8_crit_refuted` (`Errata.lean`): for $f(y) = 2 y^2$ at
    $x = 0$, $f'(0) = 0$ and $f''(0) = 4$, while $\beta_1 = \frac{13}{12}\cdot 16 h^4$, so
    $\beta_1 / (\frac{13}{12} f''(0) h^4) = 4 \neq 1$ for all $h \neq 0$.
- **Sharp formulation**: `weno5JSBeta_noncrit_isBigO`, `weno5JSBeta_noncrit_ratio_isBigO`,
  `weno5JSBeta_crit_isBigO`, and `weno5JSBeta_crit_one_isBigO` (`WenoJS.lean`) prove
  $\beta_k = f'(x)^2 h^2 + O(h^4)$ when $f'(x)$ is general and
  $\beta_k = \frac{13}{12} (f''(x))^2 h^4 + O(h^5)$ when $f'(x) = 0$.

### 2. WENO-PM Properties & WENO-IM Exponent / Endpoint Slopes — Eqs. (16), (18) (`template.tex:217–223, 253–257`)

- **Source discrepancies**:
  1. In Eq. (16) (`template.tex:221`), the fourth property duplicates $g_{PM}(1;n) = 1$ (with
     $g'_{PM}(1;n) = 0$) instead of stating the left-endpoint conditions $g_{PM}(0;n) = 0$ and
     $g'_{PM}(0;n) = 0$.
  2. In Eq. (18) (`template.tex:254`), the denominator writes $(\omega_k - d_k)^m A$, whereas the
     accompanying text (`template.tex:256`) mentions only $A > 0$ and positive even $n$ without
     constraining $m$ to equal $n$. With $m \neq n$, the mapping fails $g(0) = 0$ and $g(1) = 1$.
  3. `template.tex:256` asserts that Eq. (18) also satisfies all properties in Eq. (16), which
     includes $g'(1) = 0$ (and $g'(0) = 0$ in the intended left-endpoint slot). Instead, $g_{IM}$
     has finite positive slopes strictly greater than $1$ at both endpoints.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_13087.errata_eq18_distinct_exponents` (`Errata.lean`): for $d = 1/10$,
    $A = 1/10$, $n = 4$, and $m = 2$, the un-amended formula evaluates to $99/1000 \neq 0$ at $0$
    and $829/1000 \neq 1$ at $1$.
  - `Papers.arxiv_2209_13087.errata_eq18_deriv_endpoints_nonzero` (`Errata.lean`): for every
    $d \in (0, 1)$, $A > 0$, and positive even $n \ge 2$,
    $\mathrm{deriv}(g_{IM}\,d\,A\,n)\,0 = 1 + 1/(A d^{n-1}) > 1$ and
    $\mathrm{deriv}(g_{IM}\,d\,A\,n)\,1 = 1 + 1/(A (1 - d)^{n-1}) > 1$.
- **Sharp formulation**: `ClassicalMapped.lean` proves `gPM_zero`, `hasDerivAt_gPM_zero`, `gPM_one`,
  `hasDerivAt_gPM_one` for WENO-PM, and proves `gIM_zero`, `gIM_target`, `gIM_one`,
  `hasDerivAt_gIM_zero`, `hasDerivAt_gIM_one`, `gIM_strictMonoOn`, `iteratedDeriv_gIM_target`,
  and `wenoIM_fifth_order` for $g_{IM}$ with unified exponent $n$.

### 3. WENO-RM Formula Typo & Sign/Monotonicity Regime — Eqs. (20)–(23) (`template.tex:266–291`)

- **Source discrepancies**:
  1. Eq. (20) (`template.tex:266`) writes $a_{m+s+1}$ for the highest-degree coefficient alongside
     $\omega_k^{m+\tau+1}$ (typo for $a_{m+\tau+1}$, matching Eqs. (21)–(22) at
     `template.tex:270–281`).
  2. Eq. (23) (`template.tex:285–291`) states unconditional monotonicity of $g_{RM}(\omega; m, n, \tau)$
     on $[0, 1]$ under $m \le n$ (`template.tex:268`). For $\tau = 1$ and $m \le n$, the
     denominator polynomial `rmDenomPoly` can change sign inside $(0, 1)$, breaking monotonicity.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_13087.errata_eq20_rm_denom_neg` (`Errata.lean`): for $d = 1/10$, $m = 2$,
    $n = 4$, $\tau = 1$, `rmDenomPoly (1/10) 2 4 1 (4/100) = -9891 / 781250000 < 0`.
  - `Papers.arxiv_2209_13087.errata_eq20_rm_not_monotoneOn` (`Errata.lean`):
    `¬ MonotoneOn (gRM (1/10) 2 4 1) (Icc 0 1)`.
- **Sharp formulation**: `ClassicalMapped.lean` proves `gRM_monotoneOn` for even $n$ under explicit
  positivity of `rmDenomPoly` and nonnegativity of $(n+1) P - P'(\omega - d)$ on $[0, 1]$, and
  verifies both unconditionally for the paper's `WENO-RM260` choice ($m = 2, n = 6, \tau = 0$) at
  all ideal WENO5 weights (`rm260_denom_pos`, `rm260_deriv_cond_nonneg`, `rm260_monotoneOn`,
  `wenoRM260_fifth_order`).

### 4. WENO-AIM Parity Condition & Endpoint Derivative Typos — Eq. (27) (`template.tex:330–337`)

- **Source discrepancies**:
  1. Eq. (27) (`template.tex:332`) states monotonicity on $[0, 1]$ whenever $n \ge m - 1$, omitting
     the parity requirement that $n$ be even (`template.tex:323`). For odd $n$, $(\omega - d)^n$
     changes sign on $[0, d)$.
  2. Eq. (27) (`template.tex:334`) writes $g'_{AIM}(0) = \cdots = g^{(n)}_{AIM}(0) = 0$ at $0$
     rather than at $d_k$, immediately preceding $g'_{AIM}(0) = g'_{AIM}(1) = 1$ for $m > 1$
     (`template.tex:335`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_13087.errata_eq27_odd_not_monotoneOn` (`Errata.lean`): for odd $n = 3$,
    $m = 2$ ($n \ge m - 1$), $s = 100$, $d = 3/5$, `¬ MonotoneOn (gAIM (3/5) 100 3 2) (Icc 0 1)`.
  - `Papers.arxiv_2209_13087.errata_eq27_deriv_zero_nonzero` (`Errata.lean`): for all
    $d \in (0, 1)$, $s \in \mathbb{R}$, $n \ge 2$, and $m \ge 2$, `deriv (gAIM d s n m) 0 = 1 ≠ 0`.
  - `Papers.arxiv_2209_13087.errata_eq27_m1_deriv_zero_sharp` (`Errata.lean`): confirms
    $m > 1$ is sharp for unit endpoint slopes (`deriv (gAIM (1/10) 1 4 1) 0 = 1001 ≠ 1`).
- **Sharp formulation**: `ClassicalMapped.lean` proves `gAIM_strictMonoOn` for even $n \ge 2$ and
  $m \ge 2$ with $s \ge 0$, `iteratedDeriv_gAIM_target` at $d$, and `hasDerivAt_gAIM_zero` /
  `hasDerivAt_gAIM_one` with unit slopes at $0$ and $1$.

### 5. `WENO-AIMS` Monotonicity Regime & Remark 2 Bound — Eqs. (34), (36), Figs. 7–8, Remark 2 (`template.tex:383–397, 435–464`)

- **Source discrepancies**:
  1. `template.tex:397` states that the symmetric operator $\phi_S$ in Eq. (36) ($\kappa \ge 2$,
     $\chi \ge 0$) unconditionally satisfies the differential condition Eq. (34)
     ($(n + 1)\phi - \phi'(\omega - d) \ge 0$) and hence monotonicity Eq. (27). Both Eq. (34) and
     monotonicity of $g_{AIMS}$ fail for sufficiently large $\chi$ (such as $\chi = 1000$ when
     $n = 4$) and for $n = 2$ (such as $\chi = 100$).
  2. Remark 2 (`template.tex:442`) states $\kappa, \iota > 2$ for the asymmetric operator
     `min (ω^κ) ((1 - ω)^ι)`, whereas $2 \le \kappa, \iota$ ($\kappa \neq \iota$) already suffices.
  3. `template.tex:444` and the captions of Figs. 7–8 (`template.tex:454, 461–462`) refer to Eq.
     `(37)` instead of Eq. `(38)`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_13087.errata_eq34_phiSymm_chi1000_n4_fails` and
    `Papers.arxiv_2209_13087.errata_gAIMS_chi1000_n4_not_monotoneOn` (`Errata.lean`): at
    $\chi = 1000, \kappa = 2, n = 4, d = 1/10$, Eq. (34) fails at $\omega = 51/100$ and
    `gAIMPhi (1/10) 10000 4 (phiSymm 1000 2)` is not monotone on $[0, 1]$.
  - `Papers.arxiv_2209_13087.errata_eq34_phiSymm_chi100_n2_fails` and
    `Papers.arxiv_2209_13087.errata_gAIMS_chi100_n2_not_monotoneOn` (`Errata.lean`): at
    $\chi = 100, \kappa = 2, n = 2, d = 1/10$, Eq. (34) fails at $\omega = 11/20$ and
    `gAIMPhi (1/10) 10000 2 (phiSymm 100 2)` is not monotone on $[0, 1]$.
  - `Papers.arxiv_2209_13087.errata_remark2_minAsymmOp_sharp` (`Errata.lean`):
    `IsGenWidthOperator (minAsymmOp 2 3)` holds even though $\kappa = 2$ violates $2 < \kappa$.
- **Sharp formulation**: `AdaptiveAIM.lean` proves Eq. (34), strict monotonicity, and full mapping
  properties of `WENO-AIMS` for $\kappa = 2$, $0 \le \chi \le 100$, $n \in \{4, 6\}$, and
  $d \in \{1/10, 3/5, 3/10\}$ (`phiSymm_satisfiesAIMDiffCond`, `gAIMS_properties`), and proves
  fifth-order critical-point accuracy for all $0 \le \chi$ (`wenoAIMS_fifth_order`). By contrast,
  `phiAsymm_satisfiesAIMDiffCond_kappa_two`, `gAIMA_properties`, and `wenoAIMA_fifth_order` hold
  unconditionally for all $\chi > -1$, even $n \ge 2$, and $d \in (0, 1)$.

### 6. Adaptive `WENO-APM` & `WENO-ARM` Properties — Sections 3.2–3.3 & Figs. 9–10 (`template.tex:473–513`)

- **Source discrepancies**:
  1. **Smooth limit of $s$ (`template.tex:477, 480`)**: `template.tex:480` writes $s = c d_k$ when
     the solution is smooth. For any positive step size $h > 0$ (with $\beta_k \ge 0$ and
     $\varepsilon_m = h^5$), `s` is strictly smaller than $c d_k$, approaching $c d_k$ as $h \to 0$.
  2. **Monotonicity at large $\chi$ (`template.tex:480, 511`)**: `template.tex:480` and
     `template.tex:511` state that $g_{APM}$ and $g_{ARM}$ satisfy the monotonicity/property lists
     Eq. (16) and Eq. (23) for `phiSymm` ($\chi \ge 0$). Just as for `WENO-AIMS`, monotonicity fails
     when $\chi = 1000$.
  3. **Second derivative $g''_{ARM}(0)$ (`template.tex:511`)**: claiming Eq. (23) for $g_{ARM}$
     with $m = 2, n = 6, \tau = 0$ entails $g''_{ARM}(0) = 0$; in fact, for $s > 0$ ($\chi \ge 0$
     for `gARMS`, arbitrary $\chi$ for `gARMA`), both `gARMS` and `gARMA` have strictly positive
     second derivative at $0$ (and unit first derivative at $0$ and $1$).
  4. **Closeness comparisons in Figs. 9–10 (`template.tex:482, 513`)**: inspecting Figs. 9–10
     ($d = 0.3, s = 10, \chi = 1, n = 6$), the text states that $g_{APMA}$ (and $g_{ARMA}$ in
     Fig. 10) is closer to $d_k$ than $g_{APMS}$ ($g_{ARMS}$). This comparison holds precisely for
     $\omega^2 - 2\omega + 1/4 \le 0$ (i.e. $\omega \in [1 - \sqrt{3}/2, 1]$, which contains
     $[0.3, 1]$), and reverses on $[0, 1 - \sqrt{3}/2)$.
  5. **Minor numbering and caption slips**: `template.tex:475` cites `(19)`, `(36)`, `(37)` for
     `(15)`, `(36)`, `(38)`; `template.tex:480` cites `(18)` for `(16)`; Fig. 9 caption
     (`template.tex:492`) prints $n = 2$ whereas `template.tex:482` and the plotted curve use
     $n = 6$; `template.tex:513` writes $g_{APMA}/g_{APMS}$ in place of $g_{ARMA}/g_{ARMS}$.
- **Formal refutations and sharp results**:
  - `Papers.arxiv_2209_13087.sAPMRM_lt_limit` (`Errata.lean`) proves
    `c * d * aimLambda β (h ^ 5) < c * d` for $h > 0$, while `sAPMRM_smooth_tendsto` and
    `sAPMRM_shifted_smooth_tendsto` (`Convergence.lean`) prove convergence to $c d$.
  - `Papers.arxiv_2209_13087.errata_gAPMS_chi1000_not_monotoneOn'` and
    `Papers.arxiv_2209_13087.errata_gARMS_chi1000_not_monotoneOn'` (`Convergence.lean`, via
    `Errata.lean`) disprove monotonicity on $[0, 1]$ at $d = 1/10, n = 6, s = 1, \chi = 1000$,
    while `gAPMS_strictMonoOn` and `gARMS_strictMonoOn` prove strict monotonicity for
    $0 \le \chi \le 100, n \in \{4, 6\}$, and `gAPMA_strictMonoOn`, `gARMA_strictMonoOn` hold
    for all $\chi > -1$.
  - `Papers.arxiv_2209_13087.errata_gARMS_second_deriv_zero_nonzero'` proves
    `iteratedDeriv 2 (gARMS d s χ) 0 = s * (χ + 4) / (2 * d ^ 5) ≠ 0`, and
    `Papers.arxiv_2209_13087.errata_gARMA_second_deriv_zero_nonzero'` proves
    `iteratedDeriv 2 (gARMA d s χ) 0 = 2 * s / d ^ 5 ≠ 0`.
  - `Papers.arxiv_2209_13087.gAPMA_abs_sub_le_gAPMS` and
    `Papers.arxiv_2209_13087.gARMA_abs_sub_le_gARMS` (`Convergence.lean`) prove the closeness
    inequality on $\omega^2 - 2\omega + 1/4 \le 0$, while
    `Papers.arxiv_2209_13087.errata_gAPMA_left_further_than_gAPMS` and
    `Papers.arxiv_2209_13087.errata_gARMA_left_further_than_gARMS` (`Convergence.lean`)
    witness the reversal at $\omega = 1/10$ for $d = 3/10, s = 10, \chi = 1, n = 6$.

## Source & Attribution

- **Title**: *Several improved adaptive mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law*
- **Author(s)**: Shuijiang Tang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.13087v1 (`arXiv:2209.13087v1`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of the mathematical definitions, mapping-function
analysis, smoothness-indicator asymptotics, critical-point fifth-order convergence proofs, and
TVD Runge–Kutta stability theory from Shuijiang Tang, *"Several improved adaptive mapped weighted
essentially non-oscillatory scheme for hyperbolic conservation law"* (`arXiv:2209.13087v1`), placed
inside `namespace Papers.arxiv_2209_13087` and built on the shared fifth-order WENO carrier in
`PaperLib.NumericalAnalysis.FiniteDifference.Weno5` and the SSP Runge–Kutta carrier in
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`.

Every theorem, counterexample, and fifth-order convergence result in this formalization is proved
strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` and no custom axioms or unproved hypotheses.

### Formalization Scope

- **Covered mathematical theory**:
  - Section 2.1 (`WENO-JS`): candidate substencil fluxes, Jiang–Shu smoothness indicators and
    nonlinear power weights, $O(h^6)$ Taylor expansions at both $x$ and $x - h$, $O(h^5)$ fifth-order
    flux difference convergence away from critical points ($f'(x) \neq 0$), $O(h)$ weight
    convergence at critical points ($f'(x) = 0, f''(x) \neq 0$), and an explicit counterexample
    witnessing critical-point order loss.
  - Sections 2.2–2.6 (classical mapped WENO schemes): `WENO-M`, `WENO-PM`, `WENO-IM`, `WENO-RM`
    (including verified `WENO-RM260` with $m = 2, n = 6, \tau = 0$), and `WENO-AIM`, covering fixed
    points, positivity, monotonicity, endpoint and target-weight derivatives, local asymptotic order
    near ideal weights, and $O(h^5)$ fifth-order accuracy on WENO-JS base weights.
  - Section 3.1 (`WENO-AIMφ`, `WENO-AIMS`, `WENO-AIMA`, Remarks 1–2): center-symmetric and
    generalized width operators, generalized `WENO-AIMφ` mapping calculus, the symmetric local
    operator $\phi_S$ (`WENO-AIMS`) and asymmetric local operator $\phi_A$ (`WENO-AIMA`), the
    additional operator families of Remarks 1–2 (`polyOp`, `minSymmOp`, `sinSymmOp`, `minAsymmOp`),
    unconditional/sharp monotonicity regimes, and central-range width comparisons.
  - Sections 3.2–3.3 (`WENO-APM`, `WENO-APMS`, `WENO-APMA`, `WENO-ARM`, `WENO-ARMS`, `WENO-ARMA`):
    dynamic smoothness-scaling parameter $s = c d_k \min(\beta) / (\max(\beta) + \varepsilon_m)$,
    its smooth-region limit $s \to c d_k$ as $h \to 0$ and discontinuity degeneration $s = 0$ when
    $\min(\beta) = 0$ with $\varepsilon_m > 0$, mapping properties, monotonicity, central-range
    comparisons, and end-to-end adaptive $O(h^5)$ accuracy.
  - Section 4 (TVD-RK3 time integration, Eq. (47)): three-stage third-order SSP/TVD Runge–Kutta
    operator `tvdRK3Step` (instantiating `shuOsherStages` from
    `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`), explicit stage/forward-Euler forms,
    and convex-functional and seminorm stability bounds (`tvdRK3Step_convex_bound`,
    `tvdRK3Step_norm_le`).
  - Formalization notes and sharp parameter regimes: verified counterexamples and amended formulations for
    discrepancies in `template.tex`, documented in
    [Formalization Notes](#formalization-notes).
- **Empirical evaluations and PDE benchmarks (Sections 3.4, 4, and 5)**: Section 3.4's
  approximate dispersion relation plots and empirical calibration tables (Tables 1–6 selecting
  $\chi = 100, c = 10^4$), Section 4's 1D/2D advection and Euler simulation experiments and CPU
  timing tables (Tables 7–9, Figs. 22–30), and Section 5's qualitative summary are empirical
  numerical evaluations rather than formal mathematical theorems (whereas the analytical TVD-RK3
  SSP stability bound of Eq. (47) is formalized in `AdaptiveRM.lean`); discrete PDE solvers are
  not implemented.

## Module Structure

- `Papers/arxiv_2209_13087.lean`: root entry module exporting all 10 modules below.
- `Papers/arxiv_2209_13087/MappedFramework.lean`: `mappedWeights` normalization/positivity/accuracy
  bounds (`mappedWeno5_fifth_order`, `mappedWeno5_fifth_order_of_order_one`) and general
  `rationalMapping` calculus (monotonicity, `iteratedDeriv`, local $(\omega - d)^{n+1}$ asymptotics).
- `Papers/arxiv_2209_13087/WenoJS.lean`: candidate fluxes (`wenoJSSubFlux*`), nonlinear weights
  (`wenoJSWeight`), and $O(h^6)$ smoothness indicator Taylor expansions (`weno5JSBeta_noncrit_isBigO`,
  `weno5JSBeta_crit_isBigO`, `weno5JSBeta_crit_one_isBigO`).
- `Papers/arxiv_2209_13087/WenoJSAsymptotics.lean`: general power-weight asymptotic theorem
  (`powerWeight_sub_linear_of_expansion`), regular-point weight convergence `wenoJSWeight_noncrit_isBigO`,
  shifted cancellation `wenoJSWeight_noncrit_diff_isBigO`, and fifth-order WENO-JS accuracy away
  from critical points (`wenoJSRecon_noncrit_fifth_order`).
- `Papers/arxiv_2209_13087/WenoJSCritical.lean`: critical-point $O(h)$ weight reduction
  (`wenoJSWeight_crit_isBigO`) and counterexample `f(y) = y^2 + y^3` showing non-$O(h^2)$ weight
  convergence (`wenoJSWeight_crit_not_isBigO_sq`).
- `Papers/arxiv_2209_13087/ClassicalMapped.lean`: classical mappings `gM`, `gPM`, `gIM`, `gRM`
  (plus `rm260_denom_pos`, `rm260_monotoneOn`, `wenoRM260_fifth_order`), and `gAIM`, including fixed
  points, monotonicity, endpoint/target derivatives, and fifth-order convergence theorems.
- `Papers/arxiv_2209_13087/AdaptiveAIM.lean`: `IsWidthOperator`, `IsGenWidthOperator`,
  `SatisfiesAIMDiffCond`, `gAIMPhi`, symmetric `phiSymm` (`WENO-AIMS`), asymmetric `phiAsymm`
  (`WENO-AIMA`), and Remarks 1–2 (`polyOp`, `minSymmOp`, `sinSymmOp`, `minAsymmOp`).
- `Papers/arxiv_2209_13087/AdaptivePM.lean`: adaptive scaling parameter `sAPMRM`, generalized
  `gAPM`, `gAPMS`, and `gAPMA`, continuity, strict monotonicity, smooth/discontinuity behavior, and
  `wenoAPM_fifth_order` / `wenoAPMS_fifth_order` / `wenoAPMA_fifth_order`.
- `Papers/arxiv_2209_13087/AdaptiveRM.lean`: generalized `gARM`, `gARMS`, and `gARMA`, strict
  monotonicity at ideal WENO5 weights (`m = 2, n = 6, τ = 0`), fifth-order convergence theorems, and
  TVD-RK3 SSP stability bridged to `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`
  (`tvdRK3Step`, `tvdRK3Step_eq_stages`, `tvdRK3Step_eq_forwardEuler`, `tvdRK3Step_convex_bound`,
  `tvdRK3Step_norm_le`).
- `Papers/arxiv_2209_13087/Errata.lean`: formal standard-Lean-axiom counterexamples and sharpness
  results for Eq. (8), Eqs. (16)/(18), Eqs. (20)–(23), Eq. (27), Eq. (34)/`WENO-AIMS`/Remark 2,
  and Sections 3.2–3.3.
- `Papers/arxiv_2209_13087/Convergence.lean`: shifted smoothness-indicator asymptotics
  (`wenoJSWeight_smooth_isBigO`), end-to-end fifth-order accuracy of all 13 classical and adaptive
  mapped schemes directly on WENO-JS base weights (`weno*_fifth_order_wenoJS`), dynamic adaptive
  scaling limits and fifth-order convergence with $s(h)$ (`weno*_adaptive_fifth_order`),
  central-range closeness comparisons (`gAIMS_abs_sub_le_of_le`, `gAIMA_abs_sub_le_gAIM`,
  `gAPM_abs_sub_le_gPM`, `gARM_abs_sub_le_gRM`, `gAPMA_abs_sub_le_gAPMS`, `gARMA_abs_sub_le_gARMS`),
  and bridges to the `gAPMS`/`gARMS`/`gARMA` counterexamples.

## Verification

Verified under Lean 4 (`v4.36.0`):
- Scoped build: `lake build`
- Scoped linter: `lake exe runLinter --no-build`
- Scoped module-system check: `lake exe module-system Papers.arxiv_2209_13087`
- Scoped axiom audit: `lake exe axioms --module Papers.arxiv_2209_13087` (confirming only
  standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
