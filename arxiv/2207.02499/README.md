# Periodic and Solitary Wave Solutions of the Long Wave-Short Wave Yajima-Oikawa-Newell Model (`arXiv:2207.02499v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Periodic and solitary wave solutions of the long wave-short wave
Yajima-Oikawa-Newell model* (`arXiv:2207.02499v1`, `Fluids 2022, 7, 227`,
`YON_fluids_arXiv.tex`). All definitions, constructions, PDE/ODE
reductions, explicit periodic/soliton/rational wave families, conservation laws, and locally
repairable source discrepancies are formalized inside `namespace Papers.arxiv_2207_02499`
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical
complete elliptic integrals, hyperbolic identities, and symmetric second-derivative infrastructure
from `Mathlib`, `TauCeti`, and `PaperLib`.

Minor typographical and statement discrepancies in the compiled source are documented with
standard-Lean-axioms counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and
[`Errata.lean`](Papers/arxiv_2207_02499/Errata.lean). Section 4 (`Conclusions`) discusses preliminary numerical stability
simulations (method-of-lines pseudospectral discretization with Dormand-Prince time stepping) and
MATLAB heatmap plots (Figures 1-4), which are numerical/visual remarks rather than mathematical
theorems; the parameter tuples of Figures 1-4 are formally verified as exact solutions of the YON
model (`fig1_ellipticCn_isYONSolve`, `fig2_ellipticDn_isYONSolve`, `isYONSolve_brightSoliton_fig3`,
`isYONSolve_rational1_smooth_fig4`, and `isYONSolveOn_rational1_fig4`).

## Source & Attribution

- **Title**: *Periodic and solitary wave solutions of the long wave-short wave Yajima-Oikawa-Newell model*
- **Author(s)**: Marcos Caso-Huerta, Antonio Degasperis, Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal
- **Copyright**: Copyright © 2022 Marcos Caso-Huerta, Antonio Degasperis, Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02499 (`arXiv:2207.02499v1`); DOI: https://doi.org/10.3390/fluids7070227; Fluids 2022, 7, 227
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

| Module | Mathematical Content (`YON_fluids_arXiv.tex`) |
| :--- | :--- |
| [`Papers/arxiv_2207_02499.lean`](Papers/arxiv_2207_02499/) | Root export importing all seven modules below |
| [`Defs.lean`](Papers/arxiv_2207_02499/Defs.lean) | Coordinate partial derivatives (`dx`, `dt`, `dxx`), `(YO)`, `(N)`, `(YON)` PDE predicates, constant/dispersion solutions |
| [`SymmetriesAndLax.lean`](Papers/arxiv_2207_02499/SymmetriesAndLax.lean) | Reductions to `(YO)`/`(N)`, `3 × 3` Lax pair compatibility equivalence, space/time/phase/scaling symmetries and `α → 0` limit (Sec. 1) |
| [`TravellingWaveODE.lean`](Papers/arxiv_2207_02499/TravellingWaveODE.lean) | Travelling-wave ansatz, ODE reductions, repaired `c₃`/`μ₀` quartic equivalence, converse PDE theorem, and `sn` non-existence (Sec. 2 & 2.1) |
| [`EllipticSolutions.lean`](Papers/arxiv_2207_02499/EllipticSolutions.lean) | Jacobi `cn` and repaired `dn` periodic wave solutions, amplitudes, periods, `m = 0` plane-wave limit, and Figs. 1-2 witnesses (Sec. 2.2-2.3) |
| [`SolitonAndRational.lean`](Papers/arxiv_2207_02499/SolitonAndRational.lean) | Dark/bright `sech` solitons, repaired `|V b / (4 α²)|` background, `m → 1⁻` limits, first rational (literal & smooth), repaired second rational (Sec. 2.4-2.5) |
| [`ConservationLaws.lean`](Papers/arxiv_2207_02499/ConservationLaws.lean) | Third-order derivative `dxxx`, `IsConservationLaw*`, off-shell multiplier identity, five conserved densities/fluxes `(ρ₀, f₀)`–`(ρ₄, f₄)`, plane-wave witness (Sec. 3 & App. A) |
| [`Errata.lean`](Papers/arxiv_2207_02499/Errata.lean) | Standard-Lean-axioms counterexamples to the source discrepancies listed in [Formalization Notes](#formalization-notes) |

## Key Formalized Results

- **Model Unification, Lax Pair, and Symmetries (`SymmetriesAndLax.lean`)**:
  - `isYOSolve_iff_isYONSolve` and `isNewellSolve_iff_isYONSolve` establish exact solution
    equivalences between YON and the Yajima-Oikawa (`α = 0, β = 1`) and Newell (`α = σ, β = 0`,
    `L ↦ σ L`) systems.
  - `isYONSolveAt_iff_laxCompat_zero` proves pointwise equivalence between `IsYONSolveAt` and the
    zero-curvature compatibility condition `X_t - T_x + [X, T] = 0` for the `3 × 3` Lax pair
    `yonX`, `yonT`.
  - `IsYONSolveAt.yonScale`, `tendsto_yonScaleS_nhdsNE_zero`, `tendsto_yonScaleL_nhdsNE_zero`,
    `IsYONSolveAt.yonZeroScale`, and `IsYONSolveAt.yonBetaZeroScale` verify the general scaling
    symmetry, its `α → 0` exponential limit to shifts, and the `α = 0` and `β = 0` special scalings.
- **Travelling Waves and Elliptic Families (`TravellingWaveODE.lean`, `EllipticSolutions.lean`)**:
  - `isYONSolveAt_travelling_iff`, `four_sq_mul_sQuad_eq`, `phase_from_u_eq`, and
    `isYONSolveAt_travelling_of_u_ode` formalize the ODE reduction and converse PDE theorem.
  - `no_nonconstant_jacobiSn_solution` and `no_nonconstant_jacobiSn_travelling` rule out
    non-constant real Jacobi `sn` waves.
  - `isYONSolve_ellipticCn`, `isYONSolve_ellipticDn`, and `isYONSolve_ellipticDn_of_paper_cond`
    prove global YON validity for the Jacobi `cn` and repaired `dn` periodic wave families, together
    with exact extrema, swing amplitudes, spatial/temporal periods, and the `m = 0` plane-wave limit.
- **Solitons, Degenerations, and Rational Solutions (`SolitonAndRational.lean`)**:
  - `isYONSolve_soliton`, `isYONSolve_soliton_boundary_pos`, `isYONSolve_soliton_b_zero`, and
    `isYONSolve_brightSoliton` cover the generic, boundary, zero-background, and bright `sech`
    solitons; `tendsto_cn_*_nhdsLT_one` and `tendsto_dn_*_nhdsLT_one` prove the `m → 1⁻`
    degeneration limits.
  - `isYONSolve_rational1_smooth` and `isYONSolve_rational1Newell_smooth` provide globally smooth
    extensions of the first rational solution across `x = V t` (complemented by `isYONSolveOn_rational1`
    away from `x = V t`); `isYONSolve_rational2` and `isNewellSolve_rational2` establish global YON
    and Newell validity for the second bright rational wave with repaired `ω = -V² / 4`.
- **Conservation Laws (`ConservationLaws.lean`)**:
  - `yon1_multiplier_identity` and `yon1_multiplier_identity_complex` formalize the multiplier
    derivation for `(ρ₁, f₁)`, and `isConservationLaw_yon0` through `isConservationLaw_yon4` verify
    all five conservation laws on classical YON solutions (with `ContDiff ℝ 2` Schwarz symmetry for
    `k = 2, 3, 4`), inhabited by the non-constant plane-wave solution `nonvacuity_conservationLaws_planeWave`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2207_02499'
lake exe axioms --module 'Papers.arxiv_2207_02499'
```

## Formalization Notes

This document records minor formula, notation, and statement discrepancies observed while
formalizing `YON_fluids_arXiv.tex` (`arXiv:2207.02499v1`, *Periodic and solitary wave solutions of
the long wave-short wave Yajima-Oikawa-Newell model*, by Marcos Caso-Huerta, Antonio Degasperis,
Priscila Leal da Silva, Sara Lombardo, and Matteo Sommacal). All discrepancies below are locally
repairable; each is accompanied by a concrete counterexample in `Papers/arxiv_2207_02499/Errata.lean`
proved under standard Lean axioms alongside the repaired construction in the main modules.

---

### 1. General Scaling Symmetry Phase Time Variable (`YON_fluids_arXiv.tex:175`)

- **Source text**: Line 175 writes the scaling transformation as
  $(x, t, S, L) \mapsto (\varepsilon^{-1} x, \varepsilon^{-2} t,
  \varepsilon \exp[i \frac{(\varepsilon^2 - 1)\beta^2 t}{4\alpha^2}] S,
  \varepsilon L - \frac{(\varepsilon - 1)\beta}{2\alpha^2})$, using $t$ in the phase exponent on
  the new coordinates $(\bar{x}, \bar{t}) = (\varepsilon^{-1} x, \varepsilon^{-2} t)$ rather than
  the rescaled time $\bar{t}$ (equivalently $t_{\text{old}} = \varepsilon^2 \bar{t}$). Writing the
  transformed fields directly as functions of $(\bar{x}, \bar{t})$ with old time
  $\varepsilon^2 \bar{t}$ in the exponential fails the YON PDE.
- **Disproof & repair**:
  - Disproof: `Papers.arxiv_2207_02499.erratum_line175_scaling_old_time_fails` shows that at
    $\alpha = 1, \beta = 1, \varepsilon = 2$, substituting old time into the exponential phase
    (`yonScaleSLiteralOldTime`) fails `IsYONSolveAt` on the constant solution $(1, 2)$.
  - Repair: `Papers.arxiv_2207_02499.yonScaleS`, `yonScaleL`, and `IsYONSolveAt.yonScale`
    (`SymmetriesAndLax.lean`) place the new time $\bar{t}$ in the phase exponent
    $(\varepsilon^2 - 1)\beta^2 \bar{t} / (4\alpha^2)$ (i.e., $t = \varepsilon^{-2} t_{\text{old}}$
    when acting via pullback $S(\varepsilon \bar{x}, \varepsilon^2 \bar{t})$) and prove full YON
    solution invariance.

### 2. Typographical Coefficients in $\mu_0$ and $c_3$ (`YON_fluids_arXiv.tex:408, :423`)

- **Source text**:
  - Line 408 prints the $c$-linear term of $\mu_0$ as $2\alpha V^2 (\mu_2 + 6\omega)$ in the
    numerator over $2\alpha^3$, instead of $2\alpha^2 V (\mu_2 + 6\omega)$.
  - Line 423 prints $c_3 = \frac{V^3[-2\alpha^3 \mu_1 + 2\alpha^2 \mu_2(c + \alpha V) - (c + \alpha V)^3]}{32\alpha^4}$
    with leading factor $V^3$ instead of $-V$ (equivalently, $V [2\alpha^3 \mu_1 - 2\alpha^2 \mu_2 (c + \alpha V) + (c + \alpha V)^3] / (32\alpha^4)$).
- **Disproof & repair**:
  - Disproofs: `Papers.arxiv_2207_02499.erratum_line408_mu0_typo_fails` and
    `Papers.arxiv_2207_02499.erratum_line423_c3_typo_fails` verify that the printed formulas break
    the exact algebraic equivalence between the travelling-wave quadrature and `\eqref{diffellip}`.
  - Repairs: `Papers.arxiv_2207_02499.yonMu0`, `yonC3`, and `four_sq_mul_sQuad_eq`
    (`TravellingWaveODE.lean`).

### 3. Section 2.1 Constant-Term Non-Reality Remark (`YON_fluids_arXiv.tex:505`)

- **Source text**: Line 505 states that setting the constant term of the degree-4 polynomial in
  $\operatorname{sn}(a(z - z_0), m)$ to zero returns a non-real $\omega$ for any choice of the
  other parameters.
- **Disproof & repair**:
  - Disproof: `Papers.arxiv_2207_02499.erratum_line505_sn_const_term_real_omega` gives concrete
    real parameters ($\alpha = 1, \beta = 0, V = 2, \omega = 1/2, c = 0, \mu_2 = 0, \gamma_0 = 0,
    \gamma_1 = 1, a = 1$) at which the constant coefficient `snPolyConstCoeff` vanishes.
  - Repair: `Papers.arxiv_2207_02499.no_nonconstant_jacobiSn_solution` and
    `no_nonconstant_jacobiSn_travelling` (`TravellingWaveODE.lean`) still prove the non-existence
    of non-constant real $\operatorname{sn}$ travelling-wave solutions unconditionally by analyzing
    all polynomial coefficients ($m = 0$ degenerate case and $0 < m \le 1$ linear/cubic/quartic
    coefficients) together with the $\mu_0$ condition.

### 4. Jacobi `cn` Phase Argument, Boundary Case, and Elliptic Integral Convention (`YON_fluids_arXiv.tex:533, :554, :574`)

- **Source text**:
  - Line 533 prints $e^{i(\phi(z-\omega t)}$ with a misplaced parenthesis inside $\phi$ instead of
    $e^{i(\phi(z)-\omega t)}$.
  - Line 554 (`\eqref{constraints_CN}`) allows equality $|b / (\alpha a)| = 2m$ with $V b \ge 0$; for
    $0 < m < 1$ and $0 < V b$, the radicand in $s(z)$ hits zero quadratically at the extrema where
    $2m\alpha a \operatorname{cn}(a(z - z_0), m) + b = 0$, creating a non-differentiable cusp in
    $S$ (`z = z₀` when $b = -2 m \alpha a$).
  - Line 574 writes $K(m) = \int_0^{\pi/2} (1 - m \sin^2 \theta)^{-1/2}\,d\theta$ (parameter
    convention $m = k^2$), whereas the Jacobi functions and algebraic formulas throughout Section 2
    use modulus $m$ ($m^2$ under the square root, matching `TauCeti.Real.legendreK m`).
- **Disproof & repair**:
  - Disproofs: `Papers.arxiv_2207_02499.erratum_line533_cn_phase_typo_fails` refutes the literal
    $\phi(z - \omega t)$ formula on the Figure 1 parameter tuple;
    `Papers.arxiv_2207_02499.erratum_line554_cn_boundary_fails` proves non-differentiability of
    $S(\cdot, 0)$ at $x = 0$ and failure of `IsYONSolveAt` on the boundary tuple $\alpha = 1,
    \beta = 0, V = -1, a = 1, b = -1, z_0 = 0, m = 1/2$; and
    `Papers.arxiv_2207_02499.erratum_line574_ellipticK_mismatch` witnesses that `ellipticKParam`
    differs from `legendreK` at $m = 1/2$.
  - Repairs: `ellipticCnSField`, `isYONSolveOn_ellipticCn` (on the positivity locus under $\le$),
    `isYONSolve_ellipticCn` (global `IsYONSolve` under strict $2m < |b/(\alpha a)|$ and $0 < V b$),
    `isYONSolve_ellipticCn_one_zero` ($m = 1, b = 0$), and the period theorems
    `periodic_norm_ellipticCnSField_x`, `periodic_norm_ellipticCnSField_t`,
    `periodic_ellipticCnL_x`, `periodic_ellipticCnL_t`, `periodic_ellipticCnPhiDeriv_x`, and
    `periodic_ellipticCnPhiDeriv_t` (`EllipticSolutions.lean`) use $\phi(z) - \omega t$ and
    modulus-`m` `legendreK m`.

### 5. Jacobi `dn` Scaling, Periods, Phase Non-Periodicity, and Amplitudes (`YON_fluids_arXiv.tex:602, :627–668`)

- **Source text**:
  - Lines 602, 627–628, and 635–638 write $\operatorname{dn}(a(z - z_0), m)$ instead of
    $\operatorname{dn}(\frac{a}{m}(z - z_0), m)$.
  - Consequently, line 651 prints spatial/temporal periods $|2 K(m)/a|$ and $|2 K(m)/(a V)|$ for
    $L$ and $|S|$, missing the factor $m$ in the numerator, and further claims that *"the phase of
    $S$ has a period $|4 K(m)/a|$"*. In fact, only the phase derivative $\phi'(z)$ is periodic (with
    period $|2m K(m)/a|$, which also fails period $|4 K(m)/a|$ whenever $2/m \notin \mathbb{Z}$),
    while the integrated phase $\phi(z)$ typically has nonzero mean slope and is strictly monotone,
    so neither $\phi$, $e^{i\phi}$, nor $x \mapsto S(x, 0)$ is periodic with period $|4m K(m)/a|$ or
    $|4 K(m)/a|$.
  - Lines 657, 661, 666, and 668 print $(1 - m)^{1/2}$ (reflecting the parameter-vs-modulus
    convention) and omit $m$ from amplitude denominators instead of $\sqrt{1 - m^2}$,
    $|V a (1 - \sqrt{1 - m^2}) / (2 m \alpha)|$, and $|a (1 - \sqrt{1 - m^2}) / (m \alpha)|$.
    (Figure 2 in the source preprint plots the unrescaled parameter-convention formulas.)
- **Disproof & repair**:
  - Disproofs: `Papers.arxiv_2207_02499.erratum_line602_dn_ode_fails` and
    `erratum_line627_dn_pde_fails` refute the literal unrescaled `dn` expressions on the Figure 2
    parameter tuple at both the quartic ODE and YON PDE levels; `erratum_line651_dn_period_mismatch`
    separates $|2 K(m)/a|$ from $|2m K(m)/a|$; `erratum_line651_dn_phase_nonperiodic` proves
    `StrictMono` for `ellipticDnPhi` and refutes periodicity of $\phi$, $e^{i\phi}$, and
    $x \mapsto S(x, 0)$ at both $|4 m K(m)/a|$ and $|4 K(m)/a|$ on Figure 2, while also refuting
    period $|4 K(m)/a|$ for `ellipticDnPhiDeriv` at $m = 4/5$ ($b / (\alpha a) = 2/m$); and
    `erratum_line657_661_668_dn_amplitude_mismatch` separates the printed radicals and amplitudes from
    their repaired values.
  - Repairs: `ellipticDnU`, `ellipticDnS`, `ellipticDnL`, `ellipticDnPhiDeriv`, `ellipticDnSField`,
    `isYONSolve_ellipticDn`, `isYONSolve_ellipticDn_of_paper_cond`, `ellipticDn_extrema`,
    `ellipticDnSField_norm_sq_amplitude`, `ellipticDnL_amplitude`, `periodic_*_ellipticDn*`
    (with phase periodicity formulated on `ellipticDnPhiDeriv`), and `fig2_ellipticDn_isYONSolve`
    (`EllipticSolutions.lean`), plus the $m \to 1^-$ convergence lemmas `tendsto_dn_*_nhdsLT_one`
    (`SolitonAndRational.lean`).

### 6. `sech` Soliton Boundary Case and Short-Wave Background (`YON_fluids_arXiv.tex:706, :714, :720`)

- **Source text**:
  - Lines 706 and 714 allow the equality case $|b / (\alpha a)| = 2$ in the $b \neq 0$ `sech`
    soliton phase $\phi(z)$, which puts $\sqrt{b^2 - 4\alpha^2 a^2} = 0$ in a denominator; when
    $b = -2\alpha a$, the short-wave amplitude $s(z)$ has a zero and a non-differentiable cusp at
    $z = z_0$. (For $b = +2\alpha a$, the numerator $b - 2\alpha a$ vanishes as well and the smooth
    formula holds without the second $\arctan$ term.)
  - Line 720 prints the background of $|S|^2$ as $|V b / (4\alpha)|$ instead of
    $|V b / (4\alpha^2)|$.
- **Disproof & repair**:
  - Disproofs: `Papers.arxiv_2207_02499.erratum_line706_soliton_boundary_fails` (for
    $b = -2\alpha a$) and `erratum_line720_soliton_bg_mismatch`.
  - Repairs: `isYONSolve_soliton` (strict inequality $2 < |b/(\alpha a)|$),
    `isYONSolve_soliton_boundary_pos` ($b = 2\alpha a$), and `soliton_asymptotics_and_amplitudes`
    (`SolitonAndRational.lean`).

### 7. Rational Solution Quadrature, Phase Singularity, and Second Rational Frequency (`YON_fluids_arXiv.tex:769, :785–788, :814–818, :821, :829`)

- **Source text**:
  - Line 769 (`\eqref{eq:sprime2_2}`) omits the factor $s(z)^2$ in the quadratic bracket term,
    printing $-\frac{V}{\alpha^2}(\alpha V - \beta)$ instead of
    $-\frac{V}{\alpha^2}(\alpha V - \beta) s(z)^2$.
  - Lines 788 and 817 write $\phi(z)$ with $\arctan(\frac{3\alpha}{(\alpha V - \beta)z})$
    (respectively $\arctan(\frac{3}{V z})$ in the Newell specialization), introducing a $\pi$ jump
    discontinuity in $\phi$ across $z = x - Vt = 0$ and making $S$ non-differentiable along
    $x = V t$.
  - Lines 821 and 829 state that the second rational solution uses $\omega = -c^2 / 4$ with
    $c_1 = c_2 = c_3 = 0$, where $c = -\beta$ rather than $V$ (a holdover from earlier notation in
    which $c$ denoted the wave speed $V$); the true frequency is $\omega = -V^2 / 4$.
- **Disproof & repair**:
  - Disproofs: `Papers.arxiv_2207_02499.erratum_line769_missing_s_sq`,
    `erratum_line785_rational1_cusp_fails`, `erratum_line814_rational1Newell_cusp_fails`, and
    `erratum_line829_rational2_omega_c_sq_fails`.
  - Repairs: `yonQuad11_rational1Omega` (with $s^2$), globally smooth solutions
    `rational1SFieldSmooth` (`isYONSolve_rational1_smooth`) and `rational1NewellSFieldSmooth`
    (`isYONSolve_rational1Newell_smooth`, `isNewellSolve_rational1Newell_smooth`) replacing
    $\arctan(1/w)$ by $-\arctan(w)$, domain-restricted PDE theorems `isYONSolveOn_rational1` and
    `isYONSolveOn_rational1Newell` on $\{x - V t \neq 0\}$ for the literal formulas, and
    `rational2Omega V = -V^2 / 4` (`isYONSolve_rational2`, `isNewellSolve_rational2` in
    `SolitonAndRational.lean`).

### 8. Conservation-Law Multiplier Criterion Form (`YON_fluids_arXiv.tex:1043`)

- **Source text**: Line 1043 displays $\frac{\delta (g_i \mathcal{F}_i)}{\delta u_i} = 0$ separately
  for each component $(g_1 \mathcal{F}_1, S)$, $(g_2 \mathcal{F}_2, S^*)$, and
  $(g_3 \mathcal{F}_3, L)$, whereas the direct conservation-law multiplier condition applies
  the Euler–Lagrange operators $\frac{\delta}{\delta S}, \frac{\delta}{\delta S^*},
  \frac{\delta}{\delta L}$ to the full linear combination $g_1 \mathcal{F}_1 + g_2 \mathcal{F}_2 +
  g_3 \mathcal{F}_3$.
- **Disproof & repair**:
  - Counterexample: `Papers.arxiv_2207_02499.erratum_line1043_euler_term_nonzero` computes the
    $L$-Euler–Lagrange derivative of $g_3 \mathcal{F}_3 = \alpha L (L_t - 2(|S|^2)_x)$ on the
    rational solution `rational2` and shows it evaluates to $-2\alpha (|S|^2)_x \neq 0$ at
    $(1, 0)$.
  - Repair: `yon1_multiplier_identity` and `yon1_multiplier_identity_complex`
    (`ConservationLaws.lean`) prove the exact off-shell divergence identity for
    $(\rho_1, f_1)$, and `isConservationLaw*_yon0`–`isConservationLaw*_yon4` verify all five
    conservation laws directly on classical YON solutions.
