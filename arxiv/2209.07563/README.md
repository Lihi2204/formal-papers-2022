# Two-Strain Virus Competition Model with Cross-Immunity Time Delay (`arXiv:2209.07563v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory of Bruce Pell, Samantha Brozak, Tin Phan, Fuqing Wu,
and Yang Kuang, *"The emergence of a virus variant: dynamics of a competition model with
cross-immunity time-delay validated by wastewater surveillance data for COVID-19"*
(`arXiv:2209.07563v2`).

## Formalization Notes

**Source**: Bruce Pell, Samantha Brozak, Tin Phan, Fuqing Wu, and Yang Kuang, *"The emergence of a
virus variant: dynamics of a competition model with cross-immunity time-delay validated by
wastewater surveillance data for COVID-19"*, `arXiv:2209.07563v2`
(`Draft6.tex`).

All analytical propositions, remarks, and theorems in Sections 2 and 3 hold under standard Lean
axioms up to the four minor statement/formula discrepancies documented below.

---

### 1. Integration Range and Homogeneous Term in Eq. (2) (`Draft6.tex:206–209`)

- **Compiled statement**: Equation (2) (`Draft6.tex:206–209`, invoked in Proposition 1 at
  `Draft6.tex:281`) writes
  $$R_l(t) = \int_0^{t-\tau} \gamma_1 I_1(u) e^{-\int_{u+\tau}^t (\beta_2 I_2(\sigma) + d)\,d\sigma}\,du.$$
- **Analysis**: Integrating the recovered-compartment equation
  $\frac{dR_l}{dt} = \gamma_1 I_1(t - \tau) - (\beta_2 I_2(t) + d) R_l(t)$ from $0$ to $t$ and
  shifting $s = u - \tau$ gives
  $$R_l(t) = R_l(0) e^{-\int_0^t (\beta_2 I_2(\sigma) + d)\,d\sigma} +
    \int_{-\tau}^{t-\tau} \gamma_1 I_1(u) e^{-\int_{u+\tau}^t (\beta_2 I_2(\sigma) + d)\,d\sigma}\,du.$$
  Omitting the homogeneous initial-condition term and integrating from $0$ rather than $-\tau$
  causes the displayed expression to vanish at $t = \tau$ (and to be strictly negative on
  $(0, \tau)$ when $I_1 > 0$ on $(-\tau, 0)$), and to evaluate to $0 \ne R_l(0)$ at $t = 0$ when
  $\tau = 0$ and $R_l(0) > 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_07563.not_recovered_eq_paperDisplayedRecoveredIntegral_witness`
    (`Papers/arxiv_2209_07563/WellPosedness.lean`) evaluates the model at positive parameters
    (`a = 10`, `d = 1/20`, `β₁ = β₂ = 3/1000`, `γ₁ = 1/4`, `γ₂ = 1/5`, `d₁ = d₂ = 3/20`,
    satisfying $d \le d_1$, $d \le d_2$, and $N(0) = a / d$) and proves both that for every
    $\tau > 0$ with constant nonnegative history $(198, 1, 1, 0)$ we have $R_l(\tau) > 0$ and
    $R_l(\tau/2) > 0$ while `paperDisplayedRecoveredIntegral` equals $0$ at $t = \tau$ and is
    strictly negative at $t = \tau/2$, and that for $\tau = 0$ with constant nonnegative history
    $(197, 1, 1, 1)$ ($R_l(0) = 1$) we have $R_l(0) = 1 \ne 0$.
  - `Papers.arxiv_2209_07563.recovered_eq_shifted_of_isConstantDelaySolOn` and
    `Papers.arxiv_2209_07563.recovered_eq_shifted_of_isGlobalRetardedSol` prove the exact
    variation-of-constants identity on $[-\tau, t - \tau]$ with the homogeneous $R_l(0)$ term
    included.

---

### 2. Numerator of $I_1^*$ in the Coexistence Equilibrium Display (`Draft6.tex:353–354`)

- **Compiled statement**: Equation (6) (`Draft6.tex:353–354`) writes the
  strain-1 infectious coordinate of the coexistence steady state $E_c$ as
  $$I_1^* = \frac{d (R_1 - R_2)}{d_1 \left(\frac{a \beta_1}{d d_1} - R_2\right)},$$
  alongside $S^* = \frac{\gamma_1 + d_1}{\beta_1}$,
  $R_l^* = \frac{a}{d} \frac{R_1 - R_2}{R_1 R_2}$, and
  $$I_2^* = \frac{d (\gamma_1 R_1 + d_1) \left[R_2 - \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}\right]}
    {d_1 \beta_2 \left(\frac{a \beta_1}{d_1 d} - R_2\right)}.$$
- **Analysis**: Solving the steady-state equations $\frac{dS}{dt} = 0$ and $\frac{dR_l}{dt} = 0$ of
  system (1) with $S^* = \frac{\gamma_1 + d_1}{\beta_1}$ and
  $S^* + R_l^* = \frac{a}{d R_2}$ gives
  $$\big(\gamma_1 (S^* + R_l^*) + d_1 R_l^*\big) I_1^* = a R_l^*,$$
  whose unique solution is
  $$I_1^* = \frac{a (R_1 - R_2)}{d_1 \left(\frac{a \beta_1}{d d_1} - R_2\right)},$$
  with recruitment rate $a$ (rather than natural death rate $d$) in the numerator. Whenever
  $a \ne d$, replacing $a$ by $d$ in the numerator of $I_1^*$ fails both $\frac{dS}{dt} = 0$ and
  $\frac{dR_l}{dt} = 0$, whereas the existence condition in Proposition 3(3) (`\label{eq exist}`,
  `Draft6.tex:363`) is unaffected because $a > 0$ and $d > 0$ have the same sign.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_07563.not_isEquilibriumPoint_paperDisplayedCoexistenceEq_witness`
    (`Papers/arxiv_2209_07563/EquilibriaLocalStability.lean`) evaluates the model at the positive
    coexistence parameters of Figure 4(d) (`a = 10`, `d = 1/20`, `d₁ = d₂ = 3/20`, `γ₁ = 1/4`,
    `γ₂ = 1/5`, `β₁ = 9/1000`, `β₂ = 3/1000`, satisfying $d \le d_1$, $d \le d_2$, and
    $\frac{a \beta_1}{d(\gamma_1 R_1 + d_1)} < R_2 < R_1 < \frac{a \beta_1}{d d_1}$) and proves
    that `paperDisplayedCoexistenceEq` is not an equilibrium of system (1), whereas
    `coexistenceEq` lies in `posStateSet` and is an equilibrium.
  - `Papers.arxiv_2209_07563.existsUnique_pos_equilibrium_iff` proves that `coexistenceEq` is the
    unique strictly positive steady state of system (1) if and only if
    $\frac{a \beta_1}{d(\gamma_1 R_1 + d_1)} < R_2 < R_1$ and $R_2 < \frac{a \beta_1}{d d_1}$.

---

### 3. Initial Presence of Strain 2 ($I_2(0) > 0$) in Global Convergence to $E_2$ (`Draft6.tex:596–598`)

- **Compiled statement**: Line 285 (`Draft6.tex:285`) sets the standing initial-value convention
  $S(0) > 0$, $I_1(0) > 0$, $I_2(0) \ge 0$, $R_l(0) \ge 0$, and $N(0) = a / d$. Under these
  conventions, Theorem 10 (`Draft6.tex:596–598`) states that if $R_1 < 1$ and
  $R_2 > 1$, then $E_2$ is globally asymptotically stable, using the logarithmic Lyapunov function
  $V(S, I_2) = S - S^* \ln S + I_2 - I_2^* \ln I_2$ on $\{I_2 > 0\}$ (`Draft6.tex:625–636`).
- **Analysis**: Because $\frac{dI_2}{dt} = (\beta_2 S + \beta_2 R_l - \gamma_2 - d_2) I_2$ is
  homogeneous in $I_2$, the boundary hyperplane $\{I_2 = 0\}$ is invariant (`Draft6.tex:275`). If
  $I_2(0) = 0$ while $R_1 < 1$ and $R_2 > 1$, then $I_2(t) = 0$ for all $t \ge 0$ and the trajectory
  converges to the disease-free steady state $E_0 = (a/d, 0, 0, 0)$ rather than to
  $E_2 = \left(\frac{\gamma_2 + d_2}{\beta_2}, 0, \frac{d}{\beta_2}(R_2 - 1), 0\right)$ (which has
  $I_2^* > 0$). Requiring $I_2(0) > 0$ (matching the proof's domain $I_2 > 0$) restores global
  convergence to $E_2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_07563.not_tendsto_strainTwoEq_when_strainTwo_zero_witness`
    (`Papers/arxiv_2209_07563/GlobalStability.lean`) exhibits positive parameters satisfying
    $d \le d_1$, $d \le d_2$, $R_1 < 1 < R_2$ and a nonnegative initial history satisfying every
    standing condition of `Draft6.tex:285` ($S(0) > 0$, $I_1(0) > 0$, $I_2(0) = 0 \ge 0$,
    $R_l(0) = 0 \ge 0$, $N(0) = a / d$) whose global retarded solution converges to $E_0$ and does
    not converge to $E_2$ for any delay $\tau \ge 0$.
  - `Papers.arxiv_2209_07563.tendsto_strainTwoEq_of_isGlobalRetardedSol` proves global
    convergence to $E_2$ for all delays $\tau \ge 0$ and all nonnegative histories with
    $I_2(0) > 0$, and `Papers.arxiv_2209_07563.tendsto_diseaseFreeEq_of_strainTwo_zero` proves
    convergence to $E_0$ on the complementary boundary $I_2(0) = 0$.

---

### 4. Coexistence Condition in Table 1, Row 2 (`Draft6.tex:1015`)

- **Compiled statement**: Table 1, row 2 (`Draft6.tex:1015`) lists
  $$\frac{a \beta_1}{d (\gamma_1 R_2 + d_1)} R_2 < R_1 < \frac{a \beta_1}{d d_1}$$
  as the condition for existence of the coexistence equilibrium $E_c$.
- **Analysis**: For positive parameters, $R_1 = \frac{a \beta_1}{d (\gamma_1 + d_1)} < \frac{a \beta_1}{d d_1}$
  holds identically, and canceling $\frac{a \beta_1}{d} > 0$ simplifies
  $\frac{R_2}{\gamma_1 R_2 + d_1} < \frac{1}{\gamma_1 + d_1}$ to $d_1 R_2 < d_1$, i.e., $R_2 < 1$
  (`paperTableOneCoexistenceCond_iff_reprod_two_lt_one`). Thus the Table 1 inequality is neither
  necessary nor sufficient for coexistence equilibrium existence under Proposition 3(3)
  (`Draft6.tex:363`), $\frac{a\beta_1}{d(\gamma_1 R_1 + d_1)} < R_2 < R_1$ and
  $R_2 < \frac{a\beta_1}{d d_1}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_07563.not_paperTableOneCoexistenceCond_iff_exists_pos_equilibrium_witness`
    (`Papers/arxiv_2209_07563/EquilibriaLocalStability.lean`) disproves both implications under all
    standing assumptions ($d \le d_1$, $d \le d_2$, positive parameters): on the Figure 4(d)
    coexistence parameters (`a = 10`, `d = 1/20`, `β₁ = 9/1000`, `β₂ = 3/1000`, `γ₁ = 1/4`,
    `γ₂ = 1/5`, `d₁ = d₂ = 3/20`), a unique positive equilibrium exists while $R_2 = 12/7 > 1$
    violates `PaperTableOneCoexistenceCond`; on `a = d = β₁ = β₂ = γ₁ = γ₂ = d₁ = d₂ = 1`,
    `PaperTableOneCoexistenceCond` holds ($R_1 = R_2 = 1/2 < 1$) while no positive equilibrium
    exists.
  - `Papers.arxiv_2209_07563.existsUnique_pos_equilibrium_iff` proves the sharp existence and
    uniqueness characterization.

## Source & Attribution

- **Title**: *The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19*
- **Author(s)**: Bruce Pell, Samantha Brozak, Tin Phan, Fuqing Wu, Yang Kuang
- **Copyright**: Copyright © 2022 Bruce Pell, Samantha Brozak, Tin Phan, Fuqing Wu, Yang Kuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07563 (`arXiv:2209.07563v2`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2209_07563/` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
conditional conjecture hypotheses:

- **Section 2 — General four-dimensional competition model with cross-immunity delay $\tau \ge 0$**:
  - Variation-of-constants integral representation for $R_l(t)$, integrating-factor formulas for
    $S(t), I_1(t), I_2(t)$, nonnegativity of solutions starting from nonnegative histories, explicit uniform boundedness via the delay functional
    $f(t) = N(t) + \gamma_1 \int_{t-\tau}^t I_1(s)\,ds$, and global
    forward existence and uniqueness on $[-\tau, \infty)$ for all $\tau \ge 0$.
  - Existence and uniqueness classification of the disease-free steady state $E_0$, the strain-1
    and strain-2 boundary steady states $E_1$ and $E_2$, and the interior coexistence steady state
    $E_c$, together with properties of the threshold curve
    $f(R_1) = \frac{a\beta_1}{d(\gamma_1 R_1 + d_1)}$.
  - Exact characteristic quasi-polynomial factorizations, delay-independent spectral stability and
    instability, absence of delay-induced stability switches (harmless delay $\tau \ge 0$), zero-delay
    nonlinear ODE stability and instability, and nonlinear retarded local asymptotic stability and
    instability for all $\tau \ge 0$ at $E_0$, $E_1$, and $E_2$.
  - Global asymptotic stability of $E_0$, $E_1$, and $E_2$ for all $\tau \ge 0$, together with global asymptotic stability of the
    two-dimensional limiting system.
- **Section 3 — Two-dimensional transient quasi-steady-state model**:
  - Global forward existence, uniqueness, and positivity, explicit
    boundedness for $\tilde{R}_1 / \tilde{R}_2 > 1$, and
    exponential divergence of $I_2(t)$ for $\tilde{R}_1 / \tilde{R}_2 < 1$.
  - Existence, Jacobian trace/determinant analysis, local asymptotic stability, and saddle
    instability of $U_c$ and $U_1$.
  - Global asymptotic stability of $U_c$ in $(0, \infty)^2$,
    global asymptotic stability of $U_1$ in $[0, \infty)^2$, and the exact
    bifurcation curve in the $(\tilde{R}_1, \tilde{R}_2)$ plane.
- **Section 4 — Empirical boundary**:
  - Section 4 of `arXiv:2209.07563v2` consists of numerical least-squares curve fitting (`fmincon`)
    to Massachusetts Deer Island wastewater surveillance data and finite-difference bar-chart
    sensitivity plots rather than analytical theorems, and is outside the analytical formalization
    scope.
- **Formalization notes**: Four minor discrepancies in `arXiv:2209.07563v2` (the initial-state
  term and $[-\tau, t - \tau]$ integration range in display (2) for $R_l(t)$, the $a$ vs. $d$
  numerator factor in display (6) for $I_1^*$ of $E_c$, the positivity condition $I_2(0) > 0$
  needed to avoid the invariant $\{I_2 = 0\}$ boundary in global convergence to $E_2$, and the
  coexistence condition in Table 1 row 2) are documented with compiling counterexamples and repairs
  in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2209_07563.lean`](Papers/arxiv_2209_07563/): Top-level umbrella re-exporting all
  modules of the formalization.
- [`Defs.lean`](Papers/arxiv_2209_07563/Defs.lean): Canonical vector fields, reproduction numbers, threshold curves,
  equilibria, Jacobians, and DDE/ODE stability predicates in `namespace Papers.arxiv_2209_07563`.
- [`WellPosedness.lean`](Papers/arxiv_2209_07563/WellPosedness.lean): Variation-of-constants formulas, nonnegativity,
  delay-functional boundedness, and global existence and uniqueness on $[-\tau, \infty)$.
- [`EquilibriaLocalStability.lean`](Papers/arxiv_2209_07563/EquilibriaLocalStability.lean): Equilibrium existence and
  uniqueness classification, threshold curve properties, characteristic quasi-polynomials, spectral
  harmless-delay theorems, and zero-delay nonlinear local stability and instability.
- [`VolterraAsymptotics.lean`](Papers/arxiv_2209_07563/VolterraAsymptotics.lean): Scalar asymptotic comparison lemmas,
  properties of the Volterra logarithmic function, and global convergence for perturbed and
  unperturbed planar mass-action systems.
- [`GlobalStability.lean`](Papers/arxiv_2209_07563/GlobalStability.lean): Global asymptotic stability of $E_0$, $E_1$, and
  $E_2$ across all delays $\tau \ge 0$ and for the zero-delay ODE on invariant orthant faces,
  boundary dichotomy at $I_2(0) = 0$, and concrete biological parameter witnesses.
- [`RetardedNonlinearStability.lean`](Papers/arxiv_2209_07563/RetardedNonlinearStability.lean): Nonlinear retarded Lyapunov
  stability, local asymptotic stability, and instability of $E_0$, $E_1$, and $E_2$ in uniform
  history norm for all $\tau \ge 0$, together with nonlinear harmless-delay invariance equivalences.
- [`TransientModel.lean`](Papers/arxiv_2209_07563/TransientModel.lean): Positivity, boundedness, unboundedness, local and
  global asymptotic stability of $U_c$ and $U_1$, bifurcation curve, and regime witnesses for the
  planar transient model.
