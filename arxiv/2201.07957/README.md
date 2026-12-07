# Vacuum and Singularity Formation for Compressible Euler Equations with Time-Dependent Damping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ying Sui, Weiqiang Wang, and Huimin Yu, *Vacuum and singularity formation
for compressible Euler equations with time-dependent damping*, `arXiv:2201.07957v1` (published in
*Discrete and Continuous Dynamical Systems*, DOI: `10.3934/dcds.2022184`).

## Formalization Notes

The notes below record three printed formula discrepancies identified in the compiled source
`main.tex` (`arXiv:2201.07957v1`) during formalization, each
accompanied by a verified counterexample on genuine classical solutions in
`Papers/arxiv_2201_07957/ErrataCounterexamples.lean` and the amended formulation proved in the
main modules.

---

### 1. Conversion constant $K_p$ (`main.tex`, line 185, Section 2)

- **Source location**: `main.tex`, line 185 (`arXiv:2201.07957v1`),
  unnumbered display defining $K_\tau, K_p, K_c$ for the identities
  $\tau = K_\tau \phi^{-2/(\gamma - 1)}$, $p = K_p \phi^{2\gamma/(\gamma - 1)}$,
  $c = K_c \phi^{(\gamma + 1)/(\gamma - 1)}$.
- **Note**: Line 185 prints
  $$
  K_p := K K^{-\gamma}
  $$
  rather than $K_p := K K_\tau^{-\gamma}$, omitting the subscript $\tau$ in the base of the
  exponent. Since $p = K \tau^{-\gamma}$ and $\tau = K_\tau \phi^{-2/(\gamma - 1)}$, substituting
  gives $p = K K_\tau^{-\gamma} \phi^{2\gamma/(\gamma - 1)}$.
- **Counterexample**: `Papers.arxiv_2201_07957.kP_printed_formula_counterexample`
  (`ErrataCounterexamples.lean`) shows that at $(K, \gamma, \tau) = (2, 3, 1)$,
  $p(1) = 2 \neq (2 \cdot 2^{-3}) \phi(1)^3 = \frac{1}{4}(6)^{3/2}$.
- **Formalized statement**: `Papers.arxiv_2201_07957.kP` and
  `Papers.arxiv_2201_07957.pressure_eq_kP_mul_phi_rpow` (`Defs.lean`) use
  $K_p := K K_\tau^{-\gamma}$ and prove $p(\tau) = K_p \phi(\tau)^{2\gamma/(\gamma - 1)}$ for all
  $K > 0$, $\gamma > 1$, $\tau > 0$.

---

### 2. Uniform bound threshold $\tilde C_0$ in Lemma 2.10 (`main.tex`, line 406)

- **Source location**: `main.tex`, lines 399–407 (`arXiv:2201.07957v1`),
  Lemma 2.10 (citing `[Sui-Yu, Theorem 2.1]`), eq. (2.21).
- **Note**: Under the initial-data condition (2.8) ($|u_0(x)| \le C_0$,
  $C_0^{-1} < \tau_0(x)$), line 406 states that $|u(x, t)| \le \tilde C_0$ and
  $\tau(x, t) \ge \tilde C_0^{-1}$ hold for any constant
  $$
  \tilde C_0 > \max\left\{C_0 + C_0^{\frac{\gamma - 1}{2}},\;
    \left(C_0 + C_0^{\frac{\gamma - 1}{2}}\right)^{\frac{2}{\gamma - 1}}\right\}.
  $$
  This formula omits the polytropic prefactor $\frac{2\sqrt{K\gamma}}{\gamma - 1}$ in
  $\phi(\tau) = \frac{2\sqrt{K\gamma}}{\gamma - 1} \tau^{-(\gamma - 1)/2}$ and the conversion
  factor $K_\tau^{-1}$ in $\tau^{-1} = K_\tau^{-1} \phi^{2/(\gamma - 1)}$ (equivalently, it
  reflects a normalization with $\frac{2\sqrt{K\gamma}}{\gamma - 1} = 1$, which does not hold for
  general $K > 0$, $\gamma > 1$).
- **Counterexample**: `Papers.arxiv_2201_07957.lem1_1_printed_constant_counterexample`
  (`ErrataCounterexamples.lean`) constructs an explicit smooth classical $C^1$ solution $(\tau, u)$
  of the undamped ($\alpha = 0$) $\gamma = 3$ compressible Euler system with $K = 400 / 3$ on
  $\mathbb{R} \times [0, 10/9)$ (via decoupled Eulerian Burgers waves and an explicit Lagrangian
  coordinate transform). Its initial data satisfy $u_0 \equiv 0$ and $\tau_0(x) > 20/19 > 1$, so
  eq. (2.8) holds with $C_0 = 1$, where the printed threshold evaluates to $2$; nevertheless,
  for $\tilde C_0 = 3 > 2$, there exists a point $(x_*, 1) \in \mathbb{R} \times [0, 10/9)$ with
  $|u(x_*, 1)| > 3 = \tilde C_0$.
- **Formalized statement**: `Papers.arxiv_2201_07957.repairedM0`, `repairedC0Tilde`,
  `lem1_1_riemann_bounds`, `lem1_1_uniform_bound`, and `lem1_1_uniform_bound_strict`
  (`UniformBoundsAndRiccati.lean`) restore the sharp threshold
  $$
  M_0 := C_0 + \frac{2\sqrt{K\gamma}}{\gamma - 1} C_0^{\frac{\gamma - 1}{2}}, \qquad
  \tilde C_0^{\mathrm{rep}} := \max\left\{M_0,\; K_\tau^{-1} M_0^{\frac{2}{\gamma - 1}}\right\},
  $$
  and prove that $|u(x, t)| \le \tilde C_0$, $\tau(x, t) \ge \tilde C_0^{-1}$, and
  $\phi(\tau(x, t)) \le M_0$ hold for every $\tilde C_0 \ge \tilde C_0^{\mathrm{rep}}$.

---

### 3. Integrating-factor exponent in Lemma 2.12 (`main.tex`, lines 431 and 435)

- **Source location**: `main.tex`, lines 428–448 (`arXiv:2201.07957v1`),
  Lemma 2.12 (citing `[Sui-Yu, Lemma 3.1]`), eqs. (2.22)–(2.26).
- **Note**: Eqs. (2.22) and (2.23) (lines 431 and 435) print
  $$
  y := \left(\phi^{\frac{\gamma + 1}{2(\gamma - 1)}} w_x -
    \frac{\alpha(\gamma - 1)}{K_c(\gamma - 3)(1 + t)^\lambda}
    \phi^{\frac{\gamma - 3}{2(\gamma - 1)}}\right)
    e^{\frac{\alpha(3\gamma - 1)}{2(\gamma - 3)(1 - \lambda)}(1 + t)^{-\lambda}}
  $$
  (and analogously for $q$), with $(1 + t)^{-\lambda}$ in the exponential instead of
  $(1 + t)^{1 - \lambda}$, whereas the accompanying coefficient formulas (2.25) and
  (2.26) (lines 442 and 446) use the consistent exponent $(1 + t)^{1 - \lambda}$ whose
  time derivative is $(1 - \lambda)(1 + t)^{-\lambda}$. The same typo reappears once in the
  definition of $\bar M(t_0)$ (`main.tex`, line 1684) in the $\gamma = 3, \lambda < 0$ proof.
- **Counterexample**: `Papers.arxiv_2201_07957.lem1_2_printed_formula_counterexample`
  (`ErrataCounterexamples.lean`) exhibits the constant equilibrium $(\tau, u) \equiv (1, 0)$ with
  $(K, \gamma, \alpha, \lambda) = (1/2, 2, 1, 0)$ on $\mathbb{R} \times [0, 2)$. Along its forward
  characteristic $\gamma_f(t) = c(1)\, t$, the printed variable $y(\gamma_f(t), t)$ is constant in
  $t$ (so its derivative at $t = 0$ is $0$), while $a_0 - a_2 y^2 \neq 0$ at $t = 0$, violating
  eq. (2.24).
- **Formalized statement**: `Papers.arxiv_2201_07957.riccatiExp`, `riccatiY`, `riccatiQ`,
  `lem1_2_fwd`, and `lem1_2_bwd` (`UniformBoundsAndRiccati.lean`) use the integrating factor
  $\exp\left(\frac{\alpha(3\gamma - 1)}{2(\gamma - 3)(1 - \lambda)}(1 + t)^{1 - \lambda}\right)$
  for $\lambda \neq 1$ (and the power-law integrating factor $(1 + t)^{\frac{\alpha(3\gamma - 1)}{2(\gamma - 3)}}$
  in `lem1_2_lam_one_fwd`/`lem1_2_lam_one_bwd` for $\lambda = 1$) and prove the exact Riccati
  identities $y' = a_0 - a_2 y^2$ and $q^{\backprime} = a_0 - a_2 q^2$ along all forward and
  backward characteristics.

## Source & Attribution

- **Title**: *Vacuum and singularity formation for compressible Euler equations with time-dependent damping*
- **Author(s)**: Ying Sui, Weiqiang Wang, Huimin Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2201.07957 (`arXiv:2201.07957v1`); DOI: https://doi.org/10.3934/dcds.2022184; Discrete and Continuous Dynamical Systems
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2201_07957` and are exported via
  `Papers/arxiv_2201_07957.lean`.
- Every theorem, lemma, remark, gradient blow-up link, non-vacuity witness, and discrepancy
  counterexample is proved **under standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and zero extra axioms.
- The formalization covers all compiled theorems, lemmas, and remarks in `arXiv:2201.07957v1`
  (compiled Section 2 / Section 3 numbering under the shared `theorem`/`remark`/`lemma` counter in
  `main.tex`):
  - **Theorem 2.1 and Theorem 2.2** (cited Sui–Yu singularity
    formation theorems for $1 < \gamma < 3$, $\lambda \ge \frac{\alpha(\gamma - 1)}{\gamma - 3}$,
    including $\lambda = 1$, and $\gamma > 3$,
    $\lambda \notin [\min(1, \frac{\alpha(\gamma - 1)}{\gamma - 3}), \max(1, \frac{\alpha(\gamma - 1)}{\gamma - 3})]$).
  - **Theorem 2.3** (uniform velocity bound, positive time-dependent density lower
    bound (2.13) precluding finite-time vacuum for all $\lambda \in \mathbb{R}$, and
    finite-time singularity formation for $1 < \gamma < 3$ and $\lambda \neq 1$, exposed both in
    existential form `thm1_4`/`thm1_4_oneSided` and with explicit sharp constants
    `thm1_4_explicit`/`thm1_4_oneSided_explicit`).
  - **Theorem 2.4** (finite-time singularity formation for $\gamma > 3$ and
    $\lambda \neq 1$).
  - **Theorem 2.6** (uniform velocity bound, positive time-dependent density lower
    bound (2.18) precluding finite-time vacuum, and strict finite-time singularity
    formation $T < t_0$ before any prescribed $t_0 > 0$ for $\gamma = 3$ and all
    $\lambda \in \mathbb{R}$, exposed in both `thm9_1` and explicit `thm9_1_explicit` /
    `thm9_1_oneSided` forms).
  - **Lemmas 2.10–2.12 and Lemma 3.2**
    (uniform a priori bounds, characteristic gradient system, and decoupled characteristic Riccati
    equations for $\gamma \neq 3$ and $\gamma = 3$).
  - **Remarks 2.5, 2.7, 2.8, 2.9, and 3.1** (all-$\lambda$ validity of
    (2.13), one-sided rarefaction initial-data generalizations `InitOneSided`,
    time-independent density lower bounds at $\lambda = 0$ in the damped regime $\alpha > 0$, and
    critical damping $\lambda = 1$ for $\gamma > 3$ with
    $0 \le \alpha \le \frac{2(\gamma - 3)}{3\gamma - 1}$ or
    $\alpha \ge \frac{\gamma - 3}{\gamma - 1}$).
- **Modeling & formalization notes**:
  - Classical $C^1$ solutions are modeled via `IsEulerSolution` on the space-time strip
    $\mathbb{R} \times [0, T)$ (`ContDiffOn ℝ 1` on `Set.univ ×ˢ Set.Ico 0 T`), including the
    standard local positive lower bound on $\tau$ (`inf_pos_τ`, bounded density on compact time
    slices) needed to construct global characteristics via `ODE.nonautFlow`.
  - Finite-time blow-up of $\|(\tau_x, u_x)\|_{L^\infty}$ is formalized in two complementary forms:
    (i) explicit finite lifespan upper bounds ($T \le T_{\max}$ in Theorems 2.1–2.4 and Remark 3.1;
    strict $T < t_0$ in Theorem 2.6) and non-existence of global $C^1$ solutions, and (ii) direct
    gradient divergence theorems showing that divergence of the characteristic Riccati variables to
    $-\infty$ as $t \to T^-$ implies $|u_x| + |\tau_x| \to +\infty$ for both $\lambda \neq 1$ and
    critical damping $\lambda = 1$.
  - In Theorem 2.3, `main.tex:1048` writes
    $K_3 = \frac{\alpha(\gamma - 1)}{K_c(\gamma - 3)} \le 0$ whereas line 285 states $K_3 > 0$;
    `thm1_4_K3` resolves this cleanly for any margin $\varepsilon > 0$ using
    $K_3 = \varepsilon \phi(C_0)^{\frac{3-\gamma}{2(\gamma-1)}} > 0$, and `thm1_4_N` /
    `thm1_4_Tmax` exploit the divergent integral $\int c / (1 + s)\,ds = +\infty$ whenever
    $\lambda \ge \frac{\alpha(\gamma - 1)}{\gamma - 3}$ or
    $\alpha > 0$ with $\frac{\alpha(3\gamma - 1)}{2(3 - \gamma)} + \lambda \ge 0$. Explicit $C^1$
    witnesses in `BlowUpGammaLtThreeWitnesses.lean` establish joint non-vacuity of the exact
    `thm1_4_explicit`/`thm1_4` constants ($\varepsilon = 1/100$) under `InitBound110` across
    undamped, damped Case 1, and two-phase $\alpha > 0, \lambda < \frac{\alpha(\gamma-1)}{\gamma-3} < 0$
    regimes. Note that in extreme two-sided `InitBound110` sub-regimes where the two-sided bound
    $|u_0'|, |\tau_0'| \le C_0$ caps initial compression below the two-phase threshold
    $\sqrt{\tilde K_3 / \tilde K_4}$, the one-sided rarefaction formulation `thm1_4_oneSided`
    (`InitOneSided`) admits universal-parameter inhabitation (`thm1_4_hypotheses_inhabited`).
  - In Theorem 2.6, literal eqs. (2.19)–(2.20) (`main.tex:372, 378`)
    omit the $\phi(x_0, 0)^{-1}$ factor on the $\max$ term present in `main.tex:1692`;
    `thm9_1_literal_forces_one_lt_phi` proves that under `InitBound110` the literal inequalities
    still imply $1 < \phi(x_0, 0)$, justifying `thm9_1_explicit` (with `literalMtilde3`) alongside
    the sharper $\phi^{-1}$-scaled `thm9_1_oneSided`.
- Three printed formula discrepancies in `arXiv:2201.07957v1` (the display $K_p := K K^{-\gamma}$
  at line 185, the $K$-independent threshold $\tilde C_0$ in Lemma 2.10 at line 406, and the
  exponent $(1 + t)^{-\lambda}$ in Lemma 2.12 at lines 431 and 435) are documented with verified
  counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / item (`main.tex`, `arXiv:2201.07957v1`) | Lean module (`Papers/arxiv_2201_07957/`) | Key declarations |
|:--- |:--- |:--- |
| Section 1–2 definitions: eqs. (1.1)–(1.3), (2.1)–(2.3), (2.5), (2.8), (3.9), (3.43)–(3.44) | `Defs.lean` | `strip`, `px`, `pt`, `pressure`, `damping`, `soundSpeed`, `phiFun`, `kTau`, `kP`, `kC`, `kD`, `riemannW`, `riemannZ`, `eulerH`, `eulerH3`, `IsEulerSolution`, `InitBound17`, `InitBound110`, `InitOneSided` |
| Section 2 characteristic derivatives & eq. (2.4) | `StripCalculus.lean` | `hasDerivWithinAt_comp_curve_strip`, `IsEulerSolution.riemannW_transport`, `IsEulerSolution.riemannZ_transport`, `IsEulerSolution.phi_fwd_eq`, `IsEulerSolution.phi_bwd_eq` |
| Characteristic curve construction & compact-triangle maximum principle | `Characteristics.lean` | `IsEulerSolution.exists_soundSpeed_bound`, `IsEulerSolution.exists_fwd_char`, `IsEulerSolution.exists_bwd_char`, `hyperbolic_nonpos_of_le` |
| $C^1$-only characteristic differentiation of transport equations | `CharDeriv.lean` | `hasDerivWithinAt_px_along_char` |
| Section 2 Lemmas 2.10–2.12; Section 3.1 Step 1; Section 3.3 Lemma 3.2 | `UniformBoundsAndRiccati.lean` | `repairedM0`, `repairedC0Tilde`, `lem1_1_uniform_bound`, `lem6_1_fwd`, `lem6_1_bwd`, `step1_sqrt_soundSpeed_wx`, `step1_sqrt_soundSpeed_zx`, `lem1_2_fwd`, `lem1_2_bwd`, `lem1_2_lam_one_fwd`, `lem1_2_lam_one_bwd`, `lem6_2_fwd`, `lem6_2_bwd` |
| Riccati ODE blow-up comparison & gradient transfer | `RiccatiBlowUpCriteria.lean` | `pure_riccati_blowup_contradiction`, `perturbed_riccati_blowup_contradiction`, `riccati_linear_blowup_contradiction`, `riccati_var_coeff_pure_blowup`, `riccati_two_phase_blowup`, `tendsto_grad_atTop_of_abs_riemann_atTop` |
| Section 3.1 Steps 2–4 & Section 3.3 Steps 2–3: density lower bounds (2.13), (2.18) & Remarks 2.5, 2.7, 2.8 | `DensityLowerBounds.lean` | `densityConstLt3`, `densityBoundLt3`, `density_lower_bound_lt_three_oneSided_explicit`, `density_lower_bound_lt_three`, `densityBoundEq3`, `density_lower_bound_eq_three_oneSided`, `density_lower_bound_eq_three`, `density_lower_bound_lt_three_lam_zero`, `density_lower_bound_eq_three_lam_zero` |
| Section 2 Theorem 2.1 & Section 3.1 Step 5 Riccati bounds ($1 < \gamma < 3$) | `RiccatiEstimatesLtThree.lean` | `phiA2Const`, `riccatiA2_ge_div_one_add_of_mu_nonneg`, `riccatiA2_ge_div_one_add`, `thm1_2_oneSided`, `thm1_2`, `thm1_2_no_global_solution`, `thm1_2_grad_blowup_lam_one_of_riccati_atBot`, `thm1_2_init110_hypotheses_inhabited` |
| Section 2 Theorem 2.3 & Section 3.1 Step 5 ($1 < \gamma < 3, \lambda \neq 1$) | `BlowUpGammaLtThree.lean` | `init110SlopeBound`, `thm1_4_N`, `thm1_4_K3`, `thm1_4_K4`, `thm1_4_Tmax`, `thm1_4_oneSided_explicit`, `thm1_4_explicit`, `thm1_4_oneSided`, `thm1_4`, `thm1_4_no_global_solution`, `thm1_4_grad_blowup_of_riccati_atBot` |
| Explicit $C^1$ non-vacuity witnesses for Theorem 2.3 (`InitBound110` & `InitOneSided`) | `BlowUpGammaLtThreeWitnesses.lean` | `thm1_4_init110_inhabited_undamped`, `thm1_4_init110_inhabited_damped_case1`, `thm1_4_init110_inhabited_two_phase`, `thm1_4_oneSided_hypotheses_inhabited`, `thm1_4_hypotheses_inhabited` |
| Section 2 Theorems 2.2 & 2.4, Section 3.2 & Remark 3.1 ($\gamma > 3$) | `BlowUpGammaGtThree.lean` | `thm1_3`, `thm1_3_no_global_solution`, `thm1_1`, `rem4_1_blowup_lam_one`, `rem4_1_no_global_solution`, `thm1_3_grad_blowup_of_riccati_atBot`, `rem4_1_grad_blowup_lam_one_of_riccati_atBot`, `thm1_3_hypotheses_inhabited` |
| Section 2 Theorem 2.6 & Section 3.3 Step 4 ($\gamma = 3$) | `BlowUpGammaEqThree.lean` | `thm9_1_oneSided`, `thm9_1_explicit`, `thm9_1`, `thm9_1_no_global_solution`, `thm9_1_grad_blowup_of_riccati_atBot`, `thm9_1_oneSided_hypotheses_inhabited`, `thm9_1_literal_hypotheses_inhabited` |
| Printed formula discrepancies (line 185, Lemmas 2.10 & 2.12) | `ErrataCounterexamples.lean` | `kP_printed_formula_counterexample`, `lem1_2_printed_formula_counterexample`, `lem1_1_printed_constant_counterexample` |
