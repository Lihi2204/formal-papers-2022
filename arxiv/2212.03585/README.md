# `arXiv:2212.03585` — Exponential stability for a nonlinear porous-elastic system with delay

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line citations below refer to the compiled source `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex` (`arXiv:2212.03585`, DOI `10.46298/cm.10439`). Every discrepancy identified is a localized typo or missing scaling/energy/strictness condition in Sections 3–4 whose corrected form supports the full proof of Theorem 3.1 and Theorem 4.1 (`Papers/arxiv-2212.03585/ExponentialStability.lean`). The literal false formulas in Sections 3–4 are explicitly shown not to hold as stated via counterexample theorems proved under standard Lean axioms in `Papers/arxiv-2212.03585/Errata.lean`.

### 1. Refuted Literal Formulas in Sections 3–4 (`Errata.lean`)

1. **Strict constant $C_E > 0$ at $\mu_1 = \mu_2$ or endpoints in Lemma 3.3, Eq. (3:20) (lines 418–452)**
   - **Source text**: under the standing assumption Eq. (3:4) ($\tau \mu_2 \le \eta \le \tau(2\mu_1 - \mu_2)$, with $\mu_2 \le \mu_1$ allowed in Theorem 3.1), Lemma 3.3 asserts $\exists C_E > 0$ such that $\frac{d}{dt}E(t) \le -C_E\bigl(\int_0^1 \phi_t^2\,dx + \int_0^1 z^2(x,1,t)\,dx\bigr) \le 0$, setting $C_E = \min\bigl(\mu_1 - \frac{\mu_2}{2} - \frac{\eta}{2\tau}, \frac{\eta}{2\tau} - \frac{\mu_2}{2}\bigr)$ on line 449.
   - **Note**: when $\mu_1 = \mu_2$ (which forces $\eta = \tau \mu_1$) or at either endpoint $\eta = \tau\mu_2$ or $\eta = \tau(2\mu_1 - \mu_2)$, the formula on line 449 evaluates to $C_E = 0$, and literal $\exists C_E > 0$ fails whenever $z(\cdot, 1) = -\psi \neq 0$ (giving $\frac{d}{dt}E(0) = 0$ with positive dissipation norm).
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_3_20_endpoint_not_strictly_coercive` constructs, for every valid parameter tuple and admissible $f$, a strong solution at $\mu_2 = \mu_1, \eta = \tau \mu_1$ with $z_0(\cdot, 1) = -\psi_0 \neq 0$ satisfying $\frac{d}{dt}E(0) = 0$ and strictly violating Eq. (3:20) for every $C_E > 0$.
   - **Formalization**: `energy_hasDerivWithinAt_le` (`EnergyEstimates.lean`) proves the sharp closed Eq. (3:4) bound with $C_E \ge 0$ (which yields energy monotonicity $E(U(t)) \le E(U_0)$ throughout Theorem 3.1), while `energy_hasDerivWithinAt_strict_le` (`EnergyEstimates.lean`) proves strict $C_E > 0$ on the open interior $\tau\mu_2 < \eta < \tau(2\mu_1 - \mu_2)$ (inhabited whenever $\mu_2 < \mu_1$, as in Theorem 4.1).

2. **Overdetermined elliptic multiplier ODE Eq. (4:6) (line 531)**
   - **Source text**: defines $w$ as the solution of $-w_x = \frac{b}{\mu}\phi$ with $w(0) = w(1) = 0$.
   - **Note**: integrating $-w_x = \frac{b}{\mu}\phi$ over $(0, 1)$ gives $w(0) - w(1) = \frac{b}{\mu}\int_0^1 \phi\,dx$, which contradicts $w(0) = w(1) = 0$ whenever $\int_0^1 \phi\,dx \neq 0$ (and prevents the integration-by-parts identity $\mu\int_0^1 w_x^2\,dx = b\int_0^1 u_x w_x\,dx$ used in Eqs. (4:8)–(4:9)).
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_6_overdetermined_ode` shows that for every $b \neq 0$ and $\mu > 0$, there exists nonzero $\phi \in H^2(0, 1) \cap H_0^1(0, 1)$ admitting no $w \in H_0^1(0, 1)$ with $w_x = -(b/\mu)\phi$.
   - **Formalization**: solve the second-order Dirichlet problem $-w_{xx} = \frac{b}{\mu}\phi_x$, $w(0) = w(1) = 0$, i.e., $w(x) = \frac{b}{\mu}\bigl(x\int_0^1 \phi(s)\,ds - \int_0^x \phi(s)\,ds\bigr)$ (`ellipticMultiplierW` in `BoundaryTrace.lean`), which yields all of Eqs. (4:8)–(4:10).

3. **Omitted initial-energy dependence in Eq. (4:6a) and Lemma 4.2 constant $c_1$ (lines 545, 570)**
   - **Source text**: Eq. (4:6a) claims $\int_0^1 f(\phi)\phi\,dx \le c_1 \int_0^1 \phi_x^2\,dx$ with $c_1 > 0$ depending only on Poincaré's constant $c_p$, omitting $\|\phi\|_{2(\theta+1)}^\theta$ from the middle step of Eq. (4:6a) (and omitting $k_0$).
   - **Note**: when $\theta > 0$ (e.g., $f(x) = x^3$, where $k_0 = 3, \theta = 2$), the left-hand side scales homogeneously of degree $\theta + 2$ in amplitude while the right-hand side scales quadratically, so no energy-independent constant $c_1$ exists.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_6a_no_energy_independent_bound` constructs, for any valid parameter tuple and any candidate $c_1 \in \mathbb{R}$, a strong solution $U \in C([0,\infty); \mathcal{H})$ with cubic $f(x) = x^3$ satisfying $c_1 \int_0^1 \phi_x^2\,dx < \int_0^1 f(\phi)\phi\,dx$ at $t = 0$.
   - **Formalization**: `integral_nonlinearity_mul_le` (`EnergyLowerBound.lean`) and `functionalI1_hasDerivWithinAt_le` (`MultiplierDerivatives.lean`) retain the explicit Sobolev bound $\|\phi_x\|_{L^2} \le R_0$ (supplied along solutions by $R_0 = \sqrt{2 E(U_0)/\delta}$), yielding $c_1 = k_0 R_0^\theta$. Consequently, the decay constants $(C, \gamma)$ in Theorem 4.1 hold uniformly on every bounded initial-energy sublevel $E(U_0) \le E_{\mathrm{bd}}$ (`exponential_decay_strongSolution_sublevel`) and per initial datum $U_0 \in \mathcal{H}$ (`exponential_decay_mildSolution`).

4. **Quadratic vs. linear $\mu_2$ in Lemma 4.3, Eq. (4:7) (line 580)**
   - **Source text**: writes $+\frac{\mu_2^2 c_p}{4\lambda_2}\int_0^1 z^2(x,1,t)\,dx$ in Eq. (4:7), whereas Eq. (4:11) (line 601) derives $+\frac{\mu_2 c_p}{4\lambda_2}\int_0^1 z^2(x,1,t)\,dx$.
   - **Note**: when $\mu_2 c_p < 1$ and the delay trace $z(\cdot, 1)$ is sufficiently large, $\frac{\mu_2^2 c_p}{4\lambda_2} < \frac{\mu_2 c_p}{4\lambda_2}$ causes literal Eq. (4:7) to underestimate $\frac{d}{dt}I_2(t)$.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_7_delay_coeff_false` builds a strong solution with $f(x) = x^3$ for every $c_p > 0$ at $\mu_2 = 1/(20 c_p)$ and $\lambda_2 = 60 c_p$ where the literal Eq. (4:7) right-hand side is strictly smaller than $\frac{d}{dt}I_2(0)$.
   - **Formalization**: `functionalI2_hasDerivWithinAt_le` (`MultiplierDerivatives.lean`) proves Lemma 4.3 with the exact coefficient $\frac{\mu_2}{4\lambda_2}$ from Eq. (4:11) (with $c_p = 1$).

5. **Missing $b/\sqrt{\xi}$ factor on $\delta[\phi_x u_x]_0^1$ and missing $-(\delta/\sqrt{\xi})(\xi - b^2/\mu)\int\phi_x^2$ in Eq. (4:15) (line 632)**
   - **Source text**: Eq. (4:15) writes the boundary term as $\delta[\phi_x u_x]_{x=0}^{x=1}$ and omits the nonpositive coupling residual $-(\delta/\sqrt{\xi})(\xi - b^2/\mu)\int_0^1 \phi_x^2\,dx$ coming from $-\frac{b\delta J}{\mu\sqrt{\xi}}\int_0^1 \phi_x^2\,dx$ versus $-\frac{J\xi}{\sqrt{\xi}}\int_0^1 \phi_x^2\,dx$ under Eq. (1:6).
   - **Note**: differentiating $\frac{b J}{\sqrt{\xi}}\int_0^1 \phi_x u_t\,dx + J\int_0^1 (\frac{b}{\sqrt{\xi}}u_x + \sqrt{\xi}\phi)\phi_t\,dx$ produces $\frac{b\delta}{\sqrt{\xi}}[\phi_x u_x]_{x=0}^{x=1}$, not $\delta[\phi_x u_x]_{x=0}^{x=1}$.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_15_missing_boundary_scale` exhibits a strong solution with $b/\sqrt{\xi} = 2$ and $\rho/\mu = J/\delta = 1$ at which $\frac{d}{dt}I_3(0)$ strictly exceeds the literal Eq. (4:15) formula.
   - **Formalization**: `functionalI3_hasDerivWithinAt` (`BoundaryMultipliers.lean`) proves the exact derivative identity including $\frac{b\delta}{\sqrt{\xi}}[\phi_x u_x]_{x=0}^{x=1}$ and $-(\delta/\sqrt{\xi})(\xi - b^2/\mu)\int_0^1 \phi_x^2\,dx$.

6. **Missing $b/\sqrt{\xi}$ factor in Lemma 4.4, Eq. (4:13) (line 615) and Theorem 4.1 boundary cancellation**
   - **Source text**: Eq. (4:13) retains $\delta[\phi_x u_x]_{x=0}^{x=1}$ without the factor $b/\sqrt{\xi}$ (which can even be negative when $b < 0$), and Eq. (4:31) uses Lemma 4.5, Eq. (4:20) with unscaled weight $\frac{J\delta}{4\varepsilon}$.
   - **Note**: without $b/\sqrt{\xi}$, Eq. (4:13) fails whenever $b/\sqrt{\xi} \neq 1$.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_13_missing_boundary_scale` constructs a family of strong solutions with $b/\sqrt{\xi} = 2$ and $\rho/\mu = J/\delta = 1$ where $\frac{d}{dt}I_3(0)$ strictly exceeds the literal Eq. (4:13) bound for every candidate $c_p \in \mathbb{R}$.
   - **Formalization**: `functionalI3_hasDerivWithinAt_le` retains $\frac{b\delta}{\sqrt{\xi}}[\phi_x u_x]_{x=0}^{x=1}$, and `boundary_bracket_rescaled_le` (`BoundaryMultipliers.lean`, used in `exponential_decay_strongSolution_sublevel`) multiplies Lemma 4.5's `boundaryMultPhi` weight $\frac{J\delta}{4\varepsilon}$ by $\frac{b^2}{\xi}$ (giving $c_\varphi = \frac{J\delta b^2}{4\xi\varepsilon}$) while keeping the `boundaryMultU` weight $c_u = \frac{\rho\varepsilon}{\mu}$ unchanged (`|b|/\sqrt{\xi}` enters asymmetrically via Young's inequality) to cancel the exact boundary term regardless of the sign or magnitude of $b$.

7. **Omitted $\|\phi_x\|^{2\theta}$ factor in Lemma 4.4, Eq. (4:18) (line 669)**
   - **Source text**: Eq. (4:18) bounds $-\frac{b}{\sqrt{\xi}}\int_0^1 f(\phi)u_x\,dx$ using the constant $\frac{6 k_0^2}{\sqrt{\xi}}$ without $\|\phi_x\|_{L^2}^{2\theta}$ (where line 661 already drops $\|\phi\|_{2(\theta+1)}^\theta$).
   - **Note**: at large amplitude $R$ under superlinear growth ($\theta > 0$), the left-hand side grows like $R^{\theta+2}$ while the right-hand side grows quadratically.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_18_missing_energy_growth` exhibits a strong solution for cubic $f(x) = x^3$ at large amplitude $R$ where $-\frac{b}{\sqrt{\xi}}\int_0^1 f(\phi)u_x\,dx$ strictly exceeds the literal Eq. (4:18) right-hand side for every $c_p \in \mathbb{R}$.
   - **Formalization**: `integral_nonlinearity_mul_ux_le` (`EnergyLowerBound.lean`) and `functionalI3_hasDerivWithinAt_le` include the factor $R_0^{2\theta}$ under $\|\phi_x\|_{L^2} \le R_0$.

8. **Sign typo $-e^{2\tau}/\tau$ in Lemma 4.6, Eq. (4:30) (line 742; repeated in Eq. (4:40) line 852)**
   - **Source text**: Eq. (4:30) writes $\frac{d}{dt}I_4(t) = -2 I_4(t) - \frac{e^{2\tau}}{\tau}\int_0^1 z^2(x,1,t)\,dx + \frac{1}{\tau}\int_0^1 \phi_t^2\,dx$.
   - **Note**: integrating by parts with the weight $e^{-2\tau y}$ evaluates the boundary at $y = 1$ with coefficient $-e^{-2\tau}/\tau$, not $-e^{2\tau}/\tau$.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_30_wrong_exp_sign` proves that for every valid parameter tuple and admissible $f$, there is a strong solution with $z(x, 1, 0) \neq 0$ for which the literal Eq. (4:30) right-hand side is not the right derivative of $I_4$ at $t = 0$.
   - **Formalization**: `functionalI4_hasDerivWithinAt` (`BoundaryMultipliers.lean`) proves the exact identity with $-\frac{e^{-2\tau}}{\tau}$, which suffices for Theorem 4.1 since $M C_E$ dominates every fixed coefficient on $\int_0^1 z^2(x,1,t)\,dx$.

9. **Swapped $\gamma_1, \gamma_2$ and spurious minus sign in Eq. (4:43) (lines 889, 893)**
   - **Source text**: Eq. (4:42) writes $\frac{d}{dt}\mathcal{L}(t) \le -\frac{\beta_2}{\gamma_1}\mathcal{L}(t)$ (instead of $-\frac{\beta_2}{\gamma_2}\mathcal{L}(t)$ from $\mathcal{L}(t) \le \gamma_2 E(t)$), and Eq. (4:43) writes $E(t) \le -\frac{\gamma_2}{\gamma_1}E(0)e^{-(\beta_2/\gamma_2)t}$.
   - **Note**: the leading minus sign forces $E(t) \le -\frac{\gamma_2}{\gamma_1}E(0) < 0$ at $t = 0$ whenever $E(0) > 0$.
   - **Counterexample and formalization**: `Papers.arxiv_2212_03585.erratum_4_43_spurious_minus_sign` and `Papers.arxiv_2212_03585.erratum_4_43_spurious_minus_sign_witness` prove this contradiction whenever $\gamma_1, \gamma_2 > 0$ and $E(U_0) > 0$, instantiated on a nontrivial strong solution.
   - **Formalization**: `exponential_decay_strongSolution_sublevel` and `exponential_decay_mildSolution` (`ExponentialStability.lean`) use $\frac{d}{dt}\mathcal{L}(t) \le -\frac{\beta_2}{\gamma_2}\mathcal{L}(t)$ and conclude the positive bound $E(U(t)) \le \frac{\gamma_2}{\gamma_1}E(U_0)e^{-(\beta_2/\gamma_2)t}$.

### 2. Minor Notation & Intermediate Display Typos

- **Eq. (1:3) (line 92) and Eq. (2:9) (lines 207–208)**: $\phi_t(x,0) = \phi_0(x)$ is a misprint for $\phi_1(x)$ (matching line 99), and $z(x, 1, 0) = f_0(x, t - \tau)$ is a misprint for $z(x, y, 0) = \phi_t(x, -\tau y) = f_0(x, -\tau y)$ (matching Eq. (2:3)).
- **Intermediate display coefficients in Lemma 4.7, Eq. (4:36) (lines 790, 792, 812, 814) and Eq. (4:40) (lines 846, 851, 869–870)**:
  - Eq. (4:36) writes $\frac{Jb^2}{2}\int_0^1 u_t^2\,dx + \frac{J}{2\xi}\int_0^1 \phi_x^2\,dx$ instead of $\frac{J}{2}\int_0^1 u_t^2\,dx + \frac{Jb^2}{2\xi}\int_0^1 \phi_x^2\,dx$ (which propagates into $\alpha_1$ and $\alpha_3$ on lines 812 and 814 as $Jb^2/\rho$ and $J/\delta$ instead of $J/\rho$ and $Jb^2/(\delta\xi)$).
  - Eq. (4:40) writes $\frac{6k_0}{\sqrt{\xi}}$ (line 846), $\frac{\mu_2^2 c_p}{32\varepsilon}$ and $\frac{N\mu_2^2 c_p}{4\lambda_2}$ (line 851, omitting $\sqrt{\xi}\beta$ from $(\sqrt{\xi}\beta/8) \cdot \text{Eq. (4:3)}$ and inheriting Eq. (4:7)'s $\mu_2^2$), $\frac{\delta^2}{4\varepsilon^2}$ (line 869), and $\frac{\xi}{\mu}$ (line 870) in place of $\frac{6k_0^2}{\sqrt{\xi}}$ (with $R_0^{2\theta}$), $\frac{\sqrt{\xi}\beta\mu_2^2 c_p}{32\varepsilon}$, $\frac{N\mu_2 c_p}{4\lambda_2}$, $\frac{\delta^2}{4\varepsilon^3}$, and $\frac{\varepsilon}{\mu}$.
  - All Lean lemmas and bounds (`lyapunovFunctional_sub_energy_le`, `boundary_bracket_le`, `boundary_bracket_rescaled_le`, and `porousElastic_exponential_stability`) derive and prove the exact verified coefficients directly.

## Source & Attribution

- **Title**: *Exponential stability for a nonlinear porous-elastic system with delay*
- **Author(s)**: M. J. Dos Santos, C. A. Raposo, L. G. R. Miranda, B. Feng
- **Copyright**: Copyright © 2022 M. J. Dos Santos, C. A. Raposo, L. G. R. Miranda, B. Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.03585 (`arXiv:2212.03585v2`); DOI: https://doi.org/10.46298/cm.10439; Communications in Mathematics, Volume 31 (2023), Issue 1 (December 13, 2022) cm:10439
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This Lean 4 formalization covers every mathematical definition, lemma, theorem, and remark in the compiled source `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex` (`arXiv:2212.03585`), including:

- Complete construction of the Sobolev energy space $\mathcal{H} = H_0^1(0,1) \times L^2(0,1) \times H_0^1(0,1) \times L^2(0,1) \times L^2((0,1)^2)$ and the delay domain $L^2(0,1; H^1(0,1))$ on canonical `TauCeti.W1p0`, `TauCeti.W1p`, and `MeasureTheory.Lp` spaces.
- Generator construction for $\mathcal{A}$, domain density, Lax–Milgram resolvent solvability, and $C_0$-contraction semigroup generation (Lemma 3.1).
- Local Lipschitz continuity of the nonlinear forcing $\mathcal{F}$ (Lemma 3.2), energy dissipation along strong solutions (Lemma 3.3, repaired for closed Eq. (3:4) with $C_E \ge 0$ and strict $C_E > 0$ on the open interior), Pazy's Theorem 6.1.5 strong-solution regularity, and global well-posedness with continuous dependence on initial data (Theorem 3.1).
- The Section 4 Lyapunov multiplier estimates (Lemmas 4.1–4.7), global exponential decay of the energy $E(t)$ for mild solutions under $\mu_2 < \mu_1$ and $\rho/\mu = J/\delta$ (Theorem 4.1), a concrete non-vacuity witness (`nonempty_admissible_porousElastic_witness`), and formal counterexamples plus adjusted formulations for nine localized discrepancies in Sections 3–4 (documented in `## Formalization Notes`).

All declarations live strictly in `namespace Papers.arxiv_2212_03585` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms, building on `Mathlib`, `TauCeti` Sobolev/semigroup/Lax–Milgram foundations, and `PaperLib` Duhamel/semilinear/ODE Gronwall infrastructure.

Note on Theorem 4.1 under general superlinear growth Eq. (2:1) ($\theta > 0$): as detailed in `## Formalization Notes`, the nonlinear estimates in Lemmas 4.2 and 4.4 (Eqs. (4:6a) and (4:18)) require an energy-dependent Sobolev bound $\|\phi_x\|_{L^2} \le R_0$ (rather than energy-independent constants $c_1$ or $6 k_0^2 / \sqrt{\xi}$). Accordingly, the decay constants $(C, \gamma)$ in `porousElastic_exponential_stability` hold uniformly on every bounded initial-energy sublevel $E(U_0) \le E_{\mathrm{bd}}$ (`exponential_decay_strongSolution_sublevel`) and per initial datum $U_0 \in \mathcal{H}$ (`exponential_decay_mildSolution`).

## Module Map

| File | Mathematical Contents |
|:--- |:--- |
| `Papers/arxiv-2212.03585.lean` | Public entry module importing all 16 submodules |
| `EnergySpace.lean` | Sobolev/Lebesgue spaces on $(0,1)$ and $(0,1)^2$, Poincaré & $L^{2(\theta+1)}$ embeddings, Eqs. (3:18)–(3:19), `EnergySpace` ($\mathcal{H}$) |
| `DelaySpace.lean` | `IsH1Delay`, weak $y$-derivative, boundary traces $z(\cdot,0), z(\cdot,1)$, $y$-IBP Eq. (3:22), primitives & cutoffs (Eq. (3:13)) |
| `LinearOperator.lean` | `IsH2Dirichlet`, weak second derivative, `operatorDomain` ($D(\mathcal{A})$), `porousElasticOperator` ($\mathcal{A}$), dissipativity |
| `DomainDensity.lean` | Density of $H^2 \cap H_0^1$ in $H_0^1$, $L^2(0,1;H^1)$ in $L^2((0,1)^2)$, and $D(\mathcal{A})$ in $\mathcal{H}$ |
| `SemigroupGeneration.lean` | Lax–Milgram resolvent solvability Eqs. (3:8)–(3:16), m-dissipativity, Lemma 3.1 |
| `Nonlinearity.lean` | Eqs. (2:1)–(2:2), Nemytskii operator $\mathcal{F}$, Lemma 3.2 |
| `EnergyEstimates.lean` | Mild/strong solutions Eq. (3:1), energy $E(t)$ Eq. (3:17), coercivity Eq. (3:23-2), amended Lemma 3.3 Eq. (3:20) |
| `SemilinearStrong.lean` | Pazy Theorem 6.1.5 strong-solution regularity for globally Lipschitz semilinear flows |
| `GlobalExistence.lean` | Theorem 3.1: global mild existence, uniqueness, continuous dependence Eq. (3:24), strong regularity |
| `BoundaryTrace.lean` | $H^2$ derivative traces $u_x(0), u_x(1)$, $q(x)=2-4x$ IBP, repaired `ellipticMultiplierW` (Eq. (4:6)), weighted delay IBP |
| `EnergyLowerBound.lean` | Nonlinearity bounds (repaired Eq. (4:6a), Eq. (4:18)), coordinate projections, Lemma 4.1 (Eq. (4:1)) |
| `LyapunovFunctional.lean` | Multipliers $I_1, I_2, I_3, I_4$, Lyapunov functional $\mathcal{L}$, Lemma 4.7 (Eq. (4:32)) |
| `MultiplierDerivatives.lean` | Componentwise derivatives along strong solutions, Lemma 4.2, amended Lemma 4.3 (Eq. (4:7)) |
| `BoundaryMultipliers.lean` | Amended Lemma 4.4 (Eqs. (4:13)–(4:18)), Lemma 4.5 (Eq. (4:20)), amended Lemma 4.6 (Eq. (4:30)) |
| `ExponentialStability.lean` | Sublevel/mild decay, Theorem 4.1 (Eq. (4:39)), concrete non-vacuity witness |
| `Errata.lean` | Counterexample theorems refuting literal Sections 3–4 typos under standard Lean axioms |

## Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2212_03585`.

| Compiled Source Item (line) | Lean Declaration(s) |
|:--- |:--- |
| Eqs. (2:1)–(2:2) (L173–L180) | `nonlinearityPotential`, `NonlinearityGrowth`, `NonlinearityPotential` |
| Eqs. (3:1a)–(3:6) (L220–L259) | `porousElasticOperator`, `porousElasticNonlinearity`, `operatorDomain`, `EnergySpace`, `energyInner`, `energyNormSq` |
| Remark Eq. (3:18) (L261–L269) | `coupled_quadratic_identity`, `coupled_quadratic_nonneg` |
| Definition of mild solution (L271–L277) | `IsPorousElasticMildSolutionOn`, `IsPorousElasticMildSolution` |
| Theorem 3.1 (Eq. (3:24), L281–L291) | `porousElastic_global_wellposedness`, `porousElastic_global_wellposedness_of_mu2_le_mu1`, `exists_global_mildSolution`, `unique_mildSolution`, `continuous_dependence_mildSolution`, `strongSolution_of_mildSolution` |
| Energy Eq. (3:17) (L295–L299) | `porousElasticEnergy` |
| Theorem 4.1 (Eq. (4:39), L303–L308) | `porousElastic_exponential_stability`, `exponential_decay_strongSolution_sublevel`, `exponential_decay_mildSolution` |
| Lemma 3.1 (L314–L392) | `exists_contractionSemigroup_porousElastic`, `isMDissipative_porousElasticOperator`, `surjective_id_sub_porousElasticOperator`, `dense_operatorDomain` |
| Lemma 3.2 (L394–L413) | `lipschitzOnWith_porousElasticNonlinearity` |
| Lemma 3.3 (Eq. (3:20), L418–L452) | `energy_hasDerivWithinAt_le`, `energy_hasDerivWithinAt_strict_le`, `energyDecayRate`, `energy_hasDerivWithinAt_pos_le` |
| Remark Eqs. (3:23-1)–(3:23-2) (L454–L465) | `energy_le_initial_of_strong`, `energy_le_initial_of_mild`, `half_norm_sq_le_energy` |
| Remark Eq. (3:19) (L467–L480) | `ux_sq_le_coupled_and_phix_sq` |
| Lemma 4.1 (Eq. (4:1), L510–L522) | `energy_le_delta0_mul_modified`, `half_coupled_energy_le` |
| Multipliers $I_1$–$I_4$ (L525–L536) | `functionalI1`, `functionalI2`, `functionalI3`, `functionalI4`, `ellipticMultiplierW` |
| Lemma 4.2 (Eqs. (4:3)–(4:6a), L538–L573) | `functionalI1_hasDerivWithinAt`, `functionalI1_hasDerivWithinAt_le`, `integral_nonlinearity_mul_le` |
| Lemma 4.3 (Eqs. (4:7)–(4:12), L575–L609) | `functionalI2_hasDerivWithinAt`, `functionalI2_hasDerivWithinAt_le` |
| Lemma 4.4 (Eqs. (4:13)–(4:18), L612–L672) | `functionalI3_hasDerivWithinAt`, `functionalI3_hasDerivWithinAt_le`, `integral_nonlinearity_mul_ux_le` |
| Multiplier $q(x)$ Eq. (4:19) (L675–L677) | `multiplierQ`, `boundaryMultPhi`, `boundaryMultU` |
| Lemma 4.5 (Eqs. (4:20)–(4:28), L680–L736) | `boundaryMultPhi_hasDerivWithinAt_le`, `boundaryMultU_hasDerivWithinAt_le`, `boundary_bracket_le`, `boundary_bracket_rescaled_le` |
| Lemma 4.6 (Eq. (4:30), L739–L745) | `functionalI4_hasDerivWithinAt`, `exp_neg_two_tau_mul_integral_le_functionalI4` |
| Lyapunov Eq. (4:31) & Lemma 4.7 (Eq. (4:32), L749–L828) | `lyapunovBeta`, `lyapunovFunctional`, `lyapunovFunctional_sub_energy_le`, `lyapunovFunctional_equiv` |
| Non-vacuity witness | `nonempty_admissible_porousElastic_witness` |
| Sections 3–4 formalization notes refutations | `erratum_3_20_endpoint_not_strictly_coercive`, `erratum_4_6_overdetermined_ode`, `erratum_4_6a_no_energy_independent_bound`, `erratum_4_7_delay_coeff_false`, `erratum_4_15_missing_boundary_scale`, `erratum_4_13_missing_boundary_scale`, `erratum_4_18_missing_energy_growth`, `erratum_4_30_wrong_exp_sign`, `erratum_4_43_spurious_minus_sign`, `erratum_4_43_spurious_minus_sign_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_03585'
lake exe axioms --module 'Papers.arxiv_2212_03585'
```
