# Formalization of `arXiv:2208.03199v1`: *Moduli spaces for PT-regularized solitons*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Francisco Correa, Andreas Fring, and Takanobu Taira, *"Moduli spaces for PT-regularized solitons"* (`arXiv:2208.03199v1`, DOI `10.1007/JHEP10(2022)109`, *Journal of High Energy Physics* 2022, 109), compiled from `NHModuli.tex`.

## Source & Attribution

- **Title**: *Moduli spaces for PT-regularized solitons*
- **Author(s)**: Francisco Correa, Andreas Fring, Takanobu Taira
- **Copyright**: Copyright © 2022 Francisco Correa, Andreas Fring, Takanobu Taira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03199 (`arXiv:2208.03199v1`); DOI: https://doi.org/10.1007/JHEP10(2022)109; *Journal of High Energy Physics* 2022, 109 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2208_03199/`, `Papers/arxiv_2208_03199.lean`, and `PaperLib/Analysis/Contour/RectangularResidue.lean` are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific definitions, theorems, and proofs scoped strictly inside `namespace Papers.arxiv_2208_03199`.

Where `NHModuli.tex` contains local sign, factor, or notation discrepancies (e.g. `-V(\phi)` vs `+V(\phi)` in , `1/2` and signs in , Lorentz boost sign, `<x>_t` shift/sign, `k_s` for `\varphi_{II}^-`, `g^-` off-diagonal sign, Dyson `\eta_b^\pm` angle, `V^-(x)` `\cosh^4`, / integrands, Appendix A asymptotic phase sign, `2\pi i` contour factor, dark-peakon `k < -\sqrt{3}` pole ordering, and  dark-regime `c_1, c_2` sign), both the literal printed expression and the verified mathematical repair are formalized, accompanied by standard-Lean-axiom counterexample theorems in `ErrataReduced.lean`, `ErrataOneSoliton.lean`, `ErrataTwoSoliton.lean`, and `Errata.lean` (detailed in [Formalization Notes](#formalization-notes)).

The paper's plotted numerical curves (Figures `VGred2.pdf`, `compare3.pdf`, `Gkappa.pdf`, `triplebounce.pdf`, `Dark2sol.pdf`, `Bright2sol.pdf`) and prose conclusions (Section 4) are addressed via exact analytical theorems governing the underlying functionals, global negativity bounds, scattering-to-binding crossover thresholds, initial-condition bounds on `\kappa \in [1.8, 3.5]`, dark/bright pole trajectories, triple-bounce phase transitions across `\kappa^4 - 9\kappa^2 + 9 = 0`, and asymptotic displacements/time-delays, together with the joint intended-domain benchmark witness `arxiv_2208_03199_joint_intended_domain_witness`.

## Module Map

### Supporting `PaperLib` Library Extension

- `PaperLib/Analysis/Contour/RectangularResidue.lean` — Reusable rectangular contour residue theorems on `Complex.Rectangle`, horizontal strip contour-shift limits, periodic-strip integral evaluation via `z f(z)`, and squared simple-pole residue identities (built on `Mathlib`, `TauCeti.Analysis.Contour`, and `PaperLib.Analysis.Contour.HigherOrderPole`).

### `Papers/arxiv_2208_03199/` Modules (exported by `Papers/arxiv_2208_03199.lean`)

| Module | Source Coverage | Key Content |
| :--- | :--- | :--- |
| `Defs.lean` | §2, §3 intro | 1+1D scalar field Lagrangian/energy/momentum densities, collective-coordinate reductions, Bullough–Dodd potential, `\mathcal{PT}` symmetry. |
| `CollectiveCoordinates.lean` | §2, §2.1 | General `n`D & 1D reduced Lagrangian/energy reductions, Lorentz boost invariance, static Bogomol'nyi first integral, Euler–Lagrange equations, energy conservation, quadrature, and expectation shifts. |
| `OneSolitonProfile.lean` | §3.1–§3.3 defs | Type-I & Type-II one-soliton profiles, peakon/double-peakon poles, 2D target metrics, Dyson scaling & quadratic momentum operators, Sturm–Liouville zero modes. |
| `OneSoliton.lean` | §3.1, §3.3 | Strip branch-cut regularity, Bullough–Dodd PDE & static ODEs, real peakon regimes (`k > 0` & `k < 0`), `\mathcal{PT}` invariance, Lorentz boost derivations, and Sturm–Liouville zero-mode eigenfunctions. |
| `OneSolitonModuli.lean` | §3.1 | Exact 1D Type-I metrics `g^\pm = -2\sqrt{3}` (`+2\sqrt{3}` under `u \mapsto i u`), `V_{\mathrm{red}}^\pm = -6\sqrt{3}`, 2D singular metric `\det g^\pm = 0`, finite energy `-6|k|`, and exact `<x>_t` for energy/momentum densities. |
| `ComplexOneSoliton.lean` | §3.2 | Sixth-root-of-unity vacuum identities, Type-II Bullough–Dodd PDE, static limits & ODEs, two-modulus ansatz, and `a.e.` `slitPlane` regularity. |
| `ComplexModuli.lean` | §3.2 | Exact 2D target metrics `g^\pm` with `\det g^\pm = 0`, single-channel kinetic reductions, Dyson conjugation (`\eta_a^\pm` and repaired `\eta_b^\pm`), and vanishing printed reduced potential. |
| `TwoSolitonProfile.lean` | §3.4–§3.7, App. A | Two-soliton superpositions `\phi_\pm^{(2)}`, `G`/`W` integrands & closed forms, 6-pole strip lattice, Hirota tau-functions `\tau_0, \tau_1`, degenerate `(P, Q, \beta, k)`, triple-bounce `u_\pm`, and `\Delta x, \Delta t`. |
| `TwoSolitonSuperposition.lean` | §3.4, App. A | Multiplicative superposition identities, `\mathcal{PT}` symmetry, `\beta \mapsto \beta + \pi` crossing, 6-pole denominator roots, and `moduliMetric1D` / `reducedPotential1D` integrand derivations. |
| `TwoSolitonContour.lean` | App. A | Imaginary periodicity, linear-weight shift, `x \to \pm\infty` exponential asymptotics, uniform strip decay, strip pole injectivity, and rectangular contour residue reduction. |
| `TwoSolitonIntegrals.lean` | App. A | Exact 6-residue evaluations of `z G(z)` and `z W(z)` matching `twoSolitonMetricClosed` and `twoSolitonPotentialClosed`. |
| `TwoSolitonModuli.lean` | §3.4 | General-`\beta` closed-form metric/potential theorems, parity, `k`-decomposition, `u \to 0, \pm\infty` limits, global negativity, scattering-binding crossover, and reduced dynamics. |
| `HirotaTwoSoliton.lean` | §3.5 | Exact Hirota two-soliton PDE proof, degenerate reduction matching, `Q(\kappa) > 3`, `|k(\kappa)| > \sqrt{3}`, bright/dark `\beta + i\pi` bridge, and bright peakon separation `2 u(t)/k`. |
| `TripleBounceScattering.lean` | §3.6, §3.7 | Dark 4-pole ordering, `u_\pm(t)` formulas, analytical triple-bounce vs smeared phase transition across `\kappa^4 - 9\kappa^2 + 9 = 0`, and asymptotic `\Delta x` and `\Delta t`. |
| `ErrataReduced.lean` | §2, §2.1, §3.1, §3.2 | Formal counterexamples for Discrepancies 1–4 (, , Lorentz boost sign, `<x>_t`). |
| `ErrataOneSoliton.lean` | §3.1–§3.3 | Formal counterexamples for Discrepancies 5–8 and 13 (, `g^-` sign, `\eta_b^\pm` angle, , and `k < -\sqrt{3}` dark-peakon pole ordering). |
| `ErrataTwoSoliton.lean` | §3.4, §3.5 | Formal pointwise and global counterexamples for Discrepancies 9 and 14 ( and  dark-regime `c_1, c_2` sign). |
| `Errata.lean` | §3.4, App. A | Formal counterexamples for Discrepancies 10–12 (, , , `2\pi i` contour factor) and joint intended-domain witness `arxiv_2208_03199_joint_intended_domain_witness`. |

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source (`NHModuli.tex`, `arXiv:2208.03199v1`, Francisco Correa, Andreas Fring, and Takanobu Taira, *"Moduli spaces for PT-regularized solitons"*, DOI `10.1007/JHEP10(2022)109`) and the verified mathematical derivations. All counterexample and repair theorems below live inside `namespace Papers.arxiv_2208_03199` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign before `V(\phi)` in the reduced potential  (`NHModuli.tex:81, 220`)

- **Compiled text (`NHModuli.tex:81, 220`)**: Defines `V_{\mathrm{red}} = \int_{-\infty}^\infty [\frac{1}{2}(\phi')^2 - V(\phi)]\,dx` (`printedReducedPotential`, `printedReducedPotential1D`) alongside `L_{\mathrm{red}} = T - V_{\mathrm{red}}` (, `NHModuli.tex:67`), and states in Section 3.2 (`NHModuli.tex:220`) that the reduced potential computed from  vanishes for the Type-II complex-modulus solutions.
- **Repaired mathematics**: Compatibility with `L_{\mathrm{red}} = \int_{-\infty}^\infty \mathcal{L}\,dx = T - V_{\mathrm{red}}` (`\mathcal{L} = \frac{1}{2}\dot{\varphi}^2 - \frac{1}{2}(\varphi')^2 - V(\varphi)`) requires `+V(\phi)` inside `V_{\mathrm{red}}(\mathbf{u}) = \int_{-\infty}^\infty [\frac{1}{2}(\phi')^2 + V(\phi)]\,dx` (`reducedPotential`, `reducedPotential1D`). For decaying static solutions of , the Bogomol'nyi equipartition identity `\frac{1}{2}(\phi')^2 = V(\phi)` (`half_deriv_sq_eq_potential_of_tendsto_zero`) forces the printed `-V(\phi)` integral to vanish (`printedReducedPotential1D_eq_zero_of_static_bogomolnyi`, `printedReducedPotential_phiComplexTwoModuliPlus_eq_zero`, `printedReducedPotential_phiComplexTwoModuliMinus_eq_zero`), whereas the true reduced potential evaluates to `-6\sqrt{3}` for Type I (`reducedPotential1D_phiOneStaticPlus`, `reducedPotential1D_phiOneStaticMinus`) and `6\sqrt{3}\omega^{\pm 2}` for Type II.
- **Lean verification**: `Papers.arxiv_2208_03199.integral_fieldLagrangianDensity_collectiveAnsatz`, `Papers.arxiv_2208_03199.integral_fieldLagrangianDensity_collectiveAnsatz1D`, `Papers.arxiv_2208_03199.erratum_Lred_typeI`, `Papers.arxiv_2208_03199.erratum_Lred_typeII`.

### 2. Signs and `1/2` factor in the 1D reduced Euler–Lagrange equation  (`NHModuli.tex:111`)

- **Compiled text (`NHModuli.tex:111`)**: Prints `\ddot{u} = \frac{1}{g(u)}\left(\frac{\partial g}{\partial u}\dot{u}^2 + \frac{\partial V}{\partial u}\right)` (`printedReducedAccel1D`).
- **Repaired mathematics**: For `L_{\mathrm{red}}(u, \dot{u}) = \frac{1}{2}g(u)\dot{u}^2 - V(u)` and `g(u) \neq 0`, the Euler–Lagrange equation (, `NHModuli.tex:91`) gives `\ddot{u} = -\frac{1}{g(u)}\left(\frac{1}{2}g'(u)\dot{u}^2 + V'(u)\right)` (`repairedReducedAccel1D`). The literal printed right-hand side differs from `\ddot{u}` by `-\bigl(\frac{3}{2}g'(u)\dot{u}^2 + 2 V'(u)\bigr)/g(u)`.
- **Lean verification**: `Papers.arxiv_2208_03199.eulerLagrange1D_reducedLagrangian1D_eq_zero_iff`, `Papers.arxiv_2208_03199.erratum_ELred_general_discrepancy`, `Papers.arxiv_2208_03199.erratum_ELred_constant_metric_counterexample`, `Papers.arxiv_2208_03199.erratum_ELred_variable_metric_counterexample`, `Papers.arxiv_2208_03199.erratum_ELred_pure_kinetic_counterexample`.

### 3. Sign of the Lorentz boost velocity in Section 3.1 (`NHModuli.tex:151`)

- **Compiled text (`NHModuli.tex:151`)**: States that `\varphi_I^\pm(x, t)` is recovered from the static solution `\phi_I^\pm(x, u)` via a Lorentz boost `(x - v t)/\sqrt{1 - v^2}` with `v = \pm\sqrt{k^2 - 3}/k`.
- **Repaired mathematics**: Since `\varphi_I^\pm(x, t)` depends on `\beta + \sqrt{k^2 - 3}\,t + k x`, matching `\phi_I^\pm((x - v t)/\sqrt{1 - v^2}, u)` uniquely requires `v = -\sqrt{k^2 - 3}/k` (using `+u` for `k > \sqrt{3}`, and `-u` for `k < -\sqrt{3}`). Using `v = +\sqrt{k^2 - 3}/k` when `k > \sqrt{3}` (or omitting `u \mapsto -u` when `k < -\sqrt{3}`) produces the time-reversed wave.
- **Lean verification**: `Papers.arxiv_2208_03199.lorentzBoost_phiOneStaticPlus`, `Papers.arxiv_2208_03199.lorentzBoost_phiOneStaticMinus`, `Papers.arxiv_2208_03199.lorentzBoost_phiOneStaticPlus_neg`, `Papers.arxiv_2208_03199.lorentzBoost_phiOneStaticMinus_neg`, `Papers.arxiv_2208_03199.erratum_lorentzBoost_pos_sign_mismatch`, `Papers.arxiv_2208_03199.erratum_lorentzBoost_neg_k_requires_neg_u`.

### 4. Sign of `\beta` and `\mathcal{PT}` imaginary shift in `\langle x \rangle_t` (`NHModuli.tex:174`)

- **Compiled text (`NHModuli.tex:174`)**: Prints `\langle x \rangle_t = -\frac{1}{k}(\sqrt{k^2 - 3}\,t - \beta)` (`printedOneSolitonExpectation`) for both energy and momentum densities of `\varphi_I^\pm`.
- **Repaired mathematics**: For `\beta = \beta_r + i b_0` with `b_0 \in (0, \pi)` and `|k| > \sqrt{3}`, the exact first-moment integrals yield `\langle x \rangle_t = -\frac{1}{k}(\beta + \sqrt{k^2 - 3}\,t - \frac{2\pi i}{3})` for `\varphi_I^+` and `-\frac{1}{k}(\beta + \sqrt{k^2 - 3}\,t - \frac{\pi i}{3})` for `\varphi_I^-`, both with `+\beta` rather than `-\beta` inside the parentheses and with branch-dependent `\mathcal{PT}` imaginary shifts.
- **Lean verification**: `Papers.arxiv_2208_03199.positionExpectation_energy_phiOnePlus`, `Papers.arxiv_2208_03199.positionExpectation_energy_phiOneMinus`, `Papers.arxiv_2208_03199.positionExpectation_momentum_phiOnePlus`, `Papers.arxiv_2208_03199.positionExpectation_momentum_phiOneMinus`, `Papers.arxiv_2208_03199.erratum_oneSolitonExpectation_general`, `Papers.arxiv_2208_03199.erratum_oneSolitonExpectation_counterexample`.

### 5. Static wave-number branch for `\varphi_{II}^-` in  (`NHModuli.tex:191`)

- **Compiled text (`NHModuli.tex:191`)**: Prints `k \to k_s = \pm\sqrt{3}\omega^2` for the static limit of `\varphi_{II}^\pm`.
- **Repaired mathematics**: While `k_s = +\sqrt{3}\omega^2` annihilates `k_s^2 + 3\omega` for `\varphi_{II}^+`, the negative branch `\varphi_{II}^-` satisfies `\nu^2 = k^2 + 3\omega^{-1}` and requires `k_s = +\sqrt{3}\omega^{-2}` (so `k_s^2 + 3\omega^{-1} = 0` and `\nu = 0`). The literal value `-\sqrt{3}\omega^2` yields `k_s^2 + 3\omega^{-1} = -3\sqrt{3}i \neq 0`.
- **Lean verification**: `Papers.arxiv_2208_03199.phiComplexOneMinus_eq_staticMinus`, `Papers.arxiv_2208_03199.tendsto_phiComplexOneMinus_staticMinus`, `Papers.arxiv_2208_03199.erratum_typeII_static_neg_branch`.

### 6. Off-diagonal sign in the Type-II 2D target metric `g^-` (`NHModuli.tex:207`)

- **Compiled text (`NHModuli.tex:207`)**: Prints off-diagonal entries `-\omega^{-5/2}` inside `g^- = 2\sqrt{3}\begin{pmatrix} \omega^{-4} & -\omega^{-5/2} \\ -\omega^{-5/2} & \omega^{-1} \end{pmatrix}` (`printedComplexModuliMetricMinus`).
- **Repaired mathematics**: Computing `\int \partial_{u^i}\phi_2^- \partial_{u^j}\phi_2^-\,dx` from  (`NHModuli.tex:199`) gives off-diagonal entries `+2\sqrt{3}\omega^{-5/2}` (`complexModuliMetricMinus`), because `(i\omega^{-1/2})\cdot(\omega^{-1/2}) = i\omega^{-1}` cancels the sign relative to `g^+`. Both matrices remain singular (`\det = 0`).
- **Lean verification**: `Papers.arxiv_2208_03199.moduliMetric_phiComplexTwoModuliMinus`, `Papers.arxiv_2208_03199.det_complexModuliMetricMinus`, `Papers.arxiv_2208_03199.erratum_complexModuliMetricMinus_sign`.

### 7. Dyson map `\eta_b^\pm` scaling angle and imaginary unit (`NHModuli.tex:215–218`)

- **Compiled text (`NHModuli.tex:215–218`)**: Prints `\eta_a^\pm = \exp(\pm 4/3 \pi \dot{a} a)` and `\eta_b^\pm = \exp(\mp 2/3 \pi \dot{b} b)` (with `\hat{p} = -i\partial_b` requiring an explicit `i` factor for a complex scaling `\theta`, and angle `\theta = \mp 2\pi/3` for `\eta_b^\pm`).
- **Repaired mathematics**: Since `\omega^{\pm 1} = e^{\pm i\pi/3}` and `dysonScale \theta` multiplies `\partial_z^2` by `e^{2i\theta}`, mapping `\sqrt{3}\omega^{\pm 1}\hat{p}^2` to `+\sqrt{3}\hat{p}^2` requires `\theta = \mp\pi/6` (`2\theta = \mp\pi/3`), whereas `\theta = \mp 2\pi/3` gives `-\sqrt{3}\hat{p}^2`.
- **Lean verification**: `Papers.arxiv_2208_03199.dysonScale_channel_a_plus`, `Papers.arxiv_2208_03199.dysonScale_channel_a_minus`, `Papers.arxiv_2208_03199.dysonScale_channel_b_repaired_plus`, `Papers.arxiv_2208_03199.dysonScale_channel_b_repaired_minus`, `Papers.arxiv_2208_03199.erratum_dysonScale_channel_b_angle`.

### 8. Hyperbolic numerator in the dark zero-mode potential  (`NHModuli.tex:234`)

- **Compiled text (`NHModuli.tex:234`)**: Prints `8\sinh^4[\frac{1}{2}(\beta + \sqrt{3}x)]` in the third term of `V^-(x)` (`printedZeroModePotentialMinus`).
- **Repaired mathematics**: Evaluating `e^{\phi_1^-(x)} + 2 e^{-2\phi_1^-(x)}` yields `8\cosh^4[\frac{1}{2}(\beta + \sqrt{3}x)]` (`zeroModePotentialMinus`), for which `\Phi_0^-(x)` is an exact zero-eigenvalue eigenmode of `-\Phi'' + V^-\Phi = 0`.
- **Lean verification**: `Papers.arxiv_2208_03199.sturmLiouvillePotential_phiOneStaticMinus`, `Papers.arxiv_2208_03199.isSturmLiouvilleEigenmode_zeroModeMinus`, `Papers.arxiv_2208_03199.erratum_zeroModePotentialMinus_cosh_sinh`.

### 9. Integrand in the two-soliton metric  (`NHModuli.tex:255`)

- **Compiled text (`NHModuli.tex:255`)**: Prints `g(u, k) = \int_{-\infty}^\infty \frac{\partial^2 \phi^{(2)}(x, u)}{\partial u^2}\,dx = \int_{-\infty}^\infty G(x)\,dx`.
- **Repaired mathematics**: Per  (`NHModuli.tex:85`), the metric integrand `G(x)` equals `(\partial_u \phi_+^{(2)}(x, u))^2` rather than `\partial_u^2 \phi_+^{(2)}(x, u)`. The integral of `\partial_u^2 \phi_+^{(2)}(x, u)` over `x \in \mathbb{R}` vanishes identically (`0`) for all `0 < k`, `\beta \in (0, \pi)`, `u \neq 0`, `|u| \neq \mathrm{arcosh}\,2`, whereas `moduliMetric1D (phiTwoSuperposPlus k \beta) u = g(u, k) < 0`.
- **Lean verification**: `Papers.arxiv_2208_03199.deriv_u_phiTwoSuperposPlus_sq`, `Papers.arxiv_2208_03199.moduliMetric1D_phiTwoSuperposPlus_eq_closed`, `Papers.arxiv_2208_03199.erratum_g2_second_deriv_pointwise`, `Papers.arxiv_2208_03199.erratum_g2_second_deriv_integral`.

### 10. Missing square in the reduced potential  (`NHModuli.tex:263`)

- **Compiled text (`NHModuli.tex:263`)**: Prints `\frac{1}{2}(\frac{\partial \phi^{(2)}}{\partial x})` without the exponent `2` in `V_{\mathrm{red}}(u) = \int_{-\infty}^\infty W(x)\,dx`.
- **Repaired mathematics**: Both `W(x)` (`NHModuli.tex:264`) and  use `\frac{1}{2}(\partial_x \phi_+^{(2)})^2`. Omitting the square produces a complex-valued integrand (`\mathrm{im} > 0` at `k = 1, \beta = \pi/2, x = 0, u = 1`) whose real-line integral has real part `twoSolitonPotentialSubleading 1` rather than `twoSolitonPotentialClosed 1 1`.
- **Lean verification**: `Papers.arxiv_2208_03199.potentialDensity_phiTwoSuperposPlus`, `Papers.arxiv_2208_03199.reducedPotential1D_phiTwoSuperposPlus_eq_closed`, `Papers.arxiv_2208_03199.erratum_VVred_missing_square_pointwise`, `Papers.arxiv_2208_03199.erratum_VVred_missing_square_integral`.

### 11. Asymptotic phase sign in Appendix A  and  (`NHModuli.tex:458, 506`)

- **Compiled text (`NHModuli.tex:458, 506`)**: Prints `\lim_{x \to \pm\infty} G(x) \sim 144\sinh^2(u) e^{-2|kx| \pm i 2\beta}` and `\lim_{x \to \pm\infty} W(x) \sim 72(k^2 + 3)\cosh^2(u) e^{-2|kx| \pm i 2\beta}`.
- **Repaired mathematics**: Because `\cosh(k x + i\beta) \sim \frac{1}{2}e^{\pm(kx + i\beta)}` as `x \to \pm\infty` (`k > 0`), the asymptotic phase in the denominator ratio carries the opposite sign `e^{-2|kx| \mp 2 i\beta}`: `e^{2kx} G(x) \to 144\sinh^2(u) e^{-2i\beta}` (`x \to +\infty`) and `e^{-2kx} G(x) \to 144\sinh^2(u) e^{+2i\beta}` (`x \to -\infty`), and likewise `72(k^2 + 3)\cosh^2(u) e^{\mp 2i\beta}` for `W`.
- **Lean verification**: `Papers.arxiv_2208_03199.tendsto_exp_mul_twoSolitonMetricIntegrand_atTop`, `Papers.arxiv_2208_03199.tendsto_exp_mul_twoSolitonMetricIntegrand_atBot`, `Papers.arxiv_2208_03199.tendsto_exp_mul_twoSolitonPotentialIntegrand_atTop`, `Papers.arxiv_2208_03199.tendsto_exp_mul_twoSolitonPotentialIntegrand_atBot`, `Papers.arxiv_2208_03199.erratum_appendixA_asymptotic_phase_G`, `Papers.arxiv_2208_03199.erratum_appendixA_asymptotic_phase_W`.

### 12. Missing `2\pi i` contour factor in Appendix A (`NHModuli.tex:487`)

- **Compiled text (`NHModuli.tex:487`)**: Prints `2\pi i \sum_{\mathrm{Res}\,\Gamma_R} \tilde{G}(z) = -\frac{1}{k}\int_{-\infty}^\infty G(x)\,dx`.
- **Repaired mathematics**: By  (`NHModuli.tex:466`), `\lim_{R \to \infty} \oint_{\Gamma_R} \tilde{G}(z)\,dz = -\frac{2\pi i}{k}\int_{-\infty}^\infty G(x)\,dx`, so `2\pi i \sum_{\mathrm{Res}} \tilde{G} = -\frac{2\pi i}{k}\int_{-\infty}^\infty G(x)\,dx` and `\int_{-\infty}^\infty G(x)\,dx = -k \sum_{\mathrm{Res}} \tilde{G}` (and identically for `W`).
- **Lean verification**: `Papers.arxiv_2208_03199.integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_residue`, `Papers.arxiv_2208_03199.integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_residue`, `Papers.arxiv_2208_03199.erratum_appendixA_contour_two_pi_I`.

### 13. Outer-interval pole ordering for `\varphi_I^-` when `k < -\sqrt{3}` (`NHModuli.tex:144`)

- **Compiled text (`NHModuli.tex:144`)**: States that `\varphi_I^-` is real for `\beta \in \mathbb{R}`, `|k| > \sqrt{3}`, and `x < x_+`, `x > x_-` where `x_\pm = -[\beta \pm \mathrm{arccosh}(2) + \sqrt{k^2 - 3}\,t]/k`.
- **Repaired mathematics**: While `x_+ < x_-` holds for `k > \sqrt{3}`, negative wave numbers `k < -\sqrt{3}` reverse the division inequality so that `x_- < x_+`. Consequently, for `k < -\sqrt{3}` the literal condition `x < x_+ \lor x > x_-` includes the complex middle interval `(x_-, x_+)` (e.g. at `\beta = 0, k = -2, t = 0, x = 0`, where `\varphi_I^-(0, 0) = \ln(-1/2)` has imaginary part `\pi \neq 0`), and the true real-valued regime is `x < x_- \lor x_+ < x` (`phiOneMinus_ofReal_im_eq_zero_of_neg`, unified for all `k \neq 0` in `phiOneMinus_ofReal_im_eq_zero_of_ne_zero`).
- **Lean verification**: `Papers.arxiv_2208_03199.phiOneMinus_ofReal_im_eq_zero`, `Papers.arxiv_2208_03199.phiOneMinus_ofReal_im_eq_zero_of_neg`, `Papers.arxiv_2208_03199.phiOneMinus_ofReal_im_eq_zero_of_ne_zero`, `Papers.arxiv_2208_03199.erratum_darkDoublePeakon_outer_regime_neg_k`.

### 14. Sign of `c_1, c_2` in the degenerate dark-regime Hirota reduction  (`NHModuli.tex:331`)

- **Compiled text (`NHModuli.tex:331`)**: Specializes the exact Hirota two-soliton solution  via `\alpha_1 \to \sqrt{3}/\kappa`, `\alpha_2 \to \kappa/\sqrt{3}`, `c_1 \to -\lambda`, `c_2 \to -\lambda` across `\kappa \in \mathbb{R}` (including Fig. 4(b) at `\kappa = 0.5, \lambda = 1`) to obtain `\tilde{\varphi}^{(2)}(\kappa, x, t)`.
- **Repaired mathematics**: Matching `\tau_0 / \tau_1` with `phiTwoDegenerateRatio` requires `c = -P(\kappa) e^{-\beta(\kappa, \lambda)} = -\mathrm{sgn}(P(\kappa)/\lambda)\,\lambda`. Hence `c_1 = c_2 = -\lambda` holds when `P(\kappa)/\lambda > 0` (`|\kappa| > \sqrt{3}, \lambda > 0`), whereas `P(\kappa)/\lambda < 0` (the dark regime `0 < |\kappa| < \sqrt{3}` for `\lambda > 0`) requires `c_1 = c_2 = +\lambda`. At Fig. 4(b)'s parameters `(\kappa, \lambda, x, t) = (1/2, 1, 0, 0)`, `c_1 = c_2 = -1` gives `\tau_0 / \tau_1 = 26677/144 > 1` whereas `phiTwoDegenerateRatio (1/2) 1 0 0 = 523972693/2289239716 < 1`, while `(c_1, c_2) = (1, 1)` matches Eq. (3.27) identically.
- **Lean verification**: `Papers.arxiv_2208_03199.tauZero_div_tauOne_eq_phiTwoDegenerateRatio_bright`, `Papers.arxiv_2208_03199.phiTwoExact_eq_phiTwoDegenerate_bright`, `Papers.arxiv_2208_03199.tauZero_div_tauOne_eq_phiTwoDegenerateRatio_dark`, `Papers.arxiv_2208_03199.phiTwoExact_eq_phiTwoDegenerate_dark`, `Papers.arxiv_2208_03199.erratum_twosolsp_dark_sign`.

### Minor Typographical Notes

- `NHModuli.tex:131`: Refers to the field equation `(\ref{BDequ})` as coming from `(\ref{classEL})` (finite-dimensional Euler–Lagrange equations) rather than the scalar-field variation.
- `NHModuli.tex:215`: Omits the imaginary unit `i` inside the exponents of `\eta_a^\pm` and `\eta_b^\pm`.
- `NHModuli.tex:478`: Prints `with R \in [\mp\pi/k, \pm\pi/k]` where the vertical-edge parameter is `t \in [-\pi/k, \pi/k]` (`R > 0` is the horizontal half-width).
- `NHModuli.tex:486`: Writes all four boundary integrals in `\oint_{\Gamma_R}` with `+` signs; the top horizontal edge is oriented from `+R` to `-R` (`Contour.pdf`).
- `NHModuli.tex:508`: Refers to the closed-form potential expression `"reported in (\ref{VVred})"` instead of `(\ref{potcomp})`.
