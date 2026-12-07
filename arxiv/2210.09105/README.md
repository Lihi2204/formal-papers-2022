# Formalization of arXiv:2210.09105v2 — *New Role of Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: R. Das and Z. E. Musielak, *New Role of Null Lagrangians in Derivation of Equations of
  Motion for Dynamical Systems* ([arXiv:2210.09105](https://arxiv.org/abs/2210.09105),
  `arXiv:2210.09105v2`)
- **Source**: `HO_rd_zm_v12.tex`
- **Root umbrella**: `Papers/arxiv_2210_09105.lean` (`Papers.arxiv_2210_09105`)
- **PaperLib module**:
  - `PaperLib.Analysis.Variational.NullLagrangian`
- **Reused foundations**:
  - `PaperLib.Analysis.Calculus.PlanarPartial`,
    `TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Source & Attribution

- **Title**: *New Role of Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems*
- **Author(s)**: Rupam Das, Z. E. Musielak
- **Copyright**: Copyright © 2022 Rupam Das, Z. E. Musielak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09105 (`arXiv:2210.09105v2`); DOI: https://doi.org/10.1088/1402-4896/acbdcf; arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Null-Lagrangian & 1D Euler–Lagrange Infrastructure (`PaperLib.Analysis.Variational.NullLagrangian`)**:
   - Defines pointwise 1D Euler–Lagrange calculus (`TauCeti.eulerLagrange1D`,
     `TauCeti.lagrangianVelDeriv`, `TauCeti.lagrangianPosDeriv`, `TauCeti.lagrangianMomentum`) on
     `ℝ × ℝ × ℝ → ℝ`, local trivialization covariance
     `TauCeti.localTrivCoordLagrangian` / `TauCeti.localTrivCoordLagrangian_overlap` on
     `TangentBundle 𝓘(ℝ, ℝ) Q`, and an unconditional bridge to `TauCeti.IsActionStationary`
     (`TauCeti.isActionStationary_iff_eulerLagrange1D`).
   - Proves total time derivative chain/Hessian rules (`TauCeti.totalTimeDeriv`), nullity of
     every `C²` total time derivative (`TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero`), action
     stationarity (`TauCeti.isActionStationary_totalTimeDeriv`), general E–L composition and
     product-composition rules (`TauCeti.eulerLagrange1D_comp`, `TauCeti.eulerLagrange1D_mul`,
     `TauCeti.eulerLagrange1D_mul_comp`), rectangular Poincaré exactness for affine-velocity null
     Lagrangians (`TauCeti.exists_contDiffOn_potential_of_eulerLagrange1D_affineVel_eq_zero`),
     and the `Real.arsinh` oscillator E–L engine with an explicit global fifth-order Taylor
     remainder (`TauCeti.abs_arsinh_mul_sqrt_sub_poly5_le`,
     `TauCeti.arsinh_mul_sqrt_taylor5_isBigO`).
2. **Previous Method & Gauge System Reduction (`PreviousMethod.lean`, Sections 1–2)**:
   - Formalizes composite E–L equivalence
     (`Papers.arxiv_2210_09105.eulerLagrange1D_comp_eq_zero_iff_deriv`), manifold coordinate
     invariance (`Papers.arxiv_2210_09105.localTrivCoordLagrangian_comp_overlap`), total time
     derivative expansion (`Papers.arxiv_2210_09105.deriv_totalTimeDeriv_eq_phinulleom`), and
     the full second-order ODE gauge PDE system (`Papers.arxiv_2210_09105.IsGaugeSystemSol`).
   - Proves necessity and rectangular sufficiency of the compatibility system (identifying and
     repairing the missing Schwarz cross-compatibility `∂_t α = (1 / 2) ∂_x β` and `β' = 0`),
     time-only and constant-coefficient reductions, the Riccati solution repair
     `Papers.arxiv_2210_09105.repaired_solBeta_satisfies` /
     `Papers.arxiv_2210_09105.eq_repaired_solBeta_of_ode`, and the three unrestricted laws
     (inertia, second law of dynamics, quadratic damping) with joint non-vacuity witness
     `Papers.arxiv_2210_09105.previousMethod_joint_witness`.
3. **Generalized Non-Standard Construction (`NonStandardConstruction.lean`, Sections 3–4.1)**:
   - Formalizes Proposition 1 (`Papers.arxiv_2210_09105.nonStandardLagrangian`), raw and
     constraint-factored E–L reductions
     (`Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_of_constraints_eq_zero_iff`),
     the `F`/`G` integral relation, Corollary 1
     (`Papers.arxiv_2210_09105.corollary1Lagrangian`), general gauge-function reduction
     (`Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D`), oscillator ansatz reduction
     (`Papers.arxiv_2210_09105.oscillator_ansatz_reduction`), multiplicative repair of
     Eq. (34) (`Papers.arxiv_2210_09105.repaired_G_mul_const_plus`,
     `Papers.arxiv_2210_09105.repaired_G_mul_const_minus`,
     `Papers.arxiv_2210_09105.eq_mul_sqrt_one_add_sq_of_G_ode`), and
     `Papers.arxiv_2210_09105.nonStandardConstruction_joint_witness`.
4. **Harmonic, Sine/Pendulum, and Bateman Oscillators (`Oscillators.lean`, Sections 4.2–4.3)**:
   - Formalizes the non-standard harmonic (`Papers.arxiv_2210_09105.shoNSLagrangian`) and sine
     (`Papers.arxiv_2210_09105.sineNSLagrangian`) oscillator Lagrangians with exact E–L
     equivalences, Proposition 1 compatibility, and counterexamples/repairs for `c₀ = 0` and
     `0 < a`.
   - Formalizes the exponentially damped Bateman Lagrangian
     `Papers.arxiv_2210_09105.dampedNSLagrangian`, time-transfer identity
     `Papers.arxiv_2210_09105.dampedNullLagrangian_timeShift_general_eq`, exact E–L expansion
     Eq. (39), and concrete fifth-order / zeroth-order Taylor residual
     bounds (`Papers.arxiv_2210_09105.linearBateman_zeroth_order_residual_le`,
     `Papers.arxiv_2210_09105.nonlinearBateman_zeroth_order_residual_le`).
5. **Duffing & Sine-Duffing Oscillators (`DuffingOscillators.lean`, Section 4.4)**:
   - Formalizes classical Duffing (`Papers.arxiv_2210_09105.duffingGauge`,
     `Papers.arxiv_2210_09105.duffingNullLagrangian`,
     `Papers.arxiv_2210_09105.dampedDuffing_zeroth_order_residual_le`,
     `Papers.arxiv_2210_09105.dampedDuffing_undamped_eq_zero_iff`) and repairs the sine-Duffing
     radicand from `-4γ₀ cos(ax) + γ₀ β x⁴ + a c₁` to `-4γ₀ cos(ax) + a β x⁴ + a c₁`, including
     `Papers.arxiv_2210_09105.dampedSineDuffing_undamped_eq_zero_iff`.
6. **Potential-Type & Reciprocal NSLs, Havas Case (`PotentialLagrangians.lean`, Sections 4.5 & 5)**:
   - Formalizes Corollary 1 potential construction
     (`Papers.arxiv_2210_09105.potentialNSLagrangian`), the repaired harmonic potential
     Lagrangian (`Papers.arxiv_2210_09105.shoPotentialNSLagrangian` retaining `+ m U(x)`),
     reciprocal affine-velocity Lagrangians
     (`Papers.arxiv_2210_09105.reciprocalNSLagrangian1`,
     `Papers.arxiv_2210_09105.reciprocalNSLagrangian2`) with counterexample to
     Eq. (49) and repaired Poincaré characterization, identification and distinctness of
     Havas's SHO Lagrangian (`Papers.arxiv_2210_09105.havasNSLagrangian`), and the cross-system
     witness `Papers.arxiv_2210_09105.oscillators_joint_witness`.

## Source-to-Lean Correspondence

| Paper Section / Equations (`HO_rd_zm_v12.tex`, `arXiv:2210.09105v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Auxiliary general calculus (§1–§5) | `PaperLib/.../NullLagrangian.lean` | `TauCeti.eulerLagrange1D`, `TauCeti.localTrivCoordLagrangian`, `TauCeti.isActionStationary_iff_eulerLagrange1D`, `TauCeti.totalTimeDeriv`, `TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero`, `TauCeti.eulerLagrange1D_comp`, `TauCeti.eulerLagrange1D_mul_comp`, `TauCeti.exists_contDiffOn_potential_of_eulerLagrange1D_affineVel_eq_zero`, `TauCeti.abs_arsinh_mul_sqrt_sub_poly5_le` |
| §1–§2 (Eqs. (1)–(20), lines 84–407) | `PreviousMethod.lean` | `eulerLagrange1D_comp_eq_zero_iff_deriv`, `deriv_totalTimeDeriv_eq_phinulleom`, `IsGaugeSystemSol`, `coeffRelation_and_crossCompat_of_isGaugeSystemSol`, `exists_gaugeSystemSol_of_coeffRelation_and_crossCompat`, `exists_gaugeSystemSol_of_autonomous`, `repaired_solBeta_satisfies`, `inertiaNullLagrangian`, `secondLawNullLagrangian`, `quadDampingNullLagrangian`, `previousMethod_joint_witness` |
| §3–§4.1 Prop. 1, Cor. 1 (Eqs. (21)–(34), lines 409–565) | `NonStandardConstruction.lean` | `nonStandardLagrangian`, `corollary1Lagrangian`, `eulerLagrange1D_nonStandardLagrangian_of_constraints_eq_zero_iff`, `eulerLagrange1D_corollary1Lagrangian`, `gaugeReduction_eulerLagrange1D`, `repaired_G_mul_const_plus`, `repaired_G_mul_const_minus`, `eq_mul_sqrt_one_add_sq_of_G_ode`, `nonStandardConstruction_joint_witness` |
| §4.2–§4.3 (Eqs. (35)–(41), lines 564–630) | `Oscillators.lean` | `shoNSLagrangian`, `eulerLagrange1D_shoNSLagrangian_eq_zero_iff`, `sineNSLagrangian`, `eulerLagrange1D_sineNSLagrangian_eq_zero_iff`, `dampedNSLagrangian`, `dampedNullLagrangian_timeShift_general_eq`, `eulerLagrange1D_dampedNSLagrangian_simplified`, `damped_eom_taylor5_remainder_le`, `linearBateman_zeroth_order_residual_le`, `nonlinearBateman_zeroth_order_residual_le` |
| §4.4 Duffing & sine-Duffing (lines 633–641) | `DuffingOscillators.lean` | `duffingNullLagrangian`, `duffingGauge_solves_ode`, `dampedDuffing_zeroth_order_residual_le`, `dampedDuffing_undamped_eq_zero_iff`, `sineDuffingNullLagrangian`, `sineDuffingGauge_solves_ode`, `dampedSineDuffing_zeroth_order_residual_le`, `dampedSineDuffing_undamped_eq_zero_iff` |
| §4.5 & §5 (Eqs. (42)–(49), lines 643–761) | `PotentialLagrangians.lean` | `potentialNSLagrangian`, `shoPotential`, `shoPotentialNSLagrangian`, `repaired_shoPotentialNSLagrangian_eq_zero_iff`, `reciprocalNSLagrangian1`, `reciprocalNSLagrangian2`, `repaired_affineVel_null_iff`, `repaired_affineVel_potential`, `havasNSLagrangian`, `oscillators_joint_witness` |

## Formalization Notes

Nine mathematical discrepancies in `HO_rd_zm_v12.tex`
(`arXiv:2210.09105v2`) are paired below with compiling Lean counterexamples under standard Lean
axioms and sharp repaired theorems alongside all valid general cases, followed by five minor
source typography notes:

1. **Note 1a — Missing Schwarz cross-compatibility in the general gauge existence claim (`HO_rd_zm_v12.tex:249-258`, Eq. (7), `arXiv:2210.09105v2`)**:
   - Eliminating $\Phi(x, t)$ from $\Phi_{xx} = \alpha \Phi_x$ (Eq. (4)),
     $\Phi_{xt} = \frac{1}{2}\beta \Phi_x$ (Eq. (5)), and $\Phi_{tt} = \gamma x \Phi_x$
     (Eq. (6)) yields Eq. (7) from $\Phi_{xtt} = \Phi_{txt}$, together with
     the Schwarz cross-compatibility equation $\dot{\alpha}(x, t) = \frac{1}{2}\beta'(x, t)$ from
     $\Phi_{xxt} = \Phi_{xtx}$. On any nonempty open planar domain $\Omega$, the smooth choice
     $\alpha(x, t) = t$, $\beta(x, t) = 0$, $\gamma(x, t) = 0$ satisfies Eq. (7)
     identically ($0 = 0$) yet admits no $C^3$ solution $\Phi$ with $\Phi_x \ne 0$.
   - *Counterexample* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.erratum_relationGen_insufficient_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.coeffRelation_and_crossCompat_of_isGaugeSystemSol` (necessity of
     both relations) and
     `Papers.arxiv_2210_09105.exists_gaugeSystemSol_of_coeffRelation_and_crossCompat` (joint
     rectangular sufficiency on `I ×ˢ J` yielding a `C^(n+2)` gauge `Φ` with `0 < partialFst Φ`).

2. **Note 1b — Missing `β'(x) = 0` in the autonomous compatibility reduction (`HO_rd_zm_v12.tex:262-271`, Eq. (8), `arXiv:2210.09105v2`)**:
   - When $\alpha, \beta, \gamma$ depend only on $x$, cross-compatibility forces
     $\frac{1}{2}\beta'(x) = 0$. The smooth coefficients $\alpha(x) = 0$, $\beta(x) = 2x$,
     $\gamma(x) = \frac{1}{3} x^2$ satisfy Eq. (8) globally on $\mathbb{R}$, yet
     admit no $C^3$ gauge solution on any nonempty open rectangle $I \times J$.
   - *Counterexample* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.erratum_autonomous_relation1_insufficient_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.autonomous_coeffRelation_and_deriv_beta_of_isGaugeSystemSol` and
     `Papers.arxiv_2210_09105.exists_gaugeSystemSol_of_autonomous`.

3. **Note 2 — Wrong exponent `(c₁ + t)²` instead of `c₁ + t` in the Riccati solution (`HO_rd_zm_v12.tex:296-306`, Eqs. (10)–(11), `arXiv:2210.09105v2`)**:
   - For $\dot{\beta}(t) + \frac{1}{2}\beta^2(t) = 0$ (Eq. (10)), Eq. (11)
     writes $\beta(t) = \frac{2}{(c_1 + t)^2}$, whose ODE residual equals
     $\frac{2(1 - 2(c_1 + t))}{(c_1 + t)^4}$ (evaluating to $-2 \ne 0$ at $c_1 = 0, t = 1$). The
     nonvanishing general solution is $\beta(t) = \frac{2}{c_1 + t}$ with gauge
     $\Phi(x, t) = (c_1 + t) x$.
   - *Counterexamples* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.erratum_solBeta_sq_fails` and
     `Papers.arxiv_2210_09105.erratum_solBeta_sq_numeric_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/PreviousMethod.lean`):
     `Papers.arxiv_2210_09105.repaired_solBeta_satisfies`,
     `Papers.arxiv_2210_09105.eq_repaired_solBeta_of_ode`, and
     `Papers.arxiv_2210_09105.solBeta_gauge_satisfies`.

4. **Note 3a — Additive vs. multiplicative integration constant and domain in Eq. (34) (`HO_rd_zm_v12.tex:557-561`, Eq. (34), `arXiv:2210.09105v2`)**:
   - For the homogeneous linear ODE $\frac{dG}{du} = \frac{u}{u^2 \pm 1} G$, line 561 prints
     $G(u) = \sqrt{1 + u^2} + c_0$ and $G(u) = \sqrt{u^2 - 1} + c_0$ with an additive constant
     $c_0$, and restricts the $-1$ branch to $u > 1$. Any additive $c_0 \ne 0$ leaves nonzero
     residual for $u \ne 0$ (resp. $1 < |u|$); the general solutions are multiplicative
     ($c_0 \sqrt{1 + u^2}$ on $\mathbb{R}$ and $c_0 \sqrt{u^2 - 1}$ on all of $1 < |u|$, including
     negative arguments such as $u = -2$).
   - *Counterexamples* (`Papers/arxiv_2210_09105/NonStandardConstruction.lean`):
     `Papers.arxiv_2210_09105.erratum_G_additive_const_plus_fails`,
     `Papers.arxiv_2210_09105.erratum_G_additive_const_plus_witness`,
     `Papers.arxiv_2210_09105.erratum_G_additive_const_minus_fails`, and
     `Papers.arxiv_2210_09105.erratum_G_additive_const_minus_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/NonStandardConstruction.lean`):
     `Papers.arxiv_2210_09105.repaired_G_mul_const_plus`,
     `Papers.arxiv_2210_09105.repaired_G_mul_const_minus`, and
     `Papers.arxiv_2210_09105.eq_mul_sqrt_one_add_sq_of_G_ode`.

5. **Note 3b — Additive constant `c₀` in `G` breaks E–L vanishing for the harmonic oscillator (`HO_rd_zm_v12.tex:569-573`, Eq. (35), `arXiv:2210.09105v2`)**:
   - Using $G(L_{null}) = -\sqrt{1 + L_{null}^2} + c_0$ in Proposition 1 adds
     $c_0 \sqrt{\gamma_0 x^2 + c_1}$ to Eq. (35) (`shoNSLagrangianWithConst`), shifting
     $\hat{EL}$ by $-\frac{c_0 \gamma_0 x}{\sqrt{\gamma_0 x^2 + c_1}} \ne 0$ whenever
     $c_0, \gamma_0, x \ne 0$; consistency with Eq. (35) requires $c_0 = 0$.
   - *Counterexamples* (`Papers/arxiv_2210_09105/Oscillators.lean`):
     `Papers.arxiv_2210_09105.erratum_sho_G_additive_const_breaks_el` and
     `Papers.arxiv_2210_09105.erratum_sho_G_additive_const_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/Oscillators.lean`):
     `Papers.arxiv_2210_09105.eulerLagrange1D_shoNSLagrangian` and
     `Papers.arxiv_2210_09105.eulerLagrange1D_shoNSLagrangian_eq_zero_iff`.

6. **Note 3c — Real domain `a > 0` required in Eq. (36) (`HO_rd_zm_v12.tex:575-582`, Eq. (36), `arXiv:2210.09105v2`)**:
   - Line 575 states $f(x) = \sin(ax)$ with $a \in \mathbb{R}$ in formulas containing $\sqrt{a}$.
     Over $\mathbb{R}$, for any $a \le 0$ (`Real.sqrt a = 0`), $L_{null}^f \equiv 0$ and Eq. (36)
     loses velocity dependence, so $\hat{EL}[L_{ns}^f] = 0$ holds along non-solutions such as
     $x(s) = s^2$ at $t = 0$ when $0 < a c_2 - \gamma_0$; over $\mathbb{R}$ this construction
     requires $0 < a$ (and $0 < a c_2 - \gamma_0 \cos(ax)$).
   - *Counterexamples* (`Papers/arxiv_2210_09105/Oscillators.lean`):
     `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_zero_trivial`,
     `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_nonpos_fails`, and
     `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_neg_witness`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/Oscillators.lean`):
     `Papers.arxiv_2210_09105.eulerLagrange1D_sineNSLagrangian` and
     `Papers.arxiv_2210_09105.eulerLagrange1D_sineNSLagrangian_eq_zero_iff`.

7. **Note 4 — Spurious `γ₀` factor on `β x⁴` in the sine-Duffing null Lagrangian (`HO_rd_zm_v12.tex:638-640`, `arXiv:2210.09105v2`)**:
   - Integrating $-\Phi''/(\Phi')^3 = \gamma_0 \sin(ax) + \beta x^3$ yields radicand
     $-4\gamma_0 \cos(ax) + a\beta x^4 + a c_1$, whereas line 639 prints
     $-4\gamma_0 \cos(ax) + \gamma_0 \beta x^4 + a c_1$, satisfying
     $-\Phi''/(\Phi')^3 = \gamma_0 \sin(ax) + \frac{\gamma_0 \beta}{a} x^3$ instead.
   - *Counterexamples* (`Papers/arxiv_2210_09105/DuffingOscillators.lean`):
     `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_ode`,
     `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_fails`, and
     `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_witness`.
   - *Sharp repaired definitions and theorems* (`Papers/arxiv_2210_09105/DuffingOscillators.lean`):
     `Papers.arxiv_2210_09105.sineDuffingNullLagrangian`,
     `Papers.arxiv_2210_09105.sineDuffingGauge`,
     `Papers.arxiv_2210_09105.sineDuffingGauge_solves_ode`,
     `Papers.arxiv_2210_09105.dampedSineDuffing_zeroth_order_residual_le`, and
     `Papers.arxiv_2210_09105.dampedSineDuffing_undamped_eq_zero_iff`.

8. **Note 5 — Dropped multiplier `m` in the potential-type harmonic oscillator Lagrangian (`HO_rd_zm_v12.tex:682-687`, Eq. (46), `arXiv:2210.09105v2`)**:
   - Corollary 1 (Eq. (26)) uses $\mathcal{L}_{ns1} = Q F + R G + m U$ with
     $U(x) = k - \frac{1}{m}\ln\sqrt{\gamma_0 x^2 + c_1}$, whereas Eq. (46) prints
     $+ U(x)$ instead of $+ m U(x)$ (`shoPotentialNSLagrangianErratum`), failing E–L equivalence
     with $\ddot{x} + \gamma_0 x = 0$ for every $m \ne 0, 1$.
   - *Counterexamples* (`Papers/arxiv_2210_09105/PotentialLagrangians.lean`):
     `Papers.arxiv_2210_09105.eulerLagrange1D_shoPotentialNSLagrangianErratum`,
     `Papers.arxiv_2210_09105.erratum_lnsPotential_missing_m_fails`, and
     `Papers.arxiv_2210_09105.erratum_lnsPotential_missing_m_witness`.
   - *Sharp repaired definitions and theorems* (`Papers/arxiv_2210_09105/PotentialLagrangians.lean`):
     `Papers.arxiv_2210_09105.shoPotentialNSLagrangian` and
     `Papers.arxiv_2210_09105.repaired_shoPotentialNSLagrangian_eq_zero_iff`.

9. **Note 6 — False null-Lagrangian condition Eq. (49) (`HO_rd_zm_v12.tex:712-725`, Eqs. (48)–(49), `arXiv:2210.09105v2`)**:
   - Because $\hat{EL}[B(x, t)\dot{x} + C(x, t)] = \partial_t B - \partial_x C$
     (`TauCeti.eulerLagrange1D_affineVel_eq_sub`), neither direction of Eq. (49)
     ($\partial_t B = \partial_x(x C)$) holds: $(B, C) = (0, 1)$ is an exact null Lagrangian failing
     Eq. (49), while $(B, C) = (t, 1)$ satisfies Eq. (49) everywhere yet has
     $\hat{EL}[t\dot{x} + 1] = 1 \ne 0$ and admits no $C^2$ potential on any nonempty open set.
   - *Counterexample* (`Papers/arxiv_2210_09105/PotentialLagrangians.lean`):
     `Papers.arxiv_2210_09105.erratum_nullcond_neither_suffices_nor_necessary`.
   - *Sharp repaired theorems* (`Papers/arxiv_2210_09105/PotentialLagrangians.lean` and
     `PaperLib/Analysis/Variational/NullLagrangian.lean`):
     `Papers.arxiv_2210_09105.repaired_affineVel_null_iff`,
     `Papers.arxiv_2210_09105.repaired_affineVel_potential`, and
     `Papers.arxiv_2210_09105.eulerLagrange1D_reciprocalNSLagrangian2_eq_zero_iff`.

10. **Minor typographical slips handled transparently**:
    - `HO_rd_zm_v12.tex:389` (Eq. (20)): prints $\alpha_2(x)$ where $\alpha(x)$ is meant.
    - `HO_rd_zm_v12.tex:481` (`Corollary 1`): prints $G(l_{null})$ instead of $G(L_{null})$.
    - `HO_rd_zm_v12.tex:506` vs. `509` (Eq. (29)): prose at line 506 cites the $\lambda = 0$
      equation while Eq. (29) retains general $\lambda$ (formalized with general $\lambda$ in
      `Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D`).
    - `HO_rd_zm_v12.tex:618`: prints $\phi'\dot{x}$ instead of $\Phi'\dot{x}$.
    - `HO_rd_zm_v12.tex:703` (Eq. (47)): prints $F(x)t)$ instead of $F(x, t)$.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Analysis/Variational/NullLagrangian.lean` | 850 |
| `Papers/arxiv_2210_09105/PreviousMethod.lean` | 1,188 |
| `Papers/arxiv_2210_09105/NonStandardConstruction.lean` | 1,243 |
| `Papers/arxiv_2210_09105/Oscillators.lean` | 1,064 |
| `Papers/arxiv_2210_09105/DuffingOscillators.lean` | 370 |
| `Papers/arxiv_2210_09105/PotentialLagrangians.lean` | 843 |
| `Papers/arxiv_2210_09105.lean` | 155 |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2210_09105
```
