# *On an elastic strain-limiting special Cosserat rod model* (`arXiv:2205.10875v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and proof-display slips identified when
formalizing K. R. Rajagopal and Casey Rodriguez, *"On an elastic strain-limiting special Cosserat
rod model"* (`arXiv:2205.10875v2`, source file `Strain_Limited_SCRod.tex`),
together with exact repairs proved in Lean 4 and compiling counterexamples on genuine Cosserat rod
carriers satisfying the standing assumptions of the paper.

### Statement Discrepancies with Compiling Counterexamples

1. **Positive-definiteness determinant condition (Section 3.1, `Strain_Limited_SCRod.tex`, line 575)**
   - **Printed text**: Assumes positive parameters $p, \alpha, \beta, \gamma, \zeta, \eta \in (0, \infty)$
     and $\iota \in \mathbb{R}$ satisfying $\alpha^2 \beta^2 - \iota^2 > 0$.
   - **Discrepancy and repair**: The coupled $(u_3, v_3 - 1)$ block of the quadratic form $Q(\mathfrak{u}, \mathfrak{v})$
     has determinant $\beta^2 \eta^2 - \iota^2$ (independent of $\alpha$). When $\alpha^2 \beta^2 - \iota^2 > 0$
     but $\beta^2 \eta^2 - \iota^2 < 0$, $Q$ fails to be positive-definite and $Q^*$ is undefined or indefinite.
     The formalization uses `0 < β ^ 2 * η ^ 2 - ι ^ 2` (`RodMaterialConstants.hΔ` in
     `Papers/arxiv_2205_10875/Constitutive.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_alpha_beta_pos_det_not_posDef`
     (`Constitutive.lean`) exhibits $(\alpha, \beta, \gamma, \zeta, \eta, \iota) = (2, 1, 1, 1, 1/2, 1)$
     with $0 < \alpha^2 \beta^2 - \iota^2 = 3$ and strains $\mathfrak{u} = (0, 0, 1)$,
     $\mathfrak{v} = (0, 0, 0)$ giving $Q(\mathfrak{u}, \mathfrak{v}) = -3/4 < 0$.

2. **Shearing stress quadratic term in $Q^*(\mathfrak{m}, \mathfrak{n})$ (Section 3.1, line 580)**
   - **Printed text**: Displays $\frac{1}{\zeta^2}(v_1^2 + v_2^2)$ inside $Q^*(\mathfrak{m}, \mathfrak{n})$.
   - **Discrepancy and repair**: By duality and , this term must be
     $\frac{1}{\zeta^2}(n_1^2 + n_2^2)$ (`stressQuadForm` in `Constitutive.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_stressQuadForm_complementaryEnergy_counterexample`
     (`EnergyAndSymmetry.lean`) shows that for the printed expression with $(v_1, v_2)$ fixed,
     $\partial W^*/\partial n_1$ vanishes identically while `strainFromStressV P 0 ![1, 0, 0] 0 ≠ 0`.

3. **Small-strain shear stress expansion (Section 3.1, line 672)**
   - **Printed text**: Prints $n_\mu = \gamma \zeta^2 n_\mu$.
   - **Discrepancy and repair**: The leading-order shear constitutive expansion is
     $n_\mu = \gamma \zeta^2 v_\mu$ (`linearizedForceN` and `hasDerivAt_stressFromStrainN_zero` in
     `EnergyAndSymmetry.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_smallStrain_shear_counterexample`
     (`EnergyAndSymmetry.lean`) exhibits $\gamma = 2, \zeta = 1$, $v = (1, 0, 1)$, where the linear
     shear force component is $2 \neq 2 \cdot 2 = \gamma \zeta^2 n_1$.

4. **Transverse isotropy reflection law (Section 3.3, line 755)**
   - **Printed text**: Defines transverse isotropy by
     $\Phi(\mathsf{E} \mathfrak{u}, -\mathsf{E} \mathfrak{v}) = \Phi(\mathfrak{u}, \mathfrak{v})$.
   - **Discrepancy and repair**: Replacing $\mathfrak{v}$ by $-\mathsf{E} \mathfrak{v}$ sends
     $(0, (0, 0, 1))$ to $(0, (0, 0, -1))$, which moves outside the unstressed state and need not
     even lie in $\{Q < 1\}$. Following Healey's axial-polar symmetry for Cosserat rods, the axial
     vector $\mathfrak{u}$ changes sign and the polar vector $\mathfrak{v}$ transforms via
     $\Phi(-\mathsf{E} \mathfrak{u}, \mathsf{E} \mathfrak{v}) = \Phi(\mathfrak{u}, \mathfrak{v})$
     (`IsTransverselyIsotropic`, `storedEnergy_isotropicOnAdmissible_iff`, and
     `storedEnergy_isTransverselyIsotropic_iff` in `EnergyAndSymmetry.lean`), which holds iff $\iota = 0$.
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_isotropy_counterexample`
     (`EnergyAndSymmetry.lean`) constructs parameters with $\iota = 0, \eta = 1/4$ where
     $(\mathfrak{u}, \mathfrak{v}) = (0, (0, 0, 1))$ satisfies $Q = 0 < 1$ and $Q(\mathsf{E} \mathfrak{u}, -\mathsf{E} \mathfrak{v}) = 1/4 < 1$,
     yet $W(\mathsf{E} \mathfrak{u}, -\mathsf{E} \mathfrak{v}) \neq 0 = W(\mathfrak{u}, \mathfrak{v})$.

5. **Sign of the reduced polar-angle ODE  (Section 4.1, line 925)**
   - **Printed text**: Prints $\theta' = -u M_2$.
   - **Discrepancy and repair**: Differentiating the Euler-angle relations –
     and projecting onto $M_2 = m_1 \sin\psi + m_2 \cos\psi$ gives $\theta' = +u M_2$
     (`deriv_theta_eq` in `EulerAngles.lean`), which is also required for consistency with
     `M_3' = 0` (`eulerCoupleM_two_deriv_eq`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_thetaseq_sign_counterexample`
     (`EulerAngles.lean`) exhibits a genuine orientation-preserving strain-limited equilibrium with
     $\theta'(s) = 1/2$ while $-u M_2 = -1/2$.

6. **Implicit nonzero end-thrust hypothesis in Proposition 4.1 (Section 4.2, lines 951–963)**
   - **Printed text**: States that the center line of any pure-force equilibrium satisfying
     `\eqref{eq:TTtheta}` ($N \sin\theta (v_3 - v N \cos\theta) = 0$) is parallel to $\boldsymbol{g}_3$,
     without requiring $N \neq 0$.
   - **Discrepancy and repair**: When $N = 0$, `\eqref{eq:TTtheta}` holds trivially for every $\theta$.
     Center-line parallelism to $\boldsymbol{g}_3$ holds under `\eqref{eq:TTalt}` (`centerline_parallel_g2_of_alt`)
     and hence for all pure-force equilibria with `N ≠ 0` (`centerline_parallel_g2_of_pure_force_ne_zero` in
     `IsolatedForces.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_prop41_zero_thrust_counterexample`
     (`IsolatedForces.lean`) exhibits a stress-free ($N = 0$) tilted straight rod at $\theta = \pi / 4$
     whose center line is not parallel to $\boldsymbol{g}_3$.

7. **Missing $1 / \alpha^2$ compliance factor in $\varphi(s)$ in Proposition 4.6 (Section 4.3, line 1280)**
   - **Printed text**: Omits $\frac{1}{\alpha^2}$ in the formula for $\varphi(s)$ in Proposition 4.6
     (although $\frac{1}{\alpha^2}$ is retained in `\psi(s)` and in the pure-bending specialization on
     line 1328).
   - **Discrepancy and repair**: Integrating `\eqref{eq:phiseq}` ($\sin\theta\,\varphi' = -u M_1$)
     yields the $\frac{1}{\alpha^2}$ factor (`helicalPhi` and
     `helical_couple_equilibrium_characterization` in `HelicalEquilibria.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_prop46_phi_counterexample`
     (`HelicalEquilibria.lean`) constructs an explicit helical/circular equilibrium with $\alpha = 2$
     refuting the printed $\varphi(s)$ expression for all $s \in (0, 1]$.

8. **Printed $\cos\varphi(s)\,\boldsymbol{g}_2$ coefficient in  (Section 4.3, line 1317)**
   - **Printed text**: Prints $v_3 \sin\theta \cos\varphi(s)\,\boldsymbol{g}_2$ as the second term of
     $\boldsymbol{r}'(s) = v_3 \boldsymbol{d}_3(s)$.
   - **Discrepancy and repair**: Expanding `\eqref{eq:d3eq}` gives
     $v_3 \sin\theta \sin\varphi(s)\,\boldsymbol{g}_2$ (`helical_couple_equilibrium_characterization` in
     `HelicalEquilibria.lean`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_prop46_rprimehelix_counterexample`
     (`HelicalEquilibria.lean`) verifies at $s = 0$ ($\varphi(0) = 0$) that $\langle \boldsymbol{r}'(0), \boldsymbol{g}_2 \rangle = 0 \neq v_3 \sin\theta \cos 0$.

9. **Unshifted $\mathfrak{v}$ term and repeated damping coefficient in  (Section 5.1, lines 1381–1385, 1389–1390)**
   - **Printed text**: States that $\mathfrak{u} + \alpha \partial_t \mathfrak{u} = \frac{\partial W^*}{\partial \mathfrak{m}}(\mathfrak{m}, \mathfrak{n})$
     and $\mathfrak{v} + \alpha \partial_t \mathfrak{v} = \frac{\partial W^*}{\partial \mathfrak{n}}(\mathfrak{m}, \mathfrak{n})$
     reduce to the static constitutive relations when $\partial_t \mathfrak{u} = \partial_t \mathfrak{v} = \boldsymbol{0}$,
     while lines 1389–1390 list damping parameters $\alpha, \beta, \mu, \nu \ge 0$.
   - **Discrepancy and repair**: By lines 619–623,
     $\frac{\partial W^*}{\partial \mathfrak{n}}(\mathfrak{m}, \mathfrak{n}) = [v_1, v_2, v_3 - 1]^*$,
     so at $\partial_t \mathfrak{v} = \boldsymbol{0}$ the printed second equation gives $v_3 = v_3 - 1$,
     which evaluates to $1 = 0$ in the unstressed reference configuration $(\mathfrak{m}, \mathfrak{n}) = (\boldsymbol{0}, \boldsymbol{0})$,
     $(\mathfrak{u}, \mathfrak{v}) = (\boldsymbol{0}, [0, 0, 1]^*)$. In addition, $\alpha$ is repeated in both equations instead of $(\alpha, \beta)$.
     `IsImplicitStrainRateRelation` (`Papers/arxiv_2205_10875/ViscoelasticAndDNA.lean`) uses
     `(v - ![0, 0, 1]) + β_d * dv_dt = ∂W*/∂n(m, n)` with distinct coefficients `(α_d, β_d)`,
     recovering the exact static law at zero strain rates (`isImplicitStrainRateRelation_zero_rates_iff`).
   - **Counterexample**: `Papers.arxiv_2205_10875.exists_printed_implicitdiss_counterexample`
     (`ViscoelasticAndDNA.lean`) verifies on the unstressed straight reference rod (`straightRod 1 one_pos`,
     `unstressedStraightRod 1 one_pos`) that `IsImplicitStrainRateRelation` holds at zero rates while
     the unshifted printed third component fails (`1 + β_d * 0 ≠ 0`).

### Proof-Display and Notational Slips (Theorem Statements Unaffected)

- **Proposition 3.1 intermediate displays (Section 3.4)**: line 805 omits `+` before
  $Q(\mathfrak{u}, \mathfrak{v})^{p/2 - 1}(\beta^2 u_3 + \iota(v_3 - 1))^2$ in $\partial m_3/\partial u_3$;
  line 819 writes $Q(\mathfrak{u}, v_3 - 1)^{p/2 - 1}$ instead of $Q(\mathfrak{u}, \mathfrak{v})^{p/2 - 1}$;
  line 843 omits the exponent $p/2$ in $(1 - Q(\mathfrak{u}, \mathfrak{v}))^{1/p + 1}$; line 853 writes
  $Q(\mathfrak{a}, \mathfrak{b})$ for the homogeneous quadratic form at $(\mathfrak{a}, \mathfrak{b} + (0,0,1)^*)$;
  for $0 < p < 2$, the proof's intermediate $Q^{p/2 - 1}$ algebraic rewrite excludes $(0, (0, 0, 1)^*)$,
  which is handled separately via `storedEnergyHessian_zero_unit_quadForm` in `Monotonicity.lean`.
- **Proposition 4.3 proof displays (Section 4.2)**: line 1107 writes $1 + \cdots$ instead of
  $N^{-p} + q(x)^{p/2} + \cdots$ inside the bracket of $f'_N(x)$
  (refuted by `exists_printed_bifurcationAuxFn_deriv_counterexample` in `ShearingBifurcation.lean`);
  line 1156 prints $\beta / (\beta^2 \eta^2 - \iota^2)$ instead of $\beta^2 / (\beta^2 \eta^2 - \iota^2)$.
- **Helix handedness and signed radius prose (Section 4.3, line 1321)**: describes the center line
  in Proposition 4.6 as a "right-handed helix of radius $a = v_3 \sin\theta / \varphi'$ and pitch
  $b = v_3 \cos\theta$", whereas for $M_1 > 0$ and $\theta \in (0, \pi/2)$ one has $\varphi' < 0$ and
  hence $a < 0$ (Euclidean radius $|a|$), and $\theta = \pi/2$ reduces to a planar circle ($b = 0$).
  `helical_centerline_helix_formula` (`HelicalEquilibria.lean`) uses signed `a = helicalSignedRadius P M₁ θ`
  and proves cylinder distance `|a|`.
- **Circular pure bending translation (Section 4.3, lines 1326–1334)**: omits the constant initial-point
  offset $-a\,\boldsymbol{g}_2$ (`circularBendingCenterline_geometry` shifts the center so $\boldsymbol{r}(0) = -a\,\boldsymbol{g}_2$
  lies on the circle centered at $\boldsymbol{0}$).

## Source & Attribution

- **Title**: *On an elastic strain-limiting special Cosserat rod model*
- **Author(s)**: K. R. Rajagopal, Casey Rodriguez
- **Copyright**: Copyright © 2022 K. R. Rajagopal, Casey Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10875 (`arXiv:2205.10875v2`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a Lean 4 formalization of the mathematical theory, constitutive analysis,
equilibrium reductions, bifurcation theorems, explicit solutions, and viscoelastic static reductions
from K. R. Rajagopal and Casey Rodriguez, *"On an elastic strain-limiting special Cosserat rod
model"* (`arXiv:2205.10875v2`, compiled source `Strain_Limited_SCRod.tex`),
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
external axiomatized theorems and zero `sorry`s, strictly inside `namespace Papers.arxiv_2205_10875`.

Every formal mathematical definition, proposition, lemma, and derivation in Sections 2, 3, 4, and 5
is formalized, including:
- Cosserat rod kinematics, Darboux vector existence and uniqueness, geometric strains, momentum
  balance laws, and resultant conservation (Section 2).
- Strain-limiting complementary and stored energies, mutual inversion, strain bounds, small-strain
  moduli, 1D and 3D slender-body orientation preservation, transverse symmetry classification
  (hemitropy, flip-symmetry, and isotropy iff $\iota = 0$), and Hessian positive-definiteness and
  strict monotonicity on $\{Q < 1\}$ for all $p > 0$ (Section 3, Proposition 3.1).
- Euler-angle director parameterization and reduced six-equation equilibrium ODE system
  (Section 4.1).
- Isolated contact-force equilibrium branches: center-line parallelism for $N \neq 0$, closed-form
  unsheared twisted states and chirality sign laws, critical thrust threshold $N_{\mathrm{thresh}}$,
  existence/uniqueness of the sheared tensile bifurcation angle $\hat{\theta}(N) \in (0, \pi/2)$
  with $p = 2$ formula and $N \to \infty$ asymptotics, and explicit sheared branch construction
  (Section 4.2, Propositions 4.1–4.4).
- Isolated contact-couple equilibrium branches: pure twisting couple states with chiral Poynting
  elongation, helical center-line integration, circular pure bending with $M_1 \to \pm\infty$
  limits (Section 4.3, Propositions 4.5–4.6).
- Clamped-base uniqueness vs zero-resultant-couple branch multiplicity, static reductions of
  implicit strain-rate and Kelvin–Voigt viscoelastic laws with nonnegative dissipation rate, and the
  double-stranded DNA (`dsDNARod`) parameter witness (Section 5).

Descriptive modeling prose, historical background, time-dependent hyperbolic PDE initial-value
existence theory for $\partial_t^2 \boldsymbol{r}$ / $\partial_t [(\rho \boldsymbol{J}) \boldsymbol{w}]$
(briefly mentioned as open future work in Section 5.1), and qualitative stress-stretch plots
(`strainlimiting.pdf`, `dnaoverstretch.pdf`) are outside the formal theorem scope. Statement
discrepancies in the compiled preprint together with Lean repairs and counterexamples are
documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2205_10875.lean`](Papers/arxiv_2205_10875/): root module exporting all ten submodules.
- [`Kinematics.lean`](Papers/arxiv_2205_10875/Kinematics.lean): Section 2 — `Vec3`, `cross3`, `IsRightHandedOrthonormalFrame`,
  `RodConfiguration`, Darboux vector characterization, `RodEquilibrium`, conservation laws, `straightRod`.
- [`Constitutive.lean`](Papers/arxiv_2205_10875/Constitutive.lean): Section 3.1 — `RodMaterialConstants`, `strainQuadForm`,
  `stressQuadForm`, forward/inverse constitutive maps, global/component strain bounds, mutual inversion,
  `IsStrainLimitedEquilibrium`, and determinant condition counterexample.
- [`EnergyAndSymmetry.lean`](Papers/arxiv_2205_10875/EnergyAndSymmetry.lean): Sections 3.1–3.3 — `complementaryEnergy`,
  `storedEnergy`, coordinate partial derivatives, `linearizedCoupleM`/`linearizedForceN`, 1D and 3D
  slender-body orientation preservation, transverse symmetry classification, and Sections 3.1/3.3
  counterexamples.
- [`Monotonicity.lean`](Papers/arxiv_2205_10875/Monotonicity.lean): Section 3.4 — `storedEnergyHessian`, Fréchet
  differentiability on $\{Q < 1\}$ for all $p > 0$, quadratic-form identities, positive-definiteness
  (Proposition 3.1), and global/coordinatewise strict monotonicity.
- [`EulerAngles.lean`](Papers/arxiv_2205_10875/EulerAngles.lean): Section 4.1 — `rotateTransverseBasis`, `eulerE`, `eulerFrame`,
  `HasEulerParameterization`, reduced six-equation equilibrium ODE system, and $\theta'$ sign
  counterexample.
- [`IsolatedForces.lean`](Papers/arxiv_2205_10875/IsolatedForces.lean): Sections 4.2 & 5.1 — pure-force reduced equations,
  center-line parallelism (Proposition 4.1 + zero-thrust counterexample), unsheared twisted branch
  and chirality/asymptotics (Proposition 4.2), and clamped-base uniqueness.
- [`ShearingBifurcation.lean`](Papers/arxiv_2205_10875/ShearingBifurcation.lean): Sections 4.2 & 5.1 — `thrustThreshold`,
  `bifurcationAngle`, closed-form $p=2$ and $N \to \infty$ limit (Proposition 4.3), sheared tensile
  branch (Proposition 4.4), zero-resultant-couple multiplicity, and `chiralBifurcatingRod`.
- [`CoupleEquilibria.lean`](Papers/arxiv_2205_10875/CoupleEquilibria.lean): Section 4.3 — isolated-couple reduced ODE system,
  pure twisting couple equilibria (Proposition 4.5), net length change, chiral Poynting elongation,
  and $M_3 \to \pm\infty$ limits.
- [`HelicalEquilibria.lean`](Papers/arxiv_2205_10875/HelicalEquilibria.lean): Section 4.3 — helical couple equilibrium
  characterization and circular-helix centerline integration (Proposition 4.6), circular pure bending
  and $M_1 \to \pm\infty$ limits, and Proposition 4.6 counterexamples.
- [`ViscoelasticAndDNA.lean`](Papers/arxiv_2205_10875/ViscoelasticAndDNA.lean): Sections 5.1–5.2 — `IsImplicitStrainRateRelation`,
  `IsKelvinVoigtRelation`, `kelvinVoigtDissipationRate`, static zero-rate reductions, and `dsDNARod`.
