# Refractive Index Profiles for a $\mathcal{PT}$-Symmetric Optical Structure (`arXiv:2212.01608v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bijan Bagchi, Rahul Ghosh, and Sauvik Sen, *Refractive index profiles for a
$\mathcal{PT}$-symmetric optical structure*, `arXiv:2212.01608v2` (*Mod. Phys. Lett. A* 39, 2450082
(2024)). All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Refractive index profiles for a $\mathcal{PT}$-symmetric optical structure*
- **Author(s)**: Bijan Bagchi, Rahul Ghosh, Sauvik Sen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.01608 (`arXiv:2212.01608v2`); DOI: https://doi.org/10.1142/S0217732324500822; Mod. Phys. Lett. A39, 2450082 (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Every analytical equation, operator identity, parameter-matching condition, supersymmetric
factorization, Riccati ODE system, and $\mathcal{PT}$-symmetric refractive index profile across
Sections 1–3 of `arXiv:2212.01608v2` (`Main.tex`) is formalized in
`namespace Papers.arxiv_2212_01608` under standard Lean axioms:

- `Papers/arxiv_2212_01608/Defs.lean`: Core differential operators, Pauli ladder matrices and
  $2 \times 2$ supercharges, Riccati partner potentials and Schrödinger Hamiltonians, zero-mode
  ground-state ansatz, and periodic $\mathcal{PT}$-symmetric refractive index profiles.
- `Papers/arxiv_2212_01608/HelmholtzGUP.lean` (**Section 1**, `Main.tex:103-170`):
  - Two-dimensional scalar Helmholtz mode decomposition (`scalarHelmholtz2DOp_transverseMode`) and
    one-way operator factorization (`oneWayHelmholtzConjModeOp_comp_oneWayHelmholtzModeOp`,
    `scalarHelmholtz2D_of_oneWayHelmholtzMode`, , ).
  - Longitudinal envelope transformation $\mathcal{E}(x, z) = e^{i k z}\phi(x, z)$ under $z = c t$
    (`oneWayHelmholtzModeOp_envelope`, `oneWayHelmholtzMode_envelope_eq_zero_iff`, ).
  - Quadratic binomial Taylor polynomial $1 + \frac{1}{2} u - \frac{1}{8} u^2$ for $\sqrt{1 + u}$
    with exact derivatives at $u = 0$ and quantitative cubic remainder bound
    $\left|\sqrt{1 + u} - (1 + \frac{1}{2} u - \frac{1}{8} u^2)\right| \le \frac{3}{8}|u|^3$ on
    $|u| \le 1$ (`hasDerivAt_sqrt_one_add_zero`, `abs_sqrt_one_add_sub_binomialSqrtQuadPoly_le`,
    ).
  - Fourth-order non-paraxial envelope PDE and momentum-operator equivalence
    (`momentumOpX_sq_apply`, `momentumOpX_pow_four_apply`, `nonparaxialEnvelope_iff_momentumForm`,
    , ).
  - Operator-level matching with the fourth-order GUP-modified Schrödinger equation,
    establishing $k = mc/\hbar$, $mc = \hbar/\bar{\lambda}$,
    $\tau = \frac{3}{8 m^2 c^2} = \frac{3}{8}(\bar{\lambda}/\hbar)^2$, the dimensionless Planck
    ratio $\tau_0 = \frac{3}{8}(m_P^2 / m^2)$, and the electron-mass estimate $10^{44} < \tau_0 <
    10^{45}$ (`nonparaxialMomentumRhs_eq_gupSchrodingerRhs_iff`,
    `gupTau_eq_reducedWavelength_sq`, `dimensionlessGupTau0_eq_three_eighths_planck_ratio`,
    `electron_dimensionlessGupTau0_bounds`, , ,
    ).
  - Parity $\mathcal{P}$, time-reversal $\mathcal{T}$, and combined $\mathcal{PT}$ operator laws
    (`ptOp_algebraic_properties`, `parityOp_momentumOp1D`, `timeReversalOp_momentumOp1D`,
    `Main.tex:168`).
- `Papers/arxiv_2212_01608/SupersymmetricHelmholtz.lean` (**Section 2 & Section 3.0**,
  `Main.tex:172-250`):
  - Exact correspondence between the longitudinal scalar Helmholtz equation
    and the stationary one-dimensional Schrödinger equation via
    $V^{(+)}(z) = \varepsilon - k^2(n(z)/n_0)^2$ (`helmholtz1D_iff_schrodinger1D`,
    ).
  - Pauli ladder matrices (`pauliSigmaPlus_eq_matrixOf`, `pauliSigmaMinus_eq_matrixOf`), $2 \times
    2$ supercharge components (`superchargeQ_components`, `superchargeQPartner_components`), and
    closed graded supersymmetry algebra $Q^2 = 0 = (Q^\dagger)^2$,
    $\mathcal{H} = \{Q, Q^\dagger\} = \mathrm{diag}(\mathcal{O}^\dagger\mathcal{O},
    \mathcal{O}\mathcal{O}^\dagger)$, $[Q, \mathcal{H}] = 0 = [Q^\dagger, \mathcal{H}]$
    (`susyGradedAlgebra_identities`, , `Main.tex:193-213`).
  - Riccati partner-potential factorizations $\mathcal{O}\mathcal{O}^\dagger = -\partial_z^2 +
    V^{(+)} - \Lambda$ and $\mathcal{O}^\dagger\mathcal{O} = -\partial_z^2 + V^{(-)} - \Lambda$
    (`susyOp_comp_susyPartnerOp`, `susyPartnerOp_comp_susyOp`, , ).
  - Zero-mode ODE uniqueness $\mathcal{O}\psi = 0 \iff \psi(z) = \psi(0)\exp(-\int_0^z W(t)\,dt)$,
    annihilation $\mathcal{H}^{(-)}\psi_0 = 0$, and asymptotic decay criterion
    $\int_0^z W_{\mathbb{R}}(t)\,dt \to +\infty$ (`susyOp_eq_zero_iff_eq_susyGroundState`,
    `partnerHamiltonianMinus_susyGroundState_eq_zero`,
    `susyGroundState_tendsto_zero_iff_integral_atTop`, `Main.tex:220-225`).
  - Intertwining identities $\mathcal{O}\mathcal{H}^{(-)} = \mathcal{H}^{(+)}\mathcal{O}$,
    $\mathcal{H}^{(-)}\mathcal{O}^\dagger = \mathcal{O}^\dagger\mathcal{H}^{(+)}$ and nonzero
    eigenstate transfer (`susy_intertwining_identities`, `susy_isospectral_eigenstate_transfer`,
    `Main.tex:226-227`).
  - Partner refractive-index Riccati equations and complex superpotential decomposition
    $W(z) = f(z) + i g(z)$ (`partnerIndex_riccati_iff`, `complexSuperpotential_riccati_re_im`,
    , ).
- `Papers/arxiv_2212_01608/PartnerProfiles.lean` (**Subsections 3.1 & 3.2**, `Main.tex:254-392`):
  - **Subsection 3.1** ($v(z) = v_0 e^{i\beta z}$): $\mathcal{PT}$-symmetry of
    $n^{(+)}(z) = n_0(1 + v_0 e^{i\beta z})$ (`isPTSymmetric_planeWaveIndexPlus`), coupled
    real/imaginary Riccati equivalence (`planeWave_riccati_iff_coupled_re_im`), exact solution by
    $W(z) = -\frac{\beta v_0}{2}(\sin\beta z - i\cos\beta z)$ under $\beta = \pm 2k$ and
    $k = \pm\sqrt{\varepsilon - \lambda}$ (`planeWave_superpotential_solves_riccati`,
    ), repaired trigonometric expression and printed-formula discrepancy check
    for $V^{(-)}$ (`partnerPotentialMinus_planeWave_eq_repaired`,
    `partnerPotentialMinus_planeWave_ne_printed`, `planeWave_figure2_parameters_witness`,
    ), and superpartner index $n^{(-)}(z) = n_0(1 - v_0 e^{i\beta z})$ with
    $\mathcal{PT}$-symmetry, balanced opposite imaginary parts, and constant sum
    $n^{(+)}(z) + n^{(-)}(z) = 2 n_0$ (`planeWaveIndexMinus_superpartner_properties`,
    ).
  - **Subsection 3.2** ($v(z) = \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta z$):
    $\mathcal{PT}$-symmetry of $n^{(+)}(z) = \eta_0 + \eta_1 \cos 2\beta z + i\eta_2 \sin 2\beta z$
    (`isPTSymmetric_bichromaticIndexPlus`), coupled real/imaginary Riccati equivalence
    (`bichromatic_riccati_iff_coupled_re_im`), exact solution by
    $f(z) = -\nu_1\beta\sin 2\beta z$, $g(z) = \nu_2\beta\cos 2\beta z$ under $\beta = \pm k$ and
    $\varepsilon - \lambda = k^2(1 + \nu_1^2 - \nu_2^2)$ (`bichromatic_superpotential_solves_riccati`),
    printed-sign discrepancy check for  (`bichromatic_printed_riccati_false`,
    `bichromatic_figure3_parameters_witness`), and superpartner index
    $n^{(-)}(z) = \eta_0(1 - \nu_1 \cos 2\beta z - i\nu_2 \sin 2\beta z)$ with
    $\mathcal{PT}$-symmetry, balanced opposite imaginary parts, and constant sum
    $n^{(+)}(z) + n^{(-)}(z) = 2 \eta_0$ (`bichromaticIndexMinus_superpartner_properties`).
- `Papers/arxiv_2212_01608.lean`: Top-level module re-exporting all submodules.

Figures 1–3 (`Main.tex:285-291, 318-333, 345-360`) are numerical plots of the analytical profiles
formalized above (with their concrete parameter sets verified in
`planeWave_figure2_parameters_witness` and `bichromatic_figure3_parameters_witness`), and Section 4
(`Main.tex:393-396`) is a prose summary of Sections 2–3. Two minor equation-level typographical
notes in Section 3 are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

The analytical results and downstream supersymmetric partner refractive index profiles in Bijan
Bagchi, Rahul Ghosh, and Sauvik Sen, *Refractive index profiles for a $\mathcal{PT}$-symmetric
optical structure* (`arXiv:2212.01608v2`, `Main.tex`) are
mathematically sound. During formalization, two minor local typographical discrepancies in
displayed Section 3 equations were identified, verified by counterexamples under standard Lean
axioms, and paired with their sharp repaired forms:

1. **Constant offset in Eq. (3.10) (, `Main.tex:300-301`, `arXiv:2212.01608v2`)**:
   - **Printed statement**: For the plane-wave superpotential
     $W(z) = -\frac{\beta v_0}{2}(\sin\beta z - i\cos\beta z) = i\frac{\beta v_0}{2} e^{i\beta z}$
     (, `Main.tex:282`) and $\gamma = \frac{\beta^2 v_0^2}{4}$, Eq. (3.10)
     writes the negative partner potential $V^{(-)}(z) = W(z)^2 - W'(z) + \lambda$ (,
     `Main.tex:237`) as
     $$V^{(-)} = \gamma \left(1 - \left(\cos 2\beta z - \frac{2}{v_0}\cos\beta z\right) -
       i\left(\sin 2\beta z - \frac{2}{v_0}\sin\beta z\right)\right) + \lambda.$$
   - **Formalization note**: Direct evaluation of $W(z)^2 - W'(z) + \lambda$ yields no constant
     $\gamma \cdot 1$ term; the printed expression exceeds $W(z)^2 - W'(z) + \lambda$ by the
     constant $+\gamma = \frac{\beta^2 v_0^2}{4}$ whenever $\beta \neq 0$ and $v_0 \neq 0$ (for
     instance, at $z = 0$ with the Figure 2 parameters $k = 1, \beta = 2, \varepsilon = 1,
     \lambda = 0, v_0 = 1$ on `Main.tex:331`, $W(0)^2 - W'(0) + \lambda = 1$ whereas the printed
     formula evaluates to $2$). Downstream equations for $n^{(-)}(z) = n_0(1 - v_0 e^{i\beta z})$
     (`Main.tex:303`) and $n^{(+)}(z) + n^{(-)}(z) = 2 n_0$ (, `Main.tex:305`) are
     unaffected.
   - **Lean declarations**:
     - Discrepancy & Figure 2 witness:
       `Papers.arxiv_2212_01608.partnerPotentialMinus_planeWave_ne_printed`,
       `Papers.arxiv_2212_01608.planeWave_figure2_parameters_witness`
     - Sharp repair: `Papers.arxiv_2212_01608.partnerPotentialMinus_planeWave_eq_repaired`

2. **Derivative sign in Eq. (3.12) (, `Main.tex:366`, `arXiv:2212.01608v2`)**:
   - **Printed statement**: Applying  (`Main.tex:241`,
     $k^2 (n^{(+,-)}/n_0)^2 = \varepsilon - \lambda - (W^2 \pm W')$) to the positive-partner
     bichromatic profile $n^{(+)}(z) = \eta_0(1 + \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta z)$,
     Eq. (3.12) is printed with the lower sign $W^2 - W'$:
     $$k^2 \left(1 + \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta z\right)^2 =
       \varepsilon - \lambda - (W^2 - W').$$
   - **Formalization note**: In the immediately following real and imaginary decomposition Eqs.
     (3.13a)–(3.13b) (`Main.tex:371-376`), the authors use $-f'$ and $-g'$, corresponding to the
     intended upper-partner sign $\varepsilon - \lambda - (W^2 + W')$, which is solved by
     $f(z) = -\nu_1\beta\sin 2\beta z$, $g(z) = \nu_2\beta\cos 2\beta z$ (`Main.tex:380`) with
     $\varepsilon - \lambda = k^2(1 + \nu_1^2 - \nu_2^2)$ (`Main.tex:385`), while $\varepsilon -
     \lambda - (W^2 - W')$ gives the superpartner $n^{(-)}(z) = \eta_0(1 - \nu_1 \cos 2\beta z -
     i\nu_2 \sin 2\beta z)$ (`Main.tex:389`). For $k \neq 0$ and $(\nu_1, \nu_2) \neq (0, 0)$, the
     superpotential of `Main.tex:380` cannot satisfy the literal $W^2 - W'$ sign in Eq. (3.12) (at
     $z = 0$ on the Figure 3 parameters $k = 1, \beta = 1, \lambda = 0, \varepsilon = 13, \nu_1 = 4,
     \nu_2 = 2$ of `Main.tex:358`, the left-hand side is $25$ whereas $\varepsilon - \lambda -
     (W(0)^2 - W'(0)) = 9$).
   - **Lean declarations**:
     - Discrepancy & Figure 3 witness:
       `Papers.arxiv_2212_01608.bichromatic_printed_riccati_false`,
       `Papers.arxiv_2212_01608.bichromatic_figure3_parameters_witness`
     - Sharp repair: `Papers.arxiv_2212_01608.bichromatic_superpotential_solves_riccati`
