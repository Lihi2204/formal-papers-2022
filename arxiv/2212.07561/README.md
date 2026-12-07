# Formalization of arXiv:2212.07561v4

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Monotonicity of the period map for the equation
$-\varphi''+\varphi-\varphi^{k}=0$* by Giovana Alves and Fábio Natali (`arXiv:2212.07561v4`,
*Monatshefte für Mathematik*, DOI `10.1007/s00605-024-01969-9`), built on top of `Mathlib`,
`TauCeti`, `PaperLib.Analysis.PlanarHamiltonian`, `PaperLib.Analysis.Sobolev.PeriodicReal`,
and `PaperLib.Analysis.ODE.Hill`.

## Formalization Notes

This document records mathematical statement discrepancies, proof-method substitutions, and
formalization notes observed in `monot-per-map3-ip.tex` (`arXiv:2212.07561v4`, Giovana Alves and
Fábio Natali, *Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*).

### Note 1 (Section 2, line 247 — Limiting period at the positive center `(1, 0)`)

- **Compiled source claim**: In Section 2 (`monot-per-map3-ip.tex`,
  line 247), for the positive periodic family $B \in \left(\frac{1-k}{2(k+1)}, 0\right)$, the
  paper writes that as $B \to \frac{1-k}{2(k+1)}^+$, the period $L = L(B)$ converges to $2\pi$
  (and correspondingly uses $L > 2\pi$ in Lemma 3.6, line 464, and Lemma 3.7, line 471).
- **Note**: Linearizing $-\varphi'' + \varphi - \varphi^k = 0$ at the positive equilibrium
  $\varphi \equiv 1$ gives $-y'' + (1 - k)y = 0$, whose angular frequency is $\sqrt{k - 1}$ and
  harmonic period is $2\pi / \sqrt{k - 1}$. Thus $L(B) \to 2\pi / \sqrt{k - 1}$ as
  $B \to \frac{1-k}{2(k+1)}^+$, which equals $2\pi$ only when $k = 2$.
- **Verified counterexamples (`PlanarBase.lean`)**:
  - `Papers.arxiv_2212_07561.erratum1_posPeriodMap_limit_five_ne_two_pi`: At $k = 5$,
    $\frac{1-k}{2(k+1)} = -\frac{1}{3}$ and $L(B) \to \pi \neq 2\pi$ as $B \to (-1/3)^+$.
  - `Papers.arxiv_2212_07561.erratum1_exists_pos_periodic_sol_period_lt_two_pi`: At $k = 5$,
    there exists a strictly positive, non-constant classical periodic solution of
    $-\varphi'' + \varphi - \varphi^5 = 0$ with least positive period $3\pi / 2 < 2\pi$.
- **Formalization resolution**: The sharp asymptotic limit
  $L(B) \to 2\pi / \sqrt{k - 1}$ (`tendsto_posPeriodMap_minEnergy`) and exact period image
  $(2\pi / \sqrt{k - 1}, +\infty)$ (`image_posPeriodMap`) are proved for all $k > 1$, and all
  downstream positive-wave results use the exact threshold $L > 2\pi / \sqrt{k - 1}$.

### Note 2 (Section 3, lines 463–464 — Value of the constrained variational infimum $\nu$ and smoothness)

- **Compiled source claim**: In the proof of Lemma 3.6
  (`monot-per-map3-ip.tex`, lines 463–464), after rescaling a
  constrained minimizer $u_0$ of (3.9) ($\int_0^L u_0^{k+1}\,dx = 1$) to obtain a
  solution $\varphi$ of $-\varphi'' + \varphi - \varphi^k = 0$, the paper states that the
  constrained infimum $\nu$ in (3.9) equals $1/2$ for all $L > 0$ and $k > 1$ (and uses
  $D(\phi) = \nu = 1/2$ in the converse argument on line 464).
- **Note**: Rescaling a constrained minimizer $u_0$ (with $\int_0^L u_0^{k+1}\,dx = 1$ and
  $D(u_0) = \nu$) satisfies the Euler–Lagrange equation $-u_0'' + u_0 = 2\nu u_0^k$, so the
  unscaled ODE solution is $\psi = (2\nu)^{1/(k-1)} u_0$, not $u_0$ itself; in particular,
  $D(\psi) = \frac{1}{2}\int_0^L \psi^{k+1}\,dx$, whereas $\nu = D(u_0)$ depends on $L$ and $k$
  (and is $1/2$ only when $2\nu = 1$).
- **Verified counterexamples (`LinearizedRange.lean`)**:
  - `Papers.arxiv_2212_07561.erratum2_minEnergyValue_quarter_three_le_quarter`: At $L = 1/4$ and
    $k = 3$, testing the constant function $c = (1/4)^{-1/4}$ gives $\int_0^{1/4} c^4\,dx = 1$
    and $D(c) = 1/4$, so `minEnergyValue (1 / 4) 3 ≤ 1 / 4`.
  - `Papers.arxiv_2212_07561.erratum2_minEnergyValue_quarter_three_ne_half`: Consequently,
    `minEnergyValue (1 / 4) 3 ≠ 1 / 2`.
- **Formalization resolution**: Lemma 3.6 is formalized with the exact scaling
  $\psi = (2\nu)^{1/(k-1)} u_0$ and full $C^\infty$ (`ContDiff ℝ ∞`) bootstrap regularity for
  both $|u_0|$ (`u_fn`) and $\psi$ in `VariationalMinimization.lean`
  (`contDiff_infty_of_isPowerWaveSol_of_pos`, `minimizer_abs_smooth_sol`, `lemamin_forward`) and
  `VariationalConverse.lean` (`lemamin`). Because the paper's $\nu = 1/2$ energy-equality
  converse argument on line 464 is invalid, `VariationalConverse.lean` (`lemamin_converse`,
  `lemamin`) instead proves uniqueness of positive $L$-periodic ODE solutions up to translation via
  `strictMonoOn_posPeriodMap`, which invokes `ODE.strictMonoOn_positiveOrbitTimeMap` from
  `PaperLib.Analysis.PlanarHamiltonian.PositiveTimeMap` (the Chicone–Yagasaki monotonicity theorem
  for planar Hamiltonian centers, cited in the paper's references), combined with energy scaling.

### Note 3 (Section 3, lines 386–394 and 473–487 — Oddness of $\bar{y}(\cdot - L/4)$ and `1 ∈ range(ℒ)` for positive waves)

- **Compiled source claim**: In the proof of Lemma 3.3
  (`monot-per-map3-ip.tex`, lines 386–394), the paper sets
  $\psi = \varphi(\cdot - L/4)$ and $\chi = \bar{y}(\cdot - L/4)$ and states that $\chi$ is
  $L$-periodic and odd with zero mean ($\int_0^L \chi(x)\,dx = 0$), then uses this to conclude
  $1 \in \mathrm{range}(\mathcal{L})$ and applies Lemma 3.4 in Lemma 3.7
  (lines 473–487) under the assumption $\theta = 0$ ($z(\mathcal{L}) = 2$).
- **Note**:
  1. The half-period anti-symmetry $\varphi(x + L/2) = -\varphi(x)$ (giving odd $\psi$ and odd
     $\chi$) holds for the odd-power sign-changing family (`0 < B`), not for the positive periodic
     family (`powerWaveMinEnergy k < B < 0`), where $\varphi > 0$ is even around $0$ and
     symmetric around $L/2$. Thus $\bar{y}$ is even around $0$ without half-period anti-symmetry,
     and $\bar{y}(\cdot - L/4)$ is neither odd nor guaranteed to have zero mean.
  2. Moreover, at $k = 2$, if $\theta = 0$ (assumed for contradiction in Lemma 3.7,
     lines 473–487), then $\int_0^L \bar{y}(x)\,dx = -L \neq 0$, so
     $1 \notin \mathrm{range}(\mathcal{L})$ in that setting.
- **Verified counterexamples (`MainTheorems.lean`)**:
  - `Papers.arxiv_2212_07561.pos_shifted_companion_not_periodic_not_odd` and
    `Papers.arxiv_2212_07561.erratum3_pos_shifted_companion_not_periodic_not_odd`: For any $k > 1$
    and $B \in (\frac{1-k}{2(k+1)}, 0)$ (instantiated concretely at $k = 2$, $B = -1/12$),
    $\chi(t) = \bar{y}(t - L/4)$ is neither $L$-periodic nor odd.
  - `Papers.arxiv_2212_07561.pos_k2_companion_integral_eq` and
    `Papers.arxiv_2212_07561.erratum3_pos_k2_companion_integral_at_neg_twelfth`: At $k = 2$, for
    every $B \in (-1/6, 0)$, the normalized companion satisfies
    $\int_0^L \bar{y}(x)\,dx = (1 - 2\varphi(0))\,\theta\,\varphi''(0) - L$ (and at $B = -1/12$,
    $\varphi(0) = 1/2$ so $\int_0^L \bar{y}(x)\,dx = -L \neq 0$ unconditionally, while $\theta < 0$
    keeps $\bar{y} \notin H^2_{\mathrm{per}}([0, L])$); assuming $\theta = 0$ would therefore force
    $\int_0^L \bar{y}(x)\,dx = -L \neq 0$, contradicting $1 \in \mathrm{range}(\mathcal{L})$.
- **Formalization resolution (`LinearizedRange.lean` & `MainTheorems.lean`)**:
  - For the sign-changing family, both the variation-of-parameters construction and the Fredholm
    orthogonality argument prove $1 \in \mathrm{range}(\mathcal{L})$ and
    $\varphi^{k-1} \in \mathrm{range}(\mathcal{L})$ unconditionally
    (`one_mem_range_linearizedHillOp_signChanging`,
    `phi_pow_sub_one_mem_range_linearizedHillOp_signChanging`).
  - For the positive periodic family, `1 ∈ range(ℒ)` and `φ^{k-1} ∈ range(ℒ)`
    (`one_mem_range_linearizedHillOp_pos`, `phi_pow_sub_one_mem_range_linearizedHillOp_pos`)
    follow once $z(\mathcal{L}) = 1$ ($\ker(\mathcal{L}) = \mathrm{span}\{\varphi'\}$) is
    established (`one_mem_range_linearizedHillOp_pos_of_ker_eq_span`,
    `phi_pow_sub_one_mem_range_linearizedHillOp_pos_of_ker_eq_span`).

### Note 4 (Section 3, lines 463–487 — Proof-method substitution for positive periodic waves in Lemmas 3.6–3.7)

- **Source proof obstruction**: Because the paper's positive-wave proofs of Lemma 3.6
  (converse direction, line 464, relying on the false identity $\nu = 1/2$) and Lemma 3.7
  (lines 473–487, deducing $z(\mathcal{L}) = 1$ from Lemma 3.4 before $\theta \neq 0$ is proved)
  are mathematically broken as written (Notes 2–3), the paper's Floquet-spectral proof strategy
  for Part (ii) of Theorem 1.1 (`mainT`) cannot be carried out verbatim.
- **Formalization proof strategy**:
  - **Part (i) (sign-changing waves, `condzero` and `mainT` part (i))**: Follows the paper's own
    Floquet-spectral proof directly (`SpectralInertia.lean`), using the valid half-period
    anti-symmetry of sign-changing solutions and Neves' Floquet inertia theorem (`specprop`).
  - **Part (ii) (positive waves, `lemamin_converse` and `teospec`)**:
    1. In `VariationalConverse.lean` (`lemamin_converse`), uniqueness of positive $L$-periodic
       solutions up to translation is proved via `strictMonoOn_posPeriodMap`, invoking
       `ODE.strictMonoOn_positiveOrbitTimeMap` from
       `PaperLib.Analysis.PlanarHamiltonian.PositiveTimeMap`.
    2. In `MainTheorems.lean` (`teospec`), $n(\mathcal{L}) = 1$ is proved from the variational
       second-variation bound (`lemamin_converse` and `linearizedHillForm_self_neg`), while
       $\theta < 0$ is proved directly in `chicone_lyapunov_lt_zero` via a Chicone-style
       Wronskian/Lyapunov identity using `ODE.acpConvexityF_pos` from
       `PaperLib.Analysis.PlanarHamiltonian.TurningBranch` (the Chicone–Yagasaki convexity
       criterion for planar Hamiltonian centers). Then `specprop_pos` yields $z(\mathcal{L}) = 1$
       and $\ker(\mathcal{L}) = \mathrm{span}\{\varphi'\}$, which in turn yields
       `1 ∈ range(ℒ)` and `φ^{k-1} ∈ range(ℒ)` unconditionally.
  - This substitution preserves the exact statements of Theorem 1.1 (`mainT`, `mainT_neg`),
    Lemma 3.6 (`lemamin`), Lemma 3.7 (`teospec`), and Lemmas 3.3–3.4 while replacing the broken
    positive-wave proof steps with a complete, `sorry`-free Chicone–Yagasaki proof from
    `PaperLib.Analysis.PlanarHamiltonian`.

### Additional Source Typography Note (Section 3, lines 355 and 362)

In `PeriodDerivative.lean`, the proof of Lemma 3.2 notes a canceling pair of sign typos
in `monot-per-map3-ip.tex` (lines 355 and 362): differentiating
$\mathcal{E}(\varphi(0), 0) = B$ with respect to $B$ yields $-\varphi''(0)\,\partial_B \varphi(0) = 1$,
so $\partial_B \varphi(0) = -1/\varphi''(0)$ (printed as $1/\varphi''(0)$) and
$\bar{y} = +\partial_B \varphi$ (printed as $\bar{y} = -\partial_B \varphi$). The two minus signs
cancel, so the target identity $\partial L / \partial B = -\theta$ holds verbatim.

## Source & Attribution

- **Title**: *Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*
- **Author(s)**: Fábio Natali, Giovana Alves
- **Copyright**: Copyright © 2024 Fábio Natali, Giovana Alves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07561 (`arXiv:2212.07561v4`); DOI: https://doi.org/10.1007/s00605-024-01969-9; Monatshefte für Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

The formalization covers Sections 1–3 of `arXiv:2212.07561v4` (`monot-per-map3-ip.tex`) and the
phase portraits in `fig1.jpeg` and `fig2.jpeg`:
- Planar Hamiltonian setup, energy first integral, explicit positive and negative homoclinic
  separatrices (`\pm \widetilde{\varphi}` with all derivatives decaying as $x \to \pm\infty$),
  positive periodic orbits ($k > 1$, $(1 - k)/(2(k + 1)) < B < 0$), odd-power negative periodic
  orbits around $(-1, 0)$ (odd $k > 1$, $(1 - k)/(2(k + 1)) < B < 0$), and sign-changing zero-mean
  periodic orbits (odd integer $k > 1$, $B > 0$), including exact turning points, quadrature
  period formulas, endpoint asymptotics, and classification up to translation.
- Floquet monodromy formula $\partial L / \partial B = -\theta$ via implicit differentiation of
  the period-boundary equation.
- Constrained $H^1_{\mathrm{per}}([0, L])$ variational minimization (Lemma 3.6, `lemamin`) for
  positive periodic waves, including $C^\infty$ regularity via ODE bootstrap.
- Range characterization of the linearized Hill operator $\mathcal{L} = -\partial_x^2 + 1 - k\varphi^{k-1}$
  ($1 \in \mathrm{range}(\mathcal{L})$ and $\{\varphi^{k-1}, \varphi^k\} \subset \mathrm{range}(\mathcal{L})$),
  Morse index and nullity bounds ($n(\mathcal{L}), z(\mathcal{L})$), and strict monotonicity of
  the period map (Theorem 1.1 `mainT`, plus the negative-orbit counterpart `mainT_neg`):
  $\partial L / \partial B < 0$ for the sign-changing family (via the paper's Floquet-spectral
  proof) and $\partial L / \partial B > 0$ for the positive and negative single-well families
  (via the Chicone–Yagasaki `PaperLib.Analysis.PlanarHamiltonian` proof replacing the broken
  Part (ii) steps).

Statement discrepancies and proof-method substitutions identified during formalization (the
positive-orbit limiting period at $(1, 0)$ for $k \neq 2$, the value of the constrained variational
infimum $\nu$ in Lemma 3.6 (`lemamin`), the symmetry/zero-mean argument for positive waves in
Lemma 3.3 together with the $k=2$ companion integral identity, and the Chicone–Yagasaki library
proof replacing the broken Part (ii) steps in Lemmas 3.6–3.7) are documented with proved
counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib.Analysis.PlanarHamiltonian.*` (`Basic`, `Quadrature`, `TurningBranch`,
  `PositiveTimeMap`, `SymmetricModes`, `HomoclinicOrbit`, `Classification`):
  Planar Hamiltonian first-integral setup, turning-point branches, quadrature period maps,
  orbit classification up to shift, and the Chicone–Yagasaki monotonicity and convexity machinery
  (`ODE.strictMonoOn_positiveOrbitTimeMap`, `ODE.acpConvexityF_pos`) used in `PlanarBase.lean`,
  `PlanarOrbits.lean`, `VariationalConverse.lean`, and `MainTheorems.lean`.
- `PaperLib.Analysis.Sobolev.PeriodicReal.Basic`: Real periodic $L^2_{\mathrm{per}}([0, L])$ and
  integer-order Sobolev Hilbert spaces $H^m_{\mathrm{per}}([0, L])$ on `AddCircle L`, Parseval
  bridge to `TauCeti.CircleSobolev`, translation isometry, and integration by parts.
- `PaperLib.Analysis.Sobolev.PeriodicReal.Embedding`: Continuous embedding
  $H^m_{\mathrm{per}}([0, L]) \hookrightarrow C(\mathbb{R}/L\mathbb{Z})$ ($m \ge 1$), compact
  embeddings $H^1_{\mathrm{per}} \hookrightarrow C$ and $H^1_{\mathrm{per}} \hookrightarrow L^2$,
  modulus contraction $u \mapsto |u|$, periodic gluing, and classical $C^2$ elliptic regularity.
- `PaperLib.Analysis.ODE.Hill.FloquetMonodromy`: Picard–Lindelöf well-posedness for
  $-u'' + Q u = 0$, Wronskian constancy, Floquet monodromy shift $\theta$, Sturm separation on
  $[0, L]$, and Picone's identity / Dirichlet nodal rigidity.
- `PaperLib.Analysis.ODE.Hill.Spectrum`: Self-adjoint periodic Hill operator
  $\mathcal{P} = -\partial_x^2 + Q$, bilinear form $\mathcal{B}_Q$, Lax–Milgram shifted
  resolvent, orthonormal $C^2$ eigenbasis, discrete spectrum $\lambda_n \to +\infty$, and Fredholm
  alternative $\mathrm{range}(\mathcal{P}) = \ker(\mathcal{P})^\perp$.
- `PaperLib.Analysis.ODE.Hill.SpectralIndex`: Courant–Fischer min-max inequalities, Morse
  index $n(\mathcal{P})$, nullity bound $z(\mathcal{P}) \le 2$, positivity criteria, and unitary
  spatial translation invariance of $(n(\mathcal{P}), z(\mathcal{P}))$.
- `PaperLib.Analysis.ODE.Hill.OscillationBounds`: Ground-state strict simplicity and
  nonvanishing, glued quadratic-form identities, and two-zero periodic kernel Morse index bounds
  ($1 \le n(\mathcal{P}) \le 2$).
- `PaperLib.Analysis.ODE.Hill.FloquetInertia`: Neves' Floquet inertia theorem relating the
  sign of $\theta$ to $(n(\mathcal{P}), z(\mathcal{P}))$, and constant-potential spectral
  benchmarks.

### `Papers/arxiv_2212_07561/` Modules

- `Papers/arxiv_2212_07561/PlanarBase.lean`: Sections 1–2 nonlinear ODE, energy first integral,
  planar Hamiltonian system, homoclinic separatrix (`homoclinicWave`), positive periodic family
  ($k > 1$, $(1 - k)/(2(k + 1)) < B < 0$), classification up to shift, endpoint limits, and
  positive-limit counterexamples (Note 1).
- `Papers/arxiv_2212_07561/PlanarOrbits.lean`: Section 2 sign-changing zero-mean periodic family
  (odd $k > 1$, $B > 0$), odd-$k$ negation symmetry, negative homoclinic lobe (`-homoclinicWave`),
  negative periodic orbits around $(-1, 0)$ (`negPeriodicProfile`), classification up to shift,
  quadrature formulas, and asymptotic limits.
- `Papers/arxiv_2212_07561/PeriodDerivative.lean`: Lemma 3.2 ($\partial L / \partial B = -\theta$)
  for both the positive and sign-changing periodic families.
- `Papers/arxiv_2212_07561/VariationalMinimization.lean`: Section 3 constrained variational
  minimization problem (Eqs. (3.9)–(3.10)), $C^\infty$ bootstrap regularity
  (`contDiff_infty_of_isPowerWaveSol_of_pos`), and forward theorem of Lemma 3.6 (`lemamin`,
  `lemamin_forward`: existence, positivity, $C^\infty$ smoothness, rescaled ODE solution, and
  second-variation nonnegativity).
- `Papers/arxiv_2212_07561/LinearizedRange.lean`: Linearized operator $\mathcal{L}$, variation of
  parameters, range lemmas (Lemmas 3.3–3.4), sign-comparison integral, and constrained infimum
  counterexample (Note 2).
- `Papers/arxiv_2212_07561/VariationalConverse.lean`: Converse of Lemma 3.6 (`lemamin`,
  `lemamin_converse`: constrained minimizer characterization and nonnegative second variation for
  positive non-constant periodic solutions via `ODE.strictMonoOn_positiveOrbitTimeMap`) and
  strict monotonicity of `posPeriodMap`.
- `Papers/arxiv_2212_07561/SpectralInertia.lean`: Floquet spectral inertia Lemma 3.1
  (`specprop_pos`, `specprop_signChanging`), kernel-span characterization, and sign-changing
  spectral/monotonicity Lemma 3.5 (`condzero`).
- `Papers/arxiv_2212_07561/MainTheorems.lean`: Positive-wave and negative-wave
  spectral/monotonicity Lemma 3.7 (`teospec`, `teospec_of_isPowerWaveSol`,
  `teospec_of_isPowerWaveSol_neg` using `ODE.acpConvexityF_pos`), unconditional positive-wave
  range lemmas (Lemmas 3.3–3.4), Theorem 1.1 (`mainT`, `mainT_neg`: $\partial L / \partial B < 0$
  for sign-changing waves and $\partial L / \partial B > 0$ for positive/negative single-well
  waves), and positive-wave symmetry/companion-integral theorems (Note 3).
