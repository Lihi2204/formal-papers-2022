# Waves over a Periodic Progressive Modulation (`arxiv-2211.06294`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Waves over a periodic progressive modulation: A python tutorial*
- **Author(s)**: Hussein Nassar, Andrew N. Norris, Guoliang Huang
- **Copyright**: Copyright © 2022 Hussein Nassar, Andrew N. Norris, Guoliang Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06294 (`arXiv:2211.06294v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical theory of one-dimensional spring-mass chains and
continuous media subject to periodic progressive space-time modulations from `arXiv:2211.06294v1`
(`main.tex`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

Every mathematical derivation, ODE/PDE transformation, spectral theorem, symplectic integration
property, continuum limit, dispersion shearing formula, acoustic speed characterization, and
Willis coupling result in Sections 1–4 of `main.tex` is formalized. (The source chapter also
includes illustrative Python code listings `listing1.pygtex`–`listing4.pygtex` and numerical
simulation/contour figures `transitions.pdf`, `symptoms.png`, `symptomsCont.png`.)

All declarations live in `namespace Papers.arxiv_2211_06294` and are re-exported by
`Papers/arxiv_2211_06294.lean`.

## Formalization Notes

Five minor mathematical slips in `arXiv:2211.06294v1` (`main.tex`)
are documented below, each accompanied by a compiling counterexample on genuine carriers and a
proved sharp repair under standard Lean axioms in `namespace Papers.arxiv_2211_06294`:

1. **Sign/transpose of the unit-cell shift in the Bloch eigenvalue condition** (`main.tex:433-458`,
   Section 3.4, display before , `arXiv:2211.06294v1`):
   With the cyclic shift matrix $S$ defined in `main.tex:374` by $(S u)_n = u_{n-1}$ (and block
   lift $\mathbf{S} = \mathrm{diag}(S, S)$), imposing $\mathbf{S}^Z \varphi(0) = Q \varphi(0)$ yields
   $u_{n+Z} = Q^{-1} u_n$ rather than $u_{n+Z} = Q u_n$. On the positive constant chain $Z = 1$,
   $\texttt{c} = 3$, $m \equiv 1$, $k \equiv 1$, $\tau = 2\pi/3$, and $Q = e^{2\pi i / 3}$,
   `Papers.arxiv_2211_06294.erratum1_counterexample` (`FloquetBloch.lean`) shows that an
   explicit simultaneous eigenvector $\varphi_0 \neq 0$ of $\mathbf{S}^Z$ and
   $\mathbf{S}^\top \mathbf{m}$ violates $u_Z(0) = Q u_0(0)$ and $T$-periodicity of
   $\tilde{u}_0(t)$. Replacing $\mathbf{S}^Z$ with $(\mathbf{S}^\top)^Z$ gives the exact
   equivalence (`Papers.arxiv_2211_06294.phaseShift_transpose_pow_eig_iff_bloch`) and restores
   $T$-periodicity (`Papers.arxiv_2211_06294.blochEnvelope_periodic_and_wave`).

2. **Stress definition in the first-order spatial system** (`main.tex:586`, Section 4.3,
   `arXiv:2211.06294v1`):
   Rewriting the spatial ODEs of `main.tex:574-577` as the first-order stress-velocity system of
   `main.tex:588-591` requires $\sigma = k u'$ rather than $\sigma = k u$. On $k \equiv 1$,
   $\rho \equiv 1$, $c = 0$, $\Omega = 1$ with $u(x) = e^{i x}$, $p(x) = -i e^{i x}$,
   `Papers.arxiv_2211_06294.erratum2a_counterexample` (`FictitiousGauge.lean`) verifies that
   $\sigma = k u$ fails both stress-velocity ODEs while $\sigma = k u'$ satisfies them, yielding the
   exact bijection `Papers.arxiv_2211_06294.spatialModSolEquivStressVelSol`.

3. **Supersonic sign of fictitious sound speed and impedance** (`main.tex:648-650`, Section 4.3,
   `arXiv:2211.06294v1`):
   In the supersonic regime $|c| > s$ where $\bar{k} < 0$ and $\bar{\rho} < 0$, the real principal
   square root is $\sqrt{\bar{k}/\bar{\rho}} = |s^2 - c^2|/s = (c^2 - s^2)/s > 0$ rather than
   $s - c^2/s < 0$, and $\bar{\rho}\sqrt{\bar{k}/\bar{\rho}} = -z \neq z$.
   `Papers.arxiv_2211_06294.erratum2b_counterexample` (`ModulatedInstability.lean`) witnesses this
   on $k \equiv 1$, $\rho \equiv 1$, $c = 2$; the global identity
   `Papers.arxiv_2211_06294.sqrt_fictitiousStiff_div_fictitiousDensity` and the subsonic identity
   `Papers.arxiv_2211_06294.sqrt_fictitiousStiff_div_fictitiousDensity_subsonic` (`|c| < s`)
   formalize the sharp statement.

4. **Missing square root in the unmodulated effective sound speed $\hat{s}_o$** (`main.tex:692`,
   Section 4.5, `arXiv:2211.06294v1`):
   Setting $c = 0$ in `main.tex:677` gives $\hat{s}_o^2 = 1 / (\langle \rho \rangle \langle 1/k \rangle)$,
   so $\hat{s}_o = 1 / \sqrt{\langle \rho \rangle \langle 1/k \rangle}$ rather than
   $1 / (\langle \rho \rangle \langle 1/k \rangle)$.
   `Papers.arxiv_2211_06294.erratum3_counterexample` (`AcousticCovariance.lean`) witnesses this on
   $\rho \equiv 4$, $k \equiv 1$, $L = 1$, and `Papers.arxiv_2211_06294.effectiveSoundSpeed₀`
   recovers $s_\pm(0) = \pm \hat{s}_o$ and the $O(c)$ covariance derivative
   `Papers.arxiv_2211_06294.hasDerivAt_modulatedAcousticPlus_zero` /
   `Papers.arxiv_2211_06294.hasDerivAt_modulatedAcousticMinus_zero`.

5. **Non-existence of sign flip / co-propagation as $c \to \min s$ for constant-impedance smooth media**
   (`main.tex:694-695`, Section 4.5, `arXiv:2211.06294v1`):
   For a $C^\infty$, $2\pi$-periodic positive profile with nonconstant sound speed and constant
   unit impedance ($k(x) = 2 + \cos x$, $\rho(x) = (2 + \cos x)^{-1}$, $s(x) = 2 + \cos x$,
   $\min s = 1$, $z(x) \equiv 1$), `Papers.arxiv_2211_06294.erratum4_counterexample`
   (`CriticalModulation.lean`) proves that `fictitiousAcousticSpeed` converges to $0$ as $c \to 1^-$,
   yet $s_-(c) \le -1 < 0$ for every $c \in [0, 1)$, never changing sign or approaching $c$. The
   sharp conditions are formalized in `Papers.arxiv_2211_06294.modulatedAcousticMinus_eq_zero_iff`,
   `Papers.arxiv_2211_06294.modulatedAcousticMinus_pos_iff`, and
   `Papers.arxiv_2211_06294.copropagation_const_soundSpeed`.

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `ModulatedChain.lean` | §1, §3.0–3.2 | Chain matrices (`compatMatrix`, `massMatrix`, `stiffMatrix`, `chainMatrix`), `IsChainSol`, progressive modulation `progMod`, `chainFund`, `chainMonodromy`, Jacobi Wronskian (`det = 1`), symplecticity, eigenvalue pairing, and unit-circle stability |
| `Mathieu.lean` | §2.0–2.2 | Driven oscillator rescaling to Mathieu's equation (`eq:Mathieu`), `mathieuFund`, `mathieuMonodromy`, Wronskian conservation, boundedness/power-boundedness equivalences, eigenvalue configurations, Jordan linear growth, trace stability trichotomy, and unmodulated benchmarks |
| `SymplecticIntegrators.lean` | §1, §3.2 | Newton's constant-chain equation, `chainHamiltonian` and separability, `symplecticEulerStep` / `symplecticEulerMatrix` symplecticity and order-1 consistency, and the 3-stage 6th-order Gauss–Legendre tableau `gl6Tableau` |
| `ReducedMonodromy.lean` | §3.3–3.4 | Cyclic shift `shiftMatrix` and block lift `phaseShift`, `IsProgCovariant`, reduced monodromy factorization `𝐌 = 𝐒^Z (𝐒ᵀ 𝐦)^Z`, progressive eigenmode profiles, and simultaneous eigenvectors |
| `FloquetBloch.lean` | §3.4 | Bloch shift transpose counterexample (`erratum1_counterexample`) and `(𝐒ᵀ)^Z` repair, `blochEnvelope` `(T, Z)`-periodicity, and Fourier-series `dispersionLocus` |
| `BlochMatrices.lean` | §3.5 | Complex `2Z × 2Z` unit-cell Bloch compatibility, stiffness, chain, and shift matrices, `J`-unitarity, and progressive covariance |
| `BlochPropagators.lean` | §3.5 | Unit-cell Bloch fundamental propagator, full and reduced monodromies, `J`-unitarity along trajectories, power factorization, and spatial embedding intertwining |
| `BlochSpectral.lean` | §3.5 | Bloch eigenspace equivalence, direct-sum decomposition, characteristic polynomial factorization over `c`-th roots of unity, and full-chain vs unit-cell spectral equivalence |
| `Reciprocity.lean` | §3.6 | Homogeneous sine dispersion (`homDispersionFreq`), `Z`-branch folding, and time-independent chain reciprocity (`Q ↔ Q*`) |
| `NonReciprocity.lean` | §3.6 | Breakdown of solution time-reversal invariance and spectral non-reciprocity (`charpoly` asymmetry under `Q ↔ Q*`) on a progressively modulated chain |
| `ContinuumDefs.lean` | §4.3–4.5 | Shared continuum definitions: `localSoundSpeed`, `localImpedance`, `cellAvg`, `fictitiousStiff`, `fictitiousDensity`, `shearedFreq`, `shearedWavenumber`, and real specializations |
| `ContinuumLimit.lean` | §4.1–4.2 | Discrete differential operator `discreteDiffMatrix`, lattice derivative convergence, `O(τ)` expansion of `reducedMonodromy`, drift eigenvalue problems (`eq:sneq0`, `eq:s=0`), and `IsWavePDESol` ↔ `IsSpatialModSol` equivalence (`1=4`) |
| `FictitiousGauge.lean` | §4.3 | Stress-velocity system `IsStressVelSol`, counterexample to `σ = k u` (`erratum2a_counterexample`) and `σ = k u'` repair, phase-gauge bijection `fictitiousSolEquiv` (`eq:change1`, `1=2`), and time-dependent reconstruction (`1=3`) |
| `ModulatedInstability.lean` | §4.3 | Floquet–Bloch dispersion shearing (`eq:main`), complex-`(Q, Ω)` instability witness (`exists_stable_fictitious_unstable_modulated`), supersonic sign counterexample (`erratum2b_counterexample`), and subsonic speed/impedance invariance |
| `ShearedGroupVelocity.lean` | §4.4 | Unit-cell integral helpers, `shearedGroupVel`, chain-rule `HasDerivAt` group velocity formulas, and parity-breaking identity |
| `ModulatedSoundSpeeds.lean` | §4.5 | `fictitiousAcousticSpeed` (`ŝ`), `effectiveSoundSpeed₀` (`ŝ₀`), modulated acoustic speeds `s_±`, Cauchy–Schwarz bounds, and subsonic denominator positivity |
| `AcousticCovariance.lean` | §4.5 | Counterexample to un-rooted `ŝ_o` (`erratum3_counterexample`), `cellCovariance`, `O(c)` derivative expansion of `s_±` at `c = 0`, and slow-modulation correlation/anti-correlation signs |
| `CriticalModulation.lean` | §4.5 | Exact critical-speed characterizations for `s_- = 0` and `0 < s_-`, constant sound-speed co-propagation (`c_crit = s₀ / √(⟨z⟩ ⟨1/z⟩)`), and smooth unit-impedance counterexample (`erratum4_counterexample`) |
| `WillisCoupling.lean` | §4.4–4.5 | Heterogeneous non-parity witness, `willisWaveOperator`, plane-wave dispersion equivalence, and necessity of nonzero Willis coupling `W ≠ 0` |
