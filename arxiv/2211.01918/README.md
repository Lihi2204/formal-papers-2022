# Dynamic Observer for Infinite-Dimensional Vibrating Flexible Structures (`arXiv:2211.01918v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor typographical and boundary-case discrepancies identified in `root.tex` (`arXiv:2211.01918v2`) during formalization, together with compiling Lean counterexamples and amended statements.

---

### 1. Inner Denominator in the Resolvent Kernel Block $R^2_{ji}$ (Section IV, line 347)

- **Source location**: `root.tex`, Section IV, line 347.
- **Note**: The displayed entry $R^2_{ji}$ of $\mathrm{Res}(\hat A)$ prints $\lambda^2 + \omega_j^2$ in the inner denominator:
  $$R^2_{ji} = \frac{1}{\lambda^2 + \omega_j^2}\left(\frac{\lambda\omega_i}{\lambda^2 + \omega_j^2} \sum_{s,p=1}^r \gamma_s M^{-1}_{sp} c_{sj} c_{pi} - \omega_j \delta_{ji}\right),$$
  whereas substituting $\phi_s$ into equation (9) (lines 324 and 332) yields $\lambda^2 + \omega_i^2$ in the inner denominator:
  $$R^2_{ji} = \frac{1}{\lambda^2 + \omega_j^2}\left(\frac{\lambda\omega_i}{\lambda^2 + \omega_i^2} \sum_{s,p=1}^r \gamma_s M^{-1}_{sp} c_{sj} c_{pi} - \omega_j \delta_{ji}\right).$$
- **Lean counterexample**: `Papers.arxiv_2211_01918.printedResolventBlockR2_ne_resolventBlockR2_witness` in `Papers/arxiv_2211_01918/ErrorResolvent.lean` shows that for $\omega_j = j + 1$, $c_{0j} = (j + 1)^{-1}$, $\gamma_0 = 1$, and $\lambda = 1$, `printedResolventBlockR2` differs from the true kernel `resolventBlockR2` at $(j, i) = (0, 1)$, so the printed kernel formula does not match the first coordinate of $(\hat A - \lambda I)^{-1} \bar e$.
- **Amended formalization**: `resolventBlockR2` and the left/right resolvent inverse identities `errorOperator_sub_smul_errorResolventOp` and `errorResolventOp_errorOperator_sub_smul` in `Papers/arxiv_2211_01918/ErrorResolvent.lean`.

---

### 2. Placement of the Diagonal $+2$ Term in the Hilbert–Schmidt Bound (10) (Section IV, line 372)

- **Source location**: `root.tex`, Section IV, equation (10), line 372.
- **Note**: Equation (10) writes the upper bound on $\|\mathrm{Res}(\hat A)\|^2$ as
  $$2\sum_{j,i=1}^\infty \frac{1}{\omega_j^2}\left(\frac{1}{\omega_i^2}\left(\sum_{s,p=1}^r \gamma_s M^{-1}_{sp} c_{sj} c_{pi}\right)^2 + 2\right),$$
  placing the constant $+2$ inside the double sum over $(j, i)$. Because $\sum_{i=1}^\infty 2/\omega_j^2$ diverges for every $j \ge 1$, the double series as typeset is infinite; each of the two block columns contributes a diagonal term $\sum_{i=1}^\infty \frac{\lambda^2 + \omega_j^2}{(\lambda^2 + \omega_j^2)^2} \delta_{ji} = \frac{1}{\lambda^2 + \omega_j^2} \le \frac{1}{\omega_j^2}$, which sums over $i$ first to place $+2$ inside the outer $j$-sum rather than inside the inner $i$-sum.
- **Lean counterexample**: `Papers.arxiv_2211_01918.not_summable_printed_erres_est_inner` in `Papers/arxiv_2211_01918/TrajectoryPrecompactness.lean` proves that for any $\omega_j > 0$, `fun _ : ℕ ↦ 2 / (ω j) ^ 2` is not summable.
- **Amended formalization**: `hilbertSchmidtNorm_sq_errorResolventOp_le` and `isCompactOperator_errorResolventOp` in `Papers/arxiv_2211_01918/TrajectoryPrecompactness.lean` establish the finite bound
  $$\|\mathrm{Res}(\hat A)\|_{\mathrm{HS}}^2 \le 2\sum_{j=1}^\infty \frac{1}{\omega_j^2}\left(\sum_{i=1}^\infty \frac{1}{\lambda^2 + \omega_i^2}\left(\sum_{s,p=1}^r \gamma_s M^{-1}_{sp} c_{sj} c_{pi}\right)^2 + 2\right) < \infty.$$

---

### 3. Sign in the Characteristic Determinant $\Delta(\omega)$ (Section VI, lines 456–461)

- **Source location**: `root.tex`, Section VI, equation (15), lines 456–461.
- **Note**: Inside the $\frac{\varkappa}{4 E I \mu^5}$ term of $\Delta(\omega)$, the hyperbolic-sine bracket is printed as
  $$(\cosh \mu l - \cosh \mu(l - 2l_0))\sin \mu l - (\cos \mu(l - 2l_0) + \cos \mu l)\sinh \mu l,$$
  with a $+$ sign before $\cos \mu l \sinh \mu l$. Expanding the determinant of the jump/boundary conditions (14) gives a $-$ sign:
  $$(\cosh \mu l - \cosh \mu(l - 2l_0))\sin \mu l - (\cos \mu(l - 2l_0) - \cos \mu l)\sinh \mu l.$$
- **Lean counterexample**: `Papers.arxiv_2211_01918.printedBeamCharDet_midpoint_counterexample` in `Papers/arxiv_2211_01918/BeamSpectralCore.lean` proves that for the midpoint-attached beam (`midpointBeamParams 1 one_pos`, $l = 2$, $l_0 = 1$, $\rho = E = I = m = \varkappa = 1$) and $\omega = \pi^2$ ($\mu = \pi$), $W(x) = \sin(\pi x)$ is a nonzero eigenfunction of (14) (`IsBeamEigenfunction`), so the true determinant vanishes (`beamCharDet (midpointBeamParams 1 one_pos) (π ^ 2) = 0`), whereas `printedBeamCharDet (midpointBeamParams 1 one_pos) (π ^ 2) ≠ 0`.
- **Amended formalization**: `beamCharDet` in `Papers/arxiv_2211_01918/BeamSpectralCore.lean` and the exact spectral-characteristic equivalence `beamCharDet_eq_zero_iff_exists_eigenfunction` in `Papers/arxiv_2211_01918/BeamSpectral.lean`.

---

### 4. Eigenspace Simplicity at Doubly Resonant Attachment Coordinates (Section VI, lines 465 and 475)

- **Source location**: `root.tex`, Section VI, lines 465 and 475.
- **Note**: Section VI states (citing [ZK2021], [KZB2021]) that all roots of (15) are simple and assigns a single eigenfunction $W_j(x)$ to each $\omega_j^2$. Whenever $\sin(\mu l_0) = 0$ and $\sin(\mu(l - l_0)) = 0$ simultaneously (which occurs at resonant modes when $l_0 / l \in \mathbb{Q}$), the eigenspace of (14) at $\omega^2$ has dimension $2$ rather than $1$.
- **Lean counterexample**: `Papers.arxiv_2211_01918.doubleRoot_eigenfunction_dim_two_counterexample` in `Papers/arxiv_2211_01918/BeamSpectralOrthogonality.lean` constructs two linearly independent eigenfunctions `W₁` and `W₂` for a midpoint-attached beam (`midpointBeamParams`, $l = 2$, $l_0 = 1$) at $\omega = 4\pi^2$ ($\mu = 2\pi$).
- **Amended formalization**: `beamEigenfunction_unique_up_to_smul` in `Papers/arxiv_2211_01918/BeamSpectralOrthogonality.lean` proves one-dimensional eigenspace simplicity whenever $\neg(\sin(\mu l_0) = 0 \wedge \sin(\mu(l - l_0)) = 0)$, and `nonresonant_of_irrational_ratio` in `Papers/arxiv_2211_01918/FlexibleBeam.lean` shows that this non-resonance condition holds for every $\omega > 0$ whenever $l_0 / l$ is irrational.

## Source & Attribution

- **Title**: *A Dynamic Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures*
- **Author(s)**: Alexander Zuyev, Julia Kalosha
- **Copyright**: Copyright © 2022 Alexander Zuyev, Julia Kalosha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01918v2 (`arXiv:2211.01918v2`); DOI: https://doi.org/10.23919/ECC57647.2023.10178223; Published (math.OC, DOI `10.23919/ECC57647.2023.10178223`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, assumptions, lemmas, theorems, modal projections, finite-dimensional truncations, and analytical benchmark parameter properties of `root.tex` (`arXiv:2211.01918v2`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Sections II–III (`HamiltonianSystem.lean`)**: The modal Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R}) \times \ell^2(\mathbb{N}, \mathbb{R})$, skew-symmetric generator $A$ with domain $D(A)$, bounded finite-rank actuator and sensor operators $B$ and $C$, $m$-dissipativity and Lumer–Phillips $C_0$-semigroup generation (**Lemma 1**), explicit modal rotation group formula, Luenberger observer design with gain operator $F$, mild and classical Duhamel decoupling of the observation error $e(t) = z(t) - \bar z(t)$, and Lyapunov energy dissipation identities.
- **Section IV (`ErrorResolvent.lean`, `TrajectoryPrecompactness.lean`)**: Explicit construction of the finite-dimensional Sherman–Morrison–Woodbury matrix $M(\lambda)$ and the bounded resolvent $\mathrm{Res}(\hat A) = (\hat A - \lambda I)^{-1}$ on $H$, Hilbert–Schmidt norm upper bound under $\sum_{i=1}^\infty \omega_i^{-2} < \infty$ (Assumption 2), operator compactness of $\mathrm{Res}(\hat A)$, and precompactness of positive semitrajectories of the error dynamics via the Dafermos–Slemrod criterion (**Lemma 2**).
- **Section V (`TrajectoryPrecompactness.lean`)**: Equivalence between triviality of $\exp(tA)$-invariant subspaces in $\ker C$ (Assumption 3) and nonvanishing modal output columns (Assumption 4) for strictly increasing positive frequencies (Assumption 1), Lyapunov functional $\mathcal{W}(e) = \|e\|_H^2$, LaSalle invariance, global asymptotic stability of the trivial error equilibrium (**Theorem 1**), and norm convergence $\|z(t) - \bar z(t)\| \to 0$ as $t \to +\infty$ for mild plant–observer trajectories.
- **Section VI (`BeamSpectralCore.lean`, `BeamSpectral.lean`, `BeamSpectralOrthogonality.lean`, `BeamEigenfreq.lean`, `ExponentialIndependence.lean`, `BeamModalProjection.lean`, `FlexibleBeam.lean`)**: Fourth-order Euler–Bernoulli flexible beam with an attached spring-supported point mass at $l_0 \in (0, l)$, exact equivalence between positive roots of the characteristic determinant $\Delta(\omega) = 0$ and existence of nonzero eigenfunctions, $\tilde H$-orthogonality, non-resonant eigenspace simplicity, Cauchy–Schwarz strip monotonicity and $O(\sqrt{\Omega})$ root counting, asymptotic frequency growth $\omega_j \ge c(j+1)^2$, zero upper uniform frequency density, unconditional finite-horizon $L^2[0, \tau]$ linear independence of $\{e^{\pm i \omega_j t}\}$ and $\{\cos(\omega_j t), \sin(\omega_j t)\}$ (**Lemma 3**), Hamilton's variational equation and infinite-dimensional modal Galerkin projection, global asymptotic stability of the flexible-beam observer (**Theorem 2**), and nodal/non-resonance criteria at $l_0$.
- **Section VII (`TruncatedConvergence.lean`, `FlexibleBeam.lean`)**: $N$-mode Galerkin truncations of the plant, observer, and error dynamics, finite-horizon trigonometric observability, uniform exponential decay of every $N$-mode truncated error system, formal definitions of the simulation initial state $\Delta_j(0) = \delta_j(0) = \frac{1}{j\omega_j}$, sensor coordinates $(l_1, l_2, l_3, l_4)$, and mechanical benchmark parameters ($l = 1.875$, $l_0 = 1.378$), and proof that the hub sensor output $W_j(l_0)$ is nonzero for all modes $j \le 935$ (covering $N = 6, 16, 40$). The Maple numerical trajectory plots in Figures 1–3 are illustrative numerical visualizations rather than formal theorems.

## Module Structure

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_01918.lean` | All | Umbrella export of all modules in `Papers.arxiv_2211_01918` |
| `Papers/arxiv_2211_01918/HamiltonianSystem.lean` | Sections II–III | `StateSpace`, `hamiltonianOperator`, `isMDissipative_hamiltonianOperator`, `hamiltonianOperator_generation_and_inverse` (Lemma 1), `errorSemigroup`, `plant_sub_observer_eq_errorSemigroup` |
| `Papers/arxiv_2211_01918/ErrorResolvent.lean` | Section IV | `resolventMatrixM`, `isUnit_resolventMatrixM`, `errorResolventOp`, `errorOperator_sub_smul_errorResolventOp`, `resolventBlockR1`–`resolventBlockR4` |
| `Papers/arxiv_2211_01918/ExponentialIndependence.lean` | Section VI | `freqCount`, `HasZeroUpperFrequencyDensity`, `linearIndependent_signedExpIccLp`, `linearIndependent_cosSinIccLp`, `eq_zero_of_lp_tsum_cos_sin_eq_zero` |
| `Papers/arxiv_2211_01918/TrajectoryPrecompactness.lean` | Sections IV–V | `hilbertSchmidtNorm_sq_errorResolventOp_le`, `isCompactOperator_errorResolventOp`, `isCompact_closure_errorSemigroup_orbit` (Lemma 2), `isAsymptoticallyStableZero_errorSemigroup` (Theorem 1), `tendsto_plant_sub_observer_zero` |
| `Papers/arxiv_2211_01918/BeamSpectralCore.lean` | Section VI | `BeamParams`, `IsBeamEigenfunction`, `beamMu`, `beamCharDet`, `benchmarkBeamParams`, `midpointBeamParams` |
| `Papers/arxiv_2211_01918/BeamSpectral.lean` | Section VI | `beamEigenfunction_representation`, `beamCharDet_eq_zero_iff_exists_eigenfunction` |
| `Papers/arxiv_2211_01918/BeamSpectralOrthogonality.lean` | Section VI | `tildeHInner`, `tildeHInner_eq_zero_of_ne`, `beamEigenfunction_unique_up_to_smul`, `doubleRoot_eigenfunction_dim_two_counterexample` |
| `Papers/arxiv_2211_01918/BeamEigenfreq.lean` | Section VI | `beamMuDet`, `beamRootSet`, `beamRootSet_ncard_Icc_le`, `beamEigenfreq`, `beamEigenfreq_quadratic_lower_bound`, `hasZeroUpperFrequencyDensity_beamEigenfreq`, `linearIndependent_signedExp_beamEigenfreq`, `linearIndependent_cosSin_beamEigenfreq` (Lemma 3) |
| `Papers/arxiv_2211_01918/BeamModalProjection.lean` | Section VI | `normalizedBeamEigenmode`, `SatisfiesBeamVariationalPrinciple`, `beamVirtualWork_modal_eq_zero_iff_ode`, `beam_modal_ode_iff_first_order` |
| `Papers/arxiv_2211_01918/TruncatedConvergence.lean` | Section VII | `TruncatedStateSpace`, `truncateState`, `truncatedErrorSemigroup`, `exists_exponential_decay_truncatedErrorSemigroup`, `simulationInitialState`, `simulationSensorLocations` |
| `Papers/arxiv_2211_01918/FlexibleBeam.lean` | Sections VI–VII | `isAsymptoticallyStableZero_beamErrorSemigroup` (Theorem 2), `tendsto_beam_plant_sub_observer_zero`, `nonresonant_of_irrational_ratio`, `beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_le` |
