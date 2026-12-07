# Topological Directed Amplification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bikashkali Midya, *Topological directed amplification* (`arXiv:2206.11879v2`, Physical Review A 106, 053513, 2022), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Topological directed amplification*
- **Author(s)**: Bikashkali Midya
- **Copyright**: Copyright © 2022 Bikashkali Midya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11879 (`arXiv:2206.11879v2`); DOI: https://doi.org/10.1103/PhysRevA.106.053513; Physical Review A 106, 053513 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti` (contour winding numbers, Toeplitz Fredholm theory, matrix singular values and operator norms), and `PaperLib` (tridiagonal Toeplitz spectra, Schur triangularization and Henrici bounds, numerical ranges, transient growth, Spijker's resolvent integral inequality, the continuous-time Kreiss matrix theorem, and autonomous ODE trapping/uniqueness).

The formalization covers every analytical definition, construction, equation, and mathematical statement in `manuscript.tex` (`arXiv:2206.11879v2`):

1. **Hatano–Nelson Lattice & Bulk–Boundary Topology (Section II, Eqs. (1)–(2))**:
   - Exact boundary self-commutator `[H_g, H_g†] = 2 sinh(2g) diag(1, 0, …, 0, -1)` (`2 ≤ N`), normality iff `g = 0` (`2 ≤ N`), nonunitary diagonal gauge similarity `H_g S = S H_0`, OBC eigenvalues `2 cos((j+1)π/(N+1)) - iγ`, exponentially localized skin eigenvectors, orthogonality at `g = 0` vs. non-orthogonality for `g ≠ 0` (`2 ≤ N`), PBC spectral ellipse and winding number `W = +1` (`g > 0`) vs. `0` (`g = 0`), and semi-infinite Hardy Toeplitz Fredholm index `+1`.
2. **Dimer Dynamics, Transient Growth Rates & Henrici Departure (Section III, Eqs. (3)–(11))**:
   - Well-posedness and uniqueness of the linear Schrödinger evolution `i ψ̇ = H_g ψ`, closed-form dimer (`N = 2`) spectrum, eigenvectors, eigenvector angle `arccos(tanh g) → 0`, superposition trajectory, power formula `P(t)`, and small-time slope `sinh g - γ`.
   - General `N × N` maximum power envelope `P_max(t) = ‖G(t)‖_{2 → 2}`, spectral ordinate `α(H_g) = -γ` and asymptotic decay rate, exact numerical ordinate `ω(H_g) = 2 sinh|g| cos(π/(N+1)) - γ`, right-hand derivative `lim_{t → 0⁺} (P_max(t) - 1)/t = ω(H_g)` (together with the distinct left-hand limit showing `P_max` is not two-sided differentiable at `0` for `2 ≤ N, g ≠ 0`), exact amplification iff `ω(H_g) > 0`, and Henrici's squared departure from normality `4 (N - 1) sinh^2 g`.
3. **Pseudospectra, Topological Protection, Kreiss Bounds & Optimal Initial States (Sections III–IV, Eqs. (12)–(13), Figs. 1–3)**:
   - Open perturbation characterization of `σ_ε(H_g)`, `ε → 0⁺` convergence to `σ(H_g)`, normal `ε`-ball neighborhood characterization and lossy lower-half-plane containment (`ε ≤ γ`), large-`N` filled-ellipse quasimode inclusion for `σ_ε(H_g)` and upper-half-plane gain protrusion (`0 ≤ γ < 2 sinh g`), topological protection `W(z) = +1` on `σ_ε(H_g)` for small `ε`, the two-sided continuous-time Kreiss bracket `K(H_g) ≤ sup_{t ≥ 0} P_max(t) ≤ e N K(H_g)` for all `γ ≥ 0`, strict amplification whenever `K(H_g) > 1`, attainment of `P_max(t)` via the SVD principal right-singular vector, and uniform exponential decay `P(t) ≤ e^{-γ t} ≤ 1` for left-edge excitation (`0 ≤ g, 0 ≤ γ`).
4. **Group Velocity, Nonlinear Laser Array & Passive PT Lattice (Sections V–VII, Eqs. (14)–(16))**:
   - Floquet–Bloch group velocity `v(k, g) = -2 cosh g sin k`, directional gain/loss sign intervals, maximum leftward speed `2 cosh |g|` at `k = π/2`, and transient time `τ(N, g) = (N - 1) / (2 cosh |g|)`.
   - Smoothness, gauge-weighted energy balance, global forward existence/uniqueness (`γ > 0`), zero-gain linear reduction, gauge equivalence to a rescaled reciprocal array, and exact right-edge-pumped steady-state correspondence with `e^{2 g (N - 1)}` left-edge intensity enhancement for the saturable nonlinear laser array.
   - Nonnormality of `H_{PT}` (`2 ≤ N, κ ≠ 0, γ ≠ 0`), vanishing numerical ordinate `ω(H_{PT}) = 0`, two-sided power envelope `e^{α(H_{PT}) t} ≤ P_max(t) ≤ 1`, and the parity dichotomy separating strict stability `α(H_{PT}) < 0` on even lattices (`2 ≤ N`) from a zero mode `α(H_{PT}) = 0` on every odd lattice (`N = 2m + 1`).

Figures 1–4 in `manuscript.tex` also display finite-difference numerical plots (such as `K(H_{0.4}) ≈ 2.6` and `ω(H_{0.4}) ≈ 0.27` at `N = 25, γ = 0.55`, and `N = 7` laser time-domain simulations); those plotted numerical examples are illustrative visualizations rather than analytical theorems, while all analytical definitions and theorems underlying them are formalized. Five mathematical statement discrepancies identified in the source text are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2206_11879.lean`](Papers/arxiv_2206_11879/): Root module importing all five paper modules.
- [`Defs.lean`](Papers/arxiv_2206_11879/Defs.lean): Canonical definitions and evaluation APIs for the Hatano–Nelson lattice, gauge matrix, spectral/Toeplitz objects, propagator, ordinates, Kreiss constant, group velocity, transient time, laser RHS, and passive PT lattice.
- [`HatanoNelsonLattice.lean`](Papers/arxiv_2206_11879/HatanoNelsonLattice.lean): Section II self-commutator, nonnormality, gauge similarity, OBC spectrum/eigenvectors, skin localization, orthogonality dichotomy, PBC ellipse winding, Toeplitz Fredholm index, and index sign discrepancy.
- [`DimerAndDynamics.lean`](Papers/arxiv_2206_11879/DimerAndDynamics.lean): Section III linear ODE well-posedness, exact `N = 2` dimer analysis, `P_max(t)` asymptotic and initial rates, exact `ω(H_g)`, and Henrici departure from normality.
- [`PseudospectrumKreiss.lean`](Papers/arxiv_2206_11879/PseudospectrumKreiss.lean): Sections III–IV pseudospectra, filled-ellipse quasimodes, topological protection, continuous-time Kreiss bounds, SVD optimal initial state, left-edge non-amplification, and pseudospectral errata.
- [`VelocityLaserPT.lean`](Papers/arxiv_2206_11879/VelocityLaserPT.lean): Sections V–VII group velocity, transient time, global forward nonlinear laser well-posedness and gauge enhancement, and passive PT lattice parity dichotomy.
- [Formalization Notes](#formalization-notes): Source statement discrepancies, counterexample theorems, and sharp repairs.

## Formalization Notes

The following mathematical discrepancies were identified in `manuscript.tex` (`arXiv:2206.11879v2`, Physical Review A 106, 053513, 2022) during formalization:

1. **Semi-infinite Toeplitz Fredholm index sign (`ind H_g = -W`, Section II, Eq. (2), `manuscript.tex:102-106`)**:
   - *Source statement*: For the counterclockwise Bloch dispersion $\sigma^{\mathrm{PBC}}(k) = 2\cos(k - i g) - i\gamma$ ($k \in [0, 2\pi]$) and $g > 0$, the source computes the winding number $\mathcal{W} = +1$ and writes $\mathrm{ind}\, H_g = -\mathcal{W}$.
   - *Discrepancy and repair*: Under Eq. (1) ($[H_g]_{m,n} = e^{-g}\delta_{m-1,n} + e^{g}\delta_{m+1,n} - i\gamma\delta_{m,n}$), the semi-infinite Hardy Toeplitz operator `hatanoToeplitz g γ` on `TauCeti.HardySpace` has continuous symbol $a(t) = e^{-g}e^{2\pi i t} + e^{g}e^{-2\pi i t} - i\gamma = \sigma^{\mathrm{PBC}}(-2\pi t)$. Because the $e^{g}e^{-2\pi i t}$ leftward-shift term dominates for $g > 0$, $a$ winds clockwise (`circleWindingNumber` equals `-1`) around every interior point $z$ of the PBC ellipse, so Gohberg–Krein (`TauCeti.index_continuousToeplitz`) gives $\mathrm{ind}(T_a - z I) = +1 = +\mathcal{W} \ne -1$.
   - *Verified counterexamples and repairs* (`Papers/arxiv_2206_11879/HatanoNelsonLattice.lean`): `erratum_ind_eq_neg_winding_false` (for every $g > 0$, $\gamma \in \mathbb{R}$, and $z = \mathrm{obcEigenvalue}\; 2\; \gamma\; 0 \in \sigma^{\mathrm{OBC}}$, $\mathcal{W}(z) = 1$ while `(hatanoToeplitz g γ - z • 1).index = 1 ≠ -1`), `erratum_ind_hatanoToeplitz_zero_ne_neg_winding` (at $z = 0$ for $|\gamma| < 2\sinh g$), and `index_hatanoToeplitz_sub_of_pos`.

2. **One-sided vs. two-sided derivative of `P_{max}` at `t = 0` (Section III, Eq. (10), `manuscript.tex:161-165`)**:
   - *Source statement*: Writes $\lim_{t \to 0} \frac{d}{dt} \mathcal{P}_{\max}[H_g](t) = \omega(H_g)$.
   - *Discrepancy and repair*: Along forward time $t \to 0^+$, the right-hand slope equals $\omega(H_g) = 2\sinh|g|\cos(\pi/(N+1)) - \gamma$ (`tendsto_maxPower_sub_one_div_nhdsGT`). However, on two-sided neighborhoods of $t = 0$, the left-hand difference-quotient limit as $t \to 0^-$ is $-2\sinh|g|\cos(\pi/(N+1)) - \gamma$ (`tendsto_maxPower_sub_one_div_nhdsLT`), which differs from $\omega(H_g)$ for every $N \ge 2$ and $g \ne 0$; thus $\mathcal{P}_{\max}[H_g]$ is not two-sided differentiable at $t = 0$.
   - *Verified counterexample and repairs* (`Papers/arxiv_2206_11879/DimerAndDynamics.lean`): `not_differentiableAt_maxPower_zero` (`2 ≤ N`, `g ≠ 0`), `tendsto_maxPower_sub_one_div_nhdsGT`, and `tendsto_maxPower_sub_one_div_nhdsLT`.

3. **Closed vs. open perturbation ball in the pseudospectrum definition (Section III, Eq. (12), `manuscript.tex:174-177`)**:
   - *Source statement*: Defines $\sigma_\varepsilon^{\mathrm{OBC}}(H_g) = \{z \in \mathbb{C} : \|(z - H_g)^{-1}\| > \varepsilon^{-1}\}$ and immediately equates it in Eq. (12) to $\{z \in \mathbb{C} : z \in \sigma(H_g + H'), \|H'\| \le \varepsilon\}$.
   - *Discrepancy and repair*: Under the strict resolvent inequality `> ε⁻¹` (standard open $\varepsilon$-pseudospectrum `Matrix.pseudospectrum`), equivalence holds for the open perturbation ball `‖H'‖ < ε` (`mem_pseudospectrum_hatanoNelson_iff_pert`), whereas allowing `‖H'‖ ≤ ε` includes boundary points at exact distance $\varepsilon$ from $\sigma(H_0)$. For every $N \ge 1$, $\gamma \in \mathbb{R}$, and $\varepsilon > 0$, taking $z = 2\cos(\pi/(N+1)) - i\gamma + \varepsilon$ and $H' = \varepsilon I$ gives `‖H'‖ ≤ ε` and $z \in \sigma(H_0 + H')$, while $z$ has distance $\varepsilon$ from $\sigma(H_0)$ and hence $z \notin (H_0).\mathrm{pseudospectrum}\; \varepsilon$.
   - *Verified counterexample and repair* (`Papers/arxiv_2206_11879/PseudospectrumKreiss.lean`): `erratum_closed_vs_open_pseudospectrum` and `mem_pseudospectrum_hatanoNelson_iff_pert`.

4. **Large-$N$ pseudospectral limit (`lim_{ε → 0, N → ∞} σ_ε^{OBC} = σ^{PBC}`, Section III, `manuscript.tex:178`)**:
   - *Source statement*: States $\lim_{\varepsilon \to 0, N \to \infty} \sigma_\varepsilon^{\mathrm{OBC}} = \sigma^{\mathrm{PBC}}$, where $\sigma^{\mathrm{PBC}}$ is the one-dimensional ellipse $\{2\cos(k - i g) - i\gamma : k \in [0, 2\pi]\}$.
   - *Discrepancy and repair*: Sending $N \to \infty$ prior to $\varepsilon \to 0^+$ fills the open interior of the PBC spectral ellipse rather than concentrating solely on the curve $\sigma^{\mathrm{PBC}}$ (`exists_mem_pseudospectrum_of_mem_pbcEllipseInterior`). Moreover, for every $g \ne 0$ and every odd lattice size $N = 2m + 1$, the center point $z = -i\gamma$ lies in $\sigma(H_g)$ (and hence in $\sigma_\varepsilon^{\mathrm{OBC}}(H_g)$ for every $\varepsilon > 0$), yet stays at distance at least $2|\sinh g| > 0$ from every point of $\sigma^{\mathrm{PBC}}$.
   - *Verified counterexample and repair* (`Papers/arxiv_2206_11879/PseudospectrumKreiss.lean`): `erratum_pseudospectrum_limit_ne_pbc` and `exists_mem_pseudospectrum_of_mem_pbcEllipseInterior`.

5. **Parity dichotomy for the spectral ordinate `α(H_{PT}) < 0` of the passive PT lattice (Section VII, `manuscript.tex:252`)**:
   - *Source statement*: For $[H_{PT}]_{m,n} = \kappa\delta_{m-1,n} + \kappa\delta_{m+1,n} - i\gamma[1 + (-1)^n]\delta_{m,n}$, states unconditionally that $e^{\alpha(H_{PT})t} \le \mathcal{P}_{\max} \le e^{\omega(H_{PT})t} = 1$, where $\alpha(H_{PT}) < 0$.
   - *Discrepancy and repair*: The strict inequality $\alpha(H_{PT}) < 0$ holds on every even-length lattice $N \ge 2$ with $\kappa \ne 0$ and $\gamma > 0$ (`spectralOrdinate_ptLattice_lt_zero_of_even`), whereas on every odd-length lattice $N = 2m + 1$ the staggered sublattice mode $v_{2k} = (-1)^k$, $v_{2k+1} = 0$ is supported solely on the lossless sites and satisfies $H_{PT} v = 0$, giving $0 \in \sigma(H_{PT})$ and $\alpha(H_{PT}) = 0$ for all $\kappa \in \mathbb{R}$ and $\gamma \ge 0$.
   - *Verified counterexamples and repairs* (`Papers/arxiv_2206_11879/VelocityLaserPT.lean`): `zero_mem_spectrum_ptLattice_of_odd`, `erratum_spectralOrdinate_ptLattice_odd`, and `spectralOrdinate_ptLattice_lt_zero_of_even`.
