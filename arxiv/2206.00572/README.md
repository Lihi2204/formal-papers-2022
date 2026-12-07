# Formalization of `arXiv:2206.00572v1` (DVDM-BGK Models with Minimum Entropy)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below refer to the compiled LaTeX source of Qian Huang, Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*, `arXiv:2206.00572v1` (`Huang_Chen_Yong_DVDM-BGK.tex`, up to `\end{document}` at line 1163).

### 1. Remark 3.6 (`L543–556`, Section 3): Strict Inequality $\sigma^2 < D\theta$ at Zero Bulk Velocity

- **Compiled statement**: Remark 3.6 (`L543–556`) states unconditionally that at the discrete equilibrium $\mathcal{E}_{\mathcal{L}}$, $\sigma^2 < D \theta$, arguing in `L552` that $\frac{1}{2\rho} \sum_{m,n} \rho_m \rho_n \|u_m \bm l_m - u_n \bm l_n\|^2 > 0$.
- **Note**: Whenever the macroscopic bulk velocity vanishes ($\bm U = \bm 0$), the isotropic discrete equilibrium has $u_m = 0$ for all $m = 1, \dots, N$ ($\hat{\bm \alpha} = \bm 0$), making every pairwise difference $u_m \bm l_m - u_n \bm l_n = \bm 0$ and giving exact equality $\sigma^2 = D \theta$.
- **Counterexample and adjusted formulation (`Equilibrium.lean`)**:
  - `erratum1_sigmaSq_eq_mul_contTemperature_at_zero_velocity` constructs an explicit multiplier $\bm \alpha = (\ln(\rho / (N \sqrt{2\pi D \theta})), \bm 0, -(D\theta)^{-1}) \in \mathcal{D}$ for any $D > 0$, $N > 0$, direction family $\bm l$, $\rho > 0$, and $\theta > 0$, proving $\bm \alpha \in \mathcal{D}$, exact realization of $(\rho, \bm 0, \rho \frac{D\theta}{2})$, temperature $\theta$, and $\sigma^2 = D \theta$ (with a concrete 2D instantiation in `erratum1_witness_2d`).
  - `dvdmSigmaSq_le_mul_contTemperature` proves the sharp unconditional relation $\sigma^2 \le D \theta$, with $\sigma^2 < D \theta \iff \exists m, n,\; u_m \bm l_m \ne u_n \bm l_n$.
  - `dvdmSigmaSq_lt_mul_contTemperature_of_vel_ne_zero` proves that the paper's strict inequality $\sigma^2 < D \theta$ holds whenever $D \ge 2$ and $\bm U \ne \bm 0$.

### 2. Appendix A (`L1048–1053`, Section `sec:appendix_realize`): Sector Indexing for $\gamma_1 > 0$

- **Compiled statement**: In Appendix A, given $0 \le \gamma_1 < \dots < \gamma_N < \pi$ and $\gamma_{\bm U} \in (-\pi, \pi]$, the paper sets $s = \pm 1$ and $\eta = \gamma_{\bm U} - \frac{s-1}{2}\pi \in (0, \pi]$ (`L1048`) and selects $k \in \{1, \dots, N\}$ with $\gamma_k < \eta \le \gamma_{k+1}$ (`L1050–1053`), where $\gamma_{N+1} = \pi + \gamma_1$.
- **Note**: Whenever $\gamma_1 > 0$ (which is permitted by $0 \le \gamma_1 < \dots < \gamma_N < \pi$) and $\eta \in (0, \gamma_1]$, no index $k \in \{1, \dots, N\}$ satisfies $\gamma_k < \eta \le \gamma_{k+1}$, because $\eta \le \gamma_1 \le \gamma_k$ for all $k$.
- **Counterexample and adjusted formulation (`Realizability2D.lean`)**:
  - `not_exists_sector_of_mem_Ioc_zero_first` proves that no index $k$ exists whenever $\eta \le \gamma_0$ (in $0$-indexed notation), and `appendix_sector_index_counterexample` gives a concrete $N = 2$ orthogonal example $\gamma = (\pi/6, 2\pi/3)$ and $\bm U = (\cos(\pi/12), \sin(\pi/12))$ where $(s, \eta) = (1, \pi/12) \in (0, \pi]$ misses all sectors, while flipping $s' = -1$, $\eta' = \pi/12 + \pi \in (\gamma_0, \gamma_0 + \pi]$ places $\bm U$ in sector $k = 1$ (0-indexed `Fin 2`, corresponding to 1-indexed $k = 2$ in the paper).
  - `exists_cyclic_sector_for_nonzero_velocity` and `realizableTempLowerBound_lt_contTemperature_of_nonzero_velocity` replace the fixed range $(0, \pi]$ with the cyclic half-circle $(\gamma_1, \gamma_1 + \pi]$ (via `cyclicSectorSign` and `cyclicSectorAngle`), restoring existence and the temperature bound (`eq:real_th`) for every $\bm U \ne \bm 0$.

### 3. Table 1 Footnote (`L859`, Section 5.2): Numerical Temperature Lower Bound for $N = 15$

- **Compiled statement**: The footnote to Table 1 (`L859`) states that for $N = 15$ half-circle directions $\gamma_m = \frac{m-1}{15}\pi$ and $\bm U = (0.8, 0.4)^T$, the Eq. (`eq:real_th`) temperature lower bound is $0.0036$.
- **Formal check (`Realizability2D.lean`)**: Using $\eta = \arctan(1/2) \in (\frac{2\pi}{15}, \frac{3\pi}{15}]$, `table1_realizability_witness` proves rigorously that the exact Eq. (`eq:real_th`) value satisfies $0.00296 < \mathrm{lb} < 0.00297$ ($\approx 0.002967$), which remains strictly below every $\theta \ge 0.1$ tested in Table 1 and differs slightly from the rounded value $0.0036$ printed in the footnote.

## Source & Attribution

- **Title**: *Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*
- **Author(s)**: Qian Huang, Yihong Chen, Wen-An Yong (Huang Qian, Chen Yihong, Yong Wen-An)
- **Copyright**: Copyright © 2022 Qian Huang, Yihong Chen, Wen-An Yong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00572 (`arXiv:2206.00572v1`); DOI: https://doi.org/10.1007/s10915-023-02211-8; *Journal of Scientific Computing* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, algebraic constructions, and mathematical benchmark setups in `arXiv:2206.00572v1` (Sections 2–6 and Appendix A), proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conjecture hypotheses. Empirical MATLAB runtime figures and simulation plots in Sections 5.2 and 6 (Figs. 1–9 and Table 1 CPU timings) are represented through their exact mathematical problem definitions, parameter identities, upwind flux decompositions, CFL positivity/conservation properties, and Table 1 realizability lower bound check rather than empirical code execution. Two minor statement discrepancies discovered during formalization (Remark 3.6 strict inequality at zero bulk velocity and Appendix A sector indexing for $\gamma_1 > 0$) along with the Table 1 rounded lower-bound figure are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers/arxiv_2206_00572/`)

Root entry point: [Papers/arxiv_2206_00572.lean](Papers/arxiv_2206_00572/).

- [Defs.lean](Papers/arxiv_2206_00572/Defs.lean): Canonical `(1, D, 1)` Euclidean coordinate splitting (`dvdmPack`, `dvdmHead`, `dvdmMid`, `dvdmLast`, `dvdmSplitCLE`, `dvdmSpatialProj`) and pointwise Bregman divergence (`dvdmBregmanTerm`).
- [ContinuousBGK.lean](Papers/arxiv_2206_00572/ContinuousBGK.lean): Section 2.1 continuous BGK Maxwellian, moment reproduction, Gibbs minimum-entropy inequality, and continuous $H$-theorem.
- [PlanarFlows.lean](Papers/arxiv_2206_00572/PlanarFlows.lean): Remark 2.4 Chu (1965) and Sharipov (2015) reduced distribution pairs for planar 2D/3D flows.
- [DvdmCore.lean](Papers/arxiv_2206_00572/DvdmCore.lean): Section 2.2 discrete-velocity-direction sets (`IsDvdmDirectionSet`), discrete bracket/macroscopic moment operators, exponential equilibria, Gaussian parameterization (`eq:dvdm_gau`, `eq:stand_rel`), Theorem 2.1 optimality/uniqueness, Remark 2.2 directional non-conservation witness, and Proposition 2.5 dual gradient & strict convexity.
- [Equilibrium.lean](Papers/arxiv_2206_00572/Equilibrium.lean): Section 3 realizability (`prop:rhoimage`), boundary coercivity (`lem:alpha_to_0`), sphere-ray coercivity (`lem:uniform_on_ball`), sublevel compactness, full Theorem 2.1 existence/uniqueness (`exists_dvdmExpEquil_of_macroVec`), Remark 3.6 variance relation, and the zero-velocity equality counterexample.
- [Transport.lean](Papers/arxiv_2206_00572/Transport.lean): Section 2.2 DVDM-BGK kinetic transport PDE (`IsDvdmBgkSolution`), characteristic positivity, macroscopic Euler-form flux with stress tensor and heat flux, conservation, and discrete $H$-theorem (Theorem 2.3).
- [TransportWitnesses.lean](Papers/arxiv_2206_00572/TransportWitnesses.lean): Spatially homogeneous joint witness (`homogeneousDvdmRelaxation`) exercising `IsDvdmBgkSolution`, positivity, conservation, discrete $H$-theorem, and strict entropy decay.
- [TransportInhWitness.lean](Papers/arxiv_2206_00572/TransportInhWitness.lean): Spatially inhomogeneous joint witness (`inhomogeneousDvdmRelaxation`) with nonzero `∂_{x₀} f` and nonzero spatial entropy-flux derivative `∂_{x₀} J₀ ≠ 0`.
- [DiscreteModels.lean](Papers/arxiv_2206_00572/DiscreteModels.lean): Section 4.1 discrete-speed DVD-DVM-I equilibrium existence and uniqueness (Theorem 4.1), DVD-DVM-II per-direction minimization, and concrete non-minimality witness.
- [MomentHierarchy.lean](Papers/arxiv_2206_00572/MomentHierarchy.lean): Section 4.2 directional moment hierarchy (`dvdmBgk_moment_evolution`), DVD-EQMOM closure (`dvdmEqmom_closed_pde`), global block-diagonal flux matrices, strict hyperbolicity (Theorem 4.2), and `n = 1` / `n = 2` non-degenerate witnesses.
- [MomentHierarchyWitness.lean](Papers/arxiv_2206_00572/MomentHierarchyWitness.lean): Spatially inhomogeneous joint witness (`dvdmEqmom_moment_pde_witness`) exercising `dvdmBgk_moment_evolution` and `dvdmEqmom_closed_pde` with strictly nonzero temporal and spatial derivatives.
- [NumericalSchemes.lean](Papers/arxiv_2206_00572/NumericalSchemes.lean): Sections 5–6 DVD-DVM and DVD-EQMOM IMEX schemes, CFL convex-combination positivity, periodic conservation, kinetic upwind half-range fluxes, Armijo backtracking step existence inside the dual domain, mass-rescaling shift, and Couette / 1-D Riemann benchmark specifications.
- [Realizability2D.lean](Papers/arxiv_2206_00572/Realizability2D.lean): Appendix A 2D $\ell^1$ minimization (`lem:2dSumMin`), realizable temperature lower bound (`eq:real_th`), vanishing-gap limits, cyclic sector repair, and Table 1 ($N = 15$) bound verification.

### Supporting Reusable Theory (`PaperLib/Analysis/KineticTransport/`)

- [PolynomialHeatOp.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/PolynomialHeatOp.lean): Univariate polynomial heat/Appell operator $\mathcal{T}_s$, semigroup law, degree/monicity preservation, and heat-equation derivatives.
- [BackwardHeatPolynomials.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/BackwardHeatPolynomials.lean): Sorted real-rooted factorization, Rolle interlacing, root continuity, and Lax–Euler backward-heat preservation of real-rootedness (`splits_heatPolyOp_neg`).
- [BackwardHeatSmoothing.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/BackwardHeatSmoothing.lean): Strict backward-heat simple-root smoothing (`nodup_roots_heatPolyOp_neg`) and separability (`separable_heatPolyOp_neg`).
- [GaussianMoments.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/GaussianMoments.lean): Normalized 1D full-range Gaussian moment polynomials $\Delta_k(v, \vartheta)$ and positive/negative half-range moments with recurrences.
- [GaussianMomentClosure.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/KineticTransport/GaussianMomentClosure.lean): Univariate $n$-node Gaussian-EQMOM Jacobian invertibility, local inverse closure, companion flux matrix, and strict real diagonalizability.
