# Newtonian Gravity on an N-Sphere (`arXiv:2211.08236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T. Curtright and H. Alshal, *Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`). All definitions and theorems live in `namespace Papers.arxiv_2211_08236` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Newtonian Gravity on an N-Sphere*
- **Author(s)**: T Curtright, H Alshal
- **Copyright**: Copyright © 2022 T Curtright, H Alshal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08236 (`arXiv:2211.08236v1`); arXiv physics.class-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all definitions, explicit integrals, spectral expansions, shell theorems, limiting arguments, and appendix formulas in `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`) together with the analytical identities illustrated in Figures 1–3 (`testfig1.pdf`, `testfig2.pdf`, `testfig3.pdf`):

- **N-Sphere Laplacian Green Function (Eqs. (1)–(12), Figure 1)**: Polar-angle radial Laplacian $\nabla^2$, unit $N$-sphere surface area $A_N = 2\pi^{(N+1)/2}/\Gamma((N+1)/2)$, radial primitives $I(\theta, N)$, $K(\theta, N)$, and $J(\theta, N)$, two-point Green function $G(\widehat{r}, \widehat{s}, N)$ on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R`, repulsive radial force $F(\theta, N)$, Gauss's law cap flux $\Phi(\theta, R, N)$, monotonicity and pole limits of $\Phi$, and closed forms for $N = 2, 3$.
- **The Shell Theorem and Euclidean Limit (Proposition, lines 211–280)**: Latitude $S_{N-1}$ subspheres, great-subsphere characterization at $\vartheta = \pi/2$, antipodal Faraday points ("Far points") characterized via both intrinsic spherical distance and ambient Euclidean distance as well as distance maximization, open spherical-cap partition of $S_N(R) \setminus S_{N-1}$, the generalized Shell Theorem proved directly from the uniform $S_{N-1}$ Green-function superposition integral `nsphereShellPotentialIntegral` / `nsphereShellForceIntegral` for all $N \ge 2$ (`new_shell_theorem`) as well as for $N = 1$ (`new_shell_theorem_circle`), vanishing force at the Faraday points, Poisson uniqueness, and the $R \to \infty$ Euclidean space $\mathbb{E}_N$ shell theorem limit.
- **Simplicity of $N = 2$, 2-Sphere Shell Theorem, and Dipole Green Functions (Eqs. (13)–(34), Figures 2–3)**: Spherical coordinates and chord distance on $S_2(R)$, Helmholtz and Laplacian spectral series via both spherical harmonics $Y_{lm}$ and Legendre polynomials $P_l$, closed-form $G_{\mathrm{Laplace}}(\overrightarrow{r}, \overrightarrow{s}) = (R^2 / (4\pi))\ln(1 - \widehat{r}\cdot\widehat{s})$, zero total charge, exact ring logarithmic potential integral, dimensionless polar force $f(\theta, \vartheta)$ at arbitrary azimuth, pole superposition formula, jump discontinuity $4\pi/\sin\vartheta$, equatorial and Tropic of Cancer specializations, $\ln(\sin\theta)$ and $\ln(\tan(\theta/2))$ dipole Green functions (radial and two-point), 2-sphere Laplace-Beltrami operator `sphereLaplacianS2`, and charge-neutral multi-particle configurations on $S_2(R)$ and $S_N(R)$.
- **Appendix and Small-Angle Asymptotics (lines 149–161, 553–615)**: First-principles circle $S_1$ Green function $G(\theta) = \frac{1}{2}|\theta| - \frac{1}{4\pi}\theta^2$ on $[-\pi, \pi]$, one-sided north-pole slope jump, smooth vanishing south-pole slope, distributional second derivative $G''(\theta) = \delta(\theta) - 1/(2\pi)$, closed-form radial Green functions for all $2 \le N \le 10$, $O(\theta^2)$ small-angle expansions for $N = 2, 3$, leading small-angle singularity for general $N \ge 3$, and radial harmonicity of $\theta^{-(N-2)}$.

Two minor statement discrepancies in `arXiv:2211.08236v1` (an index typo $A_N$ vs. $A_{N-1}$ in the general-$N$ small-angle leading coefficient and a sign typo in Eq. (22)) are repaired in the formalization and documented with explicit counterexamples under `## Formalization Notes` below.

## Formalization Notes

The following two minor typographical statement discrepancies were identified in `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`) during formalization; both are accompanied by compiling counterexamples under standard Lean axioms together with repaired theorems and all downstream results:

1. **Area Index in the General-$N$ Small-Angle Leading Singularity** (`NewtonianGravityNSphere.tex:158`, `arXiv:2211.08236v1`):
   - **Source statement**: For $N > 2$, line 158 writes the leading small-angle term of $G(\widehat{r}, \widehat{s} = \widehat{z}, N)$ as $\theta \to 0^+$ as $-1 / ((N - 2) A_N \theta^{N - 2})$, where $A_N = 2\pi^{(N+1)/2} / \Gamma((N+1)/2)$ is the surface area of the unit $N$-sphere.
   - **Mathematical note & repair**: By Gauss's law (`Papers.arxiv_2211_08236.tendsto_nsphereFlux_zero`), the radial flux through the $(N - 1)$-sphere of radius $\sin\theta \sim \theta$ approaches $1$ as $\theta \to 0^+$, so $F(\theta, N) = \frac{d}{d\theta} G(\theta, N) \sim 1 / (A_{N - 1} \theta^{N - 1})$ and
     $$\lim_{\theta \to 0^+} \theta^{N - 2} G(\theta, N) = -\frac{1}{(N - 2) A_{N - 1}},$$
     involving the $(N - 1)$-sphere surface area $A_{N - 1}$ (`Metric.unitSphereArea N`) rather than $A_N$ (`Metric.unitSphereArea (N + 1)`). At $N = 3$, $A_2 = 4\pi$ whereas $A_3 = 2\pi^2$, so the literal $A_N$ expression gives $-1/(2\pi^2 \theta)$, disagreeing with Eq. (9) ($-1/(4\pi\theta)$) and the closed-form expressions for $3 \le N \le 10$ in the Appendix.
   - **Counterexample**: `Papers.arxiv_2211_08236.erratum_leading_singularity_area_index_counterexample` (`Papers/arxiv_2211_08236/ErrataCounterexamples.lean`).
   - **Repaired theorem**: `Papers.arxiv_2211_08236.tendsto_nsphereGreenRadial_mul_pow` (`Papers/arxiv_2211_08236/SmallAngleGeneralN.lean`).

2. **Sign of the North-Pole Term in Eq. (22)** (`NewtonianGravityNSphere.tex:403`, `arXiv:2211.08236v1`):
   - **Source statement**: Eq. (22) writes the dimensionless polar force $f(\theta, \vartheta)$ of a ring at colatitude $\vartheta$ in terms of the north- and south-pole point-mass forces $f(\theta, 0)$ and $f(\theta, \pi)$ as
     $$f(\theta, \vartheta) = f(\theta, \pi)\,\mathrm{Heaviside}(\vartheta - \theta) - f(\theta, 0)\,\mathrm{Heaviside}(\theta - \vartheta).$$
   - **Mathematical note & repair**: By Eq. (21) (`NewtonianGravityNSphere.tex:390-394`) and Figures 2–3 (`testfig2.pdf`, `testfig3.pdf`), $f(\theta, 0) = 2\pi \frac{\sin\theta}{\cos\theta - 1} < 0$ for $\theta \in (0, \pi)$ already incorporates the negative sign of the force toward the north pole. Subtracting $f(\theta, 0)\,\mathrm{Heaviside}(\theta - \vartheta)$ reverses the sign for $\theta > \vartheta$; at $(\theta, \vartheta) = (\pi / 2, \pi / 3)$, Eq. (21) evaluates to $-2\pi$, whereas the literal minus-sign Eq. (22) evaluates to $+2\pi$. The repaired superposition adds the two terms:
     $$f(\theta, \vartheta) = f(\theta, \pi)\,\mathrm{Heaviside}(\vartheta - \theta) + f(\theta, 0)\,\mathrm{Heaviside}(\theta - \vartheta).$$
   - **Counterexample**: `Papers.arxiv_2211_08236.erratum_eq22_sign_counterexample` (`Papers/arxiv_2211_08236/ErrataCounterexamples.lean`).
   - **Repaired theorems**: `Papers.arxiv_2211_08236.ringPolarForceS2_eq_pole_superposition` and downstream specializations `Papers.arxiv_2211_08236.ringPolarForceS2_equator`, `Papers.arxiv_2211_08236.ringPolarForceS2_tropicOfCancer` (`Papers/arxiv_2211_08236/TwoSphereShell.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2211_08236.GreenFunction` | Radial Laplacian, $A_N$ Gamma formula, primitives $I, K, J$, Green function $G$, force $F$, Gauss's law flux $\Phi$ (Eqs. (1)–(12), Fig. 1) |
| `Papers.arxiv_2211_08236.FaradayPoints` | Latitude $S_{N-1}$ subspheres and antipodal Faraday points via equidistance and distance maximization |
| `Papers.arxiv_2211_08236.ShellTheorem` | Spherical caps, opposing Faraday point, continuous shell potential, piecewise Gauss-law shell force, flux jump $Q / A_{N-1}$, and Poisson uniqueness |
| `Papers.arxiv_2211_08236.ShellSuperposition` | Genuine $S_{N-1}$ Green-function superposition integral `nsphereShellPotentialIntegral` / `nsphereShellForceIntegral`, smooth cosine-variable Green function, Proposition (New Shell Theorem) for $N \ge 2$, pole vanishing, and Euclidean-limit corollaries |
| `Papers.arxiv_2211_08236.EuclideanLimit` | Vanishing shell force at Faraday points and $R \to \infty$ Euclidean $\mathbb{E}_N$ spherical shell limit |
| `Papers.arxiv_2211_08236.TwoSphere` | Spherical coordinates, chord length, Helmholtz & Laplacian mode series ($Y_{lm}$ and $P_l$), $G_{\mathrm{Laplace}}$, zero total charge, and two-body potential energy (Eqs. (13)–(20)) |
| `Papers.arxiv_2211_08236.TwoSphereShell` | 2-sphere shell theorem for a uniform ring of colatitude $\vartheta$, vanishing azimuthal force, exact ring logarithmic potential integral, force $f(\theta, \vartheta)$ at arbitrary azimuth, repaired pole superposition, jump $4\pi/\sin\vartheta$, equator and Tropic of Cancer (Eqs. (21)–(22), Figs. 2–3) |
| `Papers.arxiv_2211_08236.TwoSphereDipoles` | $\ln(\sin\theta)$ and $\ln(\tan(\theta/2))$ dipole Green functions (radial & two-point), cap fluxes, 2-sphere Laplace-Beltrami operator, and neutral multi-particle configurations on $S_2$ and $S_N$ (Eqs. (23)–(34)) |
| `Papers.arxiv_2211_08236.CircleGreen` | First-principles $S_1$ circle Green function on $[-\pi, \pi]$, north-pole slope jump, south-pole derivatives, distributional second derivative, $N = 1$ radial Green comparison, and $N = 1$ circle shell theorem |
| `Papers.arxiv_2211_08236.AppendixClosedForms` | Closed-form radial Green functions on $S_N$ for $2 \le N \le 10$ |
| `Papers.arxiv_2211_08236.SmallAngleS2S3` | Small-angle $O(\theta^2)$ expansions for $N = 2$ and $N = 3$ (Eqs. (8)–(9)) |
| `Papers.arxiv_2211_08236.SmallAngleGeneralN` | Leading small-angle singularity for $N \ge 3$ and radial harmonicity of $\theta^{-(N-2)}$ |
| `Papers.arxiv_2211_08236.ErrataCounterexamples` | Compiling counterexamples for the two source statement discrepancies |
