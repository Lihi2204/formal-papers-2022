# Reconstructing a Space-Dependent Source Term via the Quasi-Reversibility Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Loc H. Nguyen and Huong T. T. Vu, *"Reconstructing a space-dependent source term via the quasi-reversibility method"*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Leading Sign in Step 4 of Algorithm 1 (, `LocNguyenR1.tex`, lines 546–553)

- **Source location**: `LocNguyenR1.tex`, Section 3, Algorithm 1, Step 4, lines 546–553 (`arXiv:2210.09112v1`).
- **Note**: In equation `\eqref{3.3}` (lines 337–340), substituting $u = -k^2 u_0 w$ into $\Delta u + k^2 c_0 u = -k^2 p u_0$ and dividing by $-k^2 u_0$ yields
  $$\Delta w(\mathbf{x}, \theta) + \left[\frac{\Delta u_0(\mathbf{x}, \theta)}{u_0(\mathbf{x}, \theta)} + k^2 c_0(\mathbf{x})\right] w(\mathbf{x}, \theta) + 2 \nabla w(\mathbf{x}, \theta) \cdot \frac{\nabla u_0(\mathbf{x}, \theta)}{u_0(\mathbf{x}, \theta)} = +p(\mathbf{x}).$$
  Averaging over $\theta \in [\underline{\theta}, \overline{\theta}]$ therefore recovers $+p(\mathbf{x})$ with leading factor $\frac{+1}{\overline{\theta} - \underline{\theta}}$. Step 4 of Algorithm 1 writes $\frac{-1}{\overline{\theta} - \underline{\theta}}$ in front of the integral, which evaluates to $-p(\mathbf{x})$ rather than $+p(\mathbf{x})$ whenever $p(\mathbf{x}) \ne 0$.
- **Lean formalization**: In [`Papers/arxiv_2210_09112/EllipticReduction.lean`](Papers/arxiv_2210_09112/EllipticReduction.lean), `reconstructSourceAvg` formalizes the corrected formula with leading factor $\frac{1}{b - a}$ and `reconstructSourceAvg_eq_of_transformedWaveOp_eq` proves exact recovery of $+p(\mathbf{x})$; `reconstructSourceAlg1` records the literal formula from Step 4, `reconstructSourceAlg1_eq_neg_reconstructSourceAvg` proves `reconstructSourceAlg1 a b k c₀ u₀ w_comp x = -reconstructSourceAvg a b k c₀ u₀ w_comp x`, and `reconstructSourceAlg1_counterexample` exhibits a concrete 2D instance ($[\underline{\theta}, \overline{\theta}] = [0, 2\pi]$, $k = 1$, $c_0 \equiv 2$, $u_0(x,\theta) = e^{i x \cdot \xi(\theta)}$, $w_{\mathrm{comp}} \equiv 1$, $p \equiv 1$) where `\eqref{3.3}` holds identically, `reconstructSourceAvg` evaluates to $1$, and `reconstructSourceAlg1` evaluates to $-1 \ne 1$.

## Source & Attribution

- **Title**: Reconstructing a space-dependent source term via the quasi-reversibility method
- **Authors**: Loc H. Nguyen, Huong T. Vu
- **Journal**: *Advances in Inverse Problems for Partial Differential Equations*, Contemporary Mathematics, vol. 784, Amer. Math. Soc.
- **Publication Date**: 2022-10-17
- **DOI**: `10.1090/conm/784/15755`
- **arXiv ID**: `arXiv:2210.09112v1` (staged source: `LocNguyenR1.tex`)
- **License**: CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`)

## Formalization Scope

All mathematical definitions, PDE reductions, Galerkin projections, global Carleman estimates, and convergence theorems of Sections 1–4 are formalized and proved unconditionally under standard Lean axioms:

- **Sections 1–2 (Helmholtz Inverse Source Problem & Born Linearization)**: Complex-valued differential operators ($\Delta u$, $\nabla u$, $\partial_\nu u$), Sommerfeld radiation condition, Problem 1.1 (`IsInverseSourceSolution`), incident plane waves (`helmholtz_incidentPlaneWave`), nonlinear Problem 2.1 (`IsInverseScatteringSolution`), and Born perturbation linearization (`born_perturbation_helmholtz`, `tendsto_born_rhs_zero`).
- **Section 3 (Elimination of the Source & Coupled Elliptic Galerkin System)**: Transformation $w(x,\theta) = u(x,\theta)/(-k^2 u_0(x,\theta))$, source-free third-order eliminated PDE $\mathcal{T}_w(w) = 0$ (`thetaEliminatedOp_eq_zero`), Klibanov orthogonal polynomial-exponential basis (`PaperLib.Analysis.OrthogonalPolynomials.KlibanovBasis`), unit determinant and invertibility of the derivative matrix $S$ ($\det S = 1$), Galerkin projection (`galerkin_projection_eq`), Cauchy boundary projections (`boundaryDirichletFourier_eq_fourierCoeffKlibanov`, `boundaryNeumannFourier_eq_integral_complexNormalDeriv`), equivalence of uninverted and $S^{-1}$-premultiplied elliptic systems (`ellipticSystem_equiv_inv`), and Algorithm 1 source reconstruction (`reconstructSourceAvg_eq_of_transformedWaveOp_eq`, with the Step 4 sign discrepancy documented in `## Formalization Notes` and proved in `reconstructSourceAlg1_counterexample`).
- **Section 4 (Global Carleman Estimate & Theorem 4.1)**: Exponential Carleman weight $e^{2\lambda(x_1 + x_1^2)}$, global second-order Carleman estimate on $W_0^{2,2}(\Omega)$ (`carleman_estimate_wkp0`), unweighted scalar and complex vector $H^1(\Omega)^N$ coercivity (`exists_complexCarlemanCoercivityConst_of_isBounded`), Hilbert-space $H^2(\Omega; \mathbb{C})^N$ and admissible affine space $H$ (`admissibleSet`), Lax–Milgram existence and uniqueness of the Tikhonov-regularized quasi-reversibility minimizer (`exists_unique_quasiReversibilityMinimizer`), **Theorem 4.1** (`theorem_main_quasiReversibility`), and a concrete nonzero 2D incident plane wave non-vacuity witness (`quasiReversibility_nonvacuity_witness`).

Section 5 presents 2D finite-difference numerical experiments and figures; those empirical numerical simulations are outside the mathematical theorem scope.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (, , –) | [`Papers/arxiv_2210_09112/HelmholtzScattering.lean`](Papers/arxiv_2210_09112/HelmholtzScattering.lean) | `SatisfiesSommerfeldRadiation`, `IsInverseSourceSolution`, `incidentPlaneWave`, `helmholtz_incidentPlaneWave`, `IsInverseScatteringSolution`, `born_perturbation_helmholtz`, `tendsto_born_rhs_zero` |
| Section 3 (, –, ) | [`PaperLib/Analysis/OrthogonalPolynomials/KlibanovBasis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/KlibanovBasis.lean) | `Polynomial.klibanovBasisFun`, `Polynomial.klibanovHilbertBasis`, `Polynomial.klibanovDerivMatrix`, `Polynomial.det_klibanovDerivMatrix_eq_one` |
| Section 3 (–, , ) | [`Papers/arxiv_2210_09112/EllipticReduction.lean`](Papers/arxiv_2210_09112/EllipticReduction.lean) | `transformedWave`, `transformedWaveOp_eq_source`, `thetaEliminatedOp_eq_zero`, `galerkin_projection_eq`, `boundaryNeumannFourier_eq_integral_complexNormalDeriv`, `ellipticSystem_equiv_inv`, `reconstructSourceAvg_eq_of_transformedWaveOp_eq`, `reconstructSourceAlg1_counterexample` |
| Section 4 (Global Carleman estimate) | [`Papers/arxiv_2210_09112/CarlemanEstimate.lean`](Papers/arxiv_2210_09112/CarlemanEstimate.lean) | `carlemanPhase`, `carleman_estimate_testFunction`, `carleman_estimate_wkp0` |
| Section 4 (Carleman $H^1(\Omega)^N$ coercivity) | [`Papers/arxiv_2210_09112/CarlemanCoercivity.lean`](Papers/arxiv_2210_09112/CarlemanCoercivity.lean) | `exists_carlemanCoercivityConst_of_isBounded`, `exists_complexCarlemanCoercivityConst_of_isBounded` |
| Section 4 (, Hilbert $H^2(\Omega)$ carrier) | [`Papers/arxiv_2210_09112/SobolevHilbert.lean`](Papers/arxiv_2210_09112/SobolevHilbert.lean) | `H2Hilbert`, `h2HilbertEquivWkp`, `ComplexH2Vec`, `complexH02VecSubmodule`, `admissibleSet` |
| Section 4 (, Theorem 4.1) | [`Papers/arxiv_2210_09112/QuasiReversibility.lean`](Papers/arxiv_2210_09112/QuasiReversibility.lean) | `weakEllipticSystemOpL`, `galerkinWeakEllipticOpL`, `quasiReversibilityFunctional`, `quasiReversibilityMinimizer`, `exists_unique_quasiReversibilityMinimizer`, `theorem_main_quasiReversibility` |
| Section 4 (Non-vacuity witness) | [`Papers/arxiv_2210_09112/QuasiReversibilityWitness.lean`](Papers/arxiv_2210_09112/QuasiReversibilityWitness.lean) | `quasiReversibility_nonvacuity_witness` |
| Umbrella export | [`Papers/arxiv_2210_09112.lean`](Papers/arxiv_2210_09112/) | Re-exports all seven paper modules |
