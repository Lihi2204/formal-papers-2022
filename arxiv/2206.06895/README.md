# Formalization of `arXiv:2206.06895v2`

Lean 4 formalization of the mathematical definitions, constructions, and theorems from *The cortical V1 transform as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`).

## Formalization Notes

The notes below record the seven mathematical statement discrepancies identified while formalizing Alessandro Sarti, Mattia Galeotti, and Giovanna Citti, *The cortical V1 transform as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`). Each item below is accompanied in `Papers.arxiv_2206_06895` by a compiling counterexample on genuine domain carriers proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the amended formulation used in downstream proofs.

---

### 1. Missing Factor $\frac{1}{2}$ in the Dirichlet Functional (Equations (4.3) and (4.5))

- **Source location**: Section 4.2, Equation (4.3) and Definition 4.1, Equation (4.5), compared with Section 4.4, Example 4.5, Equation (4.10) and the subsequent norm identity in Section 4.4.
- **Note**: The text defines $F(u) = \sum_{i=1}^2 \int_Q a_i^2 (X_{\theta(x),i} u)^2\,dx$ (Equation (4.3)) and $J(u) = F(u) - \int_Q f u$ (Equation (4.5)) without a leading $\frac{1}{2}$, yet computes its Fréchet differential in Equation (4.10) as $dJ(u)(h) = \int_Q \sum_{i=1}^2 a_i^2 X_{\theta(x),i} u\, X_{\theta(x),i} h\,dx - \int_Q f h\,dx$ and deduces $\|u_n\|^2 \to \int_Q f u$ in the discussion following Example 4.5. Without $\frac{1}{2}$, the directional Fréchet derivative of $u \mapsto \|u\|^2$ equals $2 \langle u, h \rangle$ rather than $\langle u, h \rangle$.
- **Counterexample (`WeakSolutions.lean`)**: `Papers.arxiv_2206_06895.rawHorizDirichletEnergy_fderiv_ne_bilinear_ball` constructs a nonzero test function $\varphi \in C_c^\infty(B(0, 1))$ on the unit disc with $a_1 = a_2 = 1$, $\theta = 0$ and proves that the Fréchet derivative of `rawHorizDirichletEnergy` at $\varphi$ evaluated on $\varphi$ equals $2 \int_{B(0,1)} ((X_1 \varphi)^2 + (X_2 \varphi)^2)\,dx$ and differs strictly from the unscaled pairing $\int_{B(0,1)} ((X_1 \varphi)^2 + (X_2 \varphi)^2)\,dx$.
- **Formalized statement**: Defining `horizDirichletEnergy := (1 / 2) * rawHorizDirichletEnergy` and `horizEnergyFunctional` via `hilbertQuadFunctional` yields the exact differential formula `fderiv_horizEnergyFunctional_ofTestFunction` matching Equation (4.10) and the Radon--Riesz norm convergence in `degenerateV1_parabolic_convergence_of_cos_ge`.

---

### 2. Squared Bi-Laplacian vs. Squared Laplacian in Equation (4.8)

- **Source location**: Section 4.3, Equation (4.8), compared with Equation (4.7), the bi-Laplacian reduction in Section 4.3, and Section 4.4, Example 4.6.
- **Note**: Equation (4.8) writes $\int_Q a_3^2 (\Delta^2 u)^2\,dx$ for the fourth-order term in $F(u)$, whereas Equation (4.7), the bi-Laplacian reduction in Section 4.3, and the variational formula in Example 4.6 require $\int_Q a_3^2 (\Delta u)^2\,dx$ so that $L_\Lambda = -dF$ contains $\Delta (a_3^2 \Delta u)$ (and $\Delta^2 u$ when $a_3 = 1$, $a_1 = a_2 = 0$). Replacing $\Delta u$ with $\Delta^2 u$ inside the quadratic energy would yield an eighth-order Euler--Lagrange operator $\Delta^2 (a_3^2 \Delta^2 u)$ instead.
- **Counterexample (`HigherOrderOperators.lean`)**: `Papers.arxiv_2206_06895.exists_testFunction_ball_laplacian_sq_ne_biLaplacian_sq` proves the existence of $\varphi \in C_c^\infty(B(0, 1))$ satisfying $\int_{B(0,1)} (\Delta \varphi)^2\,dx \ne \int_{B(0,1)} (\Delta^2 \varphi)^2\,dx$.
- **Formalized statement**: `rawMixedOrderEnergy` and `mixedOrderEnergy` integrate $a_3^2 (\Delta u)^2$ on `MixedOrderHorizSobolev0`, preserving all three reductions (`rawMixedOrderEnergy_zero_a3`, `rawMixedOrderEnergy_biLaplacian`, `integral_planarLaplacian_mul_planarLaplacian`) and the parabolic convergence result `mixedOrder_parabolic_convergence`.

---

### 3. Vector-Representation Ellipticity vs. Operator-Level Ellipticity (Section 5.1)

- **Source location**: Section 5.1, Definition 5.1 (Equations (5.4)–(5.5)), Proposition 5.3, and Section 5.2, Proposition 5.5.
- **Note**: Definition 5.1 tests ellipticity by requiring $c_2 \|\eta\|_E^2 \le \sum_{i,j=1}^m a_{ij}^\varepsilon(x) \eta_i \eta_j$ for any $\eta = \sum_{i=1}^m \eta_i z_i \in \mathbb{R}^d$ (`IsLiteralVectorElliptic`). Whenever $\Lambda \subset \mathbb{Z}^d$ is strictly larger than a coordinate basis (such as a stencil including diagonals $\pm(1,1)$) or when the conductivity matrix has negative off-diagonal couplings, the literal condition is neither necessary for Proposition 5.3 nor sufficient for Proposition 5.5:
  1. **Non-necessity for Proposition 5.3**: A reversible nearest-neighbor random walk supported on $\{\pm e_0, \pm e_1\}$ embedded inside the six-point stencil `mooreDiagStencil2D` ($\{\pm e_0, \pm e_1, \pm(1,1)\}$) satisfies all three conditions of Proposition 5.3 and operator-level discrete uniform ellipticity, yet fails `IsLiteralVectorElliptic` on $\eta = \delta_{(1,1)}$ (where the quadratic form evaluates to $0$ while $\|\eta\|_E^2 = 2$).
  2. **Insufficiency for Proposition 5.5**: On $d = 1$, $\Lambda = \{\pm 1\}$, the constant symmetric leapfrog matrix `leapfrogMatrix1D` ($1$ on the diagonal, $-1$ off-diagonal) gives $\sum_{i,j} A_{ij}\eta_i\eta_j = (\eta_1 - \eta_{-1})^2 = \|\eta_1 e_1 + \eta_{-1}(-e_1)\|_E^2$, hence satisfies `IsLiteralVectorElliptic` with $c_1 = c_2 = 1$, yet decouples even and odd subgrids so the oscillatory checkerboard/even-parabola modes `leapfrogMode` satisfy $\sup_M \|L^\varepsilon u_M\|_{L^2} \le \sqrt{192}$ while $\|u_M\|_{W^{1,2}_0} \to \infty$, giving a counterexample to the uniform Dirichlet estimate of Proposition 5.5.
- **Counterexamples (`DiscreteDirichlet.lean`)**: `Papers.arxiv_2206_06895.not_isLiteralVectorElliptic_moore_fourNeighborWalk` and `Papers.arxiv_2206_06895.literalVectorElliptic_not_uniformH10_bound_leapfrog`.
- **Formalized statement**: Operator-level discrete uniform ellipticity `IsUniformlyEllipticDiscrete` (coercive on stencil difference gradients `latticeDiffOp ε z v`, matching Kozlov 1987 and Piatnitski--Remy 2001, Def. 1.2) holds for every reversible nearest-neighbor-elliptic walk (`isUniformlyEllipticDiscrete_randomWalkMatrix`) and implies uniform existence, uniqueness, and $W^{1,2}_0 \le C\, L^2$ estimates (`existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete`).

---

### 4. Missing Factor $\frac{1}{2}$ on the Random-Walk Conductivity Diagonal (Remark 5.4)

- **Source location**: Section 5.1, Remark 5.4 and Section 5.3.
- **Note**: For a symmetric stencil $\Lambda = -\Lambda$ with reversible probabilities $p_z^\varepsilon(x) = p_{-z}^\varepsilon(x + \varepsilon z)$, Remark 5.4 rewrites the mean-value operator (Equation (5.6)) in the divergence form (Equations (5.2)–(5.3)) with $a_{ii}^\varepsilon(x) = p_{z_i}^\varepsilon(x)$ for $z_i \neq 0$ (`unhalvedRandomWalkMatrix`). Because Equation (5.2) sums over *both* $+z_i$ and $-z_i$ in $\Lambda$, using $p_{z_i}^\varepsilon$ without dividing by $2$ doubles the discrete divergence operator.
- **Counterexample (`DiscreteDirichlet.lean`)**: `Papers.arxiv_2206_06895.unhalvedRandomWalkMatrix_ne_randomWalk_dim_one` exhibits $d = 1$, $\Lambda = \{\pm 1\}$, $p \equiv 1/2$, $\varepsilon = 1/2$, and $u = \mathbf{1}_{\{0\}}$, proving that `discreteDivOp` with `unhalvedRandomWalkMatrix` equals $8 = 2 \cdot 4$ rather than the scaled mean-value expression $4$.
- **Formalized statement**: Defining `randomWalkMatrix` with $a_{ii}^\varepsilon(x) = \frac{1}{2} p_{z_i}^\varepsilon(x)$ for $z_i \neq 0$ yields the exact identity `discreteDivOp_randomWalkMatrix_eq` and `randomWalkMeanValue_eq_iff_discreteDivOp`.

---

### 5. Missing Exponent $2$ on $\|\eta\|_E$ in Remark 5.10

- **Source location**: Section 5.3, Remark 5.10.
- **Note**: Remark 5.10 states $c_2 \cdot \|\eta\|_E \le \sum_{z_i, z_j \in \Lambda \setminus \{0\}} a_{ij}^\varepsilon(\omega)\eta_i\eta_j$ with an unsquared Euclidean norm $\|\eta\|_E$ on the left-hand side instead of $\|\eta\|_E^2$ (as well as inheriting the literal vector-representation form of Definition 5.1). Because the left-hand side is homogeneous of degree $1$ in $\eta$ while the right-hand side is homogeneous of degree $2$, the inequality fails at sufficiently small $\eta$ for *every* dimension $d \ge 1$, *every* $c_2 > 0$, and *every* matrix $A$.
- **Counterexample (`StochasticHomogenization.lean`)**: `Papers.arxiv_2206_06895.not_coercive_linear_norm_rmkA` proves that for every $d \ge 1$, every stencil containing $\pm e_i$, every $c_2 > 0$, and every $A \in \mathbb{R}^{\Lambda \times \Lambda}$, evaluating at $\eta = t \delta_{e_0}$ with $t = \frac{c_2}{2(|A_{e_0 e_0}| + 1)}$ contradicts the linear-norm lower bound.
- **Formalized statement**: Nearest-neighbor quadratic coercivity $c_2 \sum_{r=1}^d (\eta_{e_r}^2 + \eta_{-e_r}^2) \le \sum_{i,j} A_{ij}\eta_j\eta_i$ combined with pointwise entry bounds yields operator-level discrete uniform ellipticity everywhere (`isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`) and $\mu$-almost surely (`ae_isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`), matching Theorem 5.11 (`stochastic_poisson_homogenization`).

---

### 6. Omitted Rotational Symmetry Hypothesis in Proposition 5.12

- **Source location**: Section 5.3, Proposition 5.12 (citing Kozlov 1987, §2).
- **Note**: Proposition 5.12 asserts that any stationary planar reversible walk $p_{z_i}^\varepsilon$ depending measurably on $\{\kappa_r(x + z_i) \mid z_i \in \Lambda\}$ and satisfying the three conditions of Proposition 5.3 discretely $H$-converges almost surely to an *isotropic* scalar matrix $A^0 = a^\delta(r) \cdot \mathrm{id}$. Without an additional directional symmetry assumption (such as invariance in law under $90^\circ$ lattice rotations), anisotropic reversible walks satisfy every stated hypothesis yet converge to a non-isotropic matrix.
- **Counterexample (`AnisotropicWalks.lean`)**: `Papers.arxiv_2206_06895.not_isHomogenizedMatrix_isotropic_anisotropicWalk` constructs the constant planar reversible walk `anisoWalkWeights2D` on $\Lambda_2 = \{\pm e_0, \pm e_1\}$ with horizontal jump probabilities $3/8$ and vertical jump probabilities $1/8$, verifies all hypotheses of Proposition 5.3 (`isReversibleEllipticWalk_anisoWalkWeights2D`) and computes its continuum effective matrix $\mathrm{diag}(3/8, 1/8)$ (`effectiveContinuumMatrix_anisoWalkWeights2D`), and proves on $B(0, 1) \subseteq \mathbb{R}^2$ under standard Lean axioms that no scalar multiple $a_0 I_2$ can be its discrete $H$-limit (yielding both $a_0 = 3/8$ and $a_0 = 1/8$).
- **Formalized statement**: `Papers.arxiv_2206_06895.isotropic_walk_homogenization_of_rot90_equivariant` (`StochasticHomogenization.lean`) adds $90^\circ$ stencil invariance and a measure-preserving $90^\circ$-equivariant transformation $(\tau, \mathrm{rot90Z})$ on $(\Omega, T, \mu)$, recovering almost-sure discrete $H$-convergence to a strictly positive isotropic matrix $a_0 I_2$.

---

### 7. Omitted $\delta \le 1$ and Four-Neighbor Stencil Restriction in Section 5.3 Harmonic-Mean Weights

- **Source location**: Section 5.3 (definition of $\kappa_r$ with $\delta > 0$ and the harmonic-mean weights following Proposition 5.12).
- **Note**: The definition of $\kappa_r$ in Section 5.3 permits any $\delta > 0$, and the harmonic-mean weight formula leaves the finite stencil $\Lambda$ generic while setting $p_{z_i}(x) = \frac{2 \kappa_r(x)\kappa_r(x + z_i)}{4(\kappa_r(x) + \kappa_r(x + z_i))}$ for $z_i \in \Lambda \setminus \{0\}$ and $p_0(x) = 1 - \sum_{z_i \neq 0} p_{z_i}(x)$. When $\delta > 1$ (even on the five-point stencil $\Lambda_2 \cup \{0\}$), or when $|\Lambda \setminus \{0\}| > 4$ (even at $\delta = 1$), each bond weight can reach $\delta / 4$ or $1/4$, forcing $p_0(x) < 0$ and violating condition (1) of Proposition 5.3.
- **Counterexamples (`StochasticHomogenization.lean`)**:
  - `Papers.arxiv_2206_06895.not_nonneg_piatnitskiRemyWeights_of_gt_one`: for any $\delta > 1$ on `nnZeroStencil2D` ($\Lambda_2 \cup \{0\}$), the constant realization $\omega \equiv \mathrm{true}$ ($\kappa_r \equiv \delta$) gives $p_0(0) = 1 - \delta < 0$.
  - `Papers.arxiv_2206_06895.not_nonneg_piatnitskiRemyWeights_moore6`: even when $\delta = 1$, enlarging $\Lambda$ to the six-step stencil `mooreDiagStencil2D ∪ {0}` yields $p_0(0) = -1/2 < 0$.
- **Formalized statement**: Restricting to $0 < \delta \le 1$ on `nnZeroStencil2D` ensures all three hypotheses of Proposition 5.3 (`isReversibleEllipticWalk_piatnitskiRemyWeights`) and establishes almost-sure isotropic discrete $H$-convergence under `bernoulliFieldMeasure r` (`piatnitskiRemy_isotropic_homogenization`).

## Source & Attribution

- **Title**: *The cortical V1 transform as a heterogeneous Poisson problem*
- **Author(s)**: Alessandro Sarti, Mattia Galeotti, Giovanna Citti
- **Copyright**: Copyright © 2022–2023 Alessandro Sarti, Mattia Galeotti, Giovanna Citti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06895 (`arXiv:2206.06895v2`, initially submitted 2022-06-14; arXiv math.AP)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical statements from Sections 2 through 5 of `arXiv:2206.06895v2` are formalized inside `namespace Papers.arxiv_2206_06895` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: All results in Sections 2 through 5 — including Theorem 5.11 (`stochastic_poisson_homogenization`), its two-dimensional isotropic corollaries (`isotropic_walk_homogenization_of_rot90_equivariant` and `piatnitskiRemy_isotropic_homogenization`, via the fully proved `EllipticHomogenization.piatnitski_remy_stochastic_difference_homogenization`), the ergodic Bernoulli-$\{\delta, 1\}$ model construction, the finite-difference and energy-normalization counterexamples, and `not_isHomogenizedMatrix_isotropic_anisotropicWalk` — are proved strictly under standard Lean axioms.
- **Empirical figures outside theorem scope**: Section 6 (*Results*, Figures 5–13) and Section 7 (*Conclusions*) present numerical finite-difference simulations (`dt = 0.1` / `dt = 0.001`) on RGB test images rather than mathematical theorems; the underlying continuous operators (Equation (6.2)) and radial logarithmic Green kernel (Section 4.4.1) are formalized in `CorticalTransform.lean`, while the experimental figures themselves are outside the mathematical theorem inventory.
- **Statement discrepancies**: Seven formalization notes and statement discrepancies in `arXiv:2206.06895v2` are documented with compiling genuine-carrier counterexamples and repairs in `## Formalization Notes`.

## Module Map

Entry module: [`Papers/arxiv_2206_06895.lean`](Papers/arxiv_2206_06895/)

| Module | Source sections | Key formalized content | Axiom basis |
|:--- |:--- |:--- |:--- |
| [`ReceptiveProfiles.lean`](Papers/arxiv_2206_06895/ReceptiveProfiles.lean) | §§2.1, 2.2, 4.2 | Orthonormal horizontal frame `horizVec1`/`horizVec2`, directional derivatives, Mexican hat & simple-cell Gaussian receptive profiles, pinwheel & salt-and-pepper orientation maps, horizontal subbundle dimension | Standard Lean axioms |
| [`CorticalTransform.lean`](Papers/arxiv_2206_06895/CorticalTransform.lean) | §§3.1, 3.2, 4.4.1, 6 | Planar convolution with Gaussian profiles (`conv2D_mexicanHatProfile`, `conv2D_simpleCellProfile`), `corticalOperator`, harmonic ambiguity, lightness constancy (`corticalOperator_add_const`), radial logarithmic Green kernel (`isGreenKernelFor_planarLaplacian_planarFundamentalKernel`) | Standard Lean axioms |
| [`SteepestDescent.lean`](Papers/arxiv_2206_06895/SteepestDescent.lean) | §4.4 | General Hilbert-space Riesz gradient `rieszGrad`, Lipschitz flow `steepestDescentFlow`, energy dissipation, Palais--Smale characterizations, asymptotic convergence `steepestDescentFlow_tendsto_isMinOn` | Standard Lean axioms |
| [`QuadraticEnergy.lean`](Papers/arxiv_2206_06895/QuadraticEnergy.lean) | §§4.2, 4.4 | Quadratic energy `hilbertQuadFunctional`, explicit exponential flow, $\ell^2(\mathbb{N})$ infinite-dimensional witness, Palais--Smale sharpness counterexample `not_exists_tendsto_steepestDescentFlow_sqrtSubLinear` | Standard Lean axioms |
| [`WeakSolutions.lean`](Papers/arxiv_2206_06895/WeakSolutions.lean) | §§4.1, 4.2, 4.4 | Weighted Dirichlet space `WeightedHorizSobolev0`, formal adjoints, weak solutions, Carleman directional Poincaré inequalities, Radon--Riesz convergence, degenerate V1 parabolic existence, missing-$\frac{1}{2}$ counterexample | Standard Lean axioms |
| [`HigherOrderOperators.lean`](Papers/arxiv_2206_06895/HigherOrderOperators.lean) | §§4.2, 4.3, 4.4 | Full weighted space `WeightedHorizSobolev`, Neumann boundary minimization, mixed second/fourth-order space `MixedOrderHorizSobolev0`, biharmonic Poincaré bound, parabolic convergence, Equation (4.8) counterexample | Standard Lean axioms |
| [`DiscreteDirichlet.lean`](Papers/arxiv_2206_06895/DiscreteDirichlet.lean) | §§5.1, 5.2 | Continuum stencil weak-form equivalence, `DiscreteW12Zero`/`DiscreteHMinus1`, `IsUniformlyEllipticDiscrete`, reversible walks `IsReversibleEllipticWalk`, uniform $W^{1,2}_0 \le C\, L^2$ bounds, Kozlov weak-derivative convergence, `leapfrogMatrix1D` / `fourNeighborWalkWeights` / unhalved-diagonal counterexamples | Standard Lean axioms |
| [`StochasticHomogenization.lean`](Papers/arxiv_2206_06895/StochasticHomogenization.lean) | §§5.2, 5.3 | Discrete $H$-convergence & uniqueness, `isUniformlyEllipticDiscrete_stationary_of_nearestNeighbor`, `stochastic_poisson_homogenization`, `bernoulliFieldMeasure`, `isotropic_walk_homogenization_of_rot90_equivariant`, `piatnitskiRemy_isotropic_homogenization`, Remark 5.10 and harmonic-mean weight sharpness counterexamples | Standard Lean axioms |
| [`AnisotropicWalks.lean`](Papers/arxiv_2206_06895/AnisotropicWalks.lean) | §5.3 | Constant anisotropic nearest-neighbor walk `anisoWalkWeights2D` ($3/8$ horizontal, $1/8$ vertical) proving `not_isHomogenizedMatrix_isotropic_anisotropicWalk` without $90^\circ$ rotational symmetry | Standard Lean axioms |

## Supporting Mathematical Libraries

The formalization builds on shared canonical carriers from `Mathlib`, `TauCeti` (`W1p`, `W1p0`, `TauCeti.PDE.IsWeakSolutionDirichlet`, `flowOfLipschitz`, `heatKernel`, `planarNewtonianKernel`), and reusable `PaperLib` modules:
- `PaperLib/Analysis/Variational/Ekeland.lean` (Palais--Smale definitions and variational completeness)
- `PaperLib/Analysis/PDE/Homogenization/DifferenceOperators.lean` (lattice difference operators, discrete Poincaré inequality, Dirichlet solvability, mesh extensions, and Kozlov weak-derivative convergence)
- `PaperLib/Analysis/PDE/Homogenization/HConvergence.lean` (discrete $H$-convergence and homogenized matrix uniqueness)
- `PaperLib/Analysis/PDE/Homogenization/OneDimHomogenization.lean` (1D periodic/harmonic-mean $H$-convergence base case)
- `PaperLib/Analysis/PDE/Homogenization/StochasticDifference.lean` (ergodic $\mathbb{Z}^d$-actions, $90^\circ$-equivariant planar isotropy, and Piatnitski--Remy Theorem 2.17)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2206_06895
lake exe axioms --module Papers.arxiv_2206_06895
```
