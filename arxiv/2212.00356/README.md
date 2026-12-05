# Controlled-Source Electromagnetic Modelling Using High-Order FDTD on a Nonuniform Grid

Lean 4 formalization of the mathematical theory from:

- **Title**: *Controlled-source electromagnetic modelling using high order finite-difference time-domain method on a nonuniform grid*
- **Authors**: Pengliang Yang and Rune Mittet
- **Preprint / Publication**: `arXiv:2212.00356` (https://arxiv.org/abs/2212.00356), published DOI `10.1190/geo2022-0134.1` (2022)

## Formalization Notes

The items below record three discrepancies found in intermediate derivation steps of the staged LaTeX source `HFD_CSEM_NUgrid.tex` for `arXiv:2212.00356` (Pengliang Yang and Rune Mittet, *Controlled-source electromagnetic modelling using high order finite-difference time-domain method on a nonuniform grid*, DOI `10.1190/geo2022-0134.1`). In each case, the paper's main downstream mathematical conclusion (the CFL stability criterion and the convergence of the geometric grid-stretching fixed-point iteration) remains valid once the intermediate step is repaired.

All counterexamples and amended theorems are formalized in `Papers/arxiv_2212_00356/ErrataCounterexamples.lean` (with supporting theory in `Papers/arxiv_2212_00356/LeapfrogStability.lean`, `Papers/arxiv_2212_00356/Stability.lean`, and `PaperLib/NumericalAnalysis/FiniteDifference/GeometricGridIteration.lean`).

---

### 1. Unitary/Orthogonal Diagonalizability of the Amplification Matrix

- **Source location**: Section 2.2 (*Stability condition*), `HFD_CSEM_NUgrid.tex`, lines 602–605 (`arXiv:2212.00356`).
- **Source statement**: The text assumes an eigendecomposition $\mathbf{A} = \bar{\mathbf{V}}\mathbf{\Lambda}\bar{\mathbf{V}}^T$ with $\bar{\mathbf{V}}^T \bar{\mathbf{V}} = \mathbf{I}$ (referred to as a unitary matrix).
- **Note**: The block leap-frog amplification matrix
  $$\mathbf{A} = \begin{bmatrix} \mathbf{I} & \Delta t \, \varepsilon^{-1} C \\ -\Delta t \, \mu^{-1} C & \mathbf{I} - \Delta t^2 (\varepsilon\mu)^{-1} C^2 \end{bmatrix}$$
  need not be normal, symmetric, unitarily diagonalizable, orthogonally diagonalizable, or even diagonalizable over $\mathbb{C}$ (at the CFL boundary):
  1. For $C = \mathrm{curlSymbolMatrix}(0, 0, i)$ and $(\Delta t, \varepsilon, \mu) = (1, 1, 1)$, $\mathbf{A}\mathbf{A}^* \neq \mathbf{A}^*\mathbf{A}$, so $\mathbf{A}$ admits no unitary eigendecomposition $\mathbf{U}\mathbf{\Lambda}\mathbf{U}^*$.
  2. For the same $C$ and $(\Delta t, \varepsilon, \mu) = (1, 1, 2)$, $\mathbf{A}^T \neq \mathbf{A}$, $\mathbf{A}\mathbf{A}^T \neq \mathbf{A}^T\mathbf{A}$, and $\mathbf{A}\mathbf{A}^* \neq \mathbf{A}^*\mathbf{A}$, ruling out both $\mathbf{V}\mathbf{\Lambda}\mathbf{V}^T$ and $\mathbf{U}\mathbf{\Lambda}\mathbf{U}^*$.
  3. At the CFL boundary $(\Delta t, \varepsilon, \mu) = (2, 1, 1)$ with the same $C$, $(\mathbf{A} + \mathbf{I})\mathbf{w} \neq 0$ while $(\mathbf{A} + \mathbf{I})^2 \mathbf{w} = 0$, so $\mathbf{A}$ has a nontrivial Jordan block and is not diagonalizable over $\mathbb{C}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_normal`
  - `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_unitarily_diagonalizable`
  - `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_orthogonally_diagonalizable`
  - `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_cfl_boundary_not_diagonalizable`
- **Amended result**: The eigenvalue elimination and CFL stability criterion do not require normality or diagonalizability; they hold directly for every eigenpair $(\lambda, (\mathbf{v}_E, \mathbf{v}_H))$ of $\mathbf{A}$ via `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_elim` and `Papers.arxiv_2212_00356.fdtd_nonuniform_cfl_stability` (and `Papers.arxiv_2212_00356.fdtd_nonuniform_cfl_stability_imag`).

---

### 2. Spurious $\mu^{-1}$ Factor in the First Block Eigenvalue Equation

- **Source location**: Section 2.2 (*Stability condition*), `HFD_CSEM_NUgrid.tex`, line 622 (`arXiv:2212.00356`).
- **Source statement**: From the block eigenvalue equation (lines 608–617), the first component is written as $\Delta t \epsilon^{-1}\mu^{-1}\nabla\times \mathbf{V}_H = \mathbf{V}_E(\mathbf{\Lambda}-\mathbf{I})$.
- **Note**: The top row of $\mathbf{A}$ (lines 593 and 609) is $[\mathbf{I}, \; \Delta t \epsilon^{-1}\nabla\times]$, giving $\Delta t \epsilon^{-1}\nabla\times \mathbf{V}_H = \mathbf{V}_E(\mathbf{\Lambda}-\mathbf{I})$ without $\mu^{-1}$. Whenever $\Delta t, \epsilon, \mu \neq 0$, $\mu \neq 1$, and $C_{\mathrm{bwd}} \mathbf{v}_H \neq 0$, the extra $\mu^{-1}$ factor makes the line-622 equation false (while the subsequent elimination equation on line 628 already uses the corrected relation without the extra $\mu^{-1}$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_line622_ne`
  - `Papers.arxiv_2212_00356.erratum_line622_spurious_mu_inv_witness` (concrete CFL-stable 3D plane-wave eigenpair with $\Delta t = 1$, $\varepsilon = 1$, $\mu = 2$)
- **Amended result**: `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_components` and `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_elim` establish the exact top-row equation $(\Delta t / \varepsilon) C_{\mathrm{bwd}} \mathbf{v}_H = (\lambda - 1) \mathbf{v}_E$ and the eliminated magnetic equation $(\lambda - 1)^2 \mathbf{v}_H = -(\Delta t^2 / (\varepsilon\mu)) \lambda (C_{\mathrm{fwd}} C_{\mathrm{bwd}}) \mathbf{v}_H$.

---

### 3. Global Derivative Bound $|g'(r)| < 1$ and Derivative Identity in the Grid-Stretching Proof

- **Source location**: Section 2.3 (*Grid stretching*), `HFD_CSEM_NUgrid.tex`, lines 721–727 (`arXiv:2212.00356`).
- **Source statement**: To justify global convergence of $r^{k+1} = g(r^k) = \bigl(\frac{L_x}{\Delta x}(r - 1) + 1\bigr)^{1/n}$ from any $r^0 > 1$, the proof asserts for general $r > 1$ that
  $$|g'(r)| = \frac{L_x}{n\Delta x}\left(\frac{L_x}{\Delta x}(r-1)+1\right)^{1/n - 1} = \frac{1}{n}\bigl(r^{-(n-1)} + r^{-(n-2)} + \cdots + 1\bigr) < 1.$$
- **Note**: For every stretched grid ($n \ge 2$, $\Delta x > 0$, $n\Delta x < L_x$), $g'(1) = L_x / (n\Delta x) > 1$, so by continuity there is a nonempty open interval $(1, r_{\mathrm{crit}})$ on which $g'(r) > 1$ and $|g'(r)| < 1$ fails. Moreover, the substitution $\frac{L_x}{\Delta x} = \frac{r^n - 1}{r - 1}$ used to rewrite $g'(r)$ as $n^{-1}\sum_{j=0}^{n-1} r^{-j}$ holds for $r > 1$ if and only if $r$ already equals the exact fixed point $r^*$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2212_00356.exists_Ioo_one_lt_geomStretchDeriv` and `Papers.arxiv_2212_00356.exists_gt_one_deriv_geomStretchMap_gt_one` (for every stretched grid $n \ge 2$, $n\Delta x < L_x$)
  - `Papers.arxiv_2212_00356.geomStretchDeriv_eq_recipSum_iff` (characterizes exact equality iff $\Delta x \sum_{j=0}^{n-1} r^j = L_x$)
  - `Papers.arxiv_2212_00356.erratum_geomStretchDeriv_deepWater_witness` (deep-water vertical grid $n = 40$, $\Delta z = 40\text{ m}$, $L_z = 3800\text{ m}$ at $r = 1.01$)
  - `Papers.arxiv_2212_00356.erratum_geomStretchDeriv_two_cell_witness` (two-cell grid $n = 2$, $\Delta x = 1$, $L_x = 3$, $r^* = 2$ at $r = 1.1$)
- **Amended result**: Despite $|g'(r)| > 1$ near $r = 1$, the convergence claim itself holds globally from every $r^0 > 1$. Because $g$ is strictly increasing and concave on $[1, \infty)$ with $g(r) > r$ on $(1, r^*)$ and $g(r) < r$ on $(r^*, \infty)$ (and $0 < g'(r) < 1$ on $[r^*, \infty)$), the iterates $r^{k+1} = g(r^k)$ converge monotonically to the unique fixed point $r^* > 1$ from every $r^0 > 1$. Formalized in `Papers.arxiv_2212_00356.geomStretchMap_repaired_convergence` and `NumericalAnalysis.tendsto_iterate_geomStretchMap`.

## Source & Attribution

- **Title**: *Controlled-source electromagnetic modelling using high order finite-difference time-domain method on a nonuniform grid*
- **Author(s)**: Pengliang Yang, Rune Mittet
- **Copyright**: Copyright © 2022 Pengliang Yang, Rune Mittet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00356 (`arXiv:2212.00356`); DOI: https://doi.org/10.1190/geo2022-0134.1; Published (math.NA, DOI 10.1190/geo2022-0134.1; staged LaTeX source `HFD_CSEM_NUgrid.tex`, dated 2022-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, translating the mathematical statements and proofs into Lean 4 and documenting three intermediate derivation discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors, copyright holders, or publisher is implied.

## Scope

All definitions and theorems in this formalization are verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

- **Formalized**: All analytical and algebraic derivations in Section 2 (Maxwell systems in the diffusive and fictitious wave domains, conductivity tensors, correspondence principle, Green's function recovery, fictitious wave transform damping and steady-state convergence), Subsection 2.1 (conventional staggered-grid $O(\Delta x)$ inconsistency, Vandermonde 1D and 3D tensor-product interpolation and first-derivative operators, coincident-node reduction, high-order polynomial exactness and truncation error bounds), Subsection 2.2 (leap-frog amplification matrix, eigenpair elimination, quadratic unit-circle criterion, 3D double-curl identity, nonuniform staggered-grid CFL condition, uniform second-order Yee specialization), Subsection 2.3 (geometric progression grid stretching, ceiling cell count, fixed-point iteration existence/uniqueness/global convergence, geometric self-similarity weight scaling $\alpha_l(i) = a_l / (\Delta x \, r^i)$, monotonicity of $D_x^{\max}$), Subsection 2.4 (exponential damping order in frequency and tail convergence), Section 3.2 (VTI anisotropy ratio and stretched-grid parameter witnesses such as $1.05^{40} > 7$), Section 4 (16x space-time refinement cost scaling), and Appendix A (uniform staggered odd-square Vandermonde weights for $L = 1, 2, 3$ and $O(\Delta x^{2L})$ error).
- **Outside formal scope**: The empirical 3D numerical experiments, CPU runtime timings, convolutional PML (CPML) absorbing boundary runs, FFT air-wave propagation tests, and numerical benchmark comparisons against `empymod` and `emg3d` reported in Subsections 2.4 and 3.1–3.3 and Section 4.

## Module Map

| Paper section | Lean module | Main contents |
|---|---|---|
| Umbrella export | `Papers/arxiv_2212_00356.lean` | Public re-export of all paper modules |
| Sec. 2, Subsec. 2.4, Sec. 3.2 | `Papers/arxiv_2212_00356/MaxwellDomains.lean` | VTI/isotropic conductivity tensors, VTI anisotropy ratio, fictitious frequency $\omega'$, correspondence factor $\gamma$, damping monotonicity, frequency-domain correspondence principle |
| Sec. 2, Subsec. 2.4 | `Papers/arxiv_2212_00356/FictitiousWave.lean` | Time-domain diffusive/wave Maxwell equations, $\partial_t \leftrightarrow -i\omega$ equivalence, Green's function recovery, exponential tail and steady-state convergence of the fictitious wave transform, plane-wave witnesses |
| Subsec. 2.2 | `Papers/arxiv_2212_00356/LeapfrogStability.lean` | Source-free leap-frog FDTD step, block amplification matrix, direct eigenpair elimination, characteristic quadratic, sharp unit-circle stability criterion $0 \le \alpha \le 4$ |
| Subsec. 2.2, Sec. 4 | `Papers/arxiv_2212_00356/Stability.lean` | 3D curl symbol matrix, discrete double-curl identity, staggered plane-wave symbols, $D_x^{\max}$, nonuniform CFL stability theorem, Yee CFL equivalence, 16x refinement cost scaling |
| Sec. 2, Subsec. 2.1, App. A | `Papers/arxiv_2212_00356/VandermondeDiscretization.lean` | Conventional 2-point staggered $O(\Delta x)$ inconsistency, Vandermonde 1D & 3D tensor-product interpolation and differentiation, uniform odd-square staggered weights ($L = 1, 2, 3$), $O(\Delta x^{2L})$ error bounds |
| Sec. 2, Subsec. 2.3, Sec. 3.2 | `Papers/arxiv_2212_00356/NonuniformStaggeredFDTD.lean` | Geometric-grid weight scaling $\alpha_l(i) = a_l / (\Delta x \, r^i)$, $D_x^{\max}$ monotonicity, 3D staggered Yee FDTD update and discrete $\nabla \cdot \mathbf{H} = 0$ conservation, deep-water witnesses |
| Subsecs. 2.2–2.3 (formalization notes) | `Papers/arxiv_2212_00356/ErrataCounterexamples.lean` | Concrete counterexamples and amended theorems for three intermediate derivation discrepancies documented in `## Formalization Notes` |
| Numerical analysis (Subsec. 2.1) | `PaperLib/NumericalAnalysis/FiniteDifference/VandermondeStencil.lean` | General shifted Vandermonde matrices, invertibility, polynomial exactness, Lagrange/Fornberg bridges, affine covariance, Taylor remainder bounds, and symmetric $O(h^{2L})$ superconvergence |
| Numerical analysis (Subsec. 2.1, App. A) | `PaperLib/NumericalAnalysis/FiniteDifference/StaggeredUniformStencil.lean` | Reduced odd-square Vandermonde system, equivalence with full $2L$-node uniform staggered stencils, and closed-form weights for $L = 1, 2, 3$ |
| Numerical analysis (Subsec. 2.3) | `PaperLib/NumericalAnalysis/FiniteDifference/GeometricGrid.lean` | Geometric progression grids, staggered-midpoint offset inconsistency, Mulder's ceiling interval bounds, and existence/uniqueness of the stretching ratio |
| Numerical analysis (Subsec. 2.3) | `PaperLib/NumericalAnalysis/FiniteDifference/GeometricGridIteration.lean` | Fixed-point map $g(r)$, derivative analysis, monotone trapping, global monotone convergence from every $r_0 > 1$, and contraction rate on $[r^*, \infty)$ |
