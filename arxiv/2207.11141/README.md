# `arxiv-2207.11141` — Deep Neural Networks on Diffeomorphism Groups for Optimal Shape Reparameterization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Elena Celledoni, Helge Glöckner, Jørgen Riseth, and Alexander Schmeding,
> *Deep neural networks on diffeomorphism groups for optimal shape reparameterization*,
> `arXiv:2207.11141v2` (published in *BIT Numerical Mathematics* **63**, 50 (2023),
> DOI: `10.1007/s10543-023-00989-5`).

## Source & Attribution

- **Title**: *Deep neural networks on diffeomorphism groups for optimal shape reparameterization*
- **Author(s)**: Elena Celledoni, Helge Glöckner, Jørgen Riseth, Alexander Schmeding
- **Copyright**: Copyright © 2022 Elena Celledoni, Helge Glöckner, Jørgen Riseth, Alexander Schmeding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11141 (`arXiv:2207.11141v2`); DOI: https://doi.org/10.1007/s10543-023-00989-5; *BIT Numerical Mathematics* **63**, 50 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Version Pin

- **Source version**: The staged source is pinned to `arXiv:2207.11141v2` (`main.tex`, 1,444 compiled lines). In `v2`, `main.tex` is self-contained and compiles Sections 1–7, Appendix A, and Appendix B directly; `introduction_new.tex`, `app-norm-estimate-strategies.tex`, and `customcommands.tex` in the source directory are uncompiled legacy files omitted from `main.tex`.
- **Formalized mathematical scope**:
  - **Section 2 & Section 5.3 (`main.tex`, Sections 2.1–2.4 and 5.3, lines 210–413, 1060–1104)**:
    Orientation-preserving diffeomorphism groups $\mathrm{Diff}^+([0, 1])$ and
    $\mathrm{Diff}^+([0, 1]^2)$ (including automatic boundary and interior invariance on
    $[0, 1]^2$), curve and surface immersion pre-shape spaces (modeling eq. (2.5), where
    `main.tex` line 274 writes $C^\infty(\Omega, \mathbb{R})$ typographically for 3D surfaces in
    $\mathbb{R}^3$, modeled with codomain `EuclideanSpace ℝ (Fin 3)`), orbit shape spaces, the
    SRVT, SRNF, and $Q$-transforms, antipodal SRVT non-convexity, exact reparametrization
    equivariance and $L^2$-distance invariance, induced curve and surface quotient shape
    pseudometrics and matching optimization energies, SRVT inversion, SRVT geodesic interpolation
    (including an explicit intended-domain non-vacuity witness for $\tau \in [0, 1]$), and direct /
    reparametrized convex shape interpolation.
  - **Section 3.1 (`main.tex`, lines 428–546)**: Boundary-fixing
    diffeomorphisms $\mathrm{Diff}_\partial(\Omega)$ on arbitrary nonempty compact convex subsets
    $\Omega \subseteq E$ with dense interior in a Banach space $E$ (simultaneously covering every
    norm on $\mathbb{R}^d$), the global open-embedding displacement chart
    $\kappa(\varphi) = \varphi - \mathrm{id}_\Omega$ onto its open image in
    $C^\infty_\partial(\Omega, E)$, the full Michal–Bastiani Fréchet manifold and Fréchet Lie group
    structure on $\mathrm{Diff}_\partial(\Omega)$ modeled on the infinite-dimensional closed Fréchet
    subspace $C^\infty_\partial(\Omega, E)$ (Section 3.1, lines 434–449), equivalence of
    $\mathrm{Lip}(f) < 1$ and $\|f\|_{\infty,\mathrm{op}} < 1$ defining $\mathcal{U}_1$, the 1D
    $f' > -1$ interval criterion (Example 3.0.1), Lemma 3.1 perturbation of identity
    ($\mathcal{U}_1 \subseteq \kappa(\mathrm{Diff}_\partial(\Omega))$), its $C^\ell$ generalization
    (Remark 3.2, lines 543–545), generation of the identity component of $\mathrm{Diff}_\partial(\Omega)$ by finite compositions
    from $\kappa^{-1}(\mathcal{U}_1)$, and the canonical group isomorphism
    $\mathrm{Diff}_\partial([0, 1]) \cong \mathrm{Diff}^+([0, 1])$.
  - **Section 3.2 (`main.tex`, lines 549–635)**: Stratified
    (boundary-tangent) vector fields $C^\infty_{\mathrm{str}}([0, 1]^d, \mathbb{R}^d)$ on cubes,
    Lemma 3.3 openness and topological embedding of $\kappa : \mathrm{Diff}([0, 1]^d)_0 \to
    C^\infty_{\mathrm{str}}([0, 1]^d, \mathbb{R}^d)$, full Michal–Bastiani Fréchet manifold and
    Fréchet Lie group structures on $\mathrm{Diff}([0, 1]^d)_0$ and $\mathrm{Diff}([0, 1]^d)$
    (via the left-coset atlas) together with smooth Lie-subgroup inclusions
    $\mathrm{Diff}([0, 1]^d)_0 \hookrightarrow \mathrm{Diff}([0, 1]^d)$ and
    $\mathrm{Diff}_\partial([0, 1]^d) \hookrightarrow \mathrm{Diff}([0, 1]^d)$ and submanifold
    slice compatibility, explicit infinite-dimensionality witnesses for the model Fréchet spaces,
    Proposition 3.4 perturbation of identity on the cube
    ($\mathcal{V}_1 \subseteq \kappa(\mathrm{Diff}([0, 1]^d)_0)$), and generation of
    $\mathrm{Diff}([0, 1]^d)_0$ by $\kappa^{-1}(\mathcal{V}_1)$. For the inclusion diagram on
    lines 598–607 (cf. Footnote 1, line 625), `CubeDiffeos.lean` proves for $d = 1$ the exact
    equalities $\mathcal{U}_1 = \mathcal{V}_1$ and
    $\kappa(\mathrm{Diff}_\partial([0, 1])) = \kappa(\mathrm{Diff}([0, 1])_0)$, for $d \ge 2$ the
    strict inclusions $\mathcal{U}_1 \subset \mathcal{V}_1$ and
    $\kappa(\mathrm{Diff}_\partial([0, 1]^d)_0) \subseteq
    \kappa(\mathrm{Diff}_\partial([0, 1]^d) \cap \mathrm{Diff}([0, 1]^d)_0) \subset
    \kappa(\mathrm{Diff}([0, 1]^d)_0)$, and for all $d \ge 1$ the strict inclusions
    $\mathcal{U}_1 \subset \kappa(\mathrm{Diff}_\partial([0, 1]^d))$,
    $\mathcal{V}_1 \subset \kappa(\mathrm{Diff}([0, 1]^d)_0)$,
    $\kappa(\mathrm{Diff}([0, 1]^d)_0) \subset C^\infty_{\mathrm{str}}([0, 1]^d, \mathbb{R}^d)
    \subset C^\infty([0, 1]^d, \mathbb{R}^d)$, and
    $\kappa(\mathrm{Diff}_\partial([0, 1]^d)) \subset \kappa(\mathrm{Diff}([0, 1]^d))$.
  - **Section 4 & Appendix A (`main.tex`, Section 4 and Appendix A, lines 636–920, 1201–1376)**:
    Quantitative $C^k$-norm estimates for $L$-fold compositions
    $((\mathrm{id}_\Omega + f_L) \circ \cdots \circ (\mathrm{id}_\Omega + f_1)) - \mathrm{id}_\Omega$
    (Proposition 4.1), exact recursion, partition formulas, monotonicity, and $1 \le k \le 10$
    values of the Schröder fourth-problem constants $M_k$ (OEIS A000311, Remark 4.2), the $C^m$
    extension (Remark 4.3), unconditional $C^0$ and Lipschitz chains for $k \in \{0, 1\}$ (Remark
    4.4), the unit-cube $\mathrm{Diff}([0, 1]^d)_0$ version (Remark 4.5), and the Appendix A
    local $\mu$-convexity seminorm characterization (Remark A.1).
  - **Section 5, Section 6.1 & Appendix B (`main.tex`, Sections 5.1–5.3, 6.1, and Appendix B, lines 965–1131, 1378–1418)**:
    Discrete curve and surface MSE loss functionals, truncated 1D sine and 2D tensor-product
    Fourier bases (dimension $M = 2(2N^2 + N)$), exact spectral/Frobenius Jacobian norms, feasible
    weight polytopes $\mathcal{W}^\varepsilon$, radial scaling projections $\pi$, end-to-end proofs
    that projected multi-layer curve and surface residual networks define elements of
    $\mathrm{Diff}^+([0, 1])$ and $\mathrm{Diff}^+([0, 1]^2)$ with quantitative $C^k$ bounds, the
    Section 6.1 Lissajous test curve and endpoint-normalized test diffeomorphism, and Appendix B
    unit norm-sum rescaling and grid derivative estimators.
- **Verification**: All theorems across every module are proved `sorry`-free under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Out-of-scope empirical/computational material**: Heuristic infinite-dimensional Riemannian
  gradient descent motivation (`main.tex` §2.3, lines 325–380), BFGS / PyTorch optimization prose
  (`main.tex` §5.4, lines 1105–1109), and empirical numerical convergence experiments, MNIST image
  plots, and Monte Carlo norm-ratio sampling (`main.tex` §6.1–6.3, lines 1123–1183, and the
  random-sampling protocol of Appendix B, lines 1400–1405) are outside scope.
- **Reusable foundations**: General locally convex theory of $C^m$/$C^\infty$ maps on compact convex
  bodies, self-diffeomorphism groups, Michal–Bastiani Fréchet manifolds / Lie groups, and Faà di
  Bruno / Schröder fourth-problem foundations live in
  `PaperLib.Analysis.Calculus.CompactSmoothMap.Basic`,
  `PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph`,
  `PaperLib.Analysis.Calculus.BastianiCalculus`,
  `PaperLib.Geometry.Lie.FrechetManifold`, and
  `PaperLib.Combinatorics.Enumerative.SchroderFourth`.

## Module Mapping

| Module | Source Sections (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2207_11141/Defs.lean` | §2.1 (lines 212–238) | Unit interval `[0, 1]`, orientation-preserving curve diffeomorphisms `CurveDiffPlus`, smooth curve immersions `CurveImmersion`, and curve shape orbit setoid `CurveShapeSpace`. |
| `Papers/arxiv_2207_11141/SurfaceImmersion.lean` | §2.1 (lines 264–312) | Unit square `[0, 1]^2`, partial derivatives, surface cross product, area factor, unit normal, Jacobian determinant, `SurfaceDiffPlus`, `SurfaceImmersion`, and `SurfaceShapeSpace`. |
| `Papers/arxiv_2207_11141/CurveShapeSpace.lean` | §2.1–2.2 (lines 234–324) | Curve SRVT and `Q`-transform, 1D `L^2` distance and Minkowski inequality, exact reparametrization invariance, curve energies, quotient pseudometrics, and infimum characterizations. |
| `Papers/arxiv_2207_11141/SurfaceShapeSpace.lean` | §2.1–2.2 (lines 264–324) | Product surface diffeomorphisms, boundary/interior invariance of `SurfaceDiffPlus`, SRNF (including translation non-invertibility) and surface `Q`-transform, 2D `L^2` invariance, quotient pseudometrics, and paraboloid/bump witnesses. |
| `Papers/arxiv_2207_11141/CurveBasis.lean` | §5.1–5.2 (lines 991–1017, 1056); App. B (lines 1407–1418) | Abstract weighted feasible polytopes and radial scaling projections, 1D sine basis, exact derivative norm `1`, `curveFeasibleSet`, `curveProject`, and Appendix B unit norm-sum rescaling. |
| `Papers/arxiv_2207_11141/SurfaceBasis.lean` | §5.2 (lines 1026–1058) | `SurfaceBasisIndex` of size `2(2N^2 + N)`, 2D tensor-product Fourier surface basis, boundary tangency, rank-one spectral = Frobenius norm, and exact Jacobian suprema `1` and `max(1/l, 2/k)`. |
| `Papers/arxiv_2207_11141/BoundaryPerturbation.lean` | §3.1 (lines 428–546) | Compact convex dense-interior bodies, openness and open-embedding of global chart `κ` on `Diff_∂(Ω)`, Lemma 3.1 perturbation of identity, Remark 3.2 `C^ℓ` extension, and Example 3.0.1 1D `f' > -1` characterization. |
| `Papers/arxiv_2207_11141/CompositionOperators.lean` | §4 (lines 712–918) | Exponential and operator perturbation chains, `compPerturb` and `compPerturbFin`, global chart `κ` product formulas, Lipschitz constants, and unconditional `C^0`/`C^1` bounds. |
| `Papers/arxiv_2207_11141/IteratedComposition.lean` | §4, App. A (lines 642–706, 796–809, 1202–1336) | Within-set Faà di Bruno formula on `UniqueDiffOn` sets and Appendix A binary / `L`-fold higher-order derivative estimates for `k >= 2`. |
| `Papers/arxiv_2207_11141/BoundaryDiffeos.lean` | §2.1, §2.4, §3.1, §5.1 (lines 218–263, 388–403, 419, 625, 991–1017) | Identity-component generation of `Diff_∂(Ω)` by `κ⁻¹(U₁)`, group isomorphism `Diff_∂([0, 1]) ≃* Diff⁺([0, 1])`, deep projected 1D curve networks in `CurveDiffPlus`, and 2D unit-disk swirl witness. |
| `Papers/arxiv_2207_11141/SurfaceProjection.lean` | §5.2 (lines 1044–1058) | Sharp surface basis Lipschitz constants `surfaceBasisLip`, eq. (5.9) counterexamples (`η₁,₁`, `φ₁,₁`, and projection failure), and sharp projected surface residual Lipschitz bounds. |
| `Papers/arxiv_2207_11141/CubeStratified.lean` | §3.2 (lines 549–593) | Cube geometry `[0, 1]^d` under arbitrary norm equivalence, boundary facets, stratified vector fields `C^∞_str`, cube unit-Lipschitz neighborhood `V₁`, and Proposition 3.4 perturbation of identity. |
| `Papers/arxiv_2207_11141/CubeChart.lean` | §3.2 (lines 559–593) | Facet invariance across `Diff([0, 1]^d)_0`, Lemma 3.3 open-embedding global chart `κ` on `Diff([0, 1]^d)_0`, and boundary-fixing submanifold slice compatibility. |
| `Papers/arxiv_2207_11141/CurveInterpolation.lean` | §5.3, §6.1 (lines 1060–1084, 1112–1131) | Exact SRVT inversion `R⁻¹`, curve SRVT geodesics (with intended-domain non-vacuity witness), direct and reparametrized convex curve interpolation, Lissajous curve, and Section 6.1 analytic test diffeomorphism with endpoint discrepancy repair. |
| `Papers/arxiv_2207_11141/MultipleComposition.lean` | §4, App. A, App. B (lines 636–750, 1337–1418) | Proposition 4.1 `C^k` composition bounds, Schröder constants `M_k` decreasing-tuple and `1..10` table, Remarks 4.3–4.5, Remark A.1 explicit local `μ`-convexity, and Appendix B ratio and rescaled curve bounds. |
| `Papers/arxiv_2207_11141/CubeDiffeos.lean` | §3.2, §5.2 (lines 598–633, 1026–1058) | Full cube inclusion diagram for `d = 1` and `d >= 2` (Footnote 1), connected-component generation by `κ⁻¹(V₁)`, `jacDet > 0` bridge to `SurfaceDiffPlus`, deep 2D projected surface residual networks, and `η₁,₁` boundary-moving witness. |
| `Papers/arxiv_2207_11141/ShapeOptimization.lean` | §2.2, §4, §5.1–5.3, App. B (lines 317–324, 985–1084, 1384–1418) | Antipodal SRVT non-convexity, discrete curve and surface MSE losses, convex surface shape interpolation, end-to-end deep neural-network `C^k` bounds, and Appendix B `CurveDiffPlus` witness. |
| `Papers/arxiv_2207_11141/BastianiSmoothOps.lean` | §3.1–3.2 (lines 432–449, 551–564) | Locally convex / Fréchet topologies on `CompactSmoothMap`, `boundaryVanishingSubmodule`, and `cubeStratifiedSmooth`; joint continuity and Bastiani $C^\infty$ smoothness of composition $(f, g) \mapsto f \circ (\mathrm{id}_\Omega + g)$ on open submodules. |
| `Papers/arxiv_2207_11141/BastianiLieGroup.lean` | §3.1 (lines 432–449) | Bastiani $C^\infty$ inversion in displacement coordinates and `FrechetLie.IsSmoothFrechetManifold` / `FrechetLie.IsFrechetLieGroup` instances on `Diff_∂(Ω)`. |
| `Papers/arxiv_2207_11141/BastianiCubeLieGroup.lean` | §3.1–3.2, Lemma 3.3 (lines 438–443, 551–564) | `FrechetLie.IsSmoothFrechetManifold` / `FrechetLie.IsFrechetLieGroup` instances on `Diff([0, 1]^d)_0` and `Diff([0, 1]^d)`, Lemma 3.3 smooth subgroup inclusions (`FrechetLie.IsSmooth`), and infinite-dimensionality witnesses for the model Fréchet spaces. |

## Formalization Notes

Source: Elena Celledoni, Helge Glöckner, Jørgen Riseth, and Alexander Schmeding,
*Deep neural networks on diffeomorphism groups for optimal shape reparameterization*,
`arXiv:2207.11141v2` (`main.tex`). Both mathematical discrepancies
documented below remain present in `arXiv:2207.11141v2`.

---

### 1. Jacobian Frobenius / Lipschitz Constants for the 2D Surface Basis Fields (`arXiv:2207.11141v2`, `main.tex`, eq. (5.9), lines 1050–1052)

1. **Compiled source location (`arXiv:2207.11141v2`, `main.tex`, lines 1028–1035 and 1044–1058)**:
   For the first-component basis vector fields on $\Omega = [0, 1]^2$,
   $$\xi_k(x, y) = \frac{\sin(\pi k x)}{\pi k}, \quad \eta_{k, l}(x, y) = \frac{\sin(\pi k x)\cos(2\pi l y)}{\pi k l}, \quad \phi_{k, l}(x, y) = \frac{\sin(\pi k x)\sin(2\pi l y)}{\pi k l}$$
   ($k, l \in \{1, \dots, N\}$), lines 1044–1053 bound the Lipschitz constants via
   $$L_n = \sup_{x \in \Omega} \|D f_n(x)\|_2 \le \sup_{x \in \Omega} \|D f_n(x)\|_F$$
   and state in eq. (5.9) (line 1051):
   $$L^\xi_k = 1, \quad L^\eta_{k, l} = \frac{\sqrt{k^2 + 2 l^2}}{k l}, \quad L^\phi_{k, l} = \frac{\sqrt{k^2 + 2 l^2}}{k l}.$$

2. **Explanation of the discrepancy**:
   Differentiating $f(x, y) = (\eta_{k, l}(x, y), 0)$ gives a rank-one $2 \times 2$ Jacobian matrix
   whose spectral and Frobenius norms coincide:
   $$\|D(\eta_{k, l}, 0)(x, y)\|_2 = \|D(\eta_{k, l}, 0)(x, y)\|_F = \sqrt{\frac{\cos^2(\pi k x)\cos^2(2\pi l y)}{l^2} + \frac{4\sin^2(\pi k x)\sin^2(2\pi l y)}{k^2}}$$
   (and analogously for $(\phi_{k, l}, 0)$ with $\cos(2\pi l y)$ and $\sin(2\pi l y)$ swapped). The
   coefficient of $l^2$ under the radical in the separate trigonometric upper bound is $4$ (from
   squaring the factor $2$ in $\partial_y \cos(2\pi l y) = -2\pi l \sin(2\pi l y)$) rather than $2$,
   yielding $\frac{\sqrt{k^2 + 4 l^2}}{k l}$. Moreover, because the squared norm is bilinear in
   $(a, b) = (\cos^2(\pi k x), \cos^2(2\pi l y)) \in [0, 1]^2$ with value
   $a b / l^2 + 4(1 - a)(1 - b)/k^2$, its exact supremum over $(x, y) \in [0, 1]^2$ is attained at
   the corners $(1, 1)$ and $(0, 0)$:
   $$\sup_{(x, y) \in [0, 1]^2} \|D(\eta_{k, l}, 0)(x, y)\|_2 = \sup_{(x, y) \in [0, 1]^2} \|D(\eta_{k, l}, 0)(x, y)\|_F = \max\!\left(\frac{1}{l}, \frac{2}{k}\right).$$
   Whenever $k^2 < 2 l^2$ — in particular already at the fundamental mode $(k, l) = (1, 1)$ — the
   actual Lipschitz constant $\max(1/l, 2/k) = 2/k$ exceeds the printed value
   $\frac{\sqrt{k^2 + 2 l^2}}{k l}$ (at $k = l = 1$, $2 > \sqrt{3}$). Consequently, using
   $L^\eta_{1, 1} = \sqrt{3}$ in the radial projection operator $\pi$ (eq. (5.10), line 1056) leaves
   fixed weights $w = (1 - \varepsilon)/\sqrt{3}$ ($0 < \varepsilon < 1 - \sqrt{3}/2$) whose
   residual map has Lipschitz constant $2(1 - \varepsilon)/\sqrt{3} > 1$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2207_11141/SurfaceProjection.lean`)**:
   - `Papers.arxiv_2207_11141.surfEtaField₁_counterexample_eq49`: evaluates
     $\|D(\eta_{1, 1}, 0)(1/2, 1/4)\|_2 = 2 > \sqrt{3}$ on $[0, 1]^2$ and refutes `LipschitzOnWith`
     with constant $\sqrt{3}$ (the suffix `_eq49` reflects standalone equation numbering `(4.9)`,
     corresponding to eq. (5.9) in `main.tex`).
   - `Papers.arxiv_2207_11141.surfPhiField₁_counterexample_eq49`: evaluates
     $\|D(\phi_{1, 1}, 0)(1/2, 0)\|_2 = 2 > \sqrt{3}$ on $[0, 1]^2$ and refutes `LipschitzOnWith`
     with constant $\sqrt{3}$.
   - `Papers.arxiv_2207_11141.surfEtaField₁_fderiv_gt_statedSurfaceBound` and
     `Papers.arxiv_2207_11141.surfPhiField₁_fderiv_gt_statedSurfaceBound`: prove for every positive
     integer pair $(k, l)$ with $k^2 < 2 l^2$ that
     $\sup_{x \in [0, 1]^2} \|D f(x)\|_2 > \frac{\sqrt{k^2 + 2 l^2}}{k l}$.
   - `Papers.arxiv_2207_11141.weightedProject_statedSurfaceBound_not_one_lipschitz`: shows at
     $(k, l) = (1, 1)$ and $\varepsilon = 1/10$ that a weight vector fixed by the projection operator
     using $\sqrt{3}$ produces a residual vector field that is not $1$-Lipschitz on $[0, 1]^2$.

4. **Repaired statements (`Papers/arxiv_2207_11141/SurfaceBasis.lean`, `Papers/arxiv_2207_11141/SurfaceProjection.lean`, `Papers/arxiv_2207_11141/CubeDiffeos.lean`)**:
   - `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfEtaField₁`,
     `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfPhiField₁`,
     `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfEtaField₂`, and
     `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfPhiField₂`: establish the exact supremum
     $\max(1/l, 2/k)$ on $[0, 1]^2$.
   - `Papers.arxiv_2207_11141.norm_fderiv_surfEtaField₁_le_frobenius` and
     `Papers.arxiv_2207_11141.norm_fderiv_surfPhiField₁_le_frobenius`: establish the
     separate-bound Frobenius inequality $\le \frac{\sqrt{k^2 + 4 l^2}}{k l}$.
   - `Papers.arxiv_2207_11141.surfaceBasisLip`,
     `Papers.arxiv_2207_11141.lipschitzWith_surfaceResidual_project`, and
     `Papers.arxiv_2207_11141.surfaceDeepProjectedDiffPlus`: prove that projecting weights with
     the sharp constants $\max(1/l, 2/k)$ guarantees $\mathrm{Lip}(f_\ell) \le 1 - \varepsilon < 1$
     and hence that every layer and multi-layer composition belongs to $\mathrm{Diff}^+([0, 1]^2)$.

---

### 2. Endpoint Normalization of the Analytic Test Diffeomorphism (`arXiv:2207.11141v2`, `main.tex`, eq. (6.1), lines 1115–1121)

1. **Compiled source location (`arXiv:2207.11141v2`, `main.tex`, lines 1115–1121, eq. (6.1))**:
   As an analytical curve-reparametrization test example on $\Omega = [0, 1]$, line 1118 specifies
   $$c(t) = [\cos(2\pi t), \sin(4\pi t)], \qquad \varphi(t) = \frac{\log(20 t + 1)}{2 \log(21)} + \frac{1 + \tanh(20(t - 0.5))}{4 \tanh(10)}.$$

2. **Explanation of the discrepancy**:
   Membership in $\mathrm{Diff}^+([0, 1])$ (`main.tex`, eq. (2.2), line 220) requires
   $\varphi(0) = 0$ and $\varphi(1) = 1$. Over $\mathbb{R}$, since $0 < \tanh(10) < 1$ and
   $\tanh(-10) = -\tanh(10)$, evaluating the printed expression at $t = 0$ and $t = 1$ gives
   $$\varphi(0) = \frac{1 - \tanh(10)}{4 \tanh(10)} = \frac{1}{2(e^{20} - 1)} > 0, \qquad \varphi(1) = 1 + \frac{1 - \tanh(10)}{4 \tanh(10)} > 1$$
   (an offset of $\approx 1.03 \times 10^{-9}$, invisible in IEEE-754 single-precision arithmetic
   where $\tanh(10)$ rounds to $1$). Replacing the constant $1$ in the numerator of the second term
   by $\tanh(10)$ gives the exact affine normalization of $\tanh(20(t - 0.5))$ onto $[0, 1/2]$:
   $$\tilde{\varphi}(t) = \frac{\log(20 t + 1)}{2 \log(21)} + \frac{\tanh(10) + \tanh(20(t - 0.5))}{4 \tanh(10)},$$
   which satisfies $\tilde{\varphi}(0) = 0$, $\tilde{\varphi}(1) = 1$, and $\tilde{\varphi}'(t) > 0$
   for all $t \in [0, 1]$.

3. **Compiling Lean counterexample (`Papers/arxiv_2207_11141/CurveInterpolation.lean`)**:
   - `Papers.arxiv_2207_11141.section51StatedPhi_endpoint_discrepancy`: proves for the printed
     expression `section51StatedPhi` on $[0, 1]$ that `0 < section51StatedPhi 0`,
     `1 < section51StatedPhi 1`, and `¬ MapsTo section51StatedPhi unitIntervalSet unitIntervalSet`.

4. **Repaired statement (`Papers/arxiv_2207_11141/CurveInterpolation.lean`)**:
   - `Papers.arxiv_2207_11141.section51CurveDiff`,
     `Papers.arxiv_2207_11141.section51CurveDiff_ne_one`,
     `Papers.arxiv_2207_11141.lissajousCurve_reparam_section51CurveDiff_srvtShapeDist`, and
     `Papers.arxiv_2207_11141.lissajousCurve_reparam_section51CurveDiff_qShapeDist`: construct the
     smooth orientation-preserving diffeomorphism $\tilde{\varphi} \in \mathrm{Diff}^+([0, 1])$ and
     verify that reparametrizing `lissajousCurve` by `section51CurveDiff` has zero quotient SRVT
     and $Q$-transform shape distance from `lissajousCurve`.
