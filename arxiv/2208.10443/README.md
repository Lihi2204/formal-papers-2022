# Rapid Evaluation of Newtonian Potentials on Planar Domains (`arXiv:2208.10443v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the analytical and numerical-analysis framework in Zewen Shen
and Kirill Serkh, *"Rapid evaluation of Newtonian potentials on planar domains"*
(`arXiv:2208.10443v4`, updated December 9, 2023; compiled source
`test225.tex`, October 3, 2023; published in *SIAM Journal on
Scientific Computing*, 2024, DOI `10.1137/22M1526666`).

All sound mathematical definitions, Green's third identity reductions, Helsing–Ojala contour
recurrences, bivariate monomial interpolation and stability estimates, Gordon–Hall curved-simplex
constructions, alternating anti-Laplacian dynamic programs, time-complexity estimates, and
analytical Poisson benchmarks across Sections 1–5 are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Three literal statement discrepancies in
`test225.tex` (`arXiv:2208.10443v4`)—missing branch-cut /
$+2\pi i \mathcal{N}_x$ hypotheses in eq. (9c) of Section 2.2,
insufficiency of star-shapedness alone for Gordon–Hall injectivity and containment in Section 3
(eq. (12)), and chained `=` between $x$- and $y$-swept anti-Laplacians plus $O(N^2)$
matrix-nonzero claims in Section 4.1 (eqs. (20a)–(20b))—are accompanied by
compiling standard-Lean-axioms counterexamples and sharp repaired theorems (see
`## Formalization Notes`), with zero downstream results omitted.

## Source & Attribution

- **Title**: *Rapid evaluation of Newtonian potentials on planar domains*
- **Author(s)**: Zewen Shen, Kirill Serkh
- **Copyright**: Copyright © 2022 Zewen Shen, Kirill Serkh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10443 (`arXiv:2208.10443v4`, updated December 9, 2023;
  compiled source `test225.tex`, October 3, 2023; DOI:
  https://doi.org/10.1137/22M1526666, *SIAM Journal on Scientific Computing*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

### Reusable Mathematical Foundations (`PaperLib/` & `TauCeti`)

| Module | Scope |
| :--- | :--- |
| `PaperLib.Analysis.MvPolynomial.AntiLaplacian` | Algebraic Laplacian on `MvPolynomial (Fin 2) R`, explicit alternating monomial anti-Laplacians (`antiLaplacianX`, `antiLaplacianY`, `antiLaplacianBalanced`), right-inverse identities, harmonic kernel difference, and support cardinality bounds |
| `PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel` | Planar single- and double-layer kernels (`singleLayerKernel`, `doubleLayerKernel`), 2-D clockwise rotation `clockwiseRot2D`, curve speed, outer unit normal parameterization, `unitSegmentCurve`, and `unitCircleCurve` |
| `TauCeti.Analysis.Green.Jordan` | Jordan contour Green's flux theorem (`TauCeti.Green.green_ac_flux_jordan`) |
| `TauCeti.Analysis.Contour.Winding.Number.Basic` & `TauCeti.Analysis.Contour.Winding.Integer` | Contour winding numbers (`TauCeti.Contour.windingNumber`) and integer-valuedness on closed contours (`TauCeti.Contour.exists_int_windingNumber_of_closed`) |

### Paper Modules (`Papers/arxiv_2208_10443/`, `namespace Papers.arxiv_2208_10443`)

| Module | Paper Sections | Highlights |
| :--- | :--- | :--- |
| `Papers.arxiv_2208_10443.GreenIdentity` | Section 2.1 | Euclidean-to-complex isometric bridge (`toComplexLinearIsometryEquiv`), Green boundary flux (`greenBoundaryFlux`), interior and exterior Jordan Green's third identity (`green_third_identity_jordan`), and unit-circle witnesses |
| `Papers.arxiv_2208_10443.ContourMoments` | Section 2.2 | Complex Cauchy and logarithmic representations of planar double- and single-layer integrals, monomial contour integrals (`monomialCauchyContour`, `monomialLogContour`), and general-endpoint recurrences |
| `Papers.arxiv_2208_10443.PoissonGreenKernel` | Sections 1, 2.1 (eqs. (1), (3), (4)) | Infinite-space Green's function $G(x, y) = \frac{1}{2\pi}\log\|x - y\|$, distributional $\Delta G = \delta$, Newtonian potential $\mathcal{N}_\Omega[f]$ (`ℂ` and `ℝ²`), algebraic properties, and full-plane Poisson equation $\Delta \mathcal{N}_{\mathbb{R}^2}[f] = f$ |
| `Papers.arxiv_2208_10443.NewtonianPotential` | Section 2.1 (eq. (4)) | Distributional symmetry $\int \mathcal{N}_\Omega[f] \Delta\psi = \int_\Omega f \psi$, classical interior PDE $\Delta \mathcal{N}_\Omega[f] = f$, and exterior harmonicity on `ℂ` and `ℝ²` |
| `Papers.arxiv_2208_10443.PoissonGreenIdentity` | Section 2.1 (Theorem 2.1, eq. (5)) | Poisson-sign boundary flux (`poissonGreenBoundaryFlux`), Green's third identity (`green_third_identity_poisson`, `green_third_identity_poisson_pos`, `green_third_identity_poisson_of_laplacian_eq`), and unit-circle witnesses |
| `Papers.arxiv_2208_10443.HelsingOjala` | Section 2.2 (eqs. (6)–(8)) | Layer potentials (`singleLayerPot`, `doubleLayerPot`), polynomial contour expansions (`polyCauchyContour_eq_sum`, `polyLogContour_eq_sum`), affine Vandermonde rescaling (`affineVandermondeTransform`), and rotated branch-cut geometry (`straightSegment_rotated_slitPlane_of_notMem_segment`, `curvedArc_rotated_slitPlane_of_re_pos`) |
| `Papers.arxiv_2208_10443.HelsingOjalaUnitEndpoints` | Section 2.2 (eqs. (9a)–(9c)) | `[-1, 1]` endpoint specialization, closed return loop (`unitReturnLoop`), winding-number base case (eq. (9a), `helsingOjala_cauchy_unitEndpoints_zero`), continuous-branch log recurrence (`helsingOjala_log_unitEndpoints_of_slitPlane`, `helsingOjala_log_unitEndpoints_of_branch`), and upper-semicircle witness and refutations (`upperSemicircle_principalLog_recurrence_false`) |
| `Papers.arxiv_2208_10443.CurvedSimplex` | Sections 3 (eq. (12)), 5.1 (eq. (22)) | Unit reference simplex $\Delta^0$ (`convexHull` and area $1/2$), Gordon–Hall blending map (`gordonHallTriangle`), global continuity at $(1, 0)$, convex containment, bijections onto straight triangles, quarter-disks, and the curved sector `curvedSectorV4` of eq. (22), plus star-shaped counterexamples |
| `Papers.arxiv_2208_10443.BivariateMonomialApproximation` | Sections 3 (eq. (11), Theorem 3.1, Figure 2(a)), 4.2 (eq. (21)) | 2-D total-degree monomial basis (`bidegreeEquiv`, `bivariateMonomialPoly`), scaled Vandermonde matrices (`scaledBivariateVandermonde`), rotated bounding-box normalization (`localBoxCoords`, `norm_rotated_boundingBox_vandermonde_le_one`), bivariate Lebesgue constant, perturbed-system error bounds (`theorem_mono_err`, `theorem_mono_err_of_le_inv`) with joint witness, and rescaled boundary-flux witness |
| `Papers.arxiv_2208_10443.PotentialAlgorithm` | Sections 4.1–4.4 | Polynomial anti-Laplacian evaluation, `(2, 0)` difference and $\Theta(N^3)$ matrix-nnz refutations, $O(N^2)$ $x$-swept DP `antiLaplacianCoeffDPX`, nested bivariate Horner evaluation, $(N + 3)$-node straight-edge reproduction, bounding-disk rescaling and Green's identity reduction, mesh assembly, shared-edge merging (`reverseCurve`), and FMM node/complexity scaling (`meshPrecomputationCube_eq_totNodes_mul_sq`, `edgeToVolumeNodeRatio_le`) |
| `Papers.arxiv_2208_10443.TriangleLayerReduction` | Sections 4.1 (eq. (20b)), 4.2, 4.3 | $O(N^2)$ $y$-swept DP `antiLaplacianCoeffDPY`, Green boundary flux decomposition into `singleLayerPot - doubleLayerPot` over piecewise-regular partitions, and straight-edge reduction of polynomial anti-Laplacians to Helsing–Ojala contour moments |
| `Papers.arxiv_2208_10443.ScaledAntiLaplacian` | Sections 4.1, 4.4, 5.3 (Table 3) | Scaled monomials `scaledMonom` on bounding boxes `[c-s, c+s] × [d-t, d+t]`, scaled alternating anti-Laplacians (`scaledAntiLaplacianMonomX`, `scaledAntiLaplacianMonomY`, `scaledAntiLaplacianMonomBalanced`), right-inverse proofs, recursive step counts linked to `(0, 0, 1, 1)` support (`scaledAntiLaplacianStepsX`, `scaledAntiLaplacianStepsY`), `(0, 0)` and `(2, 2)` refutations, Section 4.4 precomputation complexity (`precomputation_complexity_le_totNodes`), and Section 5.3 Table 3 ratio (`sourceToTargetRatio_eq`) |
| `Papers.arxiv_2208_10443.PoissonBenchmarks` | Section 5.3 (eqs. (23), (26)) | Particular-plus-harmonic reduction (`poisson_eq_particular_add_harmonic`) with witness, and exact $C^\infty$ / Laplacian verifications for Section 5.3 Benchmark 1 (`poissonBenchmark1Phi` / `poissonBenchmark1F`) and the multi-Gaussian Benchmark 2 (`poissonBenchmark2Phi` / `poissonBenchmark2F`) |
| `Papers.arxiv_2208_10443` | Umbrella | Publicly re-exports all thirteen paper modules |

Section 3 schematic figures (Figures 1–2), empirical timing and accuracy tables and
convergence plots in Section 5 (Tables 1–5 and Figures 3–11), and concluding prose
in Section 6 are computational benchmarks/illustrations outside deductive scope; the analytical
domain geometry, complexity identities, and PDE formulas introduced in Sections 3, 4.4, 5.1, and 5.3
are formalized in `CurvedSimplex`, `PotentialAlgorithm`, `ScaledAntiLaplacian`, and
`PoissonBenchmarks`.

## Formalization Notes

Three literal statement discrepancies in `test225.tex`
(`arXiv:2208.10443v4`, updated December 9, 2023) are accompanied by compiling standard-Lean-axioms
counterexamples and sharp repaired theorems in `namespace Papers.arxiv_2208_10443` (with all
downstream results formalized), alongside one minor notation generalization:

1. **Missing branch-cut / winding-number hypotheses in Section 2.2 (eqs. (9a)–(9c), `test225.tex:448–465`, `arXiv:2208.10443v4`)**:
   - While eq. (9a) includes the $+2\pi i \mathcal{N}_x$ winding-number term and eq. (9b) is exact,
     eq. (9c) writes
     $\int_\Gamma \log(z-x) z^k\,dz = \frac{1}{k+1}(\log(1-x) + (-1)^k\log(-1-x) - \int_\Gamma \frac{z^{k+1}}{z-x}\,dz)$
     without specifying a single-valued continuous branch of $\log(z-x)$ along $\Gamma$ or the
     branch-jump correction when the return loop winds around $x$ ($\mathcal{N}_x \neq 0$). On the
     upper semicircle $e^{i\pi(1-t)}$ at $x = i/2$ ($k = 0$), $\gamma(t) - x$ crosses the branch cut
     $(-\infty, 0]$ (at $\sin(\pi(1-t)) = 1/2$, $\cos(\pi(1-t)) < 0$) and the closed return loop has
     winding number $\mathcal{N}_x = -1$; consequently the principal branch `Complex.log` jumps by
     $+2\pi i$ across the cut (from $-\pi$ to $+\pi$), whereas any continuous logarithm branch $L$
     along $\gamma$ starting at `Complex.log (-1 - x)` avoids that upward jump and ends $2\pi i$
     below `Complex.log (1 - x)` ($L(1) - L(0) = \log(1-x) - \log(-1-x) - 2\pi i$), refuting
     literal eq. (9c) (`Papers.arxiv_2208_10443.upperSemicircle_log_recurrence_ne_of_slitPlane_false`
     and `Papers.arxiv_2208_10443.upperSemicircle_principalLog_recurrence_false`).
   - **Repaired theorems**: exact Cauchy base case with integer winding number
     `Papers.arxiv_2208_10443.helsingOjala_cauchy_unitEndpoints_zero`, Cauchy induction
     `Papers.arxiv_2208_10443.helsingOjala_cauchy_unitEndpoints_succ`, slit-plane log recurrence
     `Papers.arxiv_2208_10443.helsingOjala_log_unitEndpoints_of_slitPlane`, and general
     continuous-branch log recurrence `Papers.arxiv_2208_10443.helsingOjala_log_unitEndpoints_of_branch`,
     witnessed on the upper semicircle by
     `Papers.arxiv_2208_10443.upperSemicircle_unitEndpoints_witness`.

2. **Gordon–Hall blending star-shapedness in Section 3 (eq. (12), `test225.tex:586–599`, `arXiv:2208.10443v4`)**:
   - Section 3 assumes only that the curved triangle $\tilde\Delta$ is star-shaped from the
     opposite vertex $O$, stating that $\rho(\xi, \eta)$ in eq. (12) maps $\Delta^0$
     smoothly onto $\tilde\Delta$ and mapping collocation nodes accordingly. Because $\rho$
     interpolates along straight chords from $\gamma(L(1 - \xi))$ to $\xi\gamma(0) + (1 - \xi)O$
     (`Papers.arxiv_2208_10443.gordonHallTriangle_eq_chord_segment`) rather than radially from $O$,
     star-shapedness from $O$ alone guarantees neither injectivity nor containment in $\tilde\Delta$,
     refuted by `Papers.arxiv_2208_10443.nonConvexStarCurve_starShaped`,
     `Papers.arxiv_2208_10443.not_injOn_gordonHallTriangle_nonConvexStarCurve`,
     `Papers.arxiv_2208_10443.starConvex_nonConvexStarTriangle`, and
     `Papers.arxiv_2208_10443.not_mapsTo_gordonHallTriangle_nonConvexStarCurve`.
   - **Repaired theorems**: global continuity on $\Delta^0$ including the removable singularity at
     $(1, 0)$ (`Papers.arxiv_2208_10443.continuousOn_gordonHallTriangle`), containment under
     convexity (`Papers.arxiv_2208_10443.gordonHallTriangle_mapsTo_of_convex`), and full
     bijectivity onto straight triangles (`Papers.arxiv_2208_10443.gordonHallTriangle_straight_bijOn`),
     circular quarter-disks (`Papers.arxiv_2208_10443.gordonHallTriangle_quarterDisk_bijOn`), and
     the curved sector $\tilde\Delta$ of Section 5.1 (eq. (22),
     `Papers.arxiv_2208_10443.gordonHallTriangle_curvedSectorV4_bijOn`).

3. **Anti-Laplacian non-coincidence and $\Theta(N^3)$ matrix nonzeros in Section 4.1 (eqs. (20a)–(20b), `test225.tex:778–820`, `arXiv:2208.10443v4`)**:
   - Equations (20a) and (20b) chain `=` between the $x$-swept and
     $y$-swept alternating monomial anti-Laplacians, whereas they are distinct right-inverses of
     $\nabla^2$ differing by a nonzero harmonic polynomial already at $(0, 0)$
     (`Papers.arxiv_2208_10443.evalMvPolyE_scaledAntiLaplacianMonomX_zero_zero_ne_Y`,
     `Papers.arxiv_2208_10443.scaledAntiLaplacianMonomX_zero_zero_ne_Y`), on $m, n \ge 2$ at
     $(2, 2)$ (`Papers.arxiv_2208_10443.evalMvPolyE_scaledAntiLaplacianMonomX_two_two_ne_Y`,
     `Papers.arxiv_2208_10443.scaledAntiLaplacianMonomX_two_two_ne_Y`), and in the unscaled
     $(2, 0)$ case (`Papers.arxiv_2208_10443.evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero`,
     `Papers.arxiv_2208_10443.evalMvPolyE_antiLaplacianMonomX_two_zero_ne_Y`,
     `MvPolynomial.antiLaplacianMonomX_two_zero_ne_antiLaplacianMonomY_two_zero`). Furthermore, line
     819 states that the precomputed anti-Laplacian coefficient matrix has only $O(N^2)$ non-zero
     entries, whereas it has $\Theta(N^3)$ nonzeros
     (`Papers.arxiv_2208_10443.cubic_le_antiLaplacianMatrixNnz`,
     `Papers.arxiv_2208_10443.not_antiLaplacianMatrixNnz_bigO_sq`).
   - **Repaired theorems**: exact right-inverse identities for scaled and unscaled $x$-swept,
     $y$-swept, and balanced alternating anti-Laplacians
     (`Papers.arxiv_2208_10443.laplacian_scaledAntiLaplacianMonomX`,
     `Papers.arxiv_2208_10443.laplacian_scaledAntiLaplacianMonomY`,
     `Papers.arxiv_2208_10443.laplacian_scaledAntiLaplacianMonomBalanced`,
     `MvPolynomial.laplacian_antiLaplacianX`, `MvPolynomial.laplacian_antiLaplacianY`,
     `MvPolynomial.laplacian_antiLaplacianBalanced`,
     `Papers.arxiv_2208_10443.laplacian_evalMvPolyC_antiLaplacianBalanced`) and $O(N^2)$ two-term
     dynamic-programming recurrences (`Papers.arxiv_2208_10443.antiLaplacianCoeffDPX_eq_coeff_antiLaplacianX`,
     `Papers.arxiv_2208_10443.antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY`).

4. **Scalar field notation in Theorem 3.1 (eqs. (13)–(17), `test225.tex:617–624`, `arXiv:2208.10443v4`)**:
   - Line 617 specifies a complex-valued target $F : \Omega \to \mathbb{C}$ while lines 624 and 629
     write $\hat a^{(N)} \in \mathbb{R}^{\tilde N}$ and $\delta V^{(N)} \in \mathbb{R}^{\tilde N \times \tilde N}$.
     `Papers.arxiv_2208_10443.theorem_mono_err` and
     `Papers.arxiv_2208_10443.theorem_mono_err_of_le_inv` are proved uniformly over any scalar
     field `[RCLike 𝕜]` (covering both $\mathbb{R}$ and $\mathbb{C}$), witnessed by
     `Papers.arxiv_2208_10443.theorem_mono_err_witness`.
