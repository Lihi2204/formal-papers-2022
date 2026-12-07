# TetraFreeQ: Tetrahedra-Free Quadrature on Polyhedral Elements (`arXiv:2211.16620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, algorithms, and theorems of
Alvise Sommariva and Marco Vianello, *"TetraFreeQ: tetrahedra-free quadrature on polyhedral
elements"* (`arXiv:2211.16620v1`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *TetraFreeQ: tetrahedra-free quadrature on polyhedral elements*
- **Author(s)**: Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2022 Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16620 (`arXiv:2211.16620v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical result formalized in `Papers.arxiv_2211_16620` is proved solely under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all cited external
theorems (including Wilhelmsen's 1976 theorem and Carathéodory–Tchakaloff / NNLS sparsity)
formalized directly in `PaperLib/`:

- **Section 1 & Section 2.1 (Chebyshev Basis, Divergence Moment Reduction & Polygonal Facet Rules)**:
  trivariate polynomial space dimension $N_n = (n + 1)(n + 2)(n + 3)/6$ (Eq. `(dim)`), minimal
  coordinate bounding boxes $[a_1, b_1] \times [a_2, b_2] \times [a_3, b_3]$ and scaled Chebyshev
  product basis (Eq. `(mc0)`), repaired scaled Chebyshev antiderivative $\mathcal{Z}_m^{(a,b)}$
  (Eq. `(mc5)`), rigid facet rototranslations (Section 2.1), Remark 2.1 orientation reversal and
  normal-based correction via $x$-axis rotation by $\pi$ (`rotXPi` / `rotXPiPlane`), 2D Hausdorff
  surface measure (`μHE[2]`) pullback, interior positive quadrature of degree $n + 1$ on
  triangulated simple polygonal faces, and tetrahedra-free Chebyshev moment reduction (Eq. `(mc6)`)
  via the Gauss–Green / BV divergence theorem on convex polyhedra, polyhedra with convex cavities,
  almost-disjoint finite polyhedral unions, and general compact domains of finite perimeter.
- **Section 2.2 & Remark 2.2 (Wilhelmsen Tchakaloff Sets, Sparse NNLS & Tetrahedral Comparison)**:
  Wilhelmsen's 1976 theorem on positive quadrature from dense point sequences (Eq. `(tchcub)`,
  including both preconnected nonvanishing and general positive Krein formulations), conic
  Carathéodory sparsity and KKT optimality for Nonnegative Least Squares (`V^T u = \gamma`,
  Eqs. `(mm)`–`(nnls)`), finite termination of the geometric sample-growth and bounding-box
  in-polyhedron filtering loop `(ii1)–(ii4)` for any tolerance $\varepsilon > 0$ (both on general
  enclosing boxes and on the minimal bounding box `[boundingBoxLower Ω, boundingBoxUpper Ω]`),
  general barycentric coordinate transfer from the reference tetrahedron with vertices
  $(1,0,0), (0,1,0), (0,0,0), (0,0,1)$ (including arbitrary-degree Stroud transfer) and Table 1
  near-minimal rule cardinalities ($n = 1, \dots, 20$), exact-degree
  $\lceil (n+1)/2 \rceil^3 = ((n+2)/2)^3$ Stroud tetrahedral quadrature, composite tetrahedral
  quadrature $Q_T$, general Carathéodory–Tchakaloff discrete compression $Q_{TC}$, and exact
  polynomial agreement of $Q_T$, $Q_{TC}$, and the tetrahedra-free rule $Q_{TF}$ with optimal
  quadrature conditioning $1$.
- **Section 3 (Analytical Error Definitions, Test Families, Regularity & Convergence)**:
  minimal coordinate bounding boxes and uniform moment bounds $|\gamma_\alpha| \leq \mathrm{vol}(\Omega)$,
  relative quadrature error (Eq. `(relerr)`), exactness on plane-wave and affine-power test
  polynomials (Eq. `(random-p)` and Fig. 3), regularity properties of the Gaussian and radial
  distance test functions $f_1, f_2, f_3$ (Eq. `(testf)`), best polynomial approximation error
  bounds, Stone–Weierstrass convergence $Q_n(f) \to \int_\Omega f$ for continuous integrands,
  Table 2 dimensions ($n = 1, \dots, 10$), initial sample-size lower bounds
  $K_0 = \lceil 8 N \mathrm{vol}(B) / \mathrm{vol}(\Omega) \rceil$, and joint non-vacuity 3D
  polyhedral, BV, L-shaped non-convex union, and two-tetrahedron witnesses on $[0, 1]^3$,
  $[0, 3]^3 \setminus (1, 2)^3$, $[0, 1] \times [0, 2] \times [0, 1] \cup [1, 2] \times [0, 1] \times [0, 1]$,
  and paired regular / orthogonal-corner tetrahedra.
  Empirical MATLAB timing measurements, floating-point residual scatter plots, and specific numerical
  mesh benchmark runs reported in Tables 1–2 and Figures 1–6 are computational experiments outside
  deductive theorem scope.

## Formalization Notes

Three localized algebraic and indexing slips in Section 2.1 of the compiled source
`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`) are accompanied by
compiling counterexamples on canonical carriers and sharp repaired identities in
`Papers/arxiv-2211.16620/Errata.lean` and `Papers/arxiv-2211.16620/ChebyshevMoments.lean` (all
proved under standard Lean axioms); none affect the downstream TetraFreeQ algorithm or main
theorems once the repaired antiderivative scaling and closed-polygon boundary sum are used:

1. **Lower-limit evaluation in Eq. `(mc3)` (`polyhedra_APNUM.tex:258`, `arXiv:2211.16620v1`)**:
   For $m \geq 2$, Eq. `(mc3)` states
   $$\int_0^x T_m(t)\,dt = \frac{T_{m+1}(x)}{2(m+1)} - \frac{T_{m-1}(x)}{2(m-1)},$$
   which is an indefinite antiderivative omitting the lower-endpoint value at $t = 0$ (nonzero
   whenever $m \geq 2$ is odd or $m \equiv 2 \pmod 4$). At $m = 3, x = 0$, the integral vanishes
   while the right-hand side equals $3/8 \neq 0$
   (`Papers.arxiv_2211_16620.disproof_eq_mc3_at_three_zero`). Subtracting the $t = 0$ boundary
   evaluation gives the exact definite integral identity for all $m \geq 2$ and $x \in \mathbb{R}$
   (`Papers.arxiv_2211_16620.integral_T_zero_repaired`). In the divergence-theorem moment
   reduction Eq. `(mc6)`, any additive constant in $\mathcal{Z}_m^{(a,b)}$ integrates to zero
   against the outward normal over the closed boundary $\partial\Omega$.
2. **Affine substitution Jacobian factor preceding Eq. `(mc5)` (`polyhedra_APNUM.tex:261–275`, `arXiv:2211.16620v1`)**:
   Under $s = \frac{2}{b - a}\bigl(t - \frac{a + b}{2}\bigr)$ ($a \neq b$), line 263 writes
   $dt = \frac{2}{b - a}\,ds$ in place of $dt = \frac{b - a}{2}\,ds$, yielding the prefactor
   $\frac{1}{b - a}$ in line 270:
   $$\mathcal{Z}_m^{(a,b)}(x) = \frac{1}{b - a}\left(
     \frac{\tilde{T}_{m+1}^{(a,b)}(x)}{m + 1} - \frac{\tilde{T}_{m-1}^{(a,b)}(x)}{m - 1}\right).$$
   Differentiating this printed polynomial (`Papers.arxiv_2211_16620.paperWrongZ`) yields
   $\frac{4}{(b - a)^2}\tilde{T}_m^{(a,b)}(x)$ (`Papers.arxiv_2211_16620.hasDerivAt_paperWrongZ`),
   differing from $\tilde{T}_m^{(a,b)}(x)$ whenever $|b - a| \neq 2$ (witnessed on $[0, 1]$ at
   $m = 2, x = 1$ with derivative $4 \neq 1$,
   `Papers.arxiv_2211_16620.disproof_eq_mc5_unit_interval`). Replacing $\frac{1}{b - a}$ with
   $\frac{b - a}{4}$ for $m \geq 2$ (`Papers.arxiv_2211_16620.scaledChebyshevAntideriv` and
   `Papers.arxiv_2211_16620.scaledChebyshevAntideriv_eq_of_two_le`) restores
   $\frac{d}{dx}\mathcal{Z}_m^{(a,b)}(x) = \tilde{T}_m^{(a,b)}(x)$ for all $a \neq b$ and
   $m \in \mathbb{N}$ (`Papers.arxiv_2211_16620.derivative_scaledChebyshevAntideriv`,
   `Papers.arxiv_2211_16620.hasDerivAt_eval_scaledChebyshevAntideriv`), which is used in all
   downstream moment-reduction theorems.
3. **Closing edge in Remark 2.1 polygon orientation sum (`polyhedra_APNUM.tex:307–309`, `arXiv:2211.16620v1`)**:
   Remark 2.1 states that a planar simple polygon with vertices $(x_j, y_j, 0)$, $j = 1, \dots, m$,
   is counterclockwise oriented iff $\sum_{j=1}^{m-1} (x_{j+1} - x_j)(y_{j+1} + y_j) < 0$,
   omitting the closing edge $(x_1 - x_m)(y_1 + y_m)$ (without which translating all
   $y$-coordinates by $C$ alters the open sum by $(x_m - x_1) \cdot 2C$; the Remark also refers to
   this sum as signed area, whereas the closed sum equals $-2 \cdot \mathrm{signedArea}$). On the
   counterclockwise simple triangle $((0, 10), (2, 11), (1, 12))$
   (`Papers.arxiv_2211_16620.errataTriangle`, `Papers.arxiv_2211_16620.isSimple_errataTriangle`,
   `Papers.arxiv_2211_16620.isPositivelyOriented_map_planeToComplexL2_errataTriangle`), the open
   sum equals $19 > 0$ (`Papers.arxiv_2211_16620.paperOpenTrapezoidSum_errataTriangle`). Including
   the closing edge (`Papers.arxiv_2211_16620.closedTrapezoidSum`) gives
   `closedTrapezoidSum poly = -2 * poly.signedArea stdPlaneOrientation`
   (`Papers.arxiv_2211_16620.closedTrapezoidSum_eq_neg_two_mul_signedArea`, equal to $-3 < 0$ on
   `errataTriangle`, `Papers.arxiv_2211_16620.closedTrapezoidSum_errataTriangle`) and the exact
   equivalence `closedTrapezoidSum poly < 0 ↔ (poly.map planeToComplexL2).IsPositivelyOriented`
   (`Papers.arxiv_2211_16620.closedTrapezoidSum_lt_zero_iff_isPositivelyOriented`), together with
   the $\pi$-rotation orientation reversal `Papers.arxiv_2211_16620.isPositivelyOriented_map_rotXPiPlane_iff`.
4. **Krein condition in Wilhelmsen's theorem (`polyhedra_APNUM.tex:332–334`, `arXiv:2211.16620v1`)**:
   When $\Omega \subset \mathbb{R}^d$ is connected, existence of a nonvanishing $g \in \Psi$ forces
   strict constant sign by the intermediate value theorem (`wilhelmsen_tchakaloff_set_of_krein`); on
   general (possibly disconnected) compact domains, the standard strict-positivity Krein condition
   $\exists g \in \Psi,\, \forall x \in \Omega,\, g(x) > 0$ (`wilhelmsen_tchakaloff_set_of_pos_krein`,
   satisfied by $\mathbb{P}_n^3(\Omega)$ via the constant function $1$) guarantees $\nu \geq 1$.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2211_16620` and are re-exported
by `Papers/arxiv-2211.16620.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2211.16620/ChebyshevMoments.lean` | Eq. `(dim)`, scaled Chebyshev basis Eq. `(mc0)`, repaired antiderivative Eq. `(mc5)`, trivariate antiderivative $f_\alpha$ |
| `Papers/arxiv-2211.16620/Errata.lean` | Compiling counterexamples and sharp repairs for Eq. `(mc3)`, lines 261–270 preceding Eq. `(mc5)`, and Remark 2.1 |
| `Papers/arxiv-2211.16620/FaceQuadrature.lean` | Section 2.1 facet rototranslations, `rotXPi`, `μHE[2]` surface integral bridge, simple-polygon interior PI quadrature, 3D Stroud rule & simplex divergence theorem |
| `Papers/arxiv-2211.16620/TetraFreeQ.lean` | Quadrature conditioning, Gauss–Green / BV tetrahedra-free moment reduction Eq. `(mc6)` (convex, cavity, union, BV), sparse NNLS KKT rules, `tetrafreeQ_convexPolyhedron`, `tetrafreeQ_diff_convexPolyhedron`, `tetrafreeQ_iUnion_convexPolyhedron`, `tetrafreeQ_bvDomain` |
| `Papers/arxiv-2211.16620/TetrahedralComparison.lean` | Wilhelmsen threshold monotonicity & Krein variants, `(ii1)–(ii4)` geometric & bounding-box loop termination, exact-degree Stroud barycentric rule, composite $Q_T$, compressed $Q_{TC}$, $Q_{TF}$ comparison (Remark 2.2), and Section 3 $K_0 = 8N$ witness on $[0,1]^3$ |
| `Papers/arxiv-2211.16620/BarycentricCompression.lean` | Remark 2.2 reference tetrahedron `(1,0,0), (0,1,0), (0,0,0), (0,0,1)`, general & Stroud barycentric rule transfer, general Carathéodory–Tchakaloff discrete compression, Table 1 near-minimal rule cardinalities ($n = 1, \dots, 20$), and $T=2$ regular-tetrahedron mesh witness |
| `Papers/arxiv-2211.16620/PolyhedralWitnesses.lean` | Minimal bounding boxes & moment bounds, Remark 2.1 orientation flip & region image, minimal-box `tetrafreeQ_*` specializations, Section 3 error/test families/regularity/Stone–Weierstrass convergence, Table 2 dimensions, and 3D witnesses on $[0,1]^3$ and $[0,3]^3 \setminus (1,2)^3$ |
| `Papers/arxiv-2211.16620/BVWitnesses.lean` | BV variation measure and outer normal identification on bounded convex polyhedra, and joint non-vacuity instantiation of `tetrafreeQ_bvDomain` on $[0,1]^3$ |
| `Papers/arxiv-2211.16620/MeshAndUnionWitnesses.lean` | Remark 2.1 normal-based orientation correction, minimal-bounding-box `(ii1)–(ii4)` loop termination, genuine $T=2$ two-tetrahedron mesh witnesses, and genuine $r=2$ non-convex L-shaped union witness for `tetrafreeQ_iUnion_convexPolyhedron` |

Paper-independent reusable foundations used from `PaperLib/`:

- `PaperLib/Optimization/Conic/SparseNNLS.lean`: conic Carathéodory support compression
  (`NNLS.exists_conicCaratheodory`, `NNLS.exists_sparse_mulVec_eq`) and sparse primal-optimal NNLS
  solutions (`NNLS.exists_isPrimalOptimal_card_support_le`,
  `NNLS.exists_isPrimalOptimal_eq_of_mem_cone`).
- `PaperLib/NumericalAnalysis/Approximation/Wilhelmsen.lean`: Tchakaloff sets and Wilhelmsen's
  1976 theorem on positive quadrature rules extracted from dense sequences
  (`Quadrature.IsTchakaloffSet`, `Quadrature.exists_tchakaloffSet_of_dense`,
  `Quadrature.exists_tchakaloffSet_of_krein`, `Quadrature.exists_tchakaloffSet_integral`).
