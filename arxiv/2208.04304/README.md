# Rigidity of the Delaunay Triangulated Plane (`arXiv:2208.04304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Song Dai, *A Remark on the Rigidity of Delaunay Triangulated
Plane* (`arXiv:2208.04304v1`, `Delaunay.tex`).

## Formalization Notes

This document records statement discrepancies encountered between the compiled LaTeX source
(`Delaunay.tex`, Song Dai, *A Remark on the Rigidity of Delaunay
Triangulated Plane*, `arXiv:2208.04304v1`) and the Lean 4 formalization in
`Papers/arxiv-2208.04304/`. Every item below is backed by an explicit compiling counterexample on
canonical simplicial-complex and geodesic-embedding carriers.

---

### 1. Boundary Vertex Degree Bound without Interior Restriction (Section 1, Remark 1.2)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 1, Remark 1.2 (lines 84–86).
- **Compiled statement**: Under the $\epsilon$-uniformly nondegenerate condition ($\epsilon > 0$),
  $\deg i \le \frac{2\pi}{\epsilon}$ for all $i \in V$.
- **Note**: For a planar geodesic embedding of a triangulated surface with boundary, each
  interior vertex has a cyclic link whose incident angles sum to $2\pi$, giving
  $\deg i \le 2\pi / \epsilon$. At a boundary vertex, however, the vertex link is a path rather than
  a cycle, so the $\deg i - 1$ incident triangles enclose $\deg i - 1$ angles summing to less than
  $2\pi$, allowing $\deg i > 2\pi / \epsilon$ by $1$.
- **Lean counterexample**: `Papers.arxiv_2208_04304.degree_estimate_boundary_counterexample` in
  `Papers/arxiv-2208.04304/EuclideanPreliminaries.lean` constructs a 6-triangle planar geodesic fan
  on `Fin 8` with all interior angles at least $\epsilon = \pi / 3 - 1 / 100 > 0$ whose boundary
  center `0` has $\deg 0 = 7 > 2\pi / \epsilon$.
- **Sharp formalization**:
  - Interior vertices: `degree_le_two_pi_div_of_isLinkCycle` ($\deg i \le 2\pi / \epsilon$).
  - Geodesic homeomorphisms onto $\mathbb{C}$ (all vertices interior):
    `degree_le_two_pi_div_of_geodesicHomeomorphism` ($\deg i \le 2\pi / \epsilon$).
  - General planar geodesic embeddings (including boundary vertices):
    `degree_le_two_pi_div_add_one` ($\deg i \le 2\pi / \epsilon + 1$).

---

### 2. Symbol Reuse $\eta \ge \epsilon > 0$ Under $\epsilon$-Uniformly Delaunay (Section 1, Line 95)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 1, line 95.
- **Compiled statement**: Immediately after defining $\epsilon$-uniformly Delaunay as
  $\theta^k_{ij} + \theta^l_{ij} \le \pi - \epsilon$ (line 79) and the cotangent weight
  $\eta_{ij} = \frac{1}{2}(\cot \theta^k_{ij} + \cot \theta^l_{ij})$ (line 93), line 95 writes that
  under the uniformly Delaunay condition $\eta \ge \epsilon > 0$.
- **Note**: If $\epsilon$ denotes the same angle gap as in $\theta^k_{ij} + \theta^l_{ij} \le
  \pi - \epsilon$, then $\eta_{ij}$ need not satisfy $\eta_{ij} \ge \epsilon$ (for example,
  $\tan(\epsilon/2) < \epsilon$ for all $\epsilon \in (0, \pi)$). Rather, a positive constant
  $\eta_0(\epsilon) = \tan(\epsilon/2) > 0$ bounds $\eta_{ij}$ uniformly away from $0$.
- **Lean counterexample**: `Papers.arxiv_2208_04304.cotanWeight_lt_eps_uniformlyDelaunay_counterexample`
  in `Papers/arxiv-2208.04304/MainTheorems.lean` constructs a two-triangle planar geodesic embedding
  on `Fin 4` with vertices $(-1, 0), (1, 0), (0, 2), (0, -2)$, which is
  $(\pi / 3)$-uniformly Delaunay while its interior shared-edge cotangent weight equals
  `cotanWeight T l 0 1 = 3 / 4 < π / 3`.
- **Sharp formalization**: `cotanWeight_ge_tan_half_of_two_opp` and
  `cotanWeight_ge_tan_half_of_isLinkCycle` establish $\eta_{ij} \ge \tan(\epsilon/2) > 0$.

---

### 3. Inverted Hyperbolic Discrete Conformality Display (Section 2, Line 132)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 2, line 132.
- **Compiled statement**: Line 132 writes $l^{h\prime} = u^h *^h l^h$ as
  $\sinh \frac{l^h_{ij}}{2} = e^{(u^h_i + u^h_j)/2} \sinh \frac{l^{h\prime}_{ij}}{2}$ (mirroring the
  Euclidean display on line 71, where $l_{ij} = e^{(u_i+u_j)/2} l'_{ij}$ appears beside
  $l' = u * l$).
- **Note**: Every subsequent formula and proof in the paper—Lemma 2.3 (line 191:
  $u^h_i = u_i + \log \frac{1 - |z_i|^2}{1 - |z'_i|^2}$), Lemma 3.3 (lines 218–220:
  $l'_{ij_0} = e^{(u_i+u_{j_0})/2} l_{ij_0}$), Lemma 4.3 (line 254:
  $e^{(u_i-u_j)/2} = \frac{l'_{ik}}{l_{ik}}\frac{l_{jk}}{l'_{jk}}$), and Lemma 4.2
  (line 271: $e^{u_{i_0}} l_{i_0 j_0} = l'_{i_0 j_0} e^{(u_{i_0}-u_{j_0})/2}$)—uses the forward
  convention $l'_{ij} = e^{(u_i + u_j)/2} l_{ij}$ and $\sinh(l^{h\prime}_{ij}/2) =
  e^{(u^h_i + u^h_j)/2} \sinh(l^h_{ij}/2)$.
- **Lean counterexample**: `Papers.arxiv_2208_04304.inverted_scaling_display_counterexample` in
  `Papers/arxiv-2208.04304/MainTheorems.lean` constructs two concentric diamond geodesic embeddings
  on `twoTriComplex` (`Fin 4`, radii $1/2$ and $1/4$) inside the open unit disc, both inducing
  hyperbolic geodesic embeddings (`InducesHyperbolicEmbedding`), where the inverted Euclidean
  display holds with $u \equiv \log 2$ while the resulting $u^h$ from Lemma 2.3
  violates the inverted hyperbolic display on edge $\{0, 1\}$ ($4/3 \ne 64/75$).
- **Sharp formalization**: Following all four downstream lemmas and proofs, `conformalScale` and
  `hyperbolicConformalScale` use the forward scaling convention, documented in
  `HyperbolicBase.lean` (note that flipping $u^h \mapsto -u^h$ flips the sign in Lemma 3.3
  and Lemma 4.2).

---

### 4. Euclidean Circumcircle Formulation of Hyperbolic Delaunay Under Disc Möbius Maps (Section 2, Line 133 and Section 3, Line 217)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 2, line 133 and Section 3, Lemma 3.3 (line 217).
- **Compiled statement**: Line 133 defines a hyperbolic PL metric to be Delaunay if for every two
  adjacent hyperbolic triangles $\triangle ijk, \triangle ijl$ isometrically embedded in the
  Poincaré disc $\mathbb{D}$, vertex $l$ lies outside the open Euclidean circumscribed disk of
  $\triangle ijk$. Line 217 then centers vertex $i$ at $0$ by applying a Poincaré disc isometry,
  stating that the hyperbolic isometry group preserves circles and therefore preserves the Euclidean
  circumdisk Delaunay condition.
- **Note**: Möbius transformations of $\mathbb{D}$ preserve generalized circles on
  $\widehat{\mathbb{C}}$, so if the Euclidean circumcircle $C$ of $\triangle ijk$ intersects
  $\partial \mathbb{D}$ or exits $\mathbb{D}$ so that the Möbius pole $1/\overline{a}$ lies inside
  $\mathrm{int}(C)$, the Möbius image swaps the Euclidean interior and exterior of $C$ (and when $C$
  passes through $1/\overline{a}$, its image is a Euclidean straight line rather than a circle). The
  canonical Möbius-invariant condition on the hyperbolic metric (which matches the Euclidean angle-sum
  condition $\theta^k_{ij} + \theta^l_{ij} \le \pi$ after centering edge $\{i, j\}$ or vertex $i$
  into $\mathbb{D}$ via a disc isometry) is that the Euclidean circumdisk test holds after
  hyperbolic isometric normalization (for instance `mobiusCenteredMetric`), equivalently the sum of
  Euclidean angles in a Poincaré disc realization having one endpoint of the shared edge at $0$.
- **Lean counterexample**: `Papers.arxiv_2208_04304.hyperbolic_circumcircle_moebius_counterexample`
  in `Papers/arxiv-2208.04304/MainTheorems.lean` constructs a two-triangle hyperbolic geodesic
  embedding $\phi^h$ of `twoTriComplex` (`Fin 4`) into `PoincareDisc` that satisfies the uncentered
  Euclidean empty-circumdisk condition on every ordered pair of adjacent triangles, yet whose
  Poincaré disc isometry image $g \circ \phi^h$ centering vertex `0` at $0$ places vertex `3`
  strictly inside `openCircumdisk` of triangle $\{0, 1, 2\}$ (and fails `IsHyperbolicDelaunay`).
- **Sharp formalization**: `HyperbolicBase.lean` defines `IsHyperbolicDelaunay` via
  `mobiusCenteredMetric` (giving exact invariance `IsHyperbolicDelaunay.comp_isometryEquiv`), and
  `HyperbolicOneRing.lean` proves equivalence with both the centered Euclidean circumdisk criterion
  and the opposite-angle sum criterion.

---

### 5. Global Constancy in the Compact-Surface Euclidean Maximum Principle (Section 3, Lemma 3.2)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 3, Lemma 3.2 (lines 205–209).
- **Compiled statement**: Let $T = (V, E, F)$ be a triangulation of a closed surface with boundary
  and let $\phi, \phi' : |T| \to \mathbb{C}$ be Delaunay geodesic embeddings with $l' = u * l$.
  Then $\max_{j \in V} |u_j| \le \max_{j \in \partial V} |u_j|$, and if
  $\max_{j \in V^o} |u_j| = \max_{j \in V} |u_j|$, then $u$ is constant on $V$.
- **Note**: While $\max_{j \in V} |u_j| \le \max_{j \in \partial V} |u_j|$ holds
  unconditionally, global constancy on $V$ fails if a triangulation of a compact surface with
  boundary is disconnected or contains a dividing interior chord between two boundary vertices
  cutting off a boundary triangle ("ear"/"flap") whose third vertex has no neighbor in $V^o$: $u$ is
  forced constant on the interior-reachable component of the attaining interior vertex and its
  $1$-skeleton neighbors, but can differ on the isolated flap vertex.
- **Lean counterexample**: `Papers.arxiv_2208_04304.euclidean_compact_chord_counterexample` in
  `Papers/arxiv-2208.04304/EuclideanMaxPrinciples.lean` constructs a connected compact
  triangulated disk `chordComplex` on `Fin 5` with two Delaunay planar geodesic embeddings
  (`chordPhi`, `chordPhi'`) and conformal factor `u = ![log 2, log 2, log 2, log 2, 0]` where the
  unique interior vertex `3` attains $\max_{v \in \mathrm{Fin}\,5} |u_v| = \log 2$ while
  $u_4 = 0 \ne u_3$ across the dividing chord $\{0, 1\}$.
- **Sharp formalization**: `euclidean_compact_abs_max_principle` proves the unconditional boundary
  maximum inequality, `euclidean_compact_const_on_interior_closure` proves constancy throughout the
  interior-reachable component and its neighbors, and `euclidean_compact_const_of_interior_abs_max`
  proves global constancy under connectedness of $V^o$ and absence of chordal boundary flaps.

---

### 6. Truncation and Global Vanishing in the Compact-Surface Hyperbolic Minimum Principle (Section 3, Lemma 3.4)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 3, Lemma 3.4 (lines 226–230).
- **Compiled statement**: For Delaunay hyperbolic geodesic embeddings $\phi^h, \phi^{h\prime}: |T| \to
  \mathbb{D}$ of a triangulation $T$ of a closed surface with boundary with $l^{h\prime} = u^h *^h
  l^h$, $\min_{j \in V}\{u^h_j, 0\} \ge \min_{j \in \partial V}\{u^h_j, 0\}$, and if
  $\min_{j \in V^o}\{u^h_j, 0\} = \min_{j \in V}\{u^h_j, 0\}$, then $u^h$ is identically $0$ on $V$.
- **Note**: While $\min_{j \in V}\{u^h_j, 0\} \ge \min_{j \in \partial V}\{u^h_j, 0\}$ holds
  unconditionally, the second assertion fails in two independent ways:
  1. When $u^h_j > 0$ for all $j \in V$, both $\min_{j \in V^o}\{u^h_j, 0\}$ and
     $\min_{j \in V}\{u^h_j, 0\}$ equal $0$ even though $u^h > 0$ everywhere. (Lemma 3.3
     hypothesizes $u^h_i = \min_{j \in R_i}\{u^h_j, 0\} \le 0$, whereas $\min_{j \in V^o}\{u^h_j, 0\}
     = \min_{j \in V}\{u^h_j, 0\} = 0$ can occur with $u^h > 0$ on all of $V^o$.)
  2. Even when an interior vertex $i_0 \in V^o$ satisfies $u^h_{i_0} = \min_{j \in V}\{u^h_j, 0\} \le
     0$ (so $u^h_{i_0} = 0$), a dividing interior chord between boundary vertices can isolate a
     boundary flap vertex where $u^h > 0$.
- **Lean counterexamples**: Both failure modes are formalized in
  `Papers/arxiv-2208.04304/HyperbolicCounterexamples.lean`:
  - `hyperbolic_wheel_positive_counterexample`: on the 6-wheel triangulation `hyperbolicWheelComplex`
    (`Fin 7`, unique interior vertex `0`, connected $V^o$, no chordal boundary flaps), two Delaunay
    hyperbolic geodesic embeddings satisfy $l^{h\prime} = u^h *^h l^h$ with $u^h_v > 0$ for every
    $v$, so $\min_{j \in V^o}\{u^h_j, 0\} = 0 = \min_{j \in V}\{u^h_j, 0\}$ yet $u^h \not\equiv 0$.
  - `hyperbolic_compact_chord_counterexample`: on `chordComplex` (`Fin 5`, unique interior vertex
    `3`), two Delaunay hyperbolic geodesic embeddings satisfy $u^h_3 = 0 \le \min(u^h_v, 0)$ for all
    $v$ while $u^h_4 > 0$ across the chord $\{0, 1\}$.
- **Sharp formalization**: `hyperbolic_compact_min_principle` proves the unconditional inequality,
  `hyperbolic_compact_zero_on_interior_closure` proves vanishing on the interior-reachable component
  and its neighbors from $u^h_{i_0} \le \min(u^h_v, 0)$, and `hyperbolic_compact_zero_of_interior_min`
  proves $u^h \equiv 0$ on $V$ under connectedness of $V^o$ and absence of chordal boundary flaps.

---

### 7. Sign discrepancy in the Conformal-Factor Gradient Estimate (Section 4, Lemma 4.3)

- **Source reference**: `Delaunay.tex` (`arXiv:2208.04304v1`),
  Section 4, Lemma 4.3 (lines 250–256).
- **Compiled statement**: Lemma 4.3 states $|u_i - u_j| \le 4 \log \sin \epsilon$
  (and lines 254–255 write $e^{(u_i - u_j)/2} \le \sin^2 \epsilon$ and $u_i - u_j \le 4 \log \sin
  \epsilon$).
- **Note**: Since every triangle has minimum angle at most $\pi / 3$, uniform nondegeneracy on
  a triangle forces $0 < \sin \epsilon \le \sqrt{3}/2 < 1$, so $4 \log \sin \epsilon < 0$, making
  $|u_i - u_j| \le 4 \log \sin \epsilon$ impossible (even when $u \equiv 0$). In fact, the sine law
  yields the lower bound $e^{(u_i - u_j)/2} \ge \sin^2 \epsilon$ (which the paper itself uses on
  line 272 in Lemma 4.2), and by symmetry $|u_i - u_j| \le -4 \log \sin
  \epsilon$.
- **Lean counterexample**: `Papers.arxiv_2208_04304.grad_estimate_literal_sign_counterexample` in
  `Papers/arxiv-2208.04304/EuclideanPreliminaries.lean` witnesses this on `diskSingleTriangle`
  (`Fin 3`) with equilateral unit edge lengths, $u = 0$, and $\epsilon = \pi / 3$, where
  $4 \log \sin(\pi / 3) < 0 = |u_0 - u_1|$.
- **Sharp formalization**: `exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate` proves
  $\sin^2 \epsilon \le e^{(u_i - u_j)/2}$ and `conformal_factor_grad_estimate` proves
  $|u_i - u_j| \le -4 \log \sin \epsilon$.

## Source & Attribution

- **Title**: *A Remark on the Rigidity of Delaunay Triangulated Plane*
- **Author(s)**: Song Dai
- **Copyright**: Copyright © 2022 Song Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04304 (`arXiv:2208.04304v1`); arXiv math.GT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, intermediate lemmas, and main theorems compiled
in `Delaunay.tex` (`arXiv:2208.04304v1`) up to `\end{document}` under
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and
zero `sorry`s. All paper declarations reside in `namespace Papers.arxiv_2208_04304` and reuse the
shared `AbstractSimplicialComplex`, `DiscreteConformal`, `Complex.annulusModulus`,
`ProbabilityTheory.IsVELParabolic`, and `TauCeti.PoincareDisc` foundations.

Seven compiled source discrepancies discovered during formalization (boundary vertex degree bound,
cotangent weight lower bound symbol reuse, inverted hyperbolic scaling display, Euclidean circumcircle
invariance under disc Möbius maps, global constancy across dividing chords in compact Euclidean and
hyperbolic maximum principles, $\min\{u^h, 0\}$ truncation on positive conformal factors, and the
sign discrepancy in Lemma 4.3) are documented in `## Formalization Notes`, each accompanied by
an explicit compiling counterexample and adjusted formulation.

## Module Map

- Root export: `Papers/arxiv-2208.04304.lean` (`Papers.arxiv_2208_04304`)
- Section 1 & PL preliminaries:
  - `Papers/arxiv-2208.04304/EuclideanPreliminaries.lean` — `IsUniformlyAcute`, `IsFlatPLMetric`,
    `boundaryCurvature`, cotangent weight bounds (`cotanWeight_ge_tan_half_of_two_opp`), planar
    circumcircle Delaunay equivalence (`IsGeodesicEmbedding.isDelaunay_iff_notMem_openCircumdisk`),
    subcomplex polyhedra, vertex degree bounds (`degree_le_two_pi_div_of_isLinkCycle`,
    `degree_le_two_pi_div_add_one`, `degree_estimate_boundary_counterexample`), and sharp conformal
    gradient estimate (`conformal_factor_grad_estimate`,
    `grad_estimate_literal_sign_counterexample`).
- Section 2 (Hyperbolic discrete conformality & $1$-ring hyperbolic embedding):
  - `Papers/arxiv-2208.04304/HyperbolicBase.lean` — `poincareDist`, `sinh_half_poincareDist_eq`,
    `IsHyperbolicPLMetric`, `hyperbolicAngle`, `hyperbolicCurvature`, `hyperbolicConformalScale`,
    `IsHyperbolicDiscretelyConformal`, `IsHyperbolicGeodesicEmbedding`, `mobiusCenteredMetric`,
    `IsHyperbolicDelaunay`, and Möbius isometry invariance.
  - `Papers/arxiv-2208.04304/HyperbolicOneRing.lean` — `oneRingComplex`, Möbius-centered Euclidean
    circumcircle and opposite-angle equivalences for `IsHyperbolicDelaunay`.
  - `Papers/arxiv-2208.04304/HyperbolicEmbedding.lean` — Beltrami–Klein/Poincaré disc correspondence
    (`kleinMap`, `kleinInv`) and Lemma 2.3
    (`euclidean_iff_hyperbolic_discretelyConformal`).
  - `Papers/arxiv-2208.04304/HyperbolicFanGeometry.lean` — Poincaré disc orthogonal circle and
    Euclidean geodesic-chord comparison geometry (claims (1)–(3) of Lemma 2.1).
  - `Papers/arxiv-2208.04304/HyperbolicOneRingEmbedding.lean` — Lemma 2.1
    (`hyperbolic_oneRing_embedding_of_spoke_bound`) and induced hyperbolic Delaunay preservation
    (`isHyperbolicDelaunay_of_induced_oneRing`).
- Section 3 (Euclidean and hyperbolic maximum principles):
  - `Papers/arxiv-2208.04304/EuclideanMaxPrinciples.lean` — Lemma 3.1
    (`euclidean_oneRing_abs_max_principle`), Lemma 3.2
    (`euclidean_compact_abs_max_principle`, `euclidean_compact_const_of_interior_abs_max`), and
    dividing-chord counterexample (`euclidean_compact_chord_counterexample`).
  - `Papers/arxiv-2208.04304/HyperbolicMaxPrinciples.lean` — Lemma 3.3
    (`hyperbolic_oneRing_min_principle`), Lemma 3.4 (`hyperbolic_compact_min_principle`,
    `hyperbolic_compact_zero_on_interior_closure`, `hyperbolic_compact_zero_of_interior_min`).
  - `Papers/arxiv-2208.04304/HyperbolicCounterexamples.lean` — Sharpness counterexamples for Lemma
    3.4 (`hyperbolic_wheel_positive_counterexample`, `hyperbolic_compact_chord_counterexample`).
- Section 4 (Boundedness-to-rigidity, key estimate, global boundedness, and main theorems):
  - `Papers/arxiv-2208.04304/DiscreteDirichlet.lean` — Weighted discrete Laplacian, finite-subset
    maximum principles, unique smooth Dirichlet solver, and curvature first variation (`dK_i`).
  - `Papers/arxiv-2208.04304/LiouvilleParabolic.lean` — Annulus vertex extremal length lower bounds,
    VEL parabolicity (`isVELParabolic_of_geodesicHomeomorphism`), and discrete Liouville theorem for
    cotangent conductances (`discrete_liouville_of_uniformlyDelaunay`).
  - `Papers/arxiv-2208.04304/BoundedToRigid.lean` — Perturbation stability and Lemma
    4.1 (`constant_of_bounded_conformal_factor`).
  - `Papers/arxiv-2208.04304/StarSeparationCore.lean` and
    `Papers/arxiv-2208.04304/StarSeparation.lean` — Uniform $1$-ring star separation and
    two-sided subcomplex ball sandwich (`subcomplex_ball_sandwich_of_geodesicHomeomorphism`).
  - `Papers/arxiv-2208.04304/BarycentricQC.lean` — Piecewise-affine barycentric transfer map and
    quasiconformal annulus modulus distortion (`exists_qc_annulus_containment_subcomplexPolyhedron`).
  - `Papers/arxiv-2208.04304/KeyEstimate.lean` — Lemma 4.2 (`key_estimate`,
    `exists_key_estimate_const`).
  - `Papers/arxiv-2208.04304/Boundedness.lean` — Lemma 4.4
    (`boundedness_of_conformal_factor`).
  - `Papers/arxiv-2208.04304/HexagonalPlane.lean` — Standard infinite equilateral hexagonal
    triangulated plane (`hexPlaneComplex`, `hexPlaneMap`, `isGeodesicHomeomorphism_hexPlaneMap`).
  - `Papers/arxiv-2208.04304/MainTheorems.lean` — Theorems 1.5
    (`rigidity_of_uniformlyDelaunay_triangulated_plane`) and 1.4
    (`rigidity_of_uniformlyAcute_triangulated_plane`), joint non-vacuity check
    (`hexPlane_mainTheorems_nonvacuity`), and Section 1–3 formalization notes counterexamples
    (`cotanWeight_lt_eps_uniformlyDelaunay_counterexample`,
    `inverted_scaling_display_counterexample`, `hyperbolic_circumcircle_moebius_counterexample`).
