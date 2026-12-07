# Brillouin Zones of Integer Lattices and Their Perturbations (`arXiv:2204.01077`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and
corollaries in `Brillouin_20240318.tex`, isolated inside
`namespace Papers.arxiv_2204_01077`.

All declarations in this formalization are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, and `Quot.sound`) with zero `sorry`s and zero extra axioms. The formalization
covers all 19 compiled definitions, bisector-arrangement and spherical Voronoi/Brillouin
enumerations, radial/width bounds, stability results, chamber-counting bounds, chamber-size
bounds, and Appendix A cutoff and rational arithmetic results from Sections 2–6 and Appendix A
(while Sections 3.3, 4.3, 5.3, and 6.3 of the source paper consist of empirical plots and
computational experiments). Documented statement edge cases and their compiling witnesses are
recorded in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Brillouin Zones of Integer Lattices and Their Perturbations*
- **Author(s)**: Herbert Edelsbrunner, Alexey Garber, Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken
- **Copyright**: Copyright © 2024 Herbert Edelsbrunner, Alexey Garber, Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01077 (`arXiv:2204.01077v2`); DOI: https://doi.org/10.1137/22m1489071; SIAM Journal on Discrete Mathematics (Rank #105)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers Reused

- **Affine hyperplane arrangements & Edelsbrunner–Zaslavsky face counting**:
  `PaperLib.Geometry.HyperplaneArrangement.SimpleAffine` (`HyperplaneArrangement.IsSimpleAffine`,
  `HyperplaneArrangement.card_faceOfDim_of_isSimpleAffine`).
- **General position configurations**:
  `PaperLib.Geometry.Euclidean.CrescentConfiguration` (`EuclideanSpace.InAffineGeneralPosition`,
  `EuclideanSpace.InSphericalGeneralPosition`, `EuclideanSpace.InCrescentGeneralPosition`).
- **Integer lattice & Voronoi cells**:
  `PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering` (`ZLattice.stdEuclideanLattice`,
  `ZLattice.stdPlanarLattice`, `ZLattice.voronoiCell`),
  `PaperLib.Probability.StochasticGeometry.VoronoiTessellation` (`Metric.voronoiCell`,
  `Metric.bisectorHalfSpace`).
- **Planar Euler formula & Jordan curve / arc topology**:
  `PaperLib.Combinatorics.StructuralDecomposition.EulerFormula`
  (`SimpleGraph.IsPlanarDrawing.euler_formula`),
  `PaperLib.Topology.JordanCurve.PlanarGraph.Basic`, `PaperLib.Topology.Path.Arc`.
- **Gaussian integer shell counting & divisor bounds**:
  `PaperLib.NumberTheory.Zsqrtd.GaussianCounting` (`GaussianInt.normShellFinset`,
  `GaussianInt.card_normShellFinset_le_four_mul_divisors`),
  `TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds`
  (`TauCeti.exists_pos_card_divisors_le_rpow`).
- **Discrete subgroups, Delone sets, connected spheres, Euclidean inversion & volumes**:
  `TauCeti.Topology.MetricSpace.DiscreteAddSubgroup`, `TauCeti.Topology.ConnectedComponents`,
  `Mathlib.Analysis.AperiodicOrder.Delone.Basic` (`Delone.DeloneSet`),
  `Mathlib.Analysis.Normed.Module.Connected` (`isPathConnected_sphere`),
  `Mathlib.Geometry.Euclidean.Inversion.Basic`,
  `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic`, `Mathlib.Topology.Homotopy.Equiv`,
  `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`.

## Formalized Results Correspondence

| Source label (`Brillouin_20240318.tex`) | Lean module | Lean declaration(s) (in `Papers.arxiv_2204_01077`) |
| :--- | :--- | :--- |
| `sec:2.1` (Delone, locally finite, coarsely dense, lattices, periodic sets) | `PointSets.lean` | `IsLocallyFinitePointSet`, `IsCoarselyDense`, `intLattice`, `IsFullRankLattice`, `IsPeriodicPointSet`, `deloneSet_isLocallyFinitePointSet`, `deloneSet_isCoarselyDense` |
| `dfn:Brillouin_zones`, `eqn:SC1`, `eqn:SC2` (Brillouin zones) | `RayBoundary.lean`, `Defs.lean` | `brillouinZone`, `mem_brillouinZone_iff`, `brillouinZone_one_eq_voronoiCell`, `brillouinDom`, `brillouinZone_eq_closure_diff_brillouinDom`, `frontier_brillouinZone_eq_union` |
| `lem:thickened_sphere` (Thickened Sphere) | `RayBoundary.lean` | `brillouinZoneHomotopyEquivSphere`, `thickened_sphere` |
| `sec:2.3`, `prop:plane_arrangements` (Plane Arrangements) | `Defs.lean`, `PlaneArrangements.lean` | `openChamberOfCloserSet`, `IsBrillouinChamber`, `brillouinChambers`, `bisectorArrangement`, `isSimpleAffine_bisectorArrangement_of_generalPosition`, `plane_arrangements`, `card_faceOfDim_bisectorArrangement_of_generalPosition` |
| `prop:order-k_Voronoi_tessellation` (Spherical Order-$k$ Voronoi Tessellation) | `SphericalVoronoi.lean` | `order_k_voronoi_tessellation` |
| `cor:order-k_Brillouin_tessellation` (Spherical Order-$k$ Brillouin Tessellation; planar non-GP bound) | `SphericalVoronoi.lean` | `order_k_brillouin_tessellation`, `order_one_brillouin_tessellation_erratum`, `card_planar_brillouin_chambers_lt` |
| `sec:2.5` (Perturbations, magnitude, strength) | `Defs.lean` | `IsPerturbation`, `IsBoundedPerturbation`, `perturbationMagnitude`, `HasPerturbationStrength` |
| `sec:2.6` (Unit sphere area and unit ball volume) | `PointSets.lean` | `unitSphereArea`, `unitBallVolume`, `volume_closedBall_eq_unitBallVolume` |
| `eqn:points`, Bieberbach equal-volume theorem (`sec:3.1`) | `LatticeCounting.lean` | `volume_brillouinZone_intLattice`, `volume_brillouinDom_intLattice`, `card_intLattice_inter_closedBall_lt`, `lt_card_intLattice_inter_ball` |
| `thm:width_for_integer_lattices`, `eqn:mindist-integer-lattice`, `eqn:maxdist-integer-lattice`, `eqn:width-integer-lattice` | `WidthBounds.lean` | `width_for_integer_lattices`, `width_for_integer_lattices_at`, `width_for_integer_lattices_of_one_le`, `zoneMinDist_intLattice_one`, `zoneMaxDist_intLattice_one`, `zoneWidth_intLattice_one`, `not_zoneMinDist_lt_at_one`, `not_strict_width_bounds_intLattice_one_dim` |
| `thm:width_for_perturbed_integer_lattices`, `eqn:perturbed_lower_and_upper_bound`, `eqn:width-perturbed` | `WidthBounds.lean` | `width_for_perturbed_integer_lattices`, `width_for_perturbed_integer_lattices_one_le`, `not_strict_perturbed_lower_bound_one_dim` |
| `lem:stability_of_rank` (Stability of Rank) | `PlaneArrangements.lean` | `minRank`, `stability_of_rank`, `stability_of_rank_lt`, `lipschitzWith_one_minRank` |
| `lem:stability_of_crossing`, `eqn:crossing` (Stability of Crossing) | `PlaneArrangements.lean` | `stability_of_crossing`, `exists_uniform_stability_of_crossing` |
| `thm:stability_of_Brillouin_zones` (Stability of Brillouin Zones) | `Stability.lean` | `domRayRadius_eq_minRank`, `stability_of_Brillouin_zones`, `hausdorff_stability_domRayRadius`, `hausdorffDist_brillouinZone_lt` |
| `lem:integer_points_on_circle`, `eqn:coordinate1`, `eqn:coordinate2`, App. A Cramer bounds | `CircleLatticePoints.lean` | `maxCircleIntPoints`, `exists_ncard_normSq_inter_stdEuclideanLattice_le_rpow`, `exists_card_sphere_inter_stdEuclideanLattice_le_rpow`, `integer_points_on_circle`, `cramerDet`, `cramerNum0`, `cramerNum1`, `cramerCenter`, `abs_cramerDet_le`, `abs_cramerNum0_le`, `abs_cramerNum1_le`, `abs_cramerDet_lt_pow_twelve`, `abs_cramerDet_perturbed_lt_pow_fiftyThree`, `cramerNum0_printed_typo_ne` |
| `thm:chambers_for_2D_integer_lattice` (#Chambers for 2D Integer Lattice) | `Chambers2D.lean` | `chamberCloserSet`, `isPathConnected_brillouinZone`, `chamberInterGraph`, `chamberInterGraph_connected`, `exists_pos_rpow_le_card_brillouinChambers_intLattice_two`, `isBigO_rpow_card_brillouinChambers_intLattice_two`, `card_brillouinChambers_intLattice_two_le`, `chambers_for_2D_integer_lattice` |
| `lem:near_points` (#Near Points) | `ChambersHighDim.lean` | `IsKNear`, `kNearPoints`, `finite_kNearPoints`, `ncard_kNearPoints_lt`, `exists_ncard_kNearPoints_le_mul`, `near_points` |
| `thm:chambers_for_integer_lattices` (#Chambers for Integer Lattices via inversion & $k$-sets) | `PlaneArrangements.lean`, `ChambersHighDim.lean` | `unitSphereInv`, `IsKSet`, `kSetFinset`, `maxKSets`, `finite_brillouinChambers_intLattice`, `chambers_for_integer_lattices` |
| `lem:nearby_integer_points`, `eqn:r2`, `eqn:r3` (Nearby Integer Points) | `SpherePolesCones.lean` | `iteratedSliceRadius`, `spherePole`, `IsSpherePole`, `nearbySphereIntPoint`, `nearby_integer_points` |
| `lem:poles_and_cones` (Poles and Cones) | `SpherePolesCones.lean` | `directionalCone`, `poles_and_cones`, `poles_and_cones_of_mem_sphere`, `hemisphere_cap_dist_gt` |
| `thm:size_for_integer_lattices`, `eqn:distancebound` (Size for Integer Lattices) | `ChamberSize.lean` | `diam_le_of_mem_brillouinChambers_intLattice`, `volume_le_of_mem_brillouinChambers_intLattice`, `size_for_integer_lattices`, `volume_size_for_integer_lattices`, `isBigO_diam_brillouinChambers_intLattice`, `isBigO_volume_brillouinChambers_intLattice` |
| `thm:size_for_perturbed_integer_lattices` (Size for Perturbed Integer Lattices) | `ChamberSize.lean` | `size_for_perturbed_integer_lattices`, `brillouinZone_two_empty_finZero`, `not_exists_chamber_finZero`, `not_perturbationMagnitude_le_of_neg` |
| `lem:correct_Brillouin_zones` (#Correct Brillouin Zones, App. A) | `WidthBounds.lean` | `intCubeCutoff`, `perturbedCutoffSet`, `correct_Brillouin_zones`, `not_correct_Brillouin_zones_without_nonneg` |

## Module Structure

- `Papers/arxiv_2204_01077.lean`: root re-export module importing all 27 files below.
- `PointSets.lean` (§§2.1, 2.6): locally finite, coarsely dense, integer lattice, full-rank
  lattice, periodic set, `DeloneSet` bridges, unit sphere areas, and unit ball volumes.
- `RayBoundary.lean` (§2.2, §3): `brillouinZone`, `brillouinDom`, `rayCrossing`, `domRayRadius`,
  continuity of the radial boundary, `thickened_sphere`, and zone distance/width definitions.
- `Defs.lean` (§§2.2–2.3, 2.5): closure/frontier identities, open chambers and
  `brillouinChambers`, and lattice perturbation definitions/boundedness.
- `PlaneArrangements.lean` (§§2.3, 4.1, 5.2): bisector arrangement simplicity & face count
  (`plane_arrangements`), `minRank` rank stability (`stability_of_rank`), radial crossing stability
  (`stability_of_crossing`), unit-sphere inversion duality, and $k$-sets (`maxKSets`).
- `LatticeCounting.lean` (§3.1): unit cube Voronoi cells, Bieberbach equal-volume theorem for
  `intLattice d`, Gauss-circle ball-counting inequalities (`eqn:points`), and zone extrema.
- `WidthBounds.lean` (§§3.1–3.2, App. A): `width_for_integer_lattices`, exact 1D formulas,
  `width_for_perturbed_integer_lattices`, `correct_Brillouin_zones`, and errata witnesses.
- `Stability.lean` (§4.2): `domRayRadius_eq_minRank`, `stability_of_Brillouin_zones`, and
  Hausdorff stability `hausdorffDist_brillouinZone_lt`.
- `CircleLatticePoints.lean` (§5.1, App. A): Cramer circumcenter rational system & bit-width
  bounds (`< 2^12` and `< 2^53`), uniform circle lattice-point finiteness, and
  `integer_points_on_circle`.
- `SphericalVoronoi{Lift,Counting,Cells,CellTopology,Edges,EdgeArcs,Skeleton,Trivalence,Connected,Complex,Perturbation}.lean`,
  `SphericalBrillouin{Defs,Subdivision,Complex}.lean`, and `SphericalVoronoi.lean` (§2.4, §5.1):
  paraboloid-lift spherical order-$k$ Voronoi and Brillouin cell complexes on $S^2 \subset \mathbb{R}^3$,
  trivalence, Euler formula application (`order_k_voronoi_tessellation`,
  `order_k_brillouin_tessellation`), and perturbation transfer to non-general-position planar
  point sets (`card_planar_brillouin_chambers_lt`).
- `Chambers2D.lean` (§5.1): closer-set chamber bijection, path-connectedness of Brillouin zones,
  connectedness of `chamberInterGraph`, `Ω(k^(1 - ε))` lower bound, `≤ 6k - 6` upper bound, and
  `chambers_for_2D_integer_lattice`.
- `ChambersHighDim.lean` (§5.2): `kNearPoints`, `near_points`, and `chambers_for_integer_lattices`.
- `SpherePolesCones.lean` (§6.1): iterated sphere-slicing radii, sphere poles,
  `nearby_integer_points`, directional cones, `poles_and_cones`, and hemisphere cap separation.
- `ChamberSize.lean` (§§6.1–6.2): `size_for_integer_lattices`, `volume_size_for_integer_lattices`,
  `size_for_perturbed_integer_lattices`, and dimension/sign errata witnesses.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_01077'
lake exe axioms --module 'Papers.arxiv_2204_01077'
```

## Formalization Notes

This document records boundary-case and notational discrepancies observed while formalizing
`Brillouin_20240318.tex`
(*Brillouin Zones of Integer Lattices and Their Perturbations*, `arXiv:2204.01077`,
DOI `10.1137/22m1489071`) in Lean 4. Every item below includes a compiling Lean witness on the
canonical paper carriers satisfying all standing paper assumptions.

1. **Corollary `cor:order-k_Brillouin_tessellation` (§2.4, lines 432–441): `k = 1` boundary case**
   - **Source statement**: For $n \ge 4$ planar points in general position and $1 \le k \le n - 1$,
     states $(6k - 6)(n - k) - 4$ vertices, $(12k - 12)(n - k) - 6$ edges, and
     $(6k - 6)(n - k)$ regions.
   - **Formalization note**: At $k = 1$, those algebraic expressions evaluate to $-4$, $-6$, and
     $0$, whereas the order-$1$ Brillouin tessellation coincides with the ordinary order-$1$
     Voronoi tessellation and has $2n - 4 \ge 4$ vertices, $3n - 6 \ge 6$ edges, and $n \ge 4$
     regions (while the stated formulas hold for $2 \le k \le n - 1$).
   - **Lean statement & witness**: `order_k_brillouin_tessellation` (requiring `2 ≤ k`) and
     compiling witness `order_one_brillouin_tessellation_erratum` in
     [`SphericalVoronoi.lean`](Papers/arxiv_2204_01077/SphericalVoronoi.lean).

2. **Theorem `thm:width_for_integer_lattices` (§3.1, lines 503–514): `k = 1` upper bound and `d = 1` equality**
   - **Source statement**: Claims strict inequalities
     $\sqrt[d]{k/\nu_d} - \sqrt{d}/2 < r_k < \sqrt[d]{(k-1)/\nu_d}$,
     $\sqrt[d]{k/\nu_d} < R_k < \sqrt[d]{k/\nu_d} + \sqrt{d}/2$, and
     $\sqrt[d]{k/\nu_d} - \sqrt[d]{(k-1)/\nu_d} < W_k < \sqrt{d}$ for every $k \ge 1$
     (with $d$ implicitly positive).
   - **Formalization note**:
     - At $k = 1$ (for any $d \ge 2$), the origin lies in $\mathrm{Zone}_1(0, \mathbb{Z}^d)$, so
       $r_1 = 0 = \sqrt[d]{(1 - 1)/\nu_d}$, making the strict inequality $r_1 < \sqrt[d]{(k-1)/\nu_d}$
       an equality.
     - In dimension $d = 1$ (for every $k \ge 1$), the exact values are
       $r_k = (k - 1)/2$, $R_k = k/2$, and $W_k = 1/2$, while $\nu_1 = 2$, so the lower/upper bounds
       on $r_k$, lower bound on $R_k$, and lower bound on $W_k$ all attain exact equality.
     - Both strict regimes hold for $d \ge 2$ and $k \ge 2$ (`width_for_integer_lattices`), and
       a non-strict upper bound $r_k \le \sqrt[d]{(k-1)/\nu_d}$ holds for $d \ge 2$ and $k \ge 1$
       (`width_for_integer_lattices_of_one_le`).
   - **Lean statement & witnesses**: `width_for_integer_lattices`,
     `width_for_integer_lattices_of_one_le`, `zoneMinDist_intLattice_one`,
     `zoneMaxDist_intLattice_one`, `zoneWidth_intLattice_one`, and compiling witnesses
     `not_zoneMinDist_lt_at_one` and `not_strict_width_bounds_intLattice_one_dim` in
     [`WidthBounds.lean`](Papers/arxiv_2204_01077/WidthBounds.lean).

3. **Theorem `thm:width_for_perturbed_integer_lattices` (§3.2, lines 558–568): `d = 1` equality**
   - **Source statement**: Claims strict inequalities
     $\sqrt[d]{k/\nu_d} - \sqrt{d}/2 - \tau < r_k(0) < R_k(0) < \sqrt[d]{k/\nu_d} + \sqrt{d}/2 + \tau$
     and $W_k(0) < \sqrt{d} + 2\tau$ for any bounded perturbation of $\mathbb{Z}^d$ of magnitude
     $\tau$ and $k \ge 1$.
   - **Formalization note**: Strictness requires $d \ge 2$ (`width_for_perturbed_integer_lattices`).
     For $d = 1$ with the zero-magnitude perturbation $\varphi = \mathrm{id}$ ($\tau = 0$),
     $\sqrt[1]{k/\nu_1} - \sqrt{1}/2 - 0 = (k - 1)/2 = r_k(0)$, so strict `<` fails while the
     non-strict inequalities hold for all $d \ge 1$ (`width_for_perturbed_integer_lattices_one_le`).
   - **Lean statement & witness**: `width_for_perturbed_integer_lattices`,
     `width_for_perturbed_integer_lattices_one_le`, and compiling witness
     `not_strict_perturbed_lower_bound_one_dim` in [`WidthBounds.lean`](Papers/arxiv_2204_01077/WidthBounds.lean).

4. **Theorem `thm:size_for_perturbed_integer_lattices` (§6.2, lines 1136–1139): `0 ≤ τ` and `1 ≤ d` guards**
   - **Source statement**: States "For every $\tau < \frac{1}{2}$, there exists a perturbation
     $\varphi \colon \mathbb{Z}^d \to \mathbb{R}^d$ with magnitude at most $\tau$ such that for
     every $k \ge 1$ ...".
   - **Formalization note**: Two domain guards are required:
     - Since perturbation magnitude $\sup_{a \in \mathbb{Z}^d} \lVert a - \varphi(a) \rVert$ is
       nonnegative, no perturbation can have magnitude at most $\tau$ when $\tau < 0$; hence
       $0 \le \tau < 1/2$ is needed.
     - Ambient dimension $1 \le d$ is required, since for $d = 0$, $\mathbb{Z}^0 = \{0\}$ consists
       of a single point, leaving $\mathrm{Zone}_2(b, \varphi(\mathbb{Z}^0))$ and its chamber set
       empty.
   - **Lean statement & witnesses**: `size_for_perturbed_integer_lattices` and compiling witnesses
     `not_perturbationMagnitude_le_of_neg`, `brillouinZone_two_empty_finZero`, and
     `not_exists_chamber_finZero` in [`ChamberSize.lean`](Papers/arxiv_2204_01077/ChamberSize.lean).

5. **Lemma `lem:correct_Brillouin_zones` (Appendix A, lines 1420–1424): nonnegativity guard before squaring**
   - **Source statement**: States that for any perturbation $\varphi \colon \mathbb{Z}^2 \to
     \mathbb{R}^2$ of strength $\tau$ and every $k < \frac{\pi}{4}[m + 1 - \sqrt{2} -
     (2\sqrt{2} + 1)\tau]^2$, the $k$-th Brillouin zone in the cutoff arrangement
     $\mathcal{A}_m(\varphi)$ equals that in $\mathcal{A}_\infty(\varphi)$.
   - **Formalization note**: The proof squares $\sqrt{k/\pi} < \frac{1}{2}[m + 1 - \sqrt{2} -
     (2\sqrt{2} + 1)\tau]$ (lines 1428–1429), which requires
     $0 \le m + 1 - \sqrt{2} - (2\sqrt{2} + 1)\tau$ (and $1 \le k$, while nonnegativity with
     $0 \le \tau$ ensures $m \ge 1$). When the linear expression inside the brackets is negative
     (e.g. $m = 1$, $\tau = 2$, $k = 1$), the squared condition holds numerically while a shifted
     point from outside $[-1, 1]^2$ enters $\mathrm{Zone}_1(0, \varphi(\mathbb{Z}^2))$.
   - **Lean statement & witness**: `correct_Brillouin_zones` and compiling witness
     `not_correct_Brillouin_zones_without_nonneg` in [`WidthBounds.lean`](Papers/arxiv_2204_01077/WidthBounds.lean).

6. **Appendix A rational arithmetic (line 1447): index typo in $\Delta_1$**
   - **Source statement**: Prints $\Delta_1 = (a_1^2 + a_2^2) b_2 - (b_1^2 + b_2^2) a_1$ alongside
     $\Delta = 2 a_1 b_2 - 2 b_1 a_2$ and $\Delta_2 = a_1 (b_1^2 + b_2^2) - b_1 (a_1^2 + a_2^2)$.
   - **Formalization note**: The final factor in $\Delta_1$ is a typographical index swap ($a_1$
     printed in place of $a_2$); Cramer's rule for the system (1444)–(1445) gives
     $\Delta_1 = (a_1^2 + a_2^2) b_2 - (b_1^2 + b_2^2) a_2$. Notice that the coordinate-bound
     estimate $|\Delta_1| \le 4m^3$ on line 1448 holds for the true determinant.
   - **Lean statement & witness**: `cramerNum0`, `cramerCenter_linearSystem`, and compiling witness
     `cramerNum0_printed_typo_ne` in [`CircleLatticePoints.lean`](Papers/arxiv_2204_01077/CircleLatticePoints.lean).
