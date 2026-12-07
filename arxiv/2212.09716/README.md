# Differential Geometry of Space Curves: Forgotten Chapters (`arXiv:2212.09716v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dmitry Fuchs, Ivan Izmestiev, Matteo Raffaelli, Gudrun
Szewieczek, and Serge Tabachnikov, *Differential geometry of space curves: forgotten chapters*
(`arXiv:2212.09716v1`, published in *The Mathematical Intelligencer* 46 (2024), no. 1, 9–21), from
the compiled LaTeX source `evolutes8.tex`.

## Scope

- Every compiled definition, proposition, corollary, geometric remark, and worked space-curve
  example in `evolutes8.tex` (Sections 2–5) is formalized inside
  `namespace Papers.arxiv_2212_09716` and exported through `Papers/arxiv_2212_09716.lean`.
- Every declaration is proved completely under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero custom axioms.
- Six statement or formula discrepancies encountered in the compiled source are documented
  alongside compiling Lean 4 counterexamples in `## Formalization Notes`.
- Two standard informal conventions of the source are stated explicitly in Lean: in Section 3
  (lines 448, 456), the unsigned curvature-radius formulas for the cubic model use $|b c|$ (matching
  the printed $b c$ when $b c > 0$); in Section 4 (Corollary, line 551), "linear function" for a
  rectifying cone refers to a non-constant affine function $m t + b$ with $m \neq 0$, whereas the
  constant case $m = 0$ is a cylinder.

## Shared Library Foundations

The formalization is stated directly on canonical `Mathlib` and `PaperLib` carriers:

- `EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, `EuclideanGeometry.Sphere`, and
  `AffineSubspace` (`Mathlib`).
- `PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and `FrenetSerretMatrix`: Frenet–Serret
  frame, curvature, torsion, Darboux vector, cross product, triple product, and Frenet ODEs.
- `PaperLib.Geometry.DifferentialGeometry.Lancret`: planar curve characterization, generalized
  helices, and `circularHelix`.
- `PaperLib.Geometry.DifferentialGeometry.BonnetTheorem`: Fundamental Theorem of Space Curves
  (direct and indirect congruence uniqueness and global/local smooth existence from prescribed
  $\kappa > 0$ and $\tau$).
- `PaperLib.Geometry.Euclidean.PlanarCurve`: planar rotations, signed/unsigned curvature, and
  planar Frenet formulas.
- `PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic`: parametric tangent vectors,
  surface normals, and Gaussian curvature.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2212_09716.lean` | Entry module re-exporting all 12 submodules |
| `Papers/arxiv_2212_09716/Basic.lean` | Frenet regularity, osculating/normal/rectifying planes, plane-family envelopes and regression edges (Section 2) |
| `Papers/arxiv_2212_09716/Evolute.lean` | Space evolute, osculating spheres, spherical curves, conformal torsion, interior/exterior criterion (Section 3) |
| `Papers/arxiv_2212_09716/EvoluteInvariants.lean` | Evolute Frenet invariants, total curvature/torsion, curves congruent to their evolutes, cylinder spiral curve (Section 3) |
| `Papers/arxiv_2212_09716/SecondEvolute.lean` | Second space evolute, Combescure speed factor, Frenet densities, congruence biconditional, constant curvature, second-evolute ODE counterexample (Section 3) |
| `Papers/arxiv_2212_09716/InvoluteMonodromy.lean` | Planar development, rolling osculating plane, monodromy, unique closed involute, osculating circle/disk disjointness, cubic model (Section 3) |
| `Papers/arxiv_2212_09716/ClosedInvolutes.lean` | Rolling-plane realization of involutes, all-involutes-closed criterion via total torsion, constant-curvature-$1$ development (Section 3) |
| `Papers/arxiv_2212_09716/PseudoEvolute.lean` | Rectifying developable, geodesic property, pseudo-evolute formula and singularities, tangent indicatrix, cones and cylinders (Section 4) |
| `Papers/arxiv_2212_09716/PseudoInvolute.lean` | Tangent developable, two-parameter geodesic pseudo-involute family with non-perpendicular cusps, smooth closed equidistant pseudo-involute families (Section 4) |
| `Papers/arxiv_2212_09716/MongeEvolute.lean` | Monge involutes and evolutes, constant viewing angle, planar cylinder geodesics, speed/cusps/escapes, periodic cases, astroid (Section 5) |
| `Papers/arxiv_2212_09716/MongeDuality.lean` | Polar lines, normal-developable foliation, envelope theorem for Monge evolutes, pseudo-evolute as evolute of Monge involutes (Section 5) |
| `Papers/arxiv_2212_09716/Examples.lean` | Worked cusp curve $(t^2, t^3, t^4)$, its evolute, and its pseudo-evolute (Sections 3 and 4) |
| `Papers/arxiv_2212_09716/CurveExamples.lean` | Concrete curve examples: $(1, 5)$-torus knot cusp-free evolute, elliptical helix evolute cusps, closed saddle-circle pseudo-evolute escapes and cusps (Sections 3 and 4) |

## Source-to-Lean Correspondence

| Source (`evolutes8.tex`) | Lean declaration(s) in `Papers.arxiv_2212_09716` |
|:--- |:--- |
| Sec. 2 (L62–114), Frenet planes & envelopes | `osculatingPlane`, `normalPlane`, `rectifyingPlane`, `IsOnEnvelopeSurface`, `IsOnRegressionEdge`, `IsEnvelopeCusp`, `isOnRegressionEdge_osculatingPlaneFamily_iff` (`Basic`) |
| Sec. 3, Prop. `\ref{e=}` (L127–130) | `spaceEvolute`, `isOnRegressionEdge_normalPlaneFamily_iff_eq_spaceEvolute` (`Evolute`) |
| Sec. 3, Prop. `\ref{locus}` & Cor. `\ref{Radius}` (L185–206) | `osculatingSphere`, `IsOsculatingSphere`, `isOsculatingSphere_iff_eq_osculatingSphere`, `exists_unique_threeNormalPlane_inter_tendsto_spaceEvolute`, `osculatingSphereRadius_sq` (`Evolute`) |
| Sec. 3 (L214–238), cusps, spherical curves, conformal torsion | `evoluteSpeedFactor`, `hasDerivAt_spaceEvolute`, `isEnvelopeCusp_normalPlaneFamily_iff`, `hasDerivAt_osculatingSphereRadius_sq`, `evoluteSpeedFactor_eq_zero_on_Ioo_iff_on_sphere`, `conformalTorsion` (`Evolute`) |
| Sec. 3 (L240–264), torus knot, cusp curve, elliptical helix | `torusKnot15_evolute_cuspFree`, `ellipticalHelix_cuspSet_ncard` (`CurveExamples`); `cuspCurve`, `cuspCurveEvolute`, `isOnRegressionEdge_normalPlaneFamily_cuspCurve_iff`, `cuspCurve_zero` (`Examples`) |
| Sec. 3 (L266–279), interior/exterior criterion (see `## Formalization Notes` #1) | `tripleProduct3_tangent_deriv2_deriv3`, `local_exterior_of_evoluteSpeedFactor_mul_torsion_pos`, `local_interior_of_evoluteSpeedFactor_mul_torsion_neg`, `unitSpeed_circularHelix_three_fifths_four_fifths_exterior` (`Evolute`) |
| Sec. 3, Prop. `\ref{prp:CurvTorsEvol}` (L290) | `frenetCurvature_spaceEvolute`, `frenetTorsion_spaceEvolute` (`EvoluteInvariants`) |
| Sec. 3, Cor. `\ref{cor:TotalCurvTors}` (L305) | `totalCurvature_spaceEvolute`, `totalTorsion_spaceEvolute`, `totalTorsion_spaceEvolute_of_pos`, `totalTorsion_spaceEvolute_of_neg` (`EvoluteInvariants`) |
| Sec. 3, Prop. (L314–346), curves congruent to their evolutes (see `## Formalization Notes` #2) | `areDirectCongruentOn_spaceEvolute_Ioo_iff`, `areDirectCongruentOn_spaceEvolute_Ioo_classification`, `areCongruentOn_spaceEvolute_Ioo_iff`, `exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt`, `congruentEvoluteCurve`, `areDirectCongruentOn_congruentEvoluteCurve_Ioi` (`EvoluteInvariants`) |
| Sec. 3 (L355–370), second evolute, Frenet densities & `\eqref{eqn:2ndEvolute}` (see `## Formalization Notes` #3) | `secondSpaceEvolute`, `secondEvoluteSpeedFactor`, `hasDerivAt_secondSpaceEvolute`, `deriv_secondSpaceEvolute_parallel_curveTangent`, `curvatureDensity_secondSpaceEvolute`, `torsionDensity_secondSpaceEvolute`, `norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff`, `areCongruentOn_secondSpaceEvolute_Ioo_iff`, `secondSpaceEvolute_eq_self_of_frenetCurvature_const`, `exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute` (`SecondEvolute`) |
| Sec. 3 (L372–384), rolling osculating plane & unique closed involute | `planarDevelopment`, `planarSignedCurvature_planarDevelopment`, `rollingPlaneMap`, `hasDerivAt_rollingPlaneMap`, `dist_rollingPlaneMap`, `deriv_rollingPlaneMap_eq_zero_iff_mem_tangentLine`, `isOnRegressionEdge_normalPlaneFamily_rollingPlaneMap_iff`, `existsUnique_closed_involute` (`InvoluteMonodromy`) |
| Sec. 3, Prop. (L392) & Cor. (L401), rolling monodromy | `rollingMonodromy`, `rollingMonodromy_maps_initial_contact`, `rollingMonodromy_unique_of_orientationPreserving_isometry`, `rollingMonodromy_rotationAngle_eq_totalCurvature` (`InvoluteMonodromy`) |
| Sec. 3, Cor. (L407–414), all involutes closed & constant-curvature-$1$ development | `exists_rollingPlaneMap_eq_involute`, `totalCurvature_reparam_spaceEvolute`, `all_involutes_closed_of_closed_involute_totalTorsion`, `planarDevelopment_const_curvature_one`, `planarDevelopment_closed_const_curvature_one` (`ClosedInvolutes`) |
| Sec. 3, Prop. `\ref{link}` (L431–460), osculating circles & cubic model | `osculatingCircle`, `osculatingDisk`, `osculatingCircle_disjoint_osculatingPlane_eventually`, `osculatingDisk_disjoint_osculatingDisk_eventually`, `cubicModelCurve`, `cubicTraceParabola`, `curvatureRadius_cubicModelCurve_lt_cubicTraceParabola`, `cubicModel_osculatingCircle_disjoint_traceLine` (`InvoluteMonodromy`) |
| Sec. 4, Prop. `\ref{geodesic}` (L477) | `rectifyingDevelopable`, `gaussCurvature_rectifyingDevelopable`, `curve_is_geodesic_on_rectifyingDevelopable` (`PseudoEvolute`) |
| Sec. 4, Prop. `\ref{equation-pseudo}` (L502–507) | `pseudoEvolute`, `isOnRegressionEdge_rectifyingPlaneFamily_iff_eq_pseudoEvolute`, `not_exists_isOnRegressionEdge_rectifyingPlaneFamily_of_deriv_ratio_eq_zero` (`PseudoEvolute`) |
| Sec. 4, Prop. `\ref{infcusp}` (L511–525), singularities & saddle-circle example | `tendsto_norm_pseudoEvolute_atTop`, `hasDerivAt_pseudoEvolute`, `deriv_pseudoEvolute_eq_zero_iff` (`PseudoEvolute`); `saddleCircle_escapeSet_ncard`, `saddleCircle_cuspSet_ncard` (`CurveExamples`) |
| Sec. 4 (L546) & Cor. (L550), tangent indicatrix, cones, cylinders | `tangentIndicatrix_geodesicCurvature_eq_torsion_div_curvature`, `isRectifyingDevelopableConeOn_Ioo_iff`, `isRectifyingDevelopableCylinderOn_Ioo_iff` (`PseudoEvolute`) |
| Sec. 4 (L558–585), cusp curve pseudo-evolute `\label{monster}` (see `## Formalization Notes` #6) | `cuspReducedRectifyingFamily`, `cuspPseudoEvolute`, `cuspPseudoEvolute_solves_reduced_envelope`, `cuspPseudoEvolute_linear_relation`, `cuspPseudoEvolute_zero` (`Examples`) |
| Sec. 4 (L591–597), pseudo-involutes & equidistant families | `tangentDevelopable`, `gaussCurvature_tangentDevelopable`, `tangentDevelopableGeodesic`, `isOnRegressionEdge_rectifyingPlaneFamily_tangentDevelopableGeodesic_iff`, `circularHelix_tangentDevelopableGeodesic_nonperpendicular_cusp`, `equidistantPseudoInvolute`, `exists_pos_closed_equidistantPseudoInvolute_family` (`PseudoInvolute`) |
| Sec. 5 (L603–616), Monge involutes | `mongeInvolute`, `hasDerivAt_mongeInvolute`, `deriv_mongeInvolute_eq_zero_iff_eq` (`MongeEvolute`) |
| Sec. 5, Prop. `\ref{prp:StringEvolute}` (L640), planar cylinder geodesics & Cor. (L650) | `IsMongeEvoluteOn`, `mongeEvolute`, `isMongeEvoluteOn_mongeEvolute`, `exists_phase_eq_mongeEvolute_of_isMongeEvoluteOn`, `mongeEvolute_planeCurve_geodesic_on_evoluteCylinder`, `angle_mongeEvolute_const` (`MongeEvolute`) |
| Sec. 5 (L654–672), Monge evolute speed & singularities (see `## Formalization Notes` #4) | `norm_mongeEvolute_sub`, `norm_deriv_mongeEvolute_abs`, `deriv_mongeEvolute_eq_zero_iff`, `tendsto_norm_mongeEvolute_atTop`, `circularHelix_mongeEvolute_speed_neg_deriv_counterexample` (`MongeEvolute`) |
| Sec. 5, Prop. (L677) & Prop. (L692), closed Monge evolutes & involutes | `mongeEvolute_periodic_forall_iff`, `mongeEvolute_periodic_of_centrallySymmetric`, `signedMongeInvolute_periodic_iff`, `astroid_closed_signedMongeInvolute` (`MongeEvolute`) |
| Sec. 5 (L696–715), polar lines, foliation, discriminant locus (see `## Formalization Notes` #5) | `polarLine`, `existsUnique_angle_of_mem_polarLine`, `mongeEvolute_eq_spaceEvolute_iff`, `cross3_deriv_mongeFamily_eq_zero_iff`, `deriv2_mongeEvolute_at_spaceEvolute`, `exists_mongeEvolute_meeting_spaceEvolute_counterexample` (`MongeDuality`) |
| Sec. 5, Prop. (L725–736), pseudo-evolute as evolute of Monge involutes | `normalPlane_mongeInvolute_eq_rectifyingPlane`, `isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff`, `isOsculatingSphere_mongeInvolute_iff` (`MongeDuality`) |

## Formalization Notes

The notes below record verified statement and formula discrepancies found while formalizing the compiled
LaTeX source `evolutes8.tex` of D. Fuchs, I. Izmestiev, M. Raffaelli,
G. Szewieczek, and S. Tabachnikov, *Differential geometry of space curves: forgotten chapters*
(`arXiv:2212.09716v1`). Each mathematical discrepancy below is backed by a compiling Lean 4
counterexample theorem in `namespace Papers.arxiv_2212_09716`.

### 1. Local Interior vs. Exterior Osculating-Sphere Criterion (Section 3, lines 270–279)

- **Source statement**: Lines 270–279 state that a point of an arclength-parametrized space curve
  is *interior* to its osculating sphere if and only if
  $\det({\bf t}, {\bf t}'', {\bf t}''') / (k^2 \tau) > k^2$, equivalently $\sigma \tau > 0$ (and
  similarly describe positive-torsion curves whose osculating-sphere center moves in direction
  ${\bf b}$ as locally lying *inside* the osculating sphere).
- **Verified statement**: Setting $f(s) = \|\gamma(s) - e(t)\|^2 - R(t)^2$, one has
  $f'(s) = -2 F(e(t), s)$ and $F'''(e(t), t) = -\kappa(t)\tau(t)\sigma(t)$, giving
  $f^{(4)}(t) = 2 \kappa(t)\tau(t)\sigma(t)$ (while $f(t) = f'(t) = f''(t) = f'''(t) = 0$).
  Consequently, $\sigma\tau > 0$ (equivalently $\det({\bf t}, {\bf t}'', {\bf t}''') /
  (k^2 \tau) > k^2$) characterizes local *exterior* points ($R(t) < \|\gamma(s) - e(t)\|$ for
  $s \neq t$ near $t$), whereas $\sigma\tau < 0$ characterizes local *interior* points
  ($\|\gamma(s) - e(t)\| < R(t)$).
- **Lean formalization and counterexample**:
  `Papers.arxiv_2212_09716.local_exterior_of_evoluteSpeedFactor_mul_torsion_pos`,
  `Papers.arxiv_2212_09716.local_interior_of_evoluteSpeedFactor_mul_torsion_neg`, and the
  unit-speed circular helix witness
  `Papers.arxiv_2212_09716.unitSpeed_circularHelix_three_fifths_four_fifths_exterior` in
  `Papers/arxiv_2212_09716/Evolute.lean` (where $r = 3/5$, $h = 4/5$, $\kappa = 3/5$, $\tau = 4/5$,
  $\sigma = 4/3$, $\sigma\tau = 16/15 > 0$, and $R(t) < \|\gamma(s) - e(t)\|$ for all $s \neq t$).

### 2. Indirect-Congruence Family for Curves Congruent to Their Evolutes (Section 3, lines 314–337)

- **Source statement**: The Proposition on lines 314–320 states that the only space curves
  congruent to their evolutes (with a parametrization-compatible congruence) are helices with
  $k = \tau$ and curves with $k = \tau = c t^{-1/2}$ ($c > 0$), together with their mirror images.
- **Verified statement**: The proof on lines 325–336 accounts for *direct* (orientation-preserving)
  congruences (`AreDirectCongruentOn`), where matching $(\kappa_e, \tau_e) = (\kappa, \tau)$ with
  $|\sigma| = 1$ forces $\sigma = 1$, $k = \tau$ (or $\sigma = -1$, $k = -\tau$), yielding
  $(r^2/2)'' = 0$ and thus the stated helices and $c t^{-1/2}$ family. Allowing *indirect*
  (orientation-reversing) congruences (`AreCongruentOn`) reverses the sign of torsion, so
  $(\kappa_e, \tau_e) = (\kappa, -\tau)$ with $|\sigma| = 1$ admits the branch $\sigma = -1$,
  $k = \tau$ (or $\sigma = 1$, $k = -\tau$). Substituting into $\sigma = r\tau + (r'/\tau)'$ gives
  $(r^2/2)'' = -2$, whose solutions are $r^2(t) = c^2 - 2(t - t_0)^2$ on $|t - t_0| < c/\sqrt{2}$,
  i.e. $k(t) = \tau(t) = (c^2 - 2(t - t_0)^2)^{-1/2}$ (and mirror images).
- **Lean formalization and counterexample**:
  `Papers.arxiv_2212_09716.areDirectCongruentOn_spaceEvolute_Ioo_classification`,
  `Papers.arxiv_2212_09716.areCongruentOn_spaceEvolute_Ioo_iff`, and
  `Papers.arxiv_2212_09716.exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt` in
  `Papers/arxiv_2212_09716/EvoluteInvariants.lean` (constructing a smooth unit-speed curve on
  $(-1/2, 1/2)$ via Bonnet's theorem with $k(t) = \tau(t) = (1 - 2 t^2)^{-1/2}$ that is indirectly
  congruent to its evolute yet neither a helix nor of the form $c (t - t_0)^{-1/2}$ or
  $c (t_0 - t)^{-1/2}$).

### 3. Differential Equation for a Unit-Speed Second Evolute (Section 3, equation `\eqref{eqn:2ndEvolute}`, lines 363–368)

- **Source statement**: Lines 363–368 assert that an arclength parameter for $\gamma$ is also an
  arclength parameter for the second evolute $e_2$ if and only if
  $\frac{1}{r\tau} (r'/\tau)' + \left(\frac{1}{\sigma\tau}(\sigma/\tau)'\right)' = 0$.
- **Verified statement**: Direct differentiation of `secondSpaceEvolute` gives
  $e_2'(t) = \left(1 + \frac{1}{r\tau}(r'/\tau)' + (r (\sigma/\tau)')'\right){\bf t}(t)$.
  Hence $\|e_2'\| = 1$ on an open interval holds if and only if either
  $\frac{1}{r\tau}(r'/\tau)' + (r (\sigma/\tau)')' = 0$ (the $+1$ branch, with $r = 1/k$ in place
  of $1/(\sigma\tau)$) or $\frac{1}{r\tau}(r'/\tau)' + (r (\sigma/\tau)')' = -2$ (the $-1$ branch).
  In the constant-curvature case on line 370, $r' = 0$ and $\sigma/\tau = r$ is constant, so the
  constant-curvature result ($e_2 = \gamma$) holds unchanged.
- **Lean formalization and counterexample**:
  `Papers.arxiv_2212_09716.hasDerivAt_secondSpaceEvolute`,
  `Papers.arxiv_2212_09716.norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff`,
  `Papers.arxiv_2212_09716.areCongruentOn_secondSpaceEvolute_Ioo_iff`,
  `Papers.arxiv_2212_09716.secondSpaceEvolute_eq_self_of_frenetCurvature_const`, and
  `Papers.arxiv_2212_09716.exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute` in
  `Papers/arxiv_2212_09716/SecondEvolute.lean` (a Bonnet-realized smooth unit-speed curve on
  $(-1/2, 1/2)$ with $\kappa = \tau = (1 - 2 t^2)^{-1/2}$ satisfying $\|e_2'(t)\| = 1$ and direct
  congruence to $\gamma$ throughout $(-1/2, 1/2)$, while the printed left-hand side of
  `\eqref{eqn:2ndEvolute}` equals $-4 \neq 0$ everywhere on $(-1/2, 1/2)$).

### 4. Omitted Absolute Value in the Monge Evolute Speed Formula (Section 5, line 666)

- **Source statement**: Displayed equation `\label{eqn:NormEtaPrime}` (line 666) writes
  $\|\eta'\| = \left(\frac{1}{k|\cos\alpha|}\right)'$.
- **Verified statement**: Since $\left(\frac{1}{k|\cos\alpha|}\right)'$ can be negative while
  $\|\eta'\| \ge 0$, the exact identity is
  $\|\eta'\| = \left|\left(\frac{1}{k|\cos\alpha|}\right)'\right|$. The ensuing cusp
  characterization (line 669, critical points of $k\cos\alpha$) is unaffected.
- **Lean formalization and counterexample**:
  `Papers.arxiv_2212_09716.norm_deriv_mongeEvolute_abs`,
  `Papers.arxiv_2212_09716.deriv_mongeEvolute_eq_zero_iff`, and
  `Papers.arxiv_2212_09716.circularHelix_mongeEvolute_speed_neg_deriv_counterexample` in
  `Papers/arxiv_2212_09716/MongeEvolute.lean` (`circularHelix (3 / 5) (4 / 5)` with
  $\alpha(t) = (4/5) t - 1/2$ at $t = 0$, where the unsigned derivative is strictly negative while
  $\|\eta'(0)\| > 0$).

### 5. Meeting Condition and Cusp Behavior of Monge Evolutes at the Space Evolute (Section 5, lines 708–715)

- **Source statement**: Lines 708–710 state that a Monge evolute $\eta$ meets the space evolute $e$
  where $r' = r\tau\tan\alpha$, and that at those points the tangent to $\eta$ coincides with the
  binormal ${\bf b}$ of $\xi$ (making $\eta$ tangent to $e$).
- **Verified statement**: Comparing $\eta = \xi + r{\bf n} - r\tan\alpha\,{\bf b}$ with
  $e = \xi + r{\bf n} + (r'/\tau){\bf b}$, equality $\eta(t) = e(t)$ occurs if and only if
  $r'(t) = -r(t)\tau(t)\tan\alpha(t)$ (opposite sign). Furthermore, at every meeting point
  $\eta(t) = e(t)$, the derivative $\eta'(t)$ vanishes (a cusp of $\eta$), and generically
  $\eta''(t)$ is a nonzero multiple of ${\bf n}(t) - \tan\alpha(t)\,{\bf b}(t)$, which is not
  parallel to ${\bf b}(t)$. The space evolute is nevertheless the discriminant / singular locus of
  the 1-parameter family of Monge evolutes where the cross product of the family's partial
  derivatives vanishes.
- **Lean formalization and counterexample**:
  `Papers.arxiv_2212_09716.mongeEvolute_eq_spaceEvolute_iff`,
  `Papers.arxiv_2212_09716.cross3_deriv_mongeFamily_eq_zero_iff`,
  `Papers.arxiv_2212_09716.deriv2_mongeEvolute_at_spaceEvolute`, and
  `Papers.arxiv_2212_09716.exists_mongeEvolute_meeting_spaceEvolute_counterexample` in
  `Papers/arxiv_2212_09716/MongeDuality.lean` (a Bonnet-realized curve with
  $\kappa(t) = (1 + t)^{-1}$, $\tau(t) = 1$, $\alpha(t) = t - \pi/4$ at $t = 0$, where
  $\eta(0) = e(0)$, $r'(0) = 1 = -r(0)\tau(0)\tan\alpha(0) \neq r(0)\tau(0)\tan\alpha(0)$,
  $\eta'(0) = 0$, and $\eta''(0) \times {\bf b}(0) \neq 0$).

### 6. Typographical Discrepancies in the Worked Cusp-Curve Examples `(t^2, t^3, t^4)` (Section 3, line 253; Section 4, lines 574, 581, 585)

1. **Line 253 (evolute cusp coordinates)**: The text writes that the evolute of $(t^2, t^3, t^4)$
   has a cusp at $(1/2, 0, 0)$, whereas evaluating the displayed evolute formula on line 252 at
   $t = 0$ yields $(0, 0, 1/2)$ (`Papers.arxiv_2212_09716.cuspCurve_zero`).
2. **Line 574 (first line of rectifying-plane equation)**: The first line prints
   $-(16 t + 18 t^3)(z - t^2)$ instead of $-(16 t + 18 t^3)(z - t^4)$; the expanded second line on
   line 574 agrees with $(z - t^4)$
   (`Papers.arxiv_2212_09716.cuspReducedRectifyingFamily_eq_expanded`,
   `Papers.arxiv_2212_09716.cuspReducedRectifyingFamily_source_first_line_ne`).
3. **Equation `\label{monster}` (line 581, leading $z$-numerator coefficient)**: The $z(t)$
   numerator prints $460 t^{10}$ instead of $4608 t^{10}$. With $4608 t^{10}$, the curve solves the
   reduced envelope system and satisfies the linear relation $16 z - 9 x$ on line 585; with
   $460 t^{10}$ both fail at $t = 1$
   (`Papers.arxiv_2212_09716.cuspPseudoEvolute_solves_reduced_envelope`,
   `Papers.arxiv_2212_09716.cuspPseudoEvolute_linear_relation`,
   `Papers.arxiv_2212_09716.cuspPseudoEvolute_source_z_typo_fails`).
4. **Line 585 (singular point coordinates)**: The point at $t = 0$ in $\mathbb{R}^3$ is printed
   with two coordinates as $\frac{3}{350}(16, 9)$ instead of $\frac{3}{350}(16, 0, 9)$
   (`Papers.arxiv_2212_09716.cuspPseudoEvolute_zero`).

All four items are verified in `Papers/arxiv_2212_09716/Examples.lean`.

### Editorial Note (Section 5, lines 730 and 736)

The final Proposition on line 726 states accurately that the pseudo-evolute of any space curve is
the evolute of any of its Monge *involutes* (formalized as
`Papers.arxiv_2212_09716.isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff` and
`Papers.arxiv_2212_09716.isOsculatingSphere_mongeInvolute_iff` in
`Papers/arxiv_2212_09716/MongeDuality.lean`). In the proof prose on lines 730–731 and the closing
remark on line 736, the words "Monge evolute" and "Monge involute" (and the roles of $\eta$ and
$\xi$) are inadvertently swapped relative to `\eqref{eqn:XiPrime}` and the Proposition statement
itself.

## Source & Attribution

- **Title**: *Differential geometry of space curves: Forgotten chapters*
- **Author(s)**: Dmitry Fuchs, Ivan Izmestiev, Matteo Raffaelli, Gudrun Szewieczek, Serge Tabachnikov
- **Copyright**: Copyright © 2022 Dmitry Fuchs, Ivan Izmestiev, Matteo Raffaelli, Gudrun Szewieczek, Serge Tabachnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09716 (`arXiv:2212.09716v1`); DOI: https://doi.org/10.1007/s00283-023-10280-8; *The Mathematical Intelligencer* 46 (2024), no. 1, 9–21
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
