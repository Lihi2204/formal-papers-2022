# Formalization of `arXiv:2209.01543`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vaclav Skala, *"Algorithm for Finding an Exact Maximum
Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results"*, proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Algorithm for Finding an Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results*
- **Author(s)**: Vaclav Skala
- **Copyright**: Copyright © 2022 Vaclav Skala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01543 (`arXiv:2209.01543v1`); DOI: https://doi.org/10.1063/1.4826047
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, geometric pruning invariants, algorithms,
integral/area analyses, worst-case bounds, and the headline $O_{\mathrm{exp}}(N)$ expected linear
complexity theorem from `arXiv:2209.01543` (`paper.md`), on
canonical `Mathlib` carriers (`EuclideanSpace ℝ (Fin k)`, `Metric.diam`, `convexHull ℝ`,
`MeasureTheory.volume`, `MeasureTheory.Measure.pi`, `intervalIntegral`, `Asymptotics.IsBigO`) and
reusing `TauCeti.MeasureTheory.Constructions.Pi` for product-measure disintegration.

**Scope note on experimental benchmarks:** Section 5 (Table 2, Figs. 4–6) reports empirical
wall-clock timings (in milliseconds) of C# and Pascal/Delphi implementations run on a 2.8 GHz Intel
Pentium 4 PC; hardware timing measurements are experimental observations rather than mathematical
theorems and are not formalized. The qualitative mathematical claim underlying Table 2 and Fig. 6 —
that the expected number of surviving points after pruning is $O(1)$ independent of $N$ — is proved
rigorously in `expected_initialSurvivors_le`, `expected_initialSurvivor_pairs_le`, and
`fastMaxDist_expected_complexity_isBigO_linear`.

### Modules

- [`Defs.lean`](Papers/arxiv_2209_01543/Defs.lean): Squared Euclidean distance (`distSq`), $k$-dimensional axis-aligned
  bounding boxes (`AABB`), pruned regions (`AABB.omega0`, `AABB.omega0Closed`), quadrants
  (`Quadrant`), neighbor-pruning threshold (`AABB.neighborThreshold`), deterministic
  `argminFin`/`argmaxFin`/`argmaxIn`, pairwise `sDistSqPts`, and Algorithm 1 (`bruteForceDistSq`,
  `bruteForceDiam`, `bruteForceComparisons`).
- [`Geometry.lean`](Papers/arxiv_2209_01543/Geometry.lean): Convex-hull diameter invariance (`diam_convexHull_eq`),
  Algorithm 1 exactness and $O(N^2)$ complexity, $\mathbf{E}^k$ AABB opposite-corner and
  $\Omega_0$-pruning invariants, same-orthant / same-quadrant / same-octant ($\mathbf{E}^3$),
  adjacent-quadrant, $\mathbf{E}^k$ orthant-pair (`AABB.orthantPair_distSq_le`), and sharp
  $\mathbf{E}^3$ face-adjacent / non-opposite octant bounds (`AABB.face_adjacent_octant_distSq_le`,
  `AABB.nonOpposite_octant_distSq_le`), linear half-space separation soundness, and zero-pruning on
  circles.
- [`Algorithm.lean`](Papers/arxiv_2209_01543/Algorithm.lean): Complete functional specification of Algorithm 2
  (`extremeIndices`, `initialDistSq`, `reduceRegion`, `initialRegion`, `regionExtremes`,
  `afterStep4DistSq`, `runStep5`, `fastMaxDistPts`, `fastMaxDist`), exactness
  (`fastMaxDistPts_eq_diam`, `fastMaxDist_eq_diam`), deterministic $O(N)$ preprocessing and
  output-sensitive / $O(N^2)$ worst-case comparison bounds, and a 5-point non-vacuity witness
  (`nonvacuity_planar_five_points`).
- [`HigherDim.lean`](Papers/arxiv_2209_01543/HigherDim.lean): Full $\mathbf{E}^k$ and $\mathbf{E}^3$ extension of
  Algorithm 2 (`extremeIndicesK`, `initialDistSqK`, `orthantExtremesK`, `fastMaxDistKPts`,
  `fastMaxDistK`), exactness (`fastMaxDistKPts_eq_diam`, `fastMaxDistK_eq_diam`,
  `fastMaxDistE3_eq_diam`), $O(N)$ preprocessing (`fastMaxDistKPreprocComparisons_isBigO_linear`),
  $O(N^2)$ worst-case complexity (`fastMaxDistKComparisons_isBigO_sq`), and a 7-point
  $\mathbf{E}^3$ witness (`nonvacuity_E3_seven_points`).
- [`Analysis.lean`](Papers/arxiv_2209_01543/Analysis.lean): Section 2 corner-triangle area and theoretical speed-up limit
  ($v \to \infty$ as $d \to \sqrt{2}^-$), Section 4 exact integral and 2D Lebesgue measure of
  $\Omega_0$ on a centered square, surviving fraction $q = \sqrt{3} - \pi/3 \in (0.684, 0.685)$ and
  speed-up $1/q^2 \in (2.13, 2.14)$, plus compiling counterexamples for the local discrepancies
  documented in `## Formalization Notes` (including `counterexample_table1_E3_d1`).
- [`UniformMeasure.lean`](Papers/arxiv_2209_01543/UniformMeasure.lean): Uniform probability measure on $[0, a] \times [0, b]$
  (`rectUniformMeasure`) and arbitrary shifted axis-aligned rectangles $[x_0, x_0 + a] \times [y_0, y_0 + b]$
  (`shiftedRectUniformMeasure`), $N$-fold i.i.d. product measures (`rectUniformPi`,
  `shiftedRectUniformPi`), Tonelli disintegration (`rectUniformPi_apply_eq_lintegral_split`),
  translation invariance (`fastMaxDistComparisons_translate`), and Borel measurability and Bochner
  integrability of Algorithm 2's exact distance-evaluation count
  (`measurable_fastMaxDistComparisons`, `integrable_fastMaxDistComparisons`).
- [`ExpectedComplexity.lean`](Papers/arxiv_2209_01543/ExpectedComplexity.lean): Corner-shell measure bounds, moment bounds,
  $O(1)$ expected surviving points and pairs (`expected_initialSurvivors_le`,
  `expected_initialSurvivor_pairs_le`), non-asymptotic expected linear bound
  (`fastMaxDistComparisons_expected_le`), and the headline $O_{\mathrm{exp}}(N)$ theorem on both
  $[0, a] \times [0, b]$ (`fastMaxDist_expected_complexity_isBigO_linear`) and arbitrary
  axis-aligned rectangles $[x_0, x_0 + a] \times [y_0, y_0 + b]$
  (`fastMaxDist_expected_complexity_isBigO_linear_shifted`).

## Correspondence with Source Paper

Every declaration below lives in `namespace Papers.arxiv_2209_01543`.

| Source Item (`paper.md`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1 (lines 20, 56, 299): Circle worst case — points on a circle cannot be pruned by $\Omega_0$ | `circle_points_outside_omega0` |
| Section 2, Algorithm 1 (lines 38–54): Brute Force exactness, $N(N-1)/2$ comparisons, $O(N^2)$ complexity | `bruteForceDiam`, `bruteForceComparisons_eq`, `bruteForceDiam_eq_diam`, `bruteForceComparisons_isBigO_sq` |
| Section 2 & 4 (lines 69–72, 128, 138): $\mathbf{E}^k$ AABB corner bound and $\Omega_0$-pruning diameter invariance | `AABB.dist_le_oppositeCorner_of_mem_box`, `AABB.mem_omega0_iff_dist_oppositeCorner_lt`, `AABB.omega0_pruning_preserves_diam`, `AABB.omega0Closed_pruning_preserves_diam` |
| Section 2 (lines 76–87): Corner area $P$, theoretical speed-up $v$, and $v \to \infty$ for $k = 1, d \to \sqrt{2}^-$ | `cornerTriangleArea_eq`, `theoreticalSpeedup_eq`, `theoreticalSpeedup_tendsto_atTop_sqrt_two` |
| Section 2, Table 1 & $\mathbf{E}^3$/$\mathbf{E}^k$ bounds (lines 74, 96–106, 295): Same-orthant/quadrant/octant, face-adjacent and non-opposite octant bounds | `AABB.dist_le_diagLength_of_mem_box`, `AABB.same_orthant_distSq_le`, `AABB.same_quadrant_distSq_le_max_side_sq`, `AABB.same_octant_distSq_le_max_side_sq`, `AABB.nonOpposite_quadrant_distSq_le_neighborThresholdSq`, `AABB.orthantPair_distSq_le`, `AABB.face_adjacent_octant_distSq_le`, `AABB.nonOpposite_octant_distSq_le` |
| Section 3 (lines 108–114): Diameter of a point set equals diameter of its convex hull | `diam_convexHull_eq` |
| Section 4, Step 1d (line 137): Initial extreme-point distance satisfies $d \ge \max(a, b)$ | `initialDistSq_ge_max_side_sq` |
| Section 4 (lines 142–153): Exact area of $\Omega_0$ on a square, surviving fraction $q \approx 0.684$, speed-up $1/q^2 \approx 2.13$ | `integral_sqrt_sq_sub_sq`, `omega0_square_area_integral`, `volume_omega0_centeredSquare`, `surviving_fraction_eq_and_bounds` |
| Section 4 (lines 155–158, 170): Neighbor-pruning threshold $dd$ and skipping adjacent-quadrant comparisons when $d > dd$ | `AABB.neighborThreshold`, `AABB.nonOpposite_quadrant_distSq_le_neighborThresholdSq`, `AABB.neighborThreshold_le_sqrt_five_div_two` |
| Section 4, Algorithm 2 (lines 176–229): Exactness, $O(N)$ preprocessing, output-sensitive and $O(N^2)$ worst-case complexity | `fastMaxDist`, `fastMaxDistPts_eq_diam`, `fastMaxDist_eq_diam`, `fastMaxDistPreprocComparisons_le`, `fastMaxDistPreprocComparisons_isBigO_linear`, `fastMaxDistComparisons_le_linear_add_pairs`, `fastMaxDistComparisons_isBigO_sq`, `nonvacuity_planar_five_points` |
| Abstract, Section 2 & 6 ($\mathbf{E}^3$/$\mathbf{E}^k$ extension, lines 10, 106, 123, 295): $\mathbf{E}^k$ and $\mathbf{E}^3$ Algorithm 2 exactness, $O(N)$ preprocessing, $O(N^2)$ worst case | `fastMaxDistK`, `fastMaxDistKPts_eq_diam`, `fastMaxDistK_eq_diam`, `fastMaxDistE3_eq_diam`, `fastMaxDistKPreprocComparisons_isBigO_linear`, `fastMaxDistKComparisons_isBigO_sq`, `nonvacuity_E3_seven_points` |
| Section 4, Implementation notes (line 242): Linear half-space separation pruning soundness | `linear_halfspace_square_sound`, `linear_halfspace_rect_sound` |
| Title, Abstract, Sections 1, 4, 5 (Table 2, Fig. 6): Constant expected surviving points/pairs and $O_{\mathrm{exp}}(N)$ expected complexity on uniform rectangular datasets | `isProbabilityMeasure_rectUniformPi`, `measurable_fastMaxDistComparisons`, `integrable_fastMaxDistComparisons`, `expected_initialSurvivors_le`, `expected_initialSurvivor_pairs_le`, `fastMaxDistComparisons_expected_le`, `fastMaxDist_expected_complexity_isBigO_linear`, `fastMaxDist_expected_complexity_isBigO_linear_shifted` |

## Formalization Notes

During formalization of `arXiv:2209.01543`, the following local discrepancies were observed between
printed formulas or pseudocode lines in `paper.md` and the underlying geometric statements. Each
item below is accompanied by a compiling counterexample proved under standard Lean axioms in
`Papers/arxiv_2209_01543/Analysis.lean`, together with the sharp corrected statement proved in the
main development:

1. **Printed $\Omega_0$ area integral (`paper.md:144`, `arXiv:2209.01543`).**
   The displayed equation writes
   $$S_{\Omega_0} = \int_{a/2}^{a\sqrt{3}/2} \sqrt{a^2 - x^2}\,dx = a^2\!\left(\frac{\pi}{3} - \sqrt{3} + 1\right).$$
   The definite integral on the left actually evaluates to $\frac{\pi}{12} a^2$
   (`integral_sqrt_sq_sub_sq`), which differs from $a^2(\pi/3 - \sqrt{3} + 1)$ for every $a > 0$
   (`counterexample_line144_integral_formula`). Including the fourfold symmetry factor and
   subtracting the inner height $a/2$ gives the true identity
   $$4 \int_{a/2}^{a\sqrt{3}/2} \left(\sqrt{a^2 - x^2} - \frac{a}{2}\right) dx = a^2\!\left(\frac{\pi}{3} - \sqrt{3} + 1\right),$$
   proved both as a 1D integral (`omega0_square_area_integral`) and directly as the 2D Lebesgue
   measure of $\Omega_0$ on $[-a/2, a/2]^2$ (`volume_omega0_centeredSquare`).

2. **Sign in the surviving-fraction formula (`paper.md:148`, `arXiv:2209.01543`).**
   The algebra for $q = (S_\Omega - S_{\Omega_0}) / S_\Omega$ prints $\frac{\pi}{3} - \sqrt{3}$,
   which is negative (`counterexample_line148_sign_q`), whereas the intended simplification is
   $1 - (\pi/3 - \sqrt{3} + 1) = \sqrt{3} - \pi/3$. The numerical values printed immediately
   afterward ($q \approx 0.684$ and $v = 1/q^2 \approx 2.13$) agree with $\sqrt{3} - \pi/3$,
   confirmed in `surviving_fraction_eq_and_bounds` ($0.684 < \sqrt{3} - \pi/3 < 0.685$ and
   $2.13 < (\sqrt{3} - \pi/3)^{-2} < 2.14$).

3. **Asymmetric neighbor-pruning threshold (`paper.md:157`, `arXiv:2209.01543`).**
   Equation (157) defines $dd = \sqrt{a^2 + (b/2)^2} \le \frac{\sqrt{5}}{2} a$ under the condition
   $a \le b$. Whenever $0 < a < b$, the inequality reverses (`counterexample_line157_dd_ineq`).
   More importantly, using the unsymmetrized threshold $a^2 + (b/2)^2$ in Step 6 when $a < b$ can
   omit adjacent-quadrant comparisons that attain the true diameter:
   `counterexample_line157_unsymmetrized_dd_misses_diam` constructs an explicit 7-point
   configuration in $[-1, 1] \times [-5, 5]$ on which `unsymmetrizedFastMaxDistSqPts` returns
   $100.111225 < 100.2404 \le \operatorname{diam}^2$. Replacing the threshold by the symmetric
   bound $\sqrt{\max(a, b)^2 + (\min(a, b)/2)^2}$ (`AABB.neighborThreshold`, matching the intention
   of $b \le a$ in Fig. 2 and Table 1) restores both the upper bound
   $dd \le \frac{\sqrt{5}}{2}\max(a, b)$ (`AABB.neighborThreshold_le_sqrt_five_div_two`) and
   unconditional exactness of Algorithm 2 (`fastMaxDist_eq_diam`).

4. **Table 1 coefficients and notation in $\mathbf{E}^2$ and $\mathbf{E}^3$ (`paper.md:100–101`, `arXiv:2209.01543`).**
   In $\mathbf{E}^2$, Table 1 prints $d_1^2 = [\max\{a,b\}]^2 + \frac{1}{2}[\min\{a,b\}]^2$ and
   $d_2 = a^2 + b^2$, whereas line 74 and the adjacent-quadrant geometry give
   $d_1^2 = [\max\{a,b\}]^2 + (\frac{1}{2}\min\{a,b\})^2 = [\max\{a,b\}]^2 + \frac{1}{4}[\min\{a,b\}]^2$
   and $d_2^2 = a^2 + b^2$ (`counterexample_table1_half_factor`). In $\mathbf{E}^3$, Table 1
   prints $d_1^2 = [\max\{a,b,c\}]^2 + \frac{1}{2}[\min\{a,b,c\}]^2$ and $d_2 = a^2 + b^2 + c^2$.
   Neither $\frac{1}{2}[\min\{a,b,c\}]^2$ nor $\frac{1}{4}[\min\{a,b,c\}]^2$ bounds non-opposite
   or even face-adjacent octants in $\mathbf{E}^3$: `counterexample_table1_E3_d1` constructs
   points in face-adjacent octants of $[0, 10] \times [0, 10] \times [0, 2]$ at squared distance
   $116 > 102$. The sharp $\mathbf{E}^3$ bounds are
   $\max\{a,b,c\}^2 + \frac{1}{4}(\operatorname{mid}\{a,b,c\}^2 + \min\{a,b,c\}^2)$ for
   face-adjacent octants (`AABB.face_adjacent_octant_distSq_le`),
   $a^2 + b^2 + c^2 - \frac{3}{4}\min\{a,b,c\}^2$ for non-opposite octants
   (`AABB.nonOpposite_octant_distSq_le`), and $d_2^2 = a^2 + b^2 + c^2$.

5. **Algorithm 2 Step 3 pseudocode assignment (`paper.md:203`, `arXiv:2209.01543`).**
   Inside the Step 3 loop, line 203 prints `d_M := d;` next to the comment
   `# update the maximum distance d_i for the region i #`, where `d` is the squared distance from
   a point `X` to the opposite AABB corner rather than between two input points. Overwriting the
   global pairwise lower bound `d_M` with a corner distance can exceed the true diameter:
   `counterexample_alg2_step3_corner_overwrite` shows that on the 4-point cross
   $\{(\pm 1, 0), (0, \pm 1)\}$, the opposite-corner squared distance is $5 > 4 = \operatorname{diam}^2$.
   Following the inline comment on line 203, `Papers.arxiv_2209_01543.Algorithm` tracks the
   per-region extreme point maximizing opposite-corner distance (`regionExtremes`) separately from
   `d_M`, and updates `d_M` in Step 4 using pairwise distances between those extreme points
   (`afterStep4DistSq`), ensuring unconditional exactness (`fastMaxDist_eq_diam`).

6. **Minor typographical slips in Section 2 (`paper.md:79, 85, 106`, `arXiv:2209.01543`).**
   Line 79 prints $\sqrt{d^2 - b}$ in place of $\sqrt{d^2 - b^2}$, and line 85 writes $d$ in place
   of the normalized ratio $d/b$ in the denominator; `Analysis.lean` formalizes the exact
   expressions (`cornerTriangleArea_eq`, `theoreticalSpeedup_eq`). Line 106 describes the
   $\mathbf{E}^3$ AABB as having "$6+6$ extreme points" and splits into "$\Omega_0, \ldots, \Omega_6$",
   whereas a three-dimensional AABB has $2^3 = 8$ corners and octants (as stated in `paper.md:295`,
   $\Omega_1, \ldots, \Omega_8$, and $2^k$ in $\mathbf{E}^k$; formalized in `HigherDim.lean`).
