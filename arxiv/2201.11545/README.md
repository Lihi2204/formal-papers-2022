# Tiling of Rectangles with Squares via Diophantine Approximation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamás Keleti, Stephen Lacina, Changshuo Liu, Mengzhen Liu, and José Ramón Tuirán Rangel, *Tiling of rectangles with squares and related problems via Diophantine approximation* (`main.tex` full title; short title *Tiling of rectangles with squares via Diophantine approximation*, `arXiv:2201.11545`).

## Source & Attribution

- **Title**: *Tiling of rectangles with squares and related problems via Diophantine approximation* (short title: *Tiling of rectangles with squares via Diophantine approximation*)
- **Author(s)**: Tamás Keleti, Stephen Lacina, Changshuo Liu, Mengzhen Liu, José Ramón Tuirán Rangel
- **Copyright**: Copyright © 2022 Tamás Keleti, Stephen Lacina, Changshuo Liu, Mengzhen Liu, José Ramón Tuirán Rangel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11545 (`arXiv:2201.11545v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Coverage**: Formalizes every compiled definition, notation, observation, lemma, theorem, corollary, remark, and geometric sharpness construction in `main.tex` (excluding uncompiled `\comment{...}` draft blocks in `main.tex`). Three compiled-source statement discrepancies are documented below in `## Formalization Notes` with repaired theorems and explicit counterexamples in `Errata.lean`.
- **Canonical carriers**: Axis-parallel rectangles and `d`-dimensional hypercuboids use `BoxIntegral.Box` and `BoxIntegral.Prepartition` (`Mathlib.Analysis.BoxIntegral.Partition.Basic`), distance to the nearest integer uses `Real.distToInt` (`PaperLib.Analysis.Convex.TakagiFunction`), and equilateral triangles use `EuclideanSpace ℝ (Fin 2)` and `Affine.Triangle` / `Equilateral` (`Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Normed.Affine.Simplex`) via the `60°` oblique linear isomorphism `obliqueEquiv`.

## Formalization Notes

Three compiled statements in `main.tex` (`arXiv:2201.11545`) admit counterexamples as literally typeset and are formalized with both standard-Lean-axioms counterexamples (`Errata.lean`) and sharp repaired statements preserving all downstream results:

1. **Exponent index in `Theorem varieddirichlet` (`main.tex:1179`, `arXiv:2201.11545`)**:
   - The upper bound on $q$ is typeset as $1 \le q \le m_0^{|S_1|} \dots m_r^{|S_r|}$, repeating $|S_1|$ in the exponent of $m_0$ instead of $m_0^{|S_0|}$.
   - Counterexample (`Papers.arxiv_2201_11545.errata_varied_dirichlet_literal_false`): taking $r = 1$ (`Fin 2`), $S_0 = \{1/2\}$, $S_1 = \emptyset$, $m_0 = 3$, and $m_1 = 2$ yields $m_0^{|S_1|} m_1^{|S_1|} = 1$, forcing $q = 1$, whereas $\lVert 1 \cdot \tfrac{1}{2} \rVert = \tfrac{1}{2} \not< \tfrac{1}{3}$.
   - Repaired theorem (`Papers.arxiv_2201_11545.dirichlet_simultaneous_varied`, `GridAndDirichlet.lean`): proves the intended pigeonhole bound $1 \le q \le \prod_i m_i^{|S_i|}$.

2. **Missing `x`-coordinate exclusion in `Theorem rectangletheorem` (`main.tex:1105-1118`, `arXiv:2201.11545`)**:
   - The second bullet requires that no vertex of any rectangular tile has $y$-coordinate with fractional part $\frac{1}{2}$, omitting the symmetric condition on $x$-coordinates (needed so the number of $\frac{1}{2}$-shifted vertical grid lines through each tile $[a_i, b_i] \times [c_i, d_i]$ equals $\lfloor b_i + \tfrac{1}{2} \rfloor - \lfloor a_i + \tfrac{1}{2} \rfloor$, matching the paper's stated proof via `Lemma l:insteadofnetworks` with $r(x) = \lfloor x + \tfrac{1}{2} \rfloor$). Without this exclusion, both the strict-interior and closed-interval interpretations fail.
   - Strict-interior counterexample (`Papers.arxiv_2201_11545.errata_rectangle_theorem_open_false_without_x_nohalf`): partitioning $R = [3/8, 21/8] \times [0, 3]$ into $[3/8, 21/8] \times [0, 3/4]$ ($p_1 = 1, q_1 = 3$, open counts $v_1 = 3, h_1 = 1$), $[3/8, 3/2] \times [3/4, 3]$ ($p_2 = 2, q_2 = 1$, open counts $v_2 = 1, h_2 = 2$), and $[3/2, 21/8] \times [3/4, 3]$ ($p_3 = 2, q_3 = 1$, open counts $v_3 = 1, h_3 = 2$) satisfies all literal hypotheses yet every tile's width differs from its vertical grid-line count ($9/4 \ne 3$ and $9/8 \ne 1$).
   - Closed-interval counterexample (`Papers.arxiv_2201_11545.errata_rectangle_theorem_closed_false_without_x_nohalf`): partitioning $R = [-1/4, 2] \times [0, 3]$ into $[-1/4, 1/2] \times [0, 3/4]$ ($p_1 = 1, q_1 = 1$, closed counts $v_1 = 1, h_1 = 1$), $[1/2, 2] \times [0, 3/4]$ ($p_2 = 1, q_2 = 2$, closed counts $v_2 = 2, h_2 = 1$), and $[-1/4, 2] \times [3/4, 3]$ ($p_3 = 1, q_3 = 1$, closed counts $v_3 = 2, h_3 = 2$) satisfies all literal hypotheses yet every tile's width differs from its closed vertical grid-line count ($3/4 \ne 1$, $3/2 \ne 2$, $9/4 \ne 2$).
   - Repaired theorems (`Papers.arxiv_2201_11545.rectangle_tiling_width_eq_halfGrid_open` and `Papers.arxiv_2201_11545.rectangle_tiling_width_eq_halfGrid_closed`, `AlmostIntegerTilings.lean`): add `Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2` for both `i = 0` and `i = 1`. In `Lemma rectanglelemma` (`rectangle_tiling_integer_multiples_of_distToInt`), all vertex coordinates are within `< 1 / 4` of an integer, so this holds automatically and all downstream rescaling results stand unchanged.

3. **Missing boundary-integrality hypothesis in `Corollary triangcorollary` (`main.tex:1478-1488`, `arXiv:2201.11545`)**:
   - Unlike `Theorem intro_keycorollary` (`main.tex:203-215`) and `Lemma rectanglelemma` (`main.tex:1126-1144`), the literal statement omits the assumption that the ambient equilateral triangle has integer second $\Psi$-coordinates (or, symmetrically, integer first $\Psi$-coordinates), although it is derived from `Theorem triangtheorem` (`main.tex:1459-1469`) and the proof of `Theorem t:strongt` (`main.tex:1504`) checks bottom coordinate $0$ and top coordinate $q \in \mathbb{Z}$ before applying `Corollary triangcorollary`.
   - Counterexamples (`Papers.arxiv_2201_11545.errata_triangle_corollary_four_tile_counterexample`, `Papers.arxiv_2201_11545.errata_triangle_corollary_one_tile_counterexample`, `Papers.arxiv_2201_11545.errata_triangle_corollary_false_without_int_y`): $T(0, 0, 1/5)$ tiled by $T(0, 0, 1/10)$, $T(1/10, 0, 1/10)$, $T(0, 1/10, 1/10)$, and $T(1/10, 1/10, -1/10)$ (and the one-tile tiling of $T(0, 0, 1/8)$ by itself) have all vertex $\Psi$-coordinates within $< 1/4$ of integers, yet every tile has non-integer side length.
   - Repaired theorem (`Papers.arxiv_2201_11545.oblique_triangle_tiling_integer_sides_of_distToInt_lt_quarter`, `TriangleGridCounting.lean`): includes `(∃ m n : ℤ, T₀.x = m ∧ T₀.x + T₀.side = n) ∨ (∃ m n : ℤ, T₀.y = m ∧ T₀.y + T₀.side = n)`, which suffices for `Theorem t:strongt` (`equilateral_triangle_tiling_rescale`) and the trapezoid/parallelogram corollaries.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2201_11545.lean` | Root umbrella re-exporting all modules |
| [`Defs.lean`](Papers/arxiv_2201_11545/Defs.lean) | `1/2`-shifted grid counts, box/hypercuboid/rectangle predicates, `obliqueEquiv`, `ObliqueTriangle`, `IsEquilateralTiling`, `HorizTrapOrTri`, `IsHorizTrapOrTriTiling` |
| [`GridAndDirichlet.lean`](Papers/arxiv_2201_11545/GridAndDirichlet.lean) | `1/2`-shifted integer counting lemmas, `dirichlet_simultaneous` (`approximation`), repaired `dirichlet_simultaneous_varied` (`varieddirichlet`) |
| [`BoxTilingAPI.lean`](Papers/arxiv_2201_11545/BoxTilingAPI.lean) | Affine box/prepartition operations and `prepartition_isPartition_iff_closed_tiling` |
| [`DehnTheorem.lean`](Papers/arxiv_2201_11545/DehnTheorem.lean) | Max Dehn's theorem via Diophantine approximation (`obs`, `keylemma`, `maxdehntheorem`) |
| [`AlmostIntegerTilings.lean`](Papers/arxiv_2201_11545/AlmostIntegerTilings.lean) | Harmonic potential uniqueness (`l:insteadofnetworks`), almost-integer square criterion (`maintheorem`, `intro_keycorollary`), repaired rectangle grid-counting theorems (`rectangletheorem`) and `rectanglelemma` |
| [`DehnAndAlmostInt.lean`](Papers/arxiv_2201_11545/DehnAndAlmostInt.lean) | Umbrella re-exporting `DehnTheorem` and `AlmostIntegerTilings` |
| [`ObliqueTriangleAPI.lean`](Papers/arxiv_2201_11545/ObliqueTriangleAPI.lean) | Metric, `Affine.Triangle`/`Equilateral`, and convex-hull API for `ObliqueTriangle` |
| [`HorizTrapCarrier.lean`](Papers/arxiv_2201_11545/HorizTrapCarrier.lean) | `HorizTrapOrTri` closed horizontal trapezoid/triangle carrier, `ObliqueTriangle.toHorizTrapOrTri`, and `60°` boundary API |
| [`HypercuboidCoordBound.lean`](Papers/arxiv_2201_11545/HypercuboidCoordBound.lean) | Interior hyperplane covering (`l:JoseStrongEstimate` (i) via `fig:cross-section`), coordinate-pair bounds `2 * (n - 1) / d + 4` (`l:JoseStrongEstimate` (ii)) and `n + 3` (`l:coordvaluesforrectangles`), and Lebesgue-volume side-length ratio bound |
| [`TrapezoidCoordBound.lean`](Papers/arxiv_2201_11545/TrapezoidCoordBound.lean) | Proof of `l:coordvaluesfortriangles` covering interior boundaries by at most `n - 1` bounding lines |
| [`TriangleBoundaryAndWedge.lean`](Papers/arxiv_2201_11545/TriangleBoundaryAndWedge.lean) | Boundary slope constraints and levelwise vertex-vs-side alternation cardinality identity for equilateral tilings |
| [`TrianglePotential.lean`](Papers/arxiv_2201_11545/TrianglePotential.lean) | Proof of `e:trcondition` (discrete potential uniqueness for equilateral triangle/trapezoid tilings) |
| [`ScalingBounds.lean`](Papers/arxiv_2201_11545/ScalingBounds.lean) | Main rescaling bounds for hypercubes (`h:intro_hypercubesbound` / `h:hypercubesbound`, `4^n` remark), squares (`intro_tilebysquare` / `defeatbyconway`), similar hypercuboids, and similar rectangles (`intro_scaleqrect` / `scaleqrect`) |
| [`TriangleGridCounting.lean`](Papers/arxiv_2201_11545/TriangleGridCounting.lean) | `1/2`-shifted `60°`-diagonal and horizontal grid lines, `triangtheorem`, `obstriangle`, and repaired `triangcorollary` |
| [`TriangleTilings.lean`](Papers/arxiv_2201_11545/TriangleTilings.lean) | `120°` rotation pigeonhole and equilateral triangle rescaling theorem (`t:intro_strongt` / `t:strongt`) |
| [`TriangleTilingCorollaries.lean`](Papers/arxiv_2201_11545/TriangleTilingCorollaries.lean) | `60°`-rotation and translation extensions to isosceles trapezoids (`4^(2n/3)`) and parallelograms (`4^((2n+2)/3)`) |
| [`Sharpness.lean`](Papers/arxiv_2201_11545/Sharpness.lean) | Sharpness constructions: 17-square `[-1, 1]^2` tiling (`fig:counterexample3`), Fibonacci square tilings, dyadic square (`fig:counterexample4`), equilateral triangle (`fig:counterexample5`), hypercube, and prime tilings |
| [`Errata.lean`](Papers/arxiv_2201_11545/Errata.lean) | Formalized counterexamples to the three literal compiled-source statement discrepancies |

## Result Index

All public declarations live in `namespace Papers.arxiv_2201_11545`:

- **Section 1–2 (Max Dehn's Theorem & Preliminaries)**: `halfShiftedVerticalLine`, `halfShiftedHorizontalLine` (`verthordef`), `dehn_aspect_ratio_of_halfGrid` (`obs`), `square_halfGrid_count_eq_of_distToInt_lt_quarter` (`keylemma`), `dehn_square_tiling_aspect_rational` (`maxdehntheorem`), `dirichlet_simultaneous` (`approximation`).
- **Section 3 (Almost-Integer Square Tilings)**: `rectangle_tiling_potential_eq_on_y` (`l:insteadofnetworks`), `square_tiling_side_eq_halfGrid_of_int_y` (`maintheorem`), `square_tiling_integer_sides_of_distToInt_lt_quarter` (`intro_keycorollary`).
- **Section 4 (Coordinate Bounds & Squares)**: `rectangle_tiling_coord_sum_le` (`l:coordvaluesforrectangles`), `square_tiling_rescale_integer_sides` (`intro_tilebysquare` / `defeatbyconway`), `hypercuboid_tiling_interior_hyperplanes` & `hypercuboid_tiling_coord_pair_bound` (`l:JoseStrongEstimate`), `horizTrapOrTri_tiling_interior_lines` (`l:coordvaluesfortriangles`).
- **Section 5 (Tilings by Rectangles)**: `rectangle_tiling_width_eq_halfGrid_open` & `rectangle_tiling_width_eq_halfGrid_closed` (repaired `rectangletheorem`), `rectangle_tiling_integer_multiples_of_distToInt` (`rectanglelemma`), `dirichlet_simultaneous_varied` (repaired `varieddirichlet`), `rectangle_tiling_similar_rescale_integer_sides` (`intro_scaleqrect` / `scaleqrect`).
- **Section 6 (Tilings of Hypercuboids)**: `hypercuboid_longest_le_card_mul_shortest`, `hypercuboid_hypercube_tiling_rescale` (`h:intro_hypercubesbound` / `h:hypercubesbound`, for `d ≥ 2`), `hypercuboid_hypercube_tiling_rescale_four_pow` (Remark `4^n`), `hypercuboid_similar_tiling_rescale` (similar-hypercuboid rescaling theorem).
- **Section 7 (Equilateral Triangle Tilings)**: `oblique_tiling_potential_eq_on_b` & `oblique_triangle_tiling_potential_eq_on_b` (`e:trcondition`), `oblique_triangle_tiling_side_eq_halfGrid` (`triangtheorem`), `oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter` (`obstriangle`), `oblique_triangle_tiling_integer_sides_of_distToInt_lt_quarter` (repaired `triangcorollary`), `equilateral_triangle_tiling_rescale` (`t:intro_strongt` / `t:strongt`), `isosceles_trapezoid_triangle_tiling_rescale`, `parallelogram_triangle_tiling_rescale`.
- **Sharpness Examples (Section 1)**: `sharpness_quarter_quarter_bound_17` (`fig:counterexample3`), `sharpness_fibonacci_square_tiling`, `sharpness_dyadic_square_tiling` (`fig:counterexample4`), `sharpness_dyadic_triangle_tiling` (`fig:counterexample5`), `sharpness_dyadic_hypercube_tiling`, `sharpness_hypercube_prime_tiling`.
- **Statement-Repair Counterexamples**: `errata_varied_dirichlet_literal_false`, `errata_rectangle_theorem_open_false_without_x_nohalf`, `errata_rectangle_theorem_closed_false_without_x_nohalf`, `errata_triangle_corollary_four_tile_counterexample`, `errata_triangle_corollary_one_tile_counterexample`, `errata_triangle_corollary_false_without_int_y`.
