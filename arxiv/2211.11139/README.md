# Bisection of Trapezoids in Elamite Mathematics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and tablet calculations in Nasser Heydari and
Kazuo Muroi, *"Bisection of Trapezoids in Elamite Mathematics"* (`arXiv:2211.11139v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section documents two verified mathematical discrepancies found in the compiled LaTeX source
`BisectionofTrapezoids.tex` (`arXiv:2211.11139v1`). Both items are minor numerical or scope
discrepancies in the source text; each is formally disproved and amended in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Count of Integer Party-Wall Solutions for `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`

- **Source location**: `BisectionofTrapezoids.tex:495` (`arXiv:2211.11139v1`, Section 4.1).
- **Claimed statement**: *"Even if $r=2,3,\ldots,211$ and $n=3,4,\ldots,1000$ which produce 209580
  cases, there are only 32 such answers!"*
- **Note**: While the search grid indeed contains $210 \times 998 = 209580$ pairs $(r, n)$,
  there are **37** exact integer triples $(r, n, k_0)$ with $2 \le r \le 211$, $3 \le n \le 1000$,
  and $1 < k_0 < n$ satisfying the party-wall quadratic equation (the 14 solutions in Table 1 for
  $2 \le r \le 20$, plus 23 additional solutions for $21 \le r \le 211$:
  `(21, 194, 60)`, `(28, 183, 56)`, `(37, 261, 79)`, `(39, 551, 166)`, `(43, 609, 183)`,
  `(45, 319, 96)`, `(46, 15, 5)`, `(57, 52, 16)`, `(70, 69, 21)`, `(76, 123, 37)`,
  `(78, 595, 177)`, `(81, 1000, 297)`, `(93, 782, 232)`, `(98, 485, 144)`, `(99, 49, 15)`,
  `(105, 509, 151)`, `(127, 791, 234)`, `(133, 22, 7)`, `(148, 273, 81)`, `(157, 39, 12)`,
  `(172, 555, 164)`, `(173, 314, 93)`, `(211, 175, 52)`).
- **Lean 4 disproof & adjusted formulation** (`Papers/arxiv_2211_11139/StripClassification.lean`):
  - Disproof: `Papers.arxiv_2211_11139.table211_card_ne_32` (`table211SolutionFinset.card ≠ 32`).
  - Exact count & complete classification: `Papers.arxiv_2211_11139.table211_case_count`
    (`209580`), `Papers.arxiv_2211_11139.table211_complete_classification`, and
    `Papers.arxiv_2211_11139.table211_card_eq_37` (`= 37`).
  - Concrete trapezoid witness beyond Table 1:
    `Papers.arxiv_2211_11139.samplePartyWallTrapezoid46_bisection` (`(46, 15, 5)`).

### 2. Regular Strip Counts `n` in Table 1 (`2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`)

- **Source location**: `BisectionofTrapezoids.tex:779` (`arXiv:2211.11139v1`, Section 6).
- **Claimed statement**: *"By looking at the data in Table 1, those values for $r$ that provide
  answers are $2,3,4,5,6,8,9$ and the corresponding values for $n$ are $37,17,305,65,10,25,35,20$
  among which only $20, 25$ and $20$ are regular numbers. Although, the acceptable pairs of $(r,n)$
  are $(5,10), (6,25)$ and $(9,20)$, the first acceptable pair $(5,10)$ has the minimum value for
  $n$."*
- **Note**: Beyond the typographical slip *"20, 25 and 20"* for *"10, 25 and 20"*, Table 1
  (`BisectionofTrapezoids.tex:486`) also contains the triple `(r, n, k₀) = (17, 8, 3)`, whose strip
  count $n = 8 = 2^3$ is a regular (`5`-smooth) number strictly smaller than $10$. Hence $(5, 10)$
  does not minimize regular $n$ over all of Table 1 (`2 ≤ r ≤ 20`), though it does uniquely minimize
  $n$ once one restricts either to single-digit ratios $r \le 9$ (matching the paper's enumerated
  values $r \in \{2, 3, 4, 5, 6, 8, 9\}$) or to pairs where both $r$ and $n$ are regular numbers.
- **Lean 4 disproof & adjusted formulations** (`Papers/arxiv_2211_11139/SusaTablet26.lean`):
  - Counterexample across unrestricted Table 1:
    `Papers.arxiv_2211_11139.table1_not_min_n_10_unrestricted` (witnessed by `(17, 8, 3)` with
    `8 ∈ Nat.smoothNumbers 6` and `8 < 10`), together with
    `Papers.arxiv_2211_11139.table1AllRegularSolutions_eq`.
  - Adjusted formulations: `Papers.arxiv_2211_11139.smt26_unique_min_regular_solution` (for `r ≤ 9`) and
    `Papers.arxiv_2211_11139.smt26_unique_min_both_regular_solution` (for both `r` and `n`
    regular).

## Source & Attribution

- **Title**: Bisection of Trapezoids in Elamite Mathematics
- **Author(s)**: Nasser Heydari, Kazuo Muroi
- **Copyright**: Copyright © 2022 Nasser Heydari, Kazuo Muroi (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2211.11139> (`arXiv:2211.11139v1`; arXiv `math.HO`, 2022)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This material is provided "as-is" without warranties of any kind,
  express or implied, as set forth in Section 5 of CC BY 4.0.
- **Adaptation Notice**: This formalization is an AI-generated Lean 4 adaptation of the source
  preprint; all definitions, theorem statements, proofs, and accompanying documentation
  (`README.md`) were translated and formalized into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by Nasser Heydari or Kazuo
  Muroi is implied.

## Overview & Scope

All mathematical definitions, algebraic derivations, geometric area formulas, tablet calculations,
and finite classifications across Sections 2–6 of `arXiv:2211.11139v1` are formalized and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor
source discrepancies formally disproved and amended (see `## Formalization Notes`):

- **Planar Area Bisection (Section 2, `PlaneBisection.lean`)**: Arbitrary-direction area bisection
  for bounded measurable sets in `EuclideanSpace ℝ (Fin 2)` using 2-dimensional Lebesgue measure
  and the intermediate value theorem (`exists_parallel_area_bisector`,
  `exists_direction_area_bisector`, and the hypothesis-free two-half bisection theorems
  `exists_parallel_area_bisector_halves` and `exists_direction_area_bisector_halves`).
- **Classical Polygon Bisectors (Section 2, `PolygonBisectors.lean`)**: `EuclideanTriangle` and
  `EuclideanParallelogram` bridged to Mathlib's `Affine.Triangle`, `Polygon`, `convexHull`, and
  2-dimensional Lebesgue measure (`EuclideanTriangle.volume_region_eq_area`,
  `EuclideanParallelogram.volume_region_eq_area`), Apollonius's triangle median formula
  (`triangle_median_length`, `triangle_median_bisects_area`), parallel triangle bisector
  characterization (`triangle_parallel_bisector_length`, `triangle_parallel_bisector_iff`,
  `exists_triangle_parallel_bisector`), area bisection of a parallelogram by every line through its
  centroid (`parallelogram_line_through_centroid_bisects`), and parallelogram diagonal formulas
  (`parallelogram_diagonal_length`, `parallelogram_short_diagonal_length`).
- **Babylonian Transversal & Midpoint Trapezoid Bisectors (Section 3, `BabylonianTrapezoid.lean`)**:
  Planar `EuclideanTrapezoid` and `RightTrapezoid` models in `EuclideanSpace ℝ (Fin 2)`, area
  calculation and half-region measure equalities via Lebesgue integration
  (`EuclideanTrapezoid.volume_region_eq_area`, `volume_leftHalf_eq_area`,
  `volume_rightHalf_eq_area`), equivalence between equal-area transversal bisection and
  `d = √((a² + b²) / 2)` (`babylonian_transversal_bisector`), unified existence and uniqueness of
  the bisecting transversal (`existsUnique_transversal_bisector`), general-trapezoid and
  right-trapezoid midpoint bisection (`EuclideanTrapezoid.midpointBisector_equal_areas`,
  `RightTrapezoid.midpointBisectorLength_eq`), and shape preservation of right trapezoids under
  transversal cuts versus non-orthogonality under midpoint cuts
  (`RightTrapezoid.leftSubRightTrapezoid_toEuclideanTrapezoid`,
  `RightTrapezoid.bottomMidpointSubTrapezoid_not_orthogonal_of_ne`).
- **Uniform Transversal Strip Theory (Section 4, `TransversalStrips.lean`)**: Subdivision of a
  trapezoid of height `h` into `n` equal-width strips `Λ_1, ..., Λ_n` of width `h / n`,
  similar-triangle length formulas (`stripTransversal_eq`), Lebesgue strip areas
  (`transversalStrip_volume_eq_stripArea`), partial strip area sums `S_k` and `S'_k`
  (`leftStripSumArea_eq`, `rightStripSumArea_eq`), the party-wall quadratic polynomial
  `partyWallQuadPoly`, its positive discriminant `partyWallDiscriminant`, and ratio root formulas
  for `a = r * b` (`partyWallRoot_formula`, `partyWallRoot_sub_of_lt_n`).
- **Finite Diophantine Classifications (Section 4, `StripClassification.lean`)**: Complete
  classification of all 14 integer solutions `(r, n, k₀)` in Table 1 (`2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`,
  `1 < k₀ < n`; `table1_complete_classification`, `table1_case_count`) and complete classification
  of all **37** integer solutions in the extended range `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`, `1 < k₀ < n`
  (`table211_case_count`, `table211_complete_classification`, `table211_card_eq_37`, and
  `table211_card_ne_32` correcting the paper's count of 32 at `BisectionofTrapezoids.tex:495`).
- **Susa Mathematical Text No. 26 & Regular-Number Optimality (Sections 5 & 6,
  `SusaTablet26.lean`)**: Exact rational sexagesimal place-value helpers (`sexagFrac`, `sexagInt`),
  metrological conversion (`smt26_wall_thickness_units`), general party-wall partition geometry
  `PartyWallPartition` (`wallEdgeDiff_eq`, `wallMidline_eq_avg`, `wallArea_eq`,
  `wallEdges_from_midline`, `totalArea_partition`), obverse Problems 1–3 and reverse Problem 4
  calculations (`trapezoid_leftSub_sq_diff`, `smt26_obverse_problem1`,
  `smt26_obverse_problem1_sexag`, `smt26_obverse_problem2`, `smt26_obverse_problem3`,
  `smt26_obverse_problem3_sexag`, `smt26_edge_diff`, `smt26_babylonian_transversal`,
  `smt26_babylonian_transversal_sexag_steps`, `smt26_babylonian_transversal_bounds`,
  `smt26_babylonian_transversal_irrational`, `smt26_midline_and_edges`, `smt26_areas`), exact
  coincidence with the `(n, k₀) = (10, 4)` strip partition (`smt26_matches_stripPartition`),
  characterization of `5`-smooth (`Nat.smoothNumbers 6`) Babylonian regular numbers
  (`mem_smoothNumbers_six_iff`), Table 1 unrestricted regular-`n` counterexample `(17, 8, 3)`
  (`table1_not_min_n_10_unrestricted`), and minimal `n = 10` optimality of `(5, 10, 4)` under
  `r ≤ 9` or when both `r` and `n` are regular (`smt26_unique_min_regular_solution`,
  `smt26_unique_min_both_regular_solution`).

## Module Structure

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Planar Area Bisection) | [`Papers/arxiv_2211_11139/PlaneBisection.lean`](Papers/arxiv_2211_11139/PlaneBisection.lean) | `PlaneFigure`, `exists_parallel_area_bisector`, `exists_direction_area_bisector`, `exists_parallel_area_bisector_halves`, `exists_direction_area_bisector_halves` |
| Section 2 (Triangles & Parallelograms) | [`Papers/arxiv_2211_11139/PolygonBisectors.lean`](Papers/arxiv_2211_11139/PolygonBisectors.lean) | `EuclideanTriangle`, `EuclideanTriangle.volume_region_eq_area`, `triangle_median_length`, `triangle_parallel_bisector_iff`, `EuclideanParallelogram`, `EuclideanParallelogram.volume_region_eq_area`, `parallelogram_line_through_centroid_bisects`, `parallelogram_diagonal_length` |
| Section 3 (Babylonian Trapezoids) | [`Papers/arxiv_2211_11139/BabylonianTrapezoid.lean`](Papers/arxiv_2211_11139/BabylonianTrapezoid.lean) | `EuclideanTrapezoid`, `EuclideanTrapezoid.volume_region_eq_area`, `babylonian_transversal_bisector`, `existsUnique_transversal_bisector`, `RightTrapezoid`, `midpointBisector_equal_areas`, `midpointBisectorLength_eq`, `bottomMidpointSubTrapezoid_not_orthogonal_of_ne` |
| Section 4 (Transversal Strip Theory) | [`Papers/arxiv_2211_11139/TransversalStrips.lean`](Papers/arxiv_2211_11139/TransversalStrips.lean) | `stripTransversal_eq`, `transversalStrip_volume_eq_stripArea`, `leftStripSumArea_eq`, `rightStripSumArea_eq`, `partyWallQuadPoly`, `partyWallBisection_iff_quadratic`, `partyWallDiscriminant_eq`, `partyWallRoot_formula` |
| Section 4 (Finite Classifications) | [`Papers/arxiv_2211_11139/StripClassification.lean`](Papers/arxiv_2211_11139/StripClassification.lean) | `table1Solutions`, `table1_complete_classification`, `table211Solutions`, `table211_case_count`, `table211_complete_classification`, `table211_card_eq_37`, `table211_card_ne_32` |
| Sections 5 & 6 (SMT No. 26 & Optimality) | [`Papers/arxiv_2211_11139/SusaTablet26.lean`](Papers/arxiv_2211_11139/SusaTablet26.lean) | `sexagFrac`, `sexagInt`, `PartyWallPartition`, `smt26_obverse_problem1`, `smt26_obverse_problem2`, `smt26_obverse_problem3`, `smt26_babylonian_transversal_bounds`, `smt26_babylonian_transversal_irrational`, `smt26_areas`, `smt26_matches_stripPartition`, `mem_smoothNumbers_six_iff`, `table1_not_min_n_10_unrestricted`, `smt26_unique_min_regular_solution` |
