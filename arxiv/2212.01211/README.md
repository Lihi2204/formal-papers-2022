# Sometimes Two Irrational Guards are Needed (`arXiv:2212.01211`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** *Sometimes Two Irrational Guards are Needed*
- **Author(s):** Lucas Meijer, Tillmann Miltzow
- **Copyright:** Copyright © 2022 Lucas Meijer, Tillmann Miltzow (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2212.01211 (`arXiv:2212.01211`); DOI: https://doi.org/10.46298/dmtcs.11563
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** AI-generated mathematical formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Sometimes Two Irrational Guards are Needed* by Lucas Meijer and Tillmann Miltzow (`arXiv:2212.01211`) in Lean 4 (`v4.36.0`) on top of `Mathlib` and `TauCeti`. All definitions and proofs live inside `namespace Papers.arxiv_2212_01211`, using `EuclideanSpace ℝ (Fin 2)` as the ambient Euclidean plane, `TauCeti.SimplePolygon` (built on `Polygon`) for simple polygons, and `TauCeti.filledHull` for the closed polygonal region bounded by a simple polygon. Following standard computational geometry conventions (handling vertical boundary edges such as `v₃ v₄` at `x = 5/2` and `v₅ v₆` at `x = 4`), `IsMonotonePolygon P` requires a nonzero direction `u` such that every line orthogonal to `u` intersects `polygonRegion P` in a connected (`IsPreconnected`) set; for both `repairedPolygon` and `integerPolygon`, every vertical slice is a single closed interval (`SlabChain.convex_verticalSlice`).

All compiled results are proved unconditionally with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

| Paper Item | Source Location | Lean Declaration | Notes |
|---|---|---|---|
| Theorem 1 | `main.tex:208–211` | `Papers.arxiv_2212_01211.exists_simple_monotone_rational_polygon_unique_two_irrational_guards` | Simple monotone rational 26-gon with unique optimal 2-guard set, both coordinates of both guards irrational |
| `3/2` grid-approximation lower bound | `main.tex:234–237` | `Papers.arxiv_2212_01211.rational_guard_lower_bound_repairedPolygon` | Every rational guard set has size `≥ 3`, while 3 explicit rational guards suffice |
| Integer-coordinates corollary | `main.tex:286–288` | `Papers.arxiv_2212_01211.exists_simple_monotone_integer_polygon_unique_two_irrational_guards` | Scaling by LCM `1619942770462443300` yields an integer-vertex monotone polygon with unique irrational 2-guard set |
| Construction of the 26-gon (Section 3.1) | `main.tex:538–582` | `Papers.arxiv_2212_01211.repairedPolygon`, `repairedPolygon_isSimple`, `isMonotonePolygon_repairedPolygon`, `hasRationalVertices_repairedPolygon` | Simple, x-monotone, rational 26-gon matching all five Section 3.1 supporting lines |
| Sufficiency of `{l*, t*}` (Section 3.2) | `main.tex:586–605` | `Papers.arxiv_2212_01211.isGuardSet_repairedPolygon_guardL_guardT` | Verified via an 8-piece convex decomposition and portal visibility |
| Uniqueness & irrationality (Section 3.2) | `main.tex:606–672` | `Papers.arxiv_2212_01211.unique_two_guardSet_repairedPolygon`, `not_isGuardSet_singleton_repairedPolygon`, `guardL_irrational_zero`, `guardL_irrational_one`, `guardT_irrational_zero`, `guardT_irrational_one` | Guard-segment forcing, Equations (3.1)–(3.3), quadratic factorization `(10 x_l - 37)² = 968`, and irrationality via `irrational_sqrt_two` |
| Rational/irrational line incidence (Section 4) | `main.tex:691–708` | `Papers.arxiv_2212_01211.exists_unique_rationalLine_of_two_points`, `inter_rationalLines_rational`, `irrationalPoint_at_most_one_rationalLine`, `irrationalLine_at_most_one_rationalPoint` | Unique rational line through two rational points, rational intersection, and at-most-one incidence bounds |
| Literal Table 1 analysis | `main.tex:543–553` | `Papers.arxiv_2212_01211.table1Polygon_guarded_by_two_integer_guards`, `table1_v11_not_on_guardLine`, `table1_v13_not_on_rightWallLine`, `table1_w3_not_on_bottomWallLine` | Formal verification of three Table 1 typos and integer 2-guard set `{(0, 8), (6, 1)}` for the literal Table 1 polygon |

## Formalization Notes

- **Reconciling Table 1 (`main.tex:543–553`) with Section 3.1 (`main.tex:568–580`)**:
  In `arXiv:2212.01211`, Table 1 (`main.tex:543–553`) contains three minor typographical mismatches relative to the explicit supporting-line equations in Section 3.1 (`main.tex:568–580`) and the algebraic derivation in Section 3.2 (`main.tex:640–672`):
  - Vertex `v₁₁` (`main.tex:553`) is printed as `(11.4, 6)` instead of `(11.7, 6)`, whereas Section 3.1 (`main.tex:569`) states that the lower-right guard segment lies on `y = x - 5.7` (which meets `y = 6` at `x = 11.7`, connecting to `v₁₂ = (12, 6.3)`). Verified by `Papers.arxiv_2212_01211.table1_v11_not_on_guardLine`.
  - Vertex `v₁₃` (`main.tex:544`) is printed as `(12, 624712/107015)` instead of `(12, 624712/107175)`, whereas Section 3.1 (`main.tex:579`) specifies the right pocket wall `y = (101007 x - 587372) / 107175`, which evaluates at `x = 12` to `624712/107175`. Verified by `Papers.arxiv_2212_01211.table1_v13_not_on_rightWallLine`.
  - Window end `w₃` (`main.tex:552`) is printed with `+1804526` instead of `-1804526` in its second coordinate, placing it off the bottom pocket wall `y = (29343 x - 201500) / 34407` (`main.tex:580`). Verified by `Papers.arxiv_2212_01211.table1_w3_not_on_bottomWallLine`.

  Taking the literal Table 1 vertex coordinates (`Papers.arxiv_2212_01211.table1Polygon`) yields a simple, rational, x-monotone 26-gon (`table1Polygon_isSimple`, `hasRationalVertices_table1Polygon`, `isMonotonePolygon_table1Polygon`) that is guarded by the two **integer** guards `(0, 8)` and `(6, 1)` (`Papers.arxiv_2212_01211.table1Polygon_guarded_by_two_integer_guards`). Reconciling `v₁₁ = (11.7, 6)` and `v₁₃ = (12, 624712/107175)` with Section 3.1 yields `Papers.arxiv_2212_01211.repairedPolygon`, which satisfies every supporting-line equation in Section 3.1, every inequality in Section 3.2 (Equations (3.1)–(3.3)), and the full Theorem 1.

## Module Map

- `Papers/arxiv_2212_01211.lean`: Root public umbrella re-exporting all submodules.
- `Papers/arxiv_2212_01211/Defs.lean`: Planar art gallery definitions, Jordan filled-hull bridge, scaling invariance, and Section 4 rational/irrational line lemmas.
- `Papers/arxiv_2212_01211/SlabGeometry.lean`: x-monotone polygonal slab chains, filled-hull identification, monotonicity theorem, and convex portal visibility lemmas.
- `Papers/arxiv_2212_01211/SimplePolyCheck.lean`: Pure-integer rational-polygon simplicity checker and soundness proof.
- `Papers/arxiv_2212_01211/Polygon.lean`: `repairedPolygon`, optimal guards `guardL`/`guardT`, window ends `windowW1`–`windowW3`, 11-slab decomposition, and region bounds.
- `Papers/arxiv_2212_01211/Guarding.lean`: Sufficiency of `{guardL, guardT}` and the explicit 3-guard rational set `{ratGuard1, ratGuard2, ratGuard3}`.
- `Papers/arxiv_2212_01211/Uniqueness.lean`: Uniqueness of `{guardL, guardT}`, irrationality, Theorem 1, `3/2` lower bound, and integer-coordinates corollary.
- `Papers/arxiv_2212_01211/Table1Notes.lean`: Formal analysis of the literal Table 1 coordinates and integer 2-guard counterexample.
