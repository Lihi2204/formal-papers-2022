# Maximising the number of regions when embedding a N-cycle graph (`arXiv:2208.02324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adam Dunajski**, *"Maximising the number of regions when embedding a
N-cycle graph"* (`arXiv:2208.02324`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses.

## Source & Attribution

- **Title**: *Maximising the number of regions when embedding a N-cycle graph*
- **Author(s)**: Adam Dunajski
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.02324 (`arXiv:2208.02324v1`); arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, intermediate arguments, and main results of `arXiv:2208.02324` are
formalized in `namespace Papers.arxiv_2208_02324` on `SimpleGraph.cycleGraph N`, planar graph
drawings (`SimpleGraph.IsGoodDrawing`, `SimpleGraph.IsSimpleDrawing`, `SimpleGraph.IsPlanarDrawing`,
`SimpleGraph.faceSet`), and topological bounded regions (`TauCeti.filledHull`) in `ℂ`:

- **Definitions & Planarization (`Defs.lean`, `SegmentCrossings.lean`, `Subdivision.lean`,
  `PlanarizationEuler.lean`, `IntersectionBounds.lean`)**:
  - Straight-line drawings `IsStraightLineCycleDrawing N ν` of `SimpleGraph.cycleGraph N` in `ℂ`,
    bounded enclosed regions `enclosedRegionSet` and `enclosedRegionCount`, the supremum
    `maxCycleRegions N`, and the edge predicates `IsSplitter` and `IsOneOffSplitter`.
  - Planar subdivision graph `subdivisionGraph N ν` on corners and crossing points
    `subdivisionVertices N ν`, proving planarity, connectedness, and Euler's bounded-region formula
    `F + V = E + 1` (`F = E - V + 1`, `IsStraightLineCycleDrawing.euler_formula`,
    `IsStraightLineCycleDrawing.enclosedRegionCount_eq_sub`).
  - Unconditional upper bound `F + N ≤ |intersectingEdgePairs N ν| + 1`
    (`IsStraightLineCycleDrawing.enclosedRegionCount_add_le_intersectingEdgePairs`), exact general
    position (`SimpleGraph.IsSimpleDrawing`) counts (`IsStraightLineCycleDrawing.enclosedRegionCount_of_isSimple`),
    and strict region loss whenever a triple or higher-multiplicity interior crossing occurs
    (`IsStraightLineCycleDrawing.enclosedRegionCount_add_lt_intersectingEdgePairs_of_not_isSimple`).
- **Odd `N` Case (`OddConstruction.lean`)**:
  - Regular star-polygon construction `oddStarPlacement N` connecting corner `c` to
    `(c + (N - 1) / 2) mod N` on the unit circle, proving drawing validity, general position
    (`isSimpleDrawing_oddStarPlacement`), that all `N` cycle edges are splitters
    (`isSplitter_oddStarPlacement`), exact counts `V = N * (N - 1) / 2` and `E = N * (N - 2)`, and
    optimality `maxCycleRegions_odd` / `maxCycleRegions_odd_real`.
- **Even `N` Upper Bound & Construction (`ChordGeometry.lean`, `EvenSplitters.lean`,
  `EvenPerm.lean`, `EvenConstruction.lean`)**:
  - Bipartiteness of `cycleGraph N` for even `N`, strict separation of even and odd cycle corners on
    opposite sides of any splitter line, the bound of at most `2` splitters
    (`ncard_splitters_le_two_of_even`), and the upper bound `F ≤ N ^ 2 / 2 - 2 * N + 2`
    (`enclosedRegionCount_le_of_even`, `maxCycleRegions_le_of_even`).
  - Hamiltonian permutation `evenOptPerm` realizing the swapped step-`((N - 2) / 2)` chord family
    and perturbed unit-circle placement `evenOptPlacement` with zero triple crossings, `2`
    splitters, `N - 2` one-off splitters, exact counts `V = ((N - 2)^2 + 2(N - 1)) / 2` and
    `E = (N - 2)(N - 3) + 2(N - 2)`, and optimality `maxCycleRegions_even` /
    `maxCycleRegions_even_real`.
- **Small Cases, Triple-Crossing Sharpness & Main Theorem (`SmallCases.lean`, `MainTheorem.lean`)**:
  - Complete classification of all straight-line drawings for `N = 3` (`F = 1`, `maxCycleRegions_three`)
    and `N = 4` (`F = 1` non-crossing quadrilateral vs. `F = 2` hourglass dichotomy
    `IsStraightLineCycleDrawing.four_dichotomy`, `maxCycleRegions_four`), with explicit
    realizations `quadPlacement` and `hourglassPlacement`.
  - Unified main formula `maxCycleRegions_eq`, `maxCycleRegions_eq_sub`, `maxCycleRegions_eq_real`,
    and `isGreatest_enclosedRegionCount` for all `N ≥ 3`, strict suboptimality of non-simple
    drawings (`IsStraightLineCycleDrawing.enclosedRegionCount_lt_maxCycleRegions_of_not_isSimple`)
    witnessed on the regular `6`-gon (`regularHexagonTriplePlacement`), and concrete evaluations
    `maxCycleRegions_five` (`f(5) = 6`), `maxCycleRegions_six` (`f(6) = 8`), and
    `maxCycleRegions_ten` (`f(10) = 32`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2208_02324.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2208_02324/Defs.lean` | Straight-line cycle drawings, enclosed regions, `maxCycleRegions`, splitters, and one-off splitters |
| `Papers/arxiv_2208_02324/SegmentCrossings.lean` | Pairwise segment intersections, unit-circle criterion, and splitter intersection cardinalities |
| `Papers/arxiv_2208_02324/Subdivision.lean` | Planarization vertex set `subdivisionVertices`, `subdivisionGraph`, and subedge decomposition |
| `Papers/arxiv_2208_02324/PlanarizationEuler.lean` | Planarity, connectedness, and Euler's formula `F = E - V + 1` for straight-line cycle drawings |
| `Papers/arxiv_2208_02324/IntersectionBounds.lean` | Intersecting edge pairs, unconditional region bounds, triple-crossing loss, and simple-drawing counts |
| `Papers/arxiv_2208_02324/ChordGeometry.lean` | Half-plane separation (`lineEval`), unit-circle chord crossings, and general-position parameters |
| `Papers/arxiv_2208_02324/OddConstruction.lean` | Regular star-polygon construction `oddStarPlacement` and odd-`N` optimality |
| `Papers/arxiv_2208_02324/EvenSplitters.lean` | Bipartite splitter color separation, at-most-two-splitters theorem, and even-`N` upper bound |
| `Papers/arxiv_2208_02324/EvenPerm.lean` | Hamiltonian permutation `evenOptPerm` for the swapped even-cycle chord family |
| `Papers/arxiv_2208_02324/EvenConstruction.lean` | General-position construction `evenOptPlacement` and even-`N` optimality |
| `Papers/arxiv_2208_02324/SmallCases.lean` | Complete `N = 3` and `N = 4` classifications and concrete `quadPlacement` / `hourglassPlacement` |
| `Papers/arxiv_2208_02324/MainTheorem.lean` | Unified main formula (`f(N)`), `IsGreatest`, triple-crossing sharpness witness, and `N = 5, 6, 10` |
