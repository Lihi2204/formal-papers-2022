# Large $k$-gons in a 1.5D Terrain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`). All 14 compiled items in `main.tex` (Problems 1–2, Lemmas 1–8, and Theorems 1–4) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2206_02396` and exported via `Papers/arxiv_2206_02396.lean`.

## Source & Attribution

- **Title**: *Large $k$-gons in a 1.5D Terrain*
- **Author(s)**: Vahideh Keikha
- **Copyright**: Copyright © 2022 Vahideh Keikha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02396 (`arXiv:2206.02396v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Model

- **1.5D Terrain Carrier (`Defs.lean`)**: `Terrain` models a connected simple 1.5D terrain polygon in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) bounded below by a horizontal base segment `[xs 0, xs m] × {0}` and above by a continuous `x`-monotone piecewise-linear chain `(xs i, ys i)` with `1 ≤ m`, `StrictMono xs`, `0 ≤ ys i`, strictly positive interior knot heights, and at least one strictly positive knot. Visibility `Terrain.Visible p q`, inscribed triangles `TriangleInTerrain`, convex `≤ k`-gons `IsConvexPolygonInTerrain`, `maxTrianglePerimeter`, `terrainDiameter`, `maxKGonPerimeter`, and `maxKGonArea` are defined directly on `ℝ²` using Mathlib's `convexHull`, `segment`, `dist`, and `sSup`.
- **Real-RAM Complexity Model (`RealRAM.lean`)**: All algorithmic theorems (Theorems 1–4 and the Pairwise Cell Visibility Lemma) are proved on a deterministic Real-RAM operational semantics (`Exec prog σ σ' steps`, peak array allocation `liveSpace`). Theorems 2, 3, 4, and the Pairwise Cell Visibility Lemma run on the pure algebraic Real-RAM (`Stmt false`, supporting arithmetic, `sqrt`, `ceil`, comparisons, loops, and indexed arrays). Theorem 1 runs on `Stmt true`, which adds the constant-arity `O(1)`-time algebraic segment-optimizer primitive `segOpt` corresponding to solving the paper's constant-degree algebraic equation along a single terrain edge (`main.tex:305-322`), while the entire Case (ii) CDQ divide-and-conquer solver (`case2Prog`) uses pure `Stmt false`.
- **Upstream Reuse**: Built directly on Mathlib (`EuclideanSpace`, `convexHull`, `segment`, `InnerProductGeometry.angle`, `IsCompact`, `Real.sqrt`, `Nat.clog`, `Finset`, `List`). No new `PaperLib` or `CslibFrontier` modules were added.

## Compiled Source-to-Lean Mapping

Every compiled problem, lemma, and theorem in `main.tex` (stopping at `\end{document}`, excluding `\iffalse...\fi` blocks) is mapped below:

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2206_02396.*`) | Module |
| :--- | :--- | :--- | :--- |
| Problem 1 (`prob:triangle`) | `main.tex:100` | `IsLargestPerimeterTriangle`, `maxTrianglePerimeter` | `Defs.lean` |
| Problem 2 (`prob:kgon`) | `main.tex:103` | `IsConvexPolygonInTerrain`, `maxKGonPerimeter`, `maxKGonArea` | `Defs.lean` |
| Lemma 1 (`lem:base`) | `main.tex:184` | `exists_largestPerimeterTriangle_touching_base`, `exists_largestPerimeterTriangle_base_on_base` | `TriangleGeometry.lean` |
| Lemma 2 (`lem:angpstar`) | `main.tex:198` | `base_angles_le_pi_div_two` | `TriangleGeometry.lean` |
| Lemma 3 (`lem:alg`) | `main.tex:215` | `largestPerimeterTriangle_on_base_characterization` | `TriangleStructure.lean` |
| **Theorem 1** (`thm:exacttri`) | `main.tex:342` | `theorem_exact_largest_perimeter_triangle` | `ExactTriangle.lean` |
| Lemma 4 (`lem:longstick`) | `main.tex:391` | `diameter_supported_by_two_vertices` | `DiameterGeometry.lean` |
| **Theorem 2** (`thm:diameteroft`) | `main.tex:438` | `exists_diameter_touching_base`, `theorem_diameter_linear_time` | `DiameterGeometry.lean`, `Diameter.lean` |
| Lemma 5 (`lem:bigcell`) | `main.tex:488` | `largestPerimeterTriangle_subset_bigCell`, `Terrain.bigCellsK` | `TerrainLemmas.lean` |
| Lemma 6 (unnamed visibility) | `main.tex:544` | `lemma_pairwise_visible_intervals` | `Visibility.lean` |
| Lemma 7 (`lem:ellipse`) | `main.tex:580` | `exists_largestPerimeterTriangle_on_segments_at_endpoints`, `largestPerimeterTriangle_on_segments_at_endpoints_of_noncollinear` | `TerrainLemmas.lean` |
| **Theorem 3** (`thm:kgon`) | `main.tex:698` | `theorem_fptas_largest_perimeter_kgon` | `FPTASPerimeter.lean` |
| Lemma 8 (unnamed area-similarity) | `main.tex:711` | `similar_triangles_area_ratio_eq_sq`, `area_similarity_literal_counterexample` | `TerrainLemmas.lean` |
| **Theorem 4** (`thm:areatri`) | `main.tex:726` | `theorem_fptas_largest_area_kgon` | `FPTASArea.lean` |

## Formalization Notes

- **Area-Similarity Lemma (`main.tex:711-716`, `arXiv:2206.02396`)**: The source statement asserts that if two triangles `T` and `T'` have corresponding side lengths in ratio `1 - ε`, then `Area(T) ≥ (1 - ε) Area(T')`. Since planar area scales quadratically with linear side length, the exact area ratio is `(1 - ε)²`, which is strictly smaller than `1 - ε` for every `ε ∈ (0, 1)`. We formalize both a public disproof of the literal `1 - ε` bound for all `ε ∈ (0, 1)` (`Papers.arxiv_2206_02396.area_similarity_literal_counterexample`, with concrete ground witness `Papers.arxiv_2206_02396.witness_area_similarity_half` at `ε = 1/2`) and the sharp repair `Papers.arxiv_2206_02396.similar_triangles_area_ratio_eq_sq`, proving `triangleArea a b c = (1 - ε)² * triangleArea a' b' c'` and `1 - 2ε ≤ (1 - ε)²`. Rescaling `ε` by a constant factor recovers the `(1 - ε)` area guarantee; in **Theorem 4** (`Papers.arxiv_2206_02396.theorem_fptas_largest_area_kgon`), we prove the full `(1 - ε) * maxKGonArea T k` approximation bound directly for all `2 ≤ k` and `0 < ε ≤ 1` in `O(k^7 ε^{-2k} n log² n)` time and `O(n²)` space.
- **Visibility Lemma time bound (`main.tex:544-546`)**: The source states an `O(n log² n)` time bound for computing all pairwise visible maximal terrain intervals between two finer cells. Our pure Real-RAM sweep (`Visibility.lean`) achieves deterministic `O(n)` time and `O(n)` space, which directly implies the stated `O(n log² n)` time bound in `lemma_pairwise_visible_intervals`.

## Module Overview

- **Foundations & Machine Model**: `Defs.lean`, `RealRAM.lean`, `RealRAMLib.lean`, `RealRAMHoare.lean`, `RealRAMSort.lean`.
- **Structural Geometry (Lemmas 1–3, 5, 7, 8)**: `TriangleGeometry.lean`, `TriangleStructure.lean`, `TerrainLemmas.lean`.
- **Terrain Diameter (Lemma 4 & Theorem 2)**: `MonotoneStack.lean`, `DiameterGeometry.lean`, `DiameterBridge.lean`, `DiameterPass.lean`, `Diameter.lean`.
- **Pairwise Cell Visibility (Lemma 6)**: `VisibilityGeom.lean`, `VisibilityIntervals.lean`, `VisibilitySweep.lean`, `VisibilityHorizPassA.lean`, `VisibilityHoriz.lean`, `VisibilityHorizMain.lean`, `VisibilityPack.lean`, `VisibilityExtract.lean`, `Visibility.lean`.
- **Exact Largest-Perimeter Triangle (Theorem 1)**: `ExactTriangleCase1Geom.lean`, `ExactTriangleCase1Base.lean`, `ExactTriangleCase1Upper.lean`, `ExactTriangleCase1Walls.lean`, `ExactTriangleCase1Pass.lean`, `ExactTriangleCase1.lean`, `ExactTriangleCase2Geom.lean`, `ExactTriangleCase2Opt.lean`, `ExactTriangleCase2Extract.lean`, `ExactTriangle.lean`.
- **FPTAS Infrastructure (Convex Hulls, Segment Tree, Odometer)**: `FPTASPoly.lean`, `FPTASAndrewHull.lean`, `FPTASCap.lean`, `FPTASSegTreeBuild.lean`, `FPTASSegTreeQuery.lean`, `FPTASSegTree.lean`, `FPTASRAMHull.lean`, `FPTASRAM.lean`.
- **Largest-Area `k`-gon FPTAS (Theorem 4)**: `FPTASAreaPoly.lean`, `FPTASAreaPad.lean`, `FPTASAreaGeom.lean`, `FPTASAreaBoxes.lean`, `FPTASArea.lean`.
- **Largest-Perimeter `k`-gon FPTAS (Theorem 3)**: `FPTASPerimVis.lean`, `FPTASPerimGeom.lean`, `FPTASPerimGroup.lean`, `FPTASPerimSweepL.lean`, `FPTASPerimSweep.lean`, `FPTASPerimEval.lean`, `FPTASPerimeter.lean`.
- **Witnesses & Umbrella Export**: `Witnesses.lean`, `Papers/arxiv_2206_02396.lean`.
