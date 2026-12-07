# Perfectly Packing a Cube by Cubes of Nearly Harmonic Sidelength (`arXiv:2204.06038v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Perfectly packing a cube by cubes of nearly harmonic sidelength*
- **Author(s)**: Rory McClenagan
- **Copyright**: Copyright © 2023 Rory McClenagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06038 (`arXiv:2204.06038v3`); DOI: https://doi.org/10.4153/s0008439523000140; Canadian Mathematical Bulletin (Rank #223)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the results of Rory McClenagan's paper *Perfectly packing a cube by cubes of nearly harmonic sidelength* (`arXiv:2204.06038v3`) in Lean 4 (`v4.36.0`), working in `EuclideanSpace ℝ (Fin d)` with Lebesgue measure (`MeasureTheory.volume`) and `(d - 1)`-dimensional Euclidean Hausdorff measure (`μHE[d - 1]`).

Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2204_06038`.

As noted under `## Formalization Notes` below, the paper's unperturbed coordinate placement `algoCube` in Section 4 (`\label{s-pack}`, `main.tex:231–279`) can exhibit `O(ε w)` overlaps between incomparable diagonal cubes in dimensions `d ≥ 3` (verified by `exists_dim_three_algoCube_not_isBrickPacking`), and Theorem `\label{r-pack}` is formalized here via overlap-free placements for the entire parameter range `0 ≤ δ < 1` (`exists_efficient_cube_packing` for `0 < δ < 1`, `exists_efficient_cube_packing_zero` at `δ = 0`, `exists_efficient_cube_packing_all` for `0 ≤ δ < 1`, and `exists_efficient_cube_packing_sorted` for arbitrarily axis-ordered bricks), establishing the main theorem (`Theorem \label{r-main}`) in full generality for all dimensions `d > 1` and exponents `1 / d < t < 1 / (d - 1)`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2204_06038.lean`](Papers/arxiv_2204_06038/) | Root export umbrella re-exporting all submodules |
| [`Brick.lean`](Papers/arxiv_2204_06038/Brick.lean) | `d`-dimensional axis-aligned bricks `Brick d` in `EuclideanSpace ℝ (Fin d)`, coordinate projections, Hausdorff measure bounds on hyperplane slices and ridges, sorted sidelengths, width, height, volume, and eccentricity |
| [`SurfaceArea.lean`](Papers/arxiv_2204_06038/SurfaceArea.lean) | Unweighted surface area `Brick.surf`, `δ`-weighted surface area `Brick.weightedSurf`, finite/countable brick-family volume and surface area functionals, and size discrepancy `brickSizeDiscrepancy` |
| [`PackingDefs.lean`](Papers/arxiv_2204_06038/PackingDefs.lean) | Interior-disjoint packings (`IsBrickPacking`, `IsBrickPackingIn`), perfect packings (`IsPerfectBrickPackingIn`), configurations (`IsConfigurationOf`), remainder partitions (`IsBrickRemainderPartition`), simple solids (`IsSimpleSolid`), and `ε`-snug packings (`IsSnugPacking`) |
| [`PreliminaryLemmas.lean`](Papers/arxiv_2204_06038/PreliminaryLemmas.lean) | Section 2: weighted-to-unweighted surface area bound, wide-brick selection (`Lemma \label{r-brick_width}`), compactness for countable packings (`Lemma \label{r-compactness}`), snug remainder partitioning (`Lemma \label{r-snug}`), and non-vacuity witness (`exists_snug_remainderPartition_witness`) |
| [`AlgorithmPlacement.lean`](Papers/arxiv_2204_06038/AlgorithmPlacement.lean) | Section 4: mixed-radix indexing `mixedRadixEquiv`, non-increasing width order `sortedCubeWidth`, explicit cube corners `algoCorner` / `algoCube`, lattice approximation, Claims (i)–(ii) (`algoCube_coord_inter_succ`, `algoCube_coord_inter_subsingleton_of_le`), and a `d = 3` counterexample (`exists_dim_three_algoCube_not_isBrickPacking`) |
| [`BrickPackingTheorem.lean`](Papers/arxiv_2204_06038/BrickPackingTheorem.lean) | Section 4: efficient brick packing (`Theorem \label{r-pack}`, `exists_efficient_cube_packing`) for all `0 < δ < 1` |
| [`ShiftedFlushGrid.lean`](Papers/arxiv_2204_06038/ShiftedFlushGrid.lean) | Section 4: reverse-lexicographic shifted-flush cube placement `flushCube`, interior disjointness (`flushCube_isBrickPacking`), cross-covering, and cell-restricted remainder partitions |
| [`ZeroDeltaPacking.lean`](Papers/arxiv_2204_06038/ZeroDeltaPacking.lean) | Section 4: Theorem `\label{r-pack}` at the boundary `δ = 0` (`exists_efficient_cube_packing_zero`), across `0 ≤ δ < 1` (`exists_efficient_cube_packing_all`, `exists_efficient_cube_packing_sorted`), and non-vacuity witness (`exists_efficient_cube_packing_witness`) |
| [`HarmonicStep.lean`](Papers/arxiv_2204_06038/HarmonicStep.lean) | Section 3: uniform-cell cube packing (`exists_uniformCell_cube_packing`) and inductive step (`Corollary \label{r-pack_cor}`, `exists_efficient_harmonic_cube_step`) |
| [`MainTheorem.lean`](Papers/arxiv_2204_06038/MainTheorem.lean) | Section 3 downward-induction proposition (`Proposition \label{r-ind_pack}`, `exists_harmonic_cube_packing_Ico`), Section 1 main theorem (`Theorem \label{r-main}`, `exists_perfect_harmonic_cube_packing`, `exists_perfect_harmonic_cube_packing_exists_cube`), and non-vacuity witness (`exists_perfect_harmonic_cube_packing_witness`) |

## Main Results

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2204_06038`) | Summary |
| :--- | :--- | :--- |
| Theorem `\label{r-main}` (`main.tex:82–84`) | `exists_perfect_harmonic_cube_packing`, `exists_perfect_harmonic_cube_packing_exists_cube`, `exists_perfect_harmonic_cube_packing_witness` | For `1 < d` and `1 / d < t < 1 / (d - 1)`, for all sufficiently large `n₀ : ℕ`, cubes of sidelength `(n₀ + k) ^ (-t)` (`k : ℕ`) perfectly pack a `d`-cube of volume `∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-(d * t))`. |
| Inequality `\label{gen-surf_relation}` (`main.tex:113`) | `brickFamilyWeightedSurf_le_surf_rpow` | `brickFamilyWeightedSurf δ B ≤ (brickFamilySurf B) ^ (1 + δ / (d - 1))` for `1 < d` and `0 ≤ δ < 1`. |
| Lemma `\label{r-brick_width}` (`main.tex:122–124`) | `brick_exists_width_ge` | Any nonempty finite brick family `B` contains a brick of width at least `(brickFamilyVol B / brickFamilyWeightedSurf δ B) ^ (1 / (1 - δ))`. |
| Lemma `\label{r-compactness}` (`main.tex:134–136`) | `hasBrickPackingIn_of_forall_finset`, `hasBrickPackingIn_of_forall_nat`, `hasPerfectBrickPackingIn_of_forall_finset`, `hasPerfectBrickPackingIn_of_forall_nat` | Compactness principle: if every finite subcollection of a countable brick family packs into a compact set `Ω`, the entire family packs into `Ω`, and the packing is perfect whenever the volumes sum to `volume Ω`. |
| Lemma `\label{r-snug}` (`main.tex:141–143`) | `exists_remainderPartition_of_isSnugPacking`, `exists_snug_remainderPartition_witness` | Any `ε`-snug packing `P` in a brick `B₀` (`1 < d`, `0 ≤ δ < 1`) admits a finite brick remainder partition `R` with `brickFamilyWeightedSurf δ R ≤ C_{d, |ι|} * ε ^ (d - 1 + δ) * (brickMaxWidth P) ^ (d - 1 + δ)`. |
| Proposition `\label{r-ind_pack}` (`main.tex:153–167`) | `exists_harmonic_cube_packing_Ico` | Downward-inductive packing of cubes of sidelength `(n₀ + k) ^ (-t)` (`0 ≤ k < n_max - n₀`) into any finite interior-disjoint brick family of matching tail volume, controlled `δ`-weighted surface area, and bounded height. |
| Theorem `\label{r-pack}` (`main.tex:179–183`) | `exists_efficient_cube_packing`, `exists_efficient_cube_packing_zero`, `exists_efficient_cube_packing_all`, `exists_efficient_cube_packing_sorted`, `exists_efficient_cube_packing_witness` | Efficient packing of `M_* = ∏ k, M k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with discrepancy `≤ ε` into a brick `S` (`M_k w ≤ S.sideLen k ≤ (M_k + K_S) w`, or in sorted dimension order `S.sortedSide k`, for all `0 ≤ δ < 1`) with remainder `δ`-weighted surface area `≤ C₀ * (M_* / M_0) * w ^ (d - 1 + δ) + C_M * ν ε * w ^ (d - 1 + δ)`. |
| Corollary `\label{r-pack_cor}` (`main.tex:187–190`) | `exists_efficient_harmonic_cube_step` | Packs a low-eccentricity brick `S` of width `≍ M * n₀ ^ (-t)` by `n₀' - n₀ ≍ S.ecc * M ^ d` nearly harmonic cubes with remainder `δ`-weighted surface area `≤ C_cor * (1 / M) * ∑ k < n₀' - n₀, (n₀ + k) ^ (-((d - 1) * t + δ * t))`. |
| Section 4 `\label{pack-lattice}` & Claims (i)–(ii) (`main.tex:244–279`) | `abs_algoCorner_sub_mul_le`, `algoCorner_update_succ`, `algoCube_coord_inter_succ`, `algoCube_disjoint_interior_of_le`, `algoCube_coord_inter_subsingleton_of_le`, `algoCube_isBrickPacking_of_dim_le_two`, `exists_dim_three_algoCube_not_isBrickPacking` | Lattice approximation, adjacent contact, disjointness for comparable pairs and `d ≤ 2`, and the `d = 3` diagonal overlap counterexample for unperturbed `algoCube`. |

## Formalization Notes

### Interior Disjointness of the Unperturbed Cube Placement in Section 4

- **Source location**: `main.tex:231–279` (Section 4, `arXiv:2204.06038v3`).
- **Context**: After placing the descending-width cubes `C_{\vec{i}}` at lower corners
  `x^k_{\vec{i}} = ∑_{i_k'=0}^{M_k-1} w_{i_1,...,i_{k-1},i_k',0,...,0} - ∑_{i_k'=i_k}^{M_k-1} w_{i_1,...,i_{k-1},i_k',i_{k+1},...,i_d}`,
  the proof establishes Claim (ii) for adjacent vectors `\vec{i}` and `\vec{i} + \vec{e}` (`\vec{e} ∈ {0, 1}^d \ {0}`) and concludes at `main.tex:271` that none of the cubes' interiors overlap.
- **Observation & compiling counterexample**: Claim (ii) holds unconditionally for all coordinatewise-comparable pairs `\vec{i} ≤ \vec{j}` (`algoCube_disjoint_interior_of_le`, `algoCube_coord_inter_subsingleton_of_le`), and in dimensions `d ≤ 2` the unperturbed placement `algoCube` is always interior-disjoint (`algoCube_isBrickPacking_of_dim_le_two`). In dimension `d ≥ 3`, however, pairs of indices that are incomparable in the coordinatewise product order can have overlapping interiors of width `O(ε w)` whenever `ε > 0`. This is verified under standard Lean axioms by `Papers.arxiv_2204_06038.exists_dim_three_algoCube_not_isBrickPacking` in [`AlgorithmPlacement.lean`](Papers/arxiv_2204_06038/AlgorithmPlacement.lean) using `d = 3`, `M = (2, 2, 2)`, seven unit cubes, and one cube of sidelength `(1 + ε)⁻¹` (`sd(C) = ε`), where the cubes at `(1, 0, 1)` and `(0, 1, 1)` have overlapping interiors.
- **Resolution**: Theorem `\label{r-pack}` itself holds in full generality across `0 ≤ δ < 1`. In [`BrickPackingTheorem.lean`](Papers/arxiv_2204_06038/BrickPackingTheorem.lean), `exists_efficient_cube_packing` proves Theorem `\label{r-pack}` for all `0 < δ < 1` via an overlap-free axis-grid placement (`axisGridCube`). In [`ShiftedFlushGrid.lean`](Papers/arxiv_2204_06038/ShiftedFlushGrid.lean) and [`ZeroDeltaPacking.lean`](Papers/arxiv_2204_06038/ZeroDeltaPacking.lean), `exists_efficient_cube_packing_zero` proves the boundary case `δ = 0` via the reverse-lexicographic shifted-flush placement (`flushCube`), yielding `exists_efficient_cube_packing_all` and `exists_efficient_cube_packing_sorted` for all `0 ≤ δ < 1`. All downstream results (`Corollary \label{r-pack_cor}`, `Proposition \label{r-ind_pack}`, and `Theorem \label{r-main}`) hold in full generality.
