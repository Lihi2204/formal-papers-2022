# Improved Search of Relevant Points for Nearest-Neighbor Classification (`arXiv:2203.03567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alejandro Flores-Velazco, *Improved Search of Relevant Points for Nearest-Neighbor Classification* (`arXiv:2203.03567`), proving the correctness, completeness, and time-complexity bounds of Algorithm 2 (seed-based sphere-inversion border-point search) and Algorithm 1 (Eppstein's MST-initialized border-point search) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, algorithms, lemmas, and theorems from `main.tex` are formalized in `namespace Papers.arxiv_2203_03567`. Two subtleties in the paper's statements—an omitted additive linear-per-call scan term in Theorem 2 (`thm:main:best`) for `d > 3` when `k` is small relative to `n`, and the distinction between strict Voronoi-wall / relevant border points and non-strict empty-ball wording on degenerate cocircular point sets—are formally documented with compiling witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Improved Search of Relevant Points for Nearest-Neighbor Classification*
- **Author(s)**: Alejandro Flores-Velazco
- **Copyright**: Copyright © 2022 A. Flores-Velazco
- **Source**: https://arxiv.org/abs/2203.03567 (`arXiv:2203.03567v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2203_03567/Defs.lean`: Euclidean Voronoi cells and walls, strict and weak border points, relevant points, class boundaries, open class regions, sphere-inversion neighbor sets `S_p` and `E_p`, and the affine squared-distance difference identity with ball-shrinking and tie-breaking lemmas.
- `Papers/arxiv_2203_03567/Inversion.lean`: Unconditional proof of Eppstein's Lemma 3 (`mem_inversionNeighbors_iff`) via sphere inversion and V-polytope exposed extreme points, radius independence (`inversionNeighbors_eq_one`), unconditional equivalence of border points and relevant points (`isBorderPoint_iff_isRelevantPoint`), Voronoi-wall affine span equivalence (`affineSpan_voronoiWall_eq_perpBisector`, `isVoronoiWallPair_iff_affineSpan_voronoiWall`), and general-position equivalence with weak border points (`isWeakBorderPoint_iff_isBorderPoint_of_generalPosition`).
- `Papers/arxiv_2203_03567/Algorithm.lean`: Well-founded worklist implementations of Algorithm 2 (`borderSearch`, `borderSearchVisited`) and Algorithm 1 (`eppsteinBorderSearch`) with Euclidean MST bichromatic edge initialization (`IsEuclideanMST`, `mstBichromaticEndpoints`), **Lemma 1** (`lemma_seed`), soundness (`borderSearch_subset_borderPoints`), and classification/boundary preservation (`openClassRegion_borderPoints_eq`, `borderPoints_preserves_classification`).
- `Papers/arxiv_2203_03567/Connectivity.lean`: Codimension-`≥ 2` Voronoi skeleton connectedness (`isPreconnected_sdiff_voronoiBadSet`), **Lemma 2** (`lemma_walls`, `lemma_walls_borderSearch`), **Lemma 3** (`lemma_boundary`, `lemma_boundary_borderSearch`), **Lemma 4** (`lemma_boundary_jump`, `lemma_boundary_jump_borderSearch`), and unconditional correctness and completeness of Algorithm 2 (`thm_main_correctness`) and Algorithm 1 (`eppsteinBorderSearch_eq_borderPoints`).
- `Papers/arxiv_2203_03567/Complexity.lean`: Unconditional call-count and per-call size bounds (`card_borderSearchVisited_le`, `card_invertedSet_le`, `card_extremePoints_invertedSet_le`), **Theorem 1** (`thm_main_all_k`, `thm_main`), **Theorem 2** (`thm_main_best_dim3` for `d = 3`, repaired `thm_main_best_highDim` and large-`k` regime `thm_main_best_highDim_largeK` for `d > 3`), and the compiling asymptotic counterexample (`thm_main_best_requires_linear_term`).
- `Papers/arxiv_2203_03567/Witnesses.lean`: Intended-domain joint non-vacuity witnesses in `ℝ²`, `ℝ³`, and `ℝ⁴` (`witness_two_disconnected_boundaries`, `witness_adjacent_walls`, `witness_thm_main_best_dim3`, `witness_thm_main_best_dim4` over the non-singleton fair-coin probability space `(Bool, fairCoinMeasure)`) and the 4-point cocircular separation witness (`cocircular_weak_not_strict_border`).

## Upstream Libraries Reused

- **`Mathlib`**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), sphere inversion (`Mathlib.Geometry.Euclidean.Inversion.Basic`), perpendicular bisectors (`Mathlib.Geometry.Euclidean.PerpBisector`), convex hulls and extreme/exposed points (`Mathlib.Analysis.Convex.Extreme`, `Mathlib.Analysis.Convex.Exposed`), acyclic graphs / spanning trees (`Mathlib.Combinatorics.SimpleGraph.Acyclic`), and Bochner expectation (`Mathlib.MeasureTheory.Integral.Bochner.Basic`).
- **`CslibFrontier`**: V-polytope characterization and exposedness of polytope faces (`CslibFrontier.Foundations.Geometry.Polyhedra.Polytope`: `Cslib.Polyhedra.isPolytope_convexHull`, `Cslib.Polyhedra.IsPolytopeFace.isExposed`), used directly to prove Eppstein's Lemma 3 unconditionally for finite point sets in every dimension `d : ℕ`.

## Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2203_03567.*`) | Notes |
| :--- | :--- | :--- |
| Border / relevant points & boundary preservation (`main.tex:178-181`, `main.tex:328-330`) | `IsBorderPoint`, `borderPoints`, `IsRelevantPoint`, `isBorderPoint_iff_isRelevantPoint`, `isVoronoiWallPair_iff_affineSpan_voronoiWall`, `openClassRegion_borderPoints_eq`, `borderPoints_preserves_classification` | Exact equivalence of strict Voronoi-wall border points, `(d - 1)`-dimensional Voronoi walls, and relevant points in every `d : ℕ`; see Formalization Notes for weak border points (`IsWeakBorderPoint`). |
| Inversion method & Eppstein's Lemma 3 (`main.tex:220-228`) | `invertedSet`, `extremePointsFinset`, `inversionNeighbors`, `mem_inversionNeighbors_iff`, `inversionNeighbors_eq_one` | Proved unconditionally from `Mathlib` + `CslibFrontier` for all `d : ℕ` and nonzero radii `R ≠ 0`. |
| Algorithm 1 (`alg:all-border-eppstein`, `main.tex:197-214`) | `IsEuclideanMST`, `exists_isEuclideanMST`, `mstBichromaticEndpoints`, `isBichromaticWallPair_of_mst_edge`, `eppsteinBorderSearch`, `eppsteinBorderSearch_eq_borderPoints` | MST existence and initialization proved to yield a nonempty subset of border points; Algorithm 1 proved exact for all non-monochromatic sets. |
| Algorithm 2 (`alg:all-border-mine`, `main.tex:241-258`) | `borderSearch`, `borderSearchVisited`, `mem_borderSearch_iff`, `borderSearchVisited_eq` | Seed-based worklist search over `S_p` / `E_p` from any `s ∈ P`. |
| Lemma 1 (`lemma:seed`, `main.tex:298-308`) | `lemma_seed`, `borderSearch_subset_borderPoints` | Holds for every `p ∈ P` (border or non-border) and every `R ≠ 0`. |
| Lemma 2 (`lemma:walls`, `main.tex:332-341`) | `lemma_walls`, `lemma_walls_borderSearch` | Proven for all adjacent bichromatic Voronoi walls (including degenerate shared-vertex adjacency without assuming general position). |
| Lemma 3 (`lemma:boundary`, `main.tex:353-358`) | `lemma_boundary`, `lemma_boundary_borderSearch` | Induction along `SameClassBoundary` (reflexive-transitive closure of `BichromaticWallsAdjacent`). |
| Lemma 4 (`lemma:boundary-jump`, `main.tex:361-411`) | `lemma_boundary_jump`, `lemma_boundary_jump_borderSearch` | Proven for any continuous path in an open class region connecting two bichromatic walls, avoiding codimension-`≥ 2` Voronoi degeneracies via `isPreconnected_sdiff_voronoiBadSet`. |
| Theorem 1 (`thm:main`, `main.tex:414-423`) | `thm_main_correctness`, `thm_main_all_k`, `thm_main` | Exact recovery `borderSearch P l s = borderPoints P l` for all `s ∈ P` and `𝒪(n k^2)` time bound (`≤ (4 c₀ + 4) n k^2`) for non-monochromatic sets (`(c₀ + 1) n (k + 1)^2` for all `k ≥ 0`). |
| Theorem 2 (`thm:main:best`, `main.tex:425-432`) | `thm_main_best_dim3`, `thm_main_best_highDim`, `thm_main_best_highDim_largeK`, `thm_main_best_requires_linear_term` | Exact `𝒪(n k log k)` expected time for `d = 3`; for `d > 3`, repaired bound `𝒪(k (n + (n k)^{1 - 1/(⌊d/2⌋+1)}) (log n)^{c₁})` and exact paper bound when `n ≤ k^{⌊d/2⌋}` (see Formalization Notes). |

## Formalization Notes

### 1. Additive Linear-Per-Call Term in Theorem 2 (`thm:main:best`) for `d > 3`

In `main.tex:425-432` (`arXiv:2203.03567`), Theorem 2 states that when using Chan's randomized output-sensitive extreme-point algorithm (Chan 1996) in constant dimension `d > 3`, Algorithm 2 runs in expected time

$$\mathcal{O}\!\left(k (n k)^{1 - \frac{1}{\lfloor d/2 \rfloor + 1}} (\log n)^{\mathcal{O}(1)}\right).$$

When `k` is small relative to `n` (specifically, when `k^{\lfloor d/2 \rfloor} \ll n`), this expression is strictly sublinear in `n`, whereas each call to the inversion method constructs the inverted set $S_p$ of size up to $n$ (and Chan 1996, Theorem 4.2, itself contains an additive linear scan term $\mathcal{O}(m (\log h)^{\mathcal{O}(1)})$ on an $m$-point input with $h$ extreme points).

- **Asymptotic witness (`Papers.arxiv_2203_03567.thm_main_best_requires_linear_term`)**: For every `d > 3`, every constant `C > 0`, and every polylogarithmic exponent `c₁ ≥ 0`, there exists `N ≥ 2` such that for all `n ≥ N`, the `n`-point training set `lineTrainingSet hd n ⊂ ℝ^d` (one point at `(-1, 0, …, 0)` in class `false` and `n - 1` points at `(1, 0, …, 0), …, (n - 1, 0, …, 0)` in class `true`) has `|P| = n`, exact border-point count `k = 2`, and Algorithm 2 from any seed `s ∈ P` performs at least `n` point inversions in total, strictly exceeding `C * k * (n * k)^{1 - 1 / (⌊d/2⌋ + 1)} * (log n)^{c₁}`.
- **Repaired global bound (`Papers.arxiv_2203_03567.thm_main_best_highDim`)**: Retaining the additive linear-per-call term yields the sharp expected time bound
  $$\mathcal{O}\!\left(k \left(n + (n k)^{1 - \frac{1}{\lfloor d/2 \rfloor + 1}}\right) (\log n)^{c_1}\right)$$
  valid for all non-monochromatic training sets in every dimension `d > 3`.
- **Exact paper formula in the dominant regime (`Papers.arxiv_2203_03567.thm_main_best_highDim_largeK`)**: Whenever `n ≤ k^{⌊d/2⌋}`, the linear term `n` is bounded by `(n k)^{1 - 1 / (⌊d/2⌋ + 1)}`, recovering the exact bound stated in `main.tex:429`.

### 2. Strict Voronoi-Wall / Relevant Border Points vs. Non-Strict Empty-Ball Wording

In `main.tex:180` (`arXiv:2203.03567`), border points are introduced both as the points defining the boundaries between classes whose omission causes query misclassification (`IsRelevantPoint`) and via the Voronoi empty-ball property (`main.tex:180`, `main.tex:328`, where a wall is defined as a `(d - 1)`-dimensional Voronoi face).

- **Exact unconditional equivalence (`Papers.arxiv_2203_03567.isBorderPoint_iff_isRelevantPoint`, `isVoronoiWallPair_iff_affineSpan_voronoiWall`)**: Defining border points via a strict empty ball centered at a point equidistant to `p` and `p'` and strictly closer to `{p, p'}` than to all other points of `P` (`IsBorderPoint`) is unconditionally equivalent both to query-misclassification relevance (`IsRelevantPoint`) and to sharing a full `(d - 1)`-dimensional Voronoi wall (`affineSpan ℝ (voronoiWall P p p') = AffineSubspace.perpBisector p p'`) in every dimension `d : ℕ`, with no general-position assumption, and guarantees that Algorithm 2 and Algorithm 1 compute `borderPoints P l` identically (`thm_main_correctness`, `eppsteinBorderSearch_eq_borderPoints`).
- **General-position equivalence (`Papers.arxiv_2203_03567.isWeakBorderPoint_iff_isBorderPoint_of_generalPosition`)**: Whenever no `d + 2` points of `P` are cospherical (and any `k ≤ d + 1` points with a common equidistant witness are affinely independent), the non-strict empty-ball condition `IsWeakBorderPoint` coincides with `IsBorderPoint`.
- **Degenerate cocircular separation witness (`Papers.arxiv_2203_03567.cocircular_weak_not_strict_border`)**: On the 4-point cocircular planar set `{(1, 0), (0, 1), (-1, 0), (0, -1)}` with `(0, -1)` colored `false` and the remaining three points colored `true`, the point `(0, 1)` satisfies `IsWeakBorderPoint` (via the origin `(0, 0)`), yet its Voronoi cell meets the cell of `(0, -1)` only at the single point `(0, 0)` (not a 1-dimensional wall), it fails `IsBorderPoint`, it fails `IsRelevantPoint`, and Algorithm 2 does not select it.

### 3. Extreme-Point Subroutine Cost Parameterization in Theorems 1 and 2

Following `main.tex:228-230` and `main.tex:425-434` (`arXiv:2203.03567`), where Algorithm 2 delegates convex-hull extreme-point computation over `ℝ^d` to cited output-sensitive subroutines (the `𝒪(m h)` bound used in Eppstein 2022 and Chan's 1996 randomized Las Vegas algorithms), Theorems 1 and 2 model total running time via `borderSearchCost` (`Complexity.lean`) as the exact sum over all visited sites `p ∈ borderSearchVisited P l s` of the linear inversion scan cost `P.card` plus an abstract subroutine cost (`extCost m h` in `thm_main_all_k` / `thm_main`, and integrable random runtime `T_ext p ω` on a probability space `(Ω, μ)` in `thm_main_best_dim3` / `thm_main_best_highDim` / `thm_main_best_highDim_largeK`) satisfying the cited per-call output-sensitive bounds.
