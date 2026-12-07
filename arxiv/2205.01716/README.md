# Experiments with Unit Disk Cover Algorithms for Covering Massive Pointsets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, approximation bounds, tightness
constructions, randomized hashing complexity analyses, and practical heuristics from:

- **Rachel Friederich, Matthew Graham, Anirban Ghosh, Brian Hicks, Ronald Shevchenko**,
  *Experiments with Unit Disk Cover Algorithms for Covering Massive Pointsets*,
  [`arXiv:2205.01716`](https://arxiv.org/abs/2205.01716).

## Scope

Sections 1–2.6 of the paper formulate the Unit Disk Cover (UDC) problem, review five prior
algorithms (including a Section 2.4 observation on `BLMS-2017`), introduce `FastCover`
(Algorithm 6) together with its main theoretical guarantee (**Theorem 1**) and
a deterministic bounding-box matrix remark, and present two practical heuristics (`FastCover+`,
Algorithm 7; `FastCover++`, Algorithm 8) with an expected `O(n)`-time analysis. Sections 3–6
report C++/CGAL empirical experiments and runtime/size benchmarks without additional mathematical
theorems.

All mathematical results in Sections 1–2.6 are formalized unconditionally in
`namespace Papers.arxiv_2205_01716` under standard Lean axioms.

## Source & Attribution

- **Title**: *Experiments with Unit Disk Cover Algorithms for Covering Massive Pointsets*
- **Author(s)**: Rachel Friederich, Matthew Graham, Anirban Ghosh, Brian Hicks, Ronald Shevchenko
- **Copyright**: Copyright © 2022 Rachel Friederich, Matthew Graham, Anirban Ghosh, Brian Hicks, Ronald Shevchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01716 (`arXiv:2205.01716v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2205_01716/Defs.lean` | Plane `Point2`, UDC definitions, scaling remark (`main.tex:127`), $\sqrt{2}$-grid geometry, Algorithm 6 (`FastCover`) |
| `Papers/arxiv_2205_01716/Approximation.lean` | Grid-point case analysis, `7`-approximation, `7n`-point tightness (`Theorem 1`), `BLMS-2017` (with left-to-right sort) observation (`main.tex:309`), formalization note witnesses |
| `Papers/arxiv_2205_01716/Complexity.lean` | Dynamic doubling multiply-shift hash table (`O(n)` expected time, `O(s)` extra space), `CslibFrontier` WordRAM `ChainedHash` instantiation, deterministic Aho–Hopcroft–Ullman matrix remark (`main.tex:441`) |
| `Papers/arxiv_2205_01716/Heuristics.lean` | Heuristic 1 (`FastCover+`, Algorithm 7) and Heuristic 2 (`FastCover++`, Algorithm 8) soundness, monotonicity, `7`-approximation, strict-improvement witnesses |
| `Papers/arxiv_2205_01716/DynHashMap.lean` | Dynamic doubling multiply-shift key-value hash map (`DynHashMap`), 1-neighborhood cell encoding (`cellSetNeighborhood`), expected lookup and bucket-enumeration bounds |
| `Papers/arxiv_2205_01716/HeuristicsComplexity.lean` | Expected `O(n)` time (`≤ 109 * n` for `P ≠ []`, `≤ 2` for `P = []`) and `O(s)` extra space (`≤ 3 * s + 1`) analysis of Algorithm 8 (`FastCover++`, `main.tex:540, 626`) on `DynHashMap` |
| `Papers/arxiv_2205_01716/Main.lean` | Unified headline `theorem_1_fastCover`, `heuristics_summary`, and unconditional non-degenerate joint-hypothesis witnesses |

## Theorem-to-Source Mapping

| Source Location (`main.tex`) | Paper Statement | Lean Declaration (`Papers.arxiv_2205_01716.*`) |
| --- | --- | --- |
| §1 (`main.tex:127`) | Radius-`r` disk cover reduces to unit disk cover by coordinate scaling | `isRadiusDiskCover_iff_scaled` |
| §2.4 (`main.tex:309-326`) | Pairwise distance `> 2` implies `OPT = n` and `BLMS-2017` (with left-to-right sort) emits `4 * OPT` disks | `blms2017_far_points_four_opt` |
| §2.6 (`main.tex:361-368`) | Every grid cell is covered by its unique circumscribing unit grid-disk | `gridCellSet_subset_gridDisk`, `gridDisk_unique_circumscribing` |
| §2.6 (`main.tex:386-388`) | **Theorem 1** (unified): `FastCover` is a `7`-approx, `O(n)` expected time, `O(s)` extra space, tight on `7n` points | `theorem_1_fastCover` |
| §2.6 (`main.tex:393-416`) | Any unit disk contains `1`, `2`, or `4` grid points and hits `≤ 7` grid cells (`≤ 6` when containing `1` or `4`) | `card_diskGridPoints_mem`, `card_diskHitCells_le_seven`, `card_diskHitCells_le_six_of_one_gridPoint`, `card_diskHitCells_eq_six_of_four_gridPoints` |
| §2.6 (`main.tex:386, 390-416`) | **Theorem 1 (7-approx)**: `IsUnitDiskCover P (fastCover P)` and `\|fastCover P\| ≤ 7 * OPT` | `fastCover_seven_approx` |
| §2.6 (`main.tex:387, 424-427`) | **Theorem 1 (Complexity)**: `O(n)` expected time (`≤ 11 * n`) and `O(s)` extra space (`≤ 3 * s + 1`) on dynamic multiply-shift hashing; WordRAM `ChainedHash` (`≤ 16 + 146 * n` instructions, `≤ 5 * s + 8` words) | `fastCoverDynRun_correct`, `fastCoverDynRun_space_le`, `fastCoverDynRun_expected_time_le`, `fastCover_wordRAM_expected_time_space` |
| §2.6 (`main.tex:387, 434-438`) | **Theorem 1 (Tightness)**: For every `n`, a `7n`-point set with `OPT = n` and `\|fastCover P\| = 7 * OPT` | `tightGadget_props`, `fastCover_tight` |
| §2.6 (`main.tex:441`) | **Remark**: Worst-case `O(n)` deterministic time (`≤ 1 + 2 * n + 2 * s ≤ 1 + 4 * n`) via Aho–Hopcroft–Ullman tracking on an uninitialized bounding-box matrix | `fastCoverMatrixRun_correct_and_time` |
| §2.6 (`main.tex:449-529`) | **Heuristic 1 (`FastCover+`, Alg 7)**: Coordinate filters, validity, `\|FastCover+\| ≤ \|FastCover\|`, `7`-approx, strict improvement witness | `mem_gridDisk_east_imp`, `mem_gridDisk_west_imp`, `mem_gridDisk_north_imp`, `mem_gridDisk_south_imp`, `notMem_cardinal_gridDisks_of_mem_innerSquareInterior`, `fastCoverPlus_seven_approx`, `fastCoverPlus_card_le_fastCover`, `fastCoverPlus_strictly_improves_witness` |
| §2.6 (`main.tex:477-599`) | **Heuristic 2 (`FastCover++`, Alg 8)**: Bounding-box coalescing, validity, `\|FastCover++\| ≤ \|FastCover+\| ≤ \|FastCover\|`, `7`-approx, strict improvement witness, `O(n)` expected time (`≤ 109 * n` for `P ≠ []`, `≤ 2` for `P = []`) & `O(s)` extra space (`≤ 3 * s + 1`) on `DynHashMap` | `BoundingBox.union_covers_of_diagLen_le_two`, `fastCoverPlusPlus_seven_approx`, `fastCoverPlusPlus_card_le_fastCoverPlus`, `fastCoverPlusPlus_strictly_improves_witness`, `fastCoverPPDynRun_expected_time_le`, `heuristics_summary` |

## Upstream Dependencies

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)`, `Metric.closedBall`, `Int.floor`, `PMF.uniformOfFintype`, real square-root and finset APIs.
- **Cslib** (`Cslib.Algorithms.Lean.TimeM`): Time-metered monad `TimeM ℕ` for algorithmic cost accounting.
- **CslibFrontier**:
  - `CslibFrontier.Probability.HashFamily.MultiplyShift`: `Cslib.Probability.multiplyShift` and universal collision bound `card_filter_multiplyShift_eq_le`.
  - `CslibFrontier.DataStructure.Dictionary.WordRAM.ChainedHash`: `Dictionary.spec`, `ChainedHash.impl`, `ChainedHash.seq_expected_amortized`, and `ChainedHash.space_le`.

## Formalization Notes

Two intermediate steps in the proof sketch of Theorem 1 in `arXiv:2205.01716` are false as stated
under all standing hypotheses (Theorem 1 itself remains true unconditionally, and both points are
accompanied by formal counterexamples and repaired proofs), and one auxiliary remark is made explicit:

1. **Single-grid-point case in the proof of Theorem 1 (`main.tex:406`, `arXiv:2205.01716`)**:
   The proof asserts that when an optimal unit disk contains exactly one grid point $p(i, j)$, it
   can intersect only the four grid-disks sharing $p(i, j)$ and therefore triggers at most $4$
   disks in `FastCover`. In fact, a unit disk containing only one grid point can intersect $6$
   grid cells and trigger $6$ `FastCover` disks: `singleGridPoint_disk_six_cells_counterexample`
   proves that the unit disk centered at $o = (1/2, 1/2)$ contains only the grid point $p(0, 0)$
   yet intersects six grid cells $\{(0,0), (-1,0), (0,-1), (-1,-1), (1,0), (0,1)\}$ and contains a
   $6$-point subset on which `FastCover` places $6$ disks. The sharp upper bound in Case 1 is
   $\le 6$ (`card_diskHitCells_le_six_of_one_gridPoint`), which still implies the $\le 7$ bound of
   Theorem 1 (`card_diskHitCells_le_seven`, `fastCover_seven_approx`).

2. **Horizontal shift in the tightness proof sketch (`main.tex:437`, `arXiv:2205.01716`)**:
   To extend the $7$-point single-disk gadget to $7n$ points with $\mathrm{OPT} = n$, the proof
   sketch proposes shifting successive copies horizontally by $3$ units. Because $3$ is not an
   integer multiple of the grid spacing $\sqrt{2}$, shifting by $(3, 0)$ breaks grid-cell
   alignment and merges cells of the translated copy: `shift_three_copy_counterexample` proves
   that `tightGadget` union its $(3, 0)$-translate triggers only $11 < 14$ `FastCover` disks.
   Shifting copies instead by grid-aligned multiples $(3\sqrt{2}, 0)$ preserves both cell
   alignment and center separation $3\sqrt{2} > 2$, proving the $7n$-point tightness claim of
   Theorem 1 unconditionally for all $n \in \mathbb{N}$ (`fastCover_tight`, `theorem_1_fastCover`).

3. **Matrix initialization in the known-bounding-box remark (`main.tex:441`, `arXiv:2205.01716`)**:
   Naively zero-initializing a $\mathrm{width} \times \mathrm{height}$ matrix costs
   $\Theta(\mathrm{width} \cdot \mathrm{height})$ steps, which can exceed $O(n)$ on sparse
   pointsets with large bounding boxes. Using Aho–Hopcroft–Ullman constant-time tracking over
   arbitrary uninitialized `initStamp` and `initBack` arrays (charging $1$ step to initialize the
   scalar counter `count := 0`), `fastCoverMatrixRun_correct_and_time` proves genuine $O(n)$
   worst-case deterministic time ($\le 1 + 2n + 2s \le 1 + 4n$) for every bounding box.

