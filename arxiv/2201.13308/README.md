# Solving the Cauchy Problem for a Three-Dimensional Difference Equation in a Parallelepiped (`arXiv:2201.13308v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Solving the Cauchy problem for a three-dimensional difference equation in a parallelepiped*
- **Authors**: Marina S. Apanovich, Alexander P. Lyapin, and Konstantin V. Shadrin
- **Source**: [arXiv:2201.13308v1](https://arxiv.org/abs/2201.13308v1) (`math.CA`, `2022-01-09`, CC BY 4.0).

## Formalization Notes

The theoretical framework of Marina S. Apanovich, Alexander P. Lyapin, and Konstantin V. Shadrin, *Solving the Cauchy problem for a three-dimensional difference equation in a parallelepiped* (`arXiv:2201.13308v1`) — including the `n`-dimensional and three-dimensional Cauchy problems, the strict top-layer diagonal dominance solvability criterion (Section 2, Equation (10)), and the block-Toeplitz linear system structure — holds as stated and is proved in Lean 4 in `DifferenceOperator.lean` and `BlockToeplitzSolver.lean`. Below we document two domain clarifications/repairs in Section 2 and three localized indexing/pseudocode discrepancies identified in the Section 4 numerical output and Section 5 pseudocode listing, together with compiling Lean counterexamples and amended statements.

---

### 1. Row-Major vs. Column-Major Indexing Mismatch Between `T` and the Layer RHS Loop (`sn-article.tex`, Section 4 lines 507–582 and Section 5 lines 725–741)

- **Source location**: `sn-article.tex` (`arXiv:2201.13308v1`), Section 4, items 3–5 and closing display (lines 507–582), and Section 5, lines 725–741.
- **Note**: In Section 4, Equations (21)–(22) (lines 509–531), the `6 × 6` block-Toeplitz matrix `T = [[T₀, T₁], [T₋₁, T₀]]` with `3 × 3` blocks `T₋₁, T₀, T₁` orders the six interior unknowns `(x, y) ∈ {1, 2, 3} × {1, 2}` and six stencil equations `(x₀, y₀) ∈ {0, 1, 2} × {0, 1}` in **row-major** order (`y` outer, `x` inner):
  $$(1, 1),\ (2, 1),\ (3, 1),\ (1, 2),\ (2, 2),\ (3, 2).$$
  In contrast, the Section 5 pseudocode (lines 725–741) loops over `i` (`x`-direction, `0` to `2`) in the outer loop and `j` (`y`-direction, `0` to `1`) in the inner loop when assembling `b` and scattering `elements = linsolve(T, b)` back into `F` (moreover, line 732 places `linsolve(T, b)` inside the `i`-loop rather than after it). Because `b` and `F` are traversed in **column-major** order (`x` outer, `y` inner) while `T` is assembled in **row-major** order (`y` outer, `x` inner), solving `T u = b_{\mathrm{col}}` solves a permuted system rather than the difference equation `P(δ₁, δ₂, δ₃) f = 0`. Consequently, the numerical entries printed for `F₁`–`F₄` in Section 4, Equations (23) and (25)–(27) (lines 535–578) — and the final reported value `f(1, 2, 4) = -0.7080` on line 582 (which also prints `(1, 2, 4)` rather than the requested query point `A = (2, 1, 4)` from line 432, whose entry in the printed `F₄` is `-0.7080`) — do not satisfy Equation (20).
- **Compiling Lean counterexample and diagnosis**:
  - `Papers.arxiv_2201_13308.DifferenceOperator.example_printed_layer1_not_solution` (`Papers/arxiv_2201_13308/WorkedExample.lean`) evaluates the exact Section 4 difference operator (Equation (17)) on the printed layer-1 matrix `F₁` (Equation (23), lines 535–540) and proves `|P(δ₁, δ₂, δ₃) f(1, 0, 0)| > 29` (exact residual `≈ -29.8101 ≠ 0`).
  - `Papers.arxiv_2201_13308.DifferenceOperator.example_transposed_rhs_reproduces_printed_layer1` (`Papers/arxiv_2201_13308/WorkedExample.lean`) proves that solving the exact matrix `T` against the column-major reindexed right-hand side `layerRhs3D ... 0 ∘ exampleColMajorIdx` reproduces all six printed interior entries of `F₁` (`-2.1249, -1.8591, -2.6440, -1.4028, -1.3917, -2.4811`) to 4 decimal places.
- **Formalized statement**: `Papers.arxiv_2201_13308.DifferenceOperator.blockToeplitz3D_mulVec_eq_layerRhs3D_iff` and `Papers.arxiv_2201_13308.DifferenceOperator.solveCauchy3D_isCauchySolution3D` (`Papers/arxiv_2201_13308/BlockToeplitzSolver.lean`) align the ordering of `layerRhs3D` with `blockToeplitz3D` (`y` outer, `x` inner) and solve once per `z`-layer. For the Section 4 example, `example_exact_layer1` through `example_exact_layer4` and `example_exact_A_value` / `example_exact_A_approx` (`Papers/arxiv_2201_13308/WorkedExample.lean`) establish the exact rational solution on all four layers, giving
  $$f(2, 1, 4) = -\frac{16227913257416858626652709175}{37200906988900807892470537284} \approx -0.4362$$
  (and `f(1, 2, 4) ≈ -1.4509`).

---

### 2. Diagonal Block Dimension `p = size(Q, 2)` vs. `n_x = B_x + 1 - b_x` and Loop Indexing in Section 5 (`sn-article.tex`, lines 613–723)

- **Source location**: `sn-article.tex` (`arXiv:2201.13308v1`), Section 5, lines 613–651, 658–684, 691–717, and 723 (also note line 694 prints `e ≤ 1` instead of `e ≥ 1` in the `POD` `while`-loop, which skips the subdiagonal fill for `β₁(2) ≥ 2` such as Section 4's `β₁(2) = 2`, and line 723 writes the 0-indexed `A(3)` instead of the 1-indexed `A₁(3)` as the upper limit of the layer loop).
- **Note**: Line 613 sets the Toeplitz block width to `p = size(Q, 2) = b_x + 1` and lines 649, 681, and 714 compute the number of block rows/columns as `sizeTblock / size(Q, 2)`. In the Section 4 example (`B_x = 4`, `b_x = 2`), the stencil width `b_x + 1 = 3` happens to coincide with the number of interior unknowns per `y`-row `n_x = B_x + 1 - b_x = 3`. In general, however, each Toeplitz block `T_k` has size `n_x × n_x` (with `n_x = size(F, 2) - size(Q, 2) + 1 = B_x + 1 - b_x`), and the total number of unknowns per layer is `sizeTblock = n_y · n_x` (`blockToeplitz3D_size_formula`), which need not even be divisible by `b_x + 1`.
- **Compiling Lean counterexample**: `Papers.arxiv_2201_13308.DifferenceOperator.erratum_section5_block_size_counterexample` (`Papers/arxiv_2201_13308/WorkedExample.lean`) exhibits valid parameters `B_x = 5`, `B_y = 3`, `b_x = 2`, `b_y = 2`, `(x_β, y_β, m) = (1, 1, 1)` with a strictly diagonally dominant operator (`IsTopLayerDiagDominant3D`, satisfying `b_x < B_x` and `b_y < B_y`), where `n_x = 4 ≠ 3 = b_x + 1` and `sizeTblock = 8` is not divisible by `b_x + 1 = 3`.
- **Formalized statement**: `toeplitzBlock3D`, `blockToeplitz3D`, and `blockToeplitz3D_size_formula` (`Papers/arxiv_2201_13308/BlockToeplitzSolver.lean`) construct `n_x × n_x` Toeplitz blocks `T_{dy}` assembled into an `(n_y · n_x) × (n_y · n_x)` block-Toeplitz matrix for all `b_x ≤ B_x` and `b_y ≤ B_y`.

---

### 3. Strict vs. Non-Strict Rejection Guard on Line 604 (`sn-article.tex`, Section 5, line 604)

- **Source location**: `sn-article.tex` (`arXiv:2201.13308v1`), Section 5, lines 603–607, compared against Section 2, Equation (10) (lines 234–236) and Section 3 (line 348).
- **Note**: Section 3 (line 348) specifies that the algorithm must verify Equation (10), namely the **strict** inequality
  $$\|c_{x_\beta y_\beta m}\| > \sum_{(\alpha_1, \alpha_2) \neq (x_\beta, y_\beta)} \|c_{\alpha_1 \alpha_2 m}\|,$$
  so the complementary rejection condition in the algorithm should be `≤` (rejecting both `<` and `=`). Line 604 instead writes `<`, so the equality case passes the guard without triggering an error even though Equation (10) fails.
- **Compiling Lean counterexample**: `Papers.arxiv_2201_13308.DifferenceOperator.erratum_section5_strict_dom_guard_counterexample` (`Papers/arxiv_2201_13308/WorkedExample.lean`) exhibits `c_{1,1,1} = c_{0,1,1} = 1` (with all other coefficients `0`), verifying that the standing assumption `c_{1,1,1} ≠ 0` (line 216) holds, the line-604 `<` rejection test fails to fire (`¬ (1 < 1)`), and yet `IsTopLayerDiagDominant3D 2 2 1 1 1 c` is false. (As proved in `blockToeplitz3D_isUnit_of_weakDiagDom`, under `c_{x_\beta, y_\beta, m} ≠ 0` and weak equality, the finite-parallelepiped matrix `blockToeplitz3D` nevertheless remains invertible via Taussky's theorem.)
- **Formalized statement**: `isTopLayerDiagDominant3D_iff_total_sub` (`Papers/arxiv_2201_13308/DifferenceOperator.lean`) and `blockToeplitz3D_det_ne_zero` / `existsUnique_cauchySolution3D` (`Papers/arxiv_2201_13308/BlockToeplitzSolver.lean`) enforce the strict inequality `∑ ‖c_{ix, iy, m}‖ - ‖c_{xβ, yβ, m}‖ < ‖c_{xβ, yβ, m}‖`, matching Equation (10), while `existsUnique_cauchySolution3D_of_weakDiagDom` documents the finite-box extension under weak dominance with `c_{x_\beta, y_\beta, m} ≠ 0`.

---

### 4. `n`-Dimensional Initial-Data Domain Repair and Stencil-Containment Convention (`sn-article.tex`, Section 2, lines 179–231)

- **Source location**: `sn-article.tex` (`arXiv:2201.13308v1`), Section 2, line 179 (`L = (Π_'x \ Π_'β,'m) × [0, x_n]`), Equation (3) (line 183), Equation (6) (line 206), and Equations (8)–(9) (lines 217–226).
- **Note**:
  1. **`n`-dimensional initial-data domain (`m_n ≤ t_n`)**: On line 179, the paper writes `L = (Π_'x \ Π_'β,'m) × [0, x_n]` for the general `n`-dimensional initial-data set, which omits the bottom-layer restriction `t_n ≥ m_n` from the subtracted interior region (whereas the 3D specialization on line 217 explicitly includes `z > m - 1`, i.e., `z ≥ m`, in `Π_β` so that layers `0 ≤ z < m` lie in `L = Π \ Π_β`). In `DifferenceOperator.interiorParallelepiped` and `DifferenceOperator.initialDataSet` (`Papers/arxiv_2201_13308/DifferenceOperator.lean`), we include `m (Fin.last n) ≤ t (Fin.last n) ≤ B (Fin.last n)` in `interiorParallelepiped`, aligning the general `n`-dimensional definition with the 3D specialization (`interior3D` / `initialDataSet3D`, where `z > m - 1` is written uniformly over `ℕ` as `m ≤ z`).
  2. **Stencil-containment domain (`eqDomain` / `eqDomain3D`)**: In Equations (3) and (8), the paper writes `P(δ) f(t) = g(t)` for `t ∈ Π`, implicitly restricting evaluation to base points whose shifted stencil `t + [0, m]` remains inside `Π` (matching Section 4's `6 × 6` system on `(x, y) ∈ {0, 1, 2} × {0, 1}` and Section 5's loop bounds `0 ≤ i ≤ B_x - b_x`, `0 ≤ j ≤ B_y - b_y`). Our formalization makes this stencil-containment domain explicit via `DifferenceOperator.eqDomain` (`t + m ≤ B`) and `DifferenceOperator.eqDomain3D` (`x + b_x ≤ B_x ∧ y + b_y ≤ B_y`).
  3. **Minor typographical omission in Equation (6)**: In Equation (6) (`P_j(δ₁, δ₂)`), the printed coefficient `c_{i_x i_y}` omits the layer index `j` present in Equations (5) and (7); `DifferenceOperator.sliceOp3D` uses `c ix iy j`.

## Source & Attribution

- **Title**: Solving the Cauchy problem for a three-dimensional difference equation in a parallelepiped
- **Authors / Creators**: Marina S. Apanovich, Alexander P. Lyapin, Konstantin V. Shadrin
- **Copyright**: Copyright © 2022 Marina S. Apanovich, Alexander P. Lyapin, and Konstantin V. Shadrin (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2201.13308v1> (`arXiv:2201.13308v1`, `math.CA`, `2022-01-09`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is, without warranties or representations of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2201_13308/`, `README.md`, and `Papers/arxiv_2201_13308.lean`) is an AI-generated Lean 4 formalization adapted from the source preprint. It translates the `n`-dimensional and three-dimensional polynomial difference operators, Cauchy problems in a parallelepiped, Apanovich's strict diagonal dominance solvability criterion, block-Toeplitz layer reduction, repaired layer-by-layer solver, and Section 4 worked example into Lean 4, and records domain clarifications and localized numerical/pseudocode discrepancies with compiling counterexamples in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2201_13308` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra axioms, and zero open-conjecture assumptions. All paper declarations are scoped inside `namespace Papers.arxiv_2201_13308.DifferenceOperator`.

The formalization covers all mathematical definitions, solvability theorems, block-Toeplitz algebraic reductions, exact recursive algorithm semantics, and worked-example calculations in `arXiv:2201.13308v1` (`sn-article.tex`, Sections 1–6):

1. **General `n`-dimensional and 3D Cauchy problems (`DifferenceOperator.lean`)**: Coordinate and multi-index shift operators, multi-index length, box-supported constant-coefficient polynomial difference operators, characteristic polynomials in `MvPolynomial`, last-coordinate decomposition, lattice parallelepipeds, interior unknown regions, initial-data sets `L = Π \ Π_β`, the 3D specialization (Equations (5)–(9)), Apanovich's strict top-layer diagonal dominance condition (Equation (10)), and the Section 3 Cartesian-to-matrix coordinate transformation.
2. **Block-Toeplitz reduction, unique solvability, and repaired layer solver (`BlockToeplitzSolver.lean`)**: Banded Toeplitz blocks `T_{dy}`, the `(ny · nx) × (ny · nx)` block-Toeplitz matrix `T`, strict row and column diagonal dominance under Equation (10), determinant nonvanishing and invertibility over any `NormedField` (plus finite-box weak-dominance invertibility under `c_{xβ, yβ, m} ≠ 0` via Taussky's theorem), exact equivalence between the difference equation on each layer and `T *ᵥ u = b`, the repaired recursive layer-by-layer solver `solveCauchy3D`, and a complete proof of Apanovich's existence and uniqueness theorem (`existsUnique_cauchySolution3D`).
3. **Section 4 worked example & formalization notes counterexamples (`WorkedExample.lean`)**: Complete instantiation of the Section 4 operator (Equation (17); `c_{111} = 80`, off-pivot norm sum `38 < 80`) and initial data (Equation (19)) on `B_x = 4`, `B_y = 3`, verification of the `6 × 6` block-Toeplitz matrix `T = [[T₀, T₁], [T₋₁, T₀]]` (Equations (21)–(22)), exact rational solutions on layers `z = 1, 2, 3, 4` (including `f(2, 1, 4) ≈ -0.4362`), and compiling counterexamples for the Section 4–5 discrepancies documented in `## Formalization Notes`.

Empirical MATLAB 2014 / Windows 7 wall-clock timing remarks (Section 5, line 594) and external illustrative figures (Figures 1–2, which depict the explicitly displayed matrices `C` and `F`) are outside the scope of deductive formalization.

## Module Overview

All declarations below reside in `namespace Papers.arxiv_2201_13308`.

| Module | Source correspondence (`sn-article.tex`) | Key declarations |
|:--- |:--- |:--- |
| [`arxiv_2201_13308.lean`](Papers/arxiv_2201_13308/) | Umbrella module | Re-exports all three sub-modules |
| [`DifferenceOperator.lean`](Papers/arxiv_2201_13308/DifferenceOperator.lean) | Sections 2–3 (Equations (1)–(10), lines 143–348) | `DifferenceOperator.shiftOp`, `DifferenceOperator.multiIndexNorm`, `DifferenceOperator.multiShiftOp`, `DifferenceOperator.multiShiftOp_eq_foldr_shiftOp`, `DifferenceOperator.eval`, `DifferenceOperator.charPoly`, `DifferenceOperator.eval_eq_sum_last`, `DifferenceOperator.IsCauchySolution`, `DifferenceOperator.eval3D`, `DifferenceOperator.charPoly3D`, `DifferenceOperator.IsCauchySolution3D`, `DifferenceOperator.IsTopLayerDiagDominant3D`, `DifferenceOperator.cartesianToMatrix` |
| [`BlockToeplitzSolver.lean`](Papers/arxiv_2201_13308/BlockToeplitzSolver.lean) | Sections 2, 3, 5 (Equation (10), lines 233–237, 329–348, 596–746) | `DifferenceOperator.toeplitzBlock3D`, `DifferenceOperator.blockToeplitz3D`, `DifferenceOperator.blockToeplitz3D_isStrictlyRowDiagDominant`, `DifferenceOperator.blockToeplitz3D_det_ne_zero`, `DifferenceOperator.blockToeplitz3D_isUnit_of_weakDiagDom`, `DifferenceOperator.layerRhs3D`, `DifferenceOperator.blockToeplitz3D_mulVec_eq_layerRhs3D_iff`, `DifferenceOperator.solveCauchy3D`, `DifferenceOperator.solveCauchy3D_isCauchySolution3D`, `DifferenceOperator.eq_solveCauchy3D_of_isCauchySolution3D`, `DifferenceOperator.existsUnique_cauchySolution3D`, `DifferenceOperator.existsUnique_cauchySolution3D_of_weakDiagDom`, `DifferenceOperator.blockToeplitz3D_size_formula` |
| [`WorkedExample.lean`](Papers/arxiv_2201_13308/WorkedExample.lean) | Sections 4–5 (Section 4, Equations (17)–(27), lines 357–746) | `DifferenceOperator.exampleCoeff`, `DifferenceOperator.exampleInit`, `DifferenceOperator.example_isTopLayerDiagDominant3D`, `DifferenceOperator.example_blockToeplitz3D_eq`, `DifferenceOperator.example_exact_layer1`–`example_exact_layer4`, `DifferenceOperator.example_exact_A_value`, `DifferenceOperator.example_printed_layer1_not_solution`, `DifferenceOperator.exampleColMajorIdx`, `DifferenceOperator.example_transposed_rhs_reproduces_printed_layer1`, `DifferenceOperator.erratum_section5_block_size_counterexample`, `DifferenceOperator.erratum_section5_strict_dom_guard_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2201_13308
```
