# Total Orders on Compact Metric Spaces and Covering Dimension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan Mitrofanov**, *Total orders on compact metric spaces and covering dimension* (`arXiv:2206.06099v1`).

## Source & Attribution

- **Title**: *Total orders on compact metric spaces and covering dimension*
- **Author(s)**: Ivan Mitrofanov (C.N.R.S., École Normale Supérieure, PSL Research University, France)
- **Copyright**: Copyright © 2022 Ivan Mitrofanov (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2206.06099](https://arxiv.org/abs/2206.06099) (`arXiv:2206.06099v1`, submitted 2022-05-30; arXiv math.MG)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2206_06099.lean` and `Papers/arxiv_2206_06099/*.lean`), together with `README.md` (including `README.md#formalization-notes`), constitute an AI-generated mathematical formalization adapted from `arXiv:2206.06099v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All definitions and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses:

- **Snakes, snake numbers, and `T`-convexity (`Defs.lean`)**: `ContainsSnake`, pairwise `snakeNumberPair`, global `snakeNumber` in `ℕ∞`, `IsTConvex`, `tConvexHull`, order/metric invariance lemmas, and `IsTConvex.exists_tripartition`.
- **Segment and circle (`SegmentAndCircle.lean`)**: `snakeNumber [0, 1] T = 1`, glued circle order `circleGluedOrder` with `snakeNumber Circle circleGluedOrder = 2` (and exact pairwise values `1`, `0`, `2`, `1`), and universal circle lower bound `2 ≤ snakeNumber Circle T` for every total order `T`.
- **Theorem A (`TheoremA.lean`)**: cut-boundary order lemma `exists_frontier_order_of_cut`, finite `T`-convex cover of `M \ B_r(x₀)` (`exists_fin_tConvex_cover_compl_ball`), and `snakeNumber M T ≤ s → HasSmallInductiveDimensionLE M s` / `HasCoveringDimLE M s` / `coveringDim M ≤ s` for compact metric spaces.
- **Theorem B (`TheoremB.lean`)**: finite open cover refinements with bounded diameter and local ball-intersection multiplicity at most `s + 1` (`exists_fin_open_cover_refinement`), coherent infinite refinement rays, lexicographic ordering, and `HasCoveringDimLE M s → ∃ T, snakeNumber M T ≤ 2 * s + 1`.
- **Main equivalence and fiber results (`MainTheorem.lean`)**: `coveringDim M < ⊤ ↔ ∃ T, snakeNumber M T < ⊤` (`theorem_main`), ordered Hurewicz Cantor-set fiber theorem (`hurewicz_cantorSet_strictMono`), alternating fiber proposition on closed subspaces of `ℝ` (`exists_alternating_fiber_of_isClosed_real`), and joint Theorem A / B bounds on `[0, 1]^k`.
- **Separable metric remarks (`SeparableRemarks.lean`)**: extension of Theorem B to arbitrary separable metric spaces (`theoremB_separable`), existence of an order with `snakeNumber M T ≤ 1` for every totally separated separable metric space (`exists_order_snakeNumber_le_one_of_totallySeparated`), and concrete witnesses on `ℚ` and `cantorSet`.

### Supporting General Dimension Theory and Historical Context

- General separable metrizable dimension coincidence (`ind = Ind = dim`), countable closed sum theorems for `ind` and `Ind`, and Hurewicz's finite-fiber theorem are proved under standard Lean axioms in [`PaperLib/Topology/Dimension/SeparableCoincidence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Dimension/SeparableCoincidence.lean) and [`PaperLib/Topology/Dimension/HurewiczFiniteFiber.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Dimension/HurewiczFiniteFiber.lean).
- **Concluding remarks (Section 5.3)**: The paper cites Mazurkiewicz (1927) for the existence of completely metrizable, separable, totally disconnected spaces of arbitrary dimension `n ≥ 1` (and infinite dimension), showing that compactness cannot be omitted in Theorem A or the main theorem; this classical construction, together with the open question asking for the exact minimal bound `s(n) ∈ {2n, 2n + 1}` for `n ≥ 2` (citing `arXiv:2109.12181` for lower bounds on products of tripods and `s(1) = 3`), is historical commentary rather than a theorem proved in the paper.

## Module Map

| Paper Section (`arXiv:2206.06099v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root export | [`Papers/arxiv_2206_06099.lean`](Papers/arxiv_2206_06099/) | Re-exports all six paper modules |
| §1 & §3 Core definitions | [`Defs.lean`](Papers/arxiv_2206_06099/Defs.lean) | `ContainsSnake`, `snakeNumberPair`, `snakeNumber`, `IsTConvex`, `tConvexHull`, `IsTConvex.exists_tripartition` |
| §2.1 Segment and circle | [`SegmentAndCircle.lean`](Papers/arxiv_2206_06099/SegmentAndCircle.lean) | `snakeNumber_unitInterval_eq_one`, `circleGluedOrder`, `snakeNumber_circleGluedOrder_eq_two`, `two_le_snakeNumber_circle` |
| §1 (`thm:A`) & §3 Proof of Theorem A | [`TheoremA.lean`](Papers/arxiv_2206_06099/TheoremA.lean) | `exists_frontier_order_of_cut_succ`, `exists_frontier_order_of_cut`, `exists_fin_tConvex_cover_compl_ball`, `theoremA_hasSmallInductiveDimensionLE`, `theoremA`, `theoremA_coveringDim` |
| §1 (`thm:B`) & §4 Proof of Theorem B | [`TheoremB.lean`](Papers/arxiv_2206_06099/TheoremB.lean) | `exists_fin_open_cover_refinement`, `theoremB`, `theoremB_coveringDim` |
| §1 Main theorem & fiber results | [`MainTheorem.lean`](Papers/arxiv_2206_06099/MainTheorem.lean) | `theorem_main`, `theorem_main_hasFiniteCoveringDim`, `hurewicz_cantorSet_strictMono`, `exists_alternating_fiber_of_isClosed_real`, `exists_order_snakeNumber_unitCube_pi_bounds` |
| §5 Concluding remarks | [`SeparableRemarks.lean`](Papers/arxiv_2206_06099/SeparableRemarks.lean) | `theoremB_separable`, `coveringDim_eq_zero_and_snakeNumber_of_compact_totallySeparated`, `exists_order_snakeNumber_le_one_of_totallySeparated`, `exists_order_snakeNumber_eq_one_rat`, `exists_order_snakeNumber_eq_one_cantorSet` |

See [Formalization Notes](#formalization-notes) for minor typographical and statement notes identified in `arXiv:2206.06099v1`.

## Formalization Notes

The following minor statement discrepancy was noted in the compiled LaTeX source (`main.tex`) of Ivan Mitrofanov, *Total orders on compact metric spaces and covering dimension* (`arXiv:2206.06099v1`, 2022-05-30). It does not affect the global snake number of the example or any of the main theorems.

### 1. Pairwise Snake Numbers in the Glued Circle Example (`Example \ref{ex:2}`)

- **Source location**: `arXiv:2206.06099v1`, Section 2.1, Example `\ref{ex:2}` (`main.tex`, lines 171–175).
- **Discrepancy**: Using the glued order $T$ on $S^1$ with $0 = 1 <_T x$ for all $x \in (0, 1)$ and $x <_T y$ for $0 < x < y < 1$, Example `\ref{ex:2}` states:
  > *"It is easy to see that if $0 < x, y < 1$, then $\mathrm{Snake}(x, y) = 1$, and $\mathrm{Snake}(0, x) = 2$, so $\mathrm{Snake}(S^1, T) = 2$."*

  By Definitions 1 and 2 (`main.tex`, lines 93–109), containment of a snake in $(U_1, U_2)$ is asymmetric in the two neighborhoods ($a_0 \in U_1$, $a_1 \in U_2$, $a_0 <_T a_1$):
  1. For distinct $x, y \in (0, 1)$, $\mathrm{Snake}_T(x, y) = 1$ holds when $x < y$, whereas when $y < x$ every small neighborhood of $x$ lies strictly $T$-above a small neighborhood of $y$, giving $\mathrm{Snake}_T(x, y) = 0$.
  2. For $0 < x < 1$, $\mathrm{Snake}_T(0, x) = 2$ holds for $(0, x)$, whereas the reversed pair has $\mathrm{Snake}_T(x, 0) = 1$.

  The global supremum $\mathrm{Snake}(S^1, T) = 2$ remains exact.
- **Lean witness**: `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_counterexample` (`Papers/arxiv_2206_06099/SegmentAndCircle.lean`) proves `snakeNumberPair circleGluedOrder (circlePoint (2 / 3)) (circlePoint (1 / 3)) = 0` at $x = 2/3$, $y = 1/3 \in (0, 1)$.
- **Repaired statements**: `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_circlePoint_lt` ($0 < x < y < 1 \Rightarrow \mathrm{Snake}_T(x, y) = 1$), `snakeNumberPair_circleGluedOrder_circlePoint_gt` ($0 < y < x < 1 \Rightarrow \mathrm{Snake}_T(x, y) = 0$), `snakeNumberPair_circleGluedOrder_one_circlePoint` ($\mathrm{Snake}_T(1, \mathrm{circlePoint}\,t) = 2$), `snakeNumberPair_circleGluedOrder_circlePoint_one` ($\mathrm{Snake}_T(\mathrm{circlePoint}\,t, 1) = 1$), and `snakeNumber_circleGluedOrder_eq_two` ($\mathrm{Snake}(S^1, T) = 2$).
