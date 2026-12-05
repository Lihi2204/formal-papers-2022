# Four-Splitting CGM Parallel Algorithm for the Optimal Binary Search Tree Problem (`arXiv:2207.06083`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, correctness results,
complexity bounds, and formal complexity analysis of Zeutouo, Kengne Tchendji, and Myoupo,
*"Four-splitting based coarse-grained multicomputer parallel algorithm for the optimal binary search
tree problem"* (`arXiv:2207.06083`), built on `Cslib.Algorithms.Lean.OptimalBST` and
`Cslib.Algorithms.WordRAM.OptimalBST` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Four-splitting based coarse-grained multicomputer parallel algorithm for the optimal binary search tree problem*
- **Author(s)**: Jerry Lacmou Zeutouo, Vianney Kengne Tchendji, Jean Frederic Myoupo
- **Copyright**: Copyright © 2022 Jerry Lacmou Zeutouo, Vianney Kengne Tchendji, Jean Frederic Myoupo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06083 (`arXiv:2207.06083`); DOI: https://doi.org/10.1080/17445760.2022.2102168
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All mathematical definitions, algorithms, structural properties, correctness theorems, and
communication-round bounds in Sections 2–4 of `arXiv:2207.06083` are formalized under standard Lean
axioms, with one refuted worst-case complexity claim and one repaired edge-set boundary:

- **Proved**:
  - Equations (1)–(2), Section 2 worked example (`20, 26, 21, 18, 16`; optimum `16`), and upstream
    recalls of Algorithm 1 (Godbole) and Algorithm 2 (Knuth, including quadratic Word-RAM runtime)
    via `Cslib.Algorithms.Lean.OptimalBST` and `Cslib.Algorithms.WordRAM.OptimalBST`.
  - Section 3 dynamic graph $D_n$, reduced graph $D_n'$, and **Theorem 3.2 (Duality Theorem)** on
    the symmetric jump set matching `main.tex:235–236, 258–262` (with an explicit counterexample at
    $n = 2$ for the literal strict inequality `s < t` at `main.tex:226`).
  - Section 4.1–4.3 irregular $k$-fragmented partitioning ($f(p) = \lceil\sqrt{2p}\rceil$,
    $\theta(n, p)$, $\theta(n, p, l)$, nested dyadic grid), Remark 1 and all four Figure 5
    scenarios, four-splitting `(LL, LU, RL, RU)` dependency acyclicity, and cyclic snake-like
    processor mapping (load difference $\le 1$ block; at most $1$ block per processor per diagonal
    for $p \ge 4$).
  - **Algorithm 3** (`fourSplittingCGM`) and end-to-end DP table and optimal BST correctness
    (`agrees_fourSplittingCGMTable`, `fourSplittingCGM_eq_opt`, `isOptimal_fourSplittingCGM`).
  - **Theorem 4.1 (communication rounds)**: both the exact round count and the paper's closed-form
    formula $E$ satisfy $\le 24 k \sqrt{p}$ (`commRoundsExact_le`, `commRoundsPaperFormula_le`).
  - **Positive companions for Theorem 4.1 execution time**: the paper's algebraic series $D$
    satisfies $D \le 6 n^2 / \sqrt{p}$ uniformly in $k$ (`paperSeriesD_le`); any OBST instance
    whose Knuth windows are bounded by $W$ (including the strictly positive uniform distribution,
    where $W = 2$) executes in $\le 18 W (n + 1)^2 / \sqrt{p}$ parallel Knuth comparisons
    (`parallelKnuthTime_of_bounded_window`, `parallelKnuthTime_uniform_le`).
- **Refuted**:
  - **Theorem 4.1 (worst-case execution time $\mathcal{O}(n^2 / \sqrt{p})$)** and its intermediate
    per-subblock step (`main.tex:433`) are formally disproved under Algorithm 3's exact Knuth
    comparison-count model: the true worst-case parallel Knuth complexity is $\Theta(n^2)$
    independent of $p$ and $k$ (`theorem41_worstCase_executionTime_refuted`,
    `line433_subblock_bound_refuted`, matched by `parallelKnuthTime_le_two_mul_sq`).
- **Out of scope**: Section 5 (`main.tex:453–655`) reports empirical cluster timings on MPI/C
  hardware rather than mathematical theorems.

## Refuted Key Results

- **Theorem 4.1, worst-case execution-time bound $\mathcal{O}(n^2 / \sqrt{p})$**
  (`main.tex:420–422`, `arXiv:2207.06083`): disproved under all standing and local hypotheses by
  `Papers.arxiv_2207_06083.theorem41_worstCase_executionTime_refuted` (standard Lean axioms,
  witnessed on the strictly positive probability family `(advP n, advQ n)` proved valid by
  `Papers.arxiv_2207_06083.adv_isStrictOBSTProbDist` and jointly inhabited at `n = 31, p = 6,
  k = 2` by `Papers.arxiv_2207_06083.joint_nonvacuity_witness`).
- **Theorem 4.1 proof step, per-subblock time bound $\mathcal{O}(n^2 / (4^{l+1} p))$**
  (`main.tex:433`, `arXiv:2207.06083`): disproved under all standing and local hypotheses by
  `Papers.arxiv_2207_06083.line433_subblock_bound_refuted`.

Downstream results not formalized (depend on refuted Theorem 4.1): None (Sections 5–6 contain
empirical cluster benchmarks and conclusions, with no downstream theoretical claims).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2207_06083.lean](Papers/arxiv_2207_06083/) | Public top-level re-export of all 7 submodules. |
| [OBST.lean](Papers/arxiv_2207_06083/OBST.lean) | Equations (1)–(2), probability distributions, Section 2 example, upstream Godbole & Knuth recalls (`Cslib.Algorithms.Lean.OptimalBST`, `Cslib.Algorithms.WordRAM.OptimalBST`). |
| [DynamicGraph.lean](Papers/arxiv_2207_06083/DynamicGraph.lean) | Section 3 dynamic graph $D_n$, reduced graph $D_n'$, Theorem 3.2 (`duality_theorem`), and $n = 2$ counterexample for literal `s < t`. |
| [GridParams.lean](Papers/arxiv_2207_06083/GridParams.lean) | Sizing functions $f(p) = \lceil\sqrt{2p}\rceil$, $\theta(n, p)$, $\theta(n, p, l)$, real-ceiling identities, and nested dyadic grid `gridPt` / `gridIndex`. |
| [Partition.lean](Papers/arxiv_2207_06083/Partition.lean) | Irregular $k$-fragmented partition `PartBlock`, Remark 1, Figure 5 verification, `(LL, LU, RL, RU)` dependency acyclicity, row-0 diagonal uniqueness, and snake-like processor mapping. |
| [Algorithm.lean](Papers/arxiv_2207_06083/Algorithm.lean) | Algorithm 3 (`fourSplittingCGM`) and end-to-end correctness (`agrees_fourSplittingCGMTable`, `fourSplittingCGM_eq_opt`, `isOptimal_fourSplittingCGM`). |
| [Complexity.lean](Papers/arxiv_2207_06083/Complexity.lean) | Theorem 4.1 communication-round bounds (`commRoundsExact_le`, `commRoundsPaperFormula_le`), exact Knuth cost model, tight $2 n^2$ upper bound, paper series $D$, and bounded-window / uniform $\mathcal{O}(n^2 / \sqrt{p})$ positive companions. |
| [Refutation.lean](Papers/arxiv_2207_06083/Refutation.lean) | Adversarial strictly positive distribution `(advP, advQ)`, $\Omega(n^2)$ row-0 lower bound, refutations of Theorem 4.1 execution time and `main.tex:433`, and `joint_nonvacuity_witness`. |

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2207_06083.*`) | Status |
| :--- | :--- | :--- |
| Eq. (1)–(2), Section 2 (`main.tex:127–139`) | `IsOBSTProbDist`, `obstWeight`, `obstCost`, `obstDP`, `obstCost_eq_treeCost_add`, `obstDP_eq_optCost_add`, `isLeast_obstDP` | Proved |
| Section 2 worked example (`main.tex:114–125`) | `section2_example_costs` | Proved |
| Algorithm 1 — Godbole (`main.tex:143–163`) | `godboleAlgorithm`, `godbole_optimality` (via `Cslib.Algorithms.Lean.OptimalBST.plainBST`) | Proved |
| Algorithm 2 — Knuth (`main.tex:181–201`) | `knuthAlgorithm`, `knuth_monotonicity`, `knuth_optimality`, `knuth_window_sum_le`, `knuth_wordRAM_quadratic` | Proved |
| Definition 3.1 — $D_n$ (`main.tex:208–239`) | `DynVertex`, `DynEdge`, `DynPath`, `edgeWeight`, `pathWeight`, `isLeast_pathWeight`, `isLeast_reducedPathWeight` | Proved (symmetric jump set; see note) |
| Theorem 3.2 — Duality (`main.tex:258–260`) | `duality_theorem`, `duality_literal_jump_set_counterexample` | Repaired + counterexample |
| Section 4.1 sizing & partition (`main.tex:266–294`) | `fParam`, `theta`, `thetaLevel`, `PartBlock`, `existsUnique_block_of_cell`, `figure5_counts` | Proved |
| Remark 1 (`main.tex:295–304`) | `first_diag_LL_empty`, `totalDiagonals_succ`, `odd_fParam_peak_diagonal_count`, `figure5_counts` | Proved |
| Section 4.2 dependencies (`main.tex:306–342`) | `SubblockKind`, `existsUnique_subblock_of_cell`, `subblock_stepOrder_le_of_subinterval`, `ownerBlock_diag_le_of_subinterval` | Proved |
| Section 4.3 snake-like mapping (`main.tex:343–354`) | `blockProcessor`, `processorBlockCount`, `processor_load_diff_le_one`, `blocksOnDiag_length_le_p`, `section43_six_processor_example` | Proved |
| Algorithm 3 (`main.tex:406–418`) | `evalRect`, `evalBlock`, `evalDiag`, `fourSplittingCGMTable`, `fourSplittingCGM`, `agrees_fourSplittingCGMTable`, `fourSplittingCGM_eq_opt`, `isOptimal_fourSplittingCGM` | Proved |
| Theorem 4.1 — communication rounds (`main.tex:420–422, 443–449`) | `commRoundsExact`, `commRoundsPaperFormula`, `commRoundsExact_eq_paperFormula_add_one`, `commRoundsExact_le`, `commRoundsPaperFormula_le` | Proved |
| Theorem 4.1 — execution time (`main.tex:420–422, 433–440`) | `theorem41_worstCase_executionTime_refuted`, `line433_subblock_bound_refuted`, `parallelKnuthTime_le_two_mul_sq`, `paperSeriesD_le`, `parallelKnuthTime_of_bounded_window`, `parallelKnuthTime_uniform_le` | Refuted (worst case) + positive companions |

## Formalization Notes

1. **Theorem 4.1 worst-case execution time (`main.tex:420–422, 433`, `arXiv:2207.06083`)**:
   In the proof of Theorem 4.1 (`main.tex:433`), each level-$l$ subblock of side length
   $\Theta(n / (2^{l+1}\sqrt{p}))$ is charged $\mathcal{O}(n^2 / (4^{l+1} p))$ time when evaluated
   sequentially by Knuth's algorithm. However, Knuth's $\mathcal{O}(n^2)$ global bound comes from
   telescoping $\sum_i (\mathrm{Cut}[i+1, i+d] - \mathrm{Cut}[i, i+d-1] + 1) \le 2n$ across an
   *entire* matrix diagonal, not from bounding each cell's window by $\mathcal{O}(1)$. On an
   isolated subblock, individual cells can still have $\Omega(n)$-wide Knuth windows.
   Concretely, for every $n \ge 2$, the strictly positive probability distribution `(advP n, advQ n)`
   defined by $B = 4(n+1)^2$, $p_1 = B^{n+2}/Z$, $p_k = B^k/Z$ ($2 \le k \le n$), and $q_g = 1/Z$
   ($0 \le g \le n$) has unique optimal roots $\mathrm{Cut}[0, j] = 1$ ($1 \le j \le n$) and
   $\mathrm{Cut}[1, j] = j$ ($2 \le j \le n$). Consequently every cell $(0, j)$ ($2 \le j \le n$)
   in row $0$ scans a Knuth window of exact length $j$ (`knuthCellWork_adv_row_zero`). Since at
   most one block per diagonal intersects row $0$ (`row_zero_block_unique_on_diag`) and each block
   is evaluated sequentially on one processor, Algorithm 3 performs at least
   $\sum_{j=2}^n j = n(n+1)/2 - 1 = \Omega(n^2)$ parallel Knuth comparisons regardless of $p$ and
   $k$ (`parallelKnuthTime_adv_ge`), disproving the worst-case $\mathcal{O}(n^2 / \sqrt{p})$ claim
   even when restricted to strictly positive probability distributions and exact divisibility
   $2^k f(p) \mid (n + 1)$ (`theorem41_worstCase_executionTime_refuted`). Moreover, the corner
   block owning $(0, n)$ alone requires $\Omega(n^2 / (2^k \sqrt{p}))$ comparisons, disproving the
   per-subblock $\mathcal{O}(n^2 / (4^{k+1} p))$ step at `main.tex:433`
   (`line433_subblock_bound_refuted`). Matching this lower bound, `parallelKnuthTime_le_two_mul_sq`
   establishes the tight $\le 2 n^2$ upper bound for every quadrangle-inequality weight function.
   On the positive side, the paper's algebraic series $D$ (`main.tex:436–439`) does satisfy
   $D \le 6 n^2 / \sqrt{p}$ uniformly in $k$ (`paperSeriesD_le`), and any OBST instance whose
   Knuth windows are uniformly bounded by $W$ — exemplified by the strictly positive uniform
   distribution `(uniformP n, uniformQ n)` where $W = 2$ (`knuthCellWork_uniform_le_two`) — does
   achieve $\mathcal{O}(n^2 / \sqrt{p})$ parallel Knuth time (`parallelKnuthTime_of_bounded_window`,
   `parallelKnuthTime_uniform_le`).

2. **Definition 3.1 / Theorem 3.2 vertical jump boundary (`main.tex:225–226, 235–236, 258–262`,
   `arXiv:2207.06083`)**:
   In Definition 3.1 (`main.tex:225–226`), vertical jumps $(s, t) \Uparrow (i, t)$ are listed with
   strict inequality $0 \le i < s < t \le n$, whereas the weight assignment (`main.tex:236`)
   explicitly indexes vertical jumps $(k + 1, j) \Uparrow (i, j)$ for $0 \le i \le k < j \le n$
   (allowing $s = k + 1 = t$ when $k = j - 1$), Theorem 3.2 (`main.tex:259`) invokes the vertical
   jump $(k + 1, j) \Uparrow (i, j)$ for all $i < k < j$, and $D_n'$ (`main.tex:262`) removes
   horizontal jumps with $i = k < j$. Under the literal strict bound $s < t$ at `main.tex:226`,
   Theorem 3.2 fails already at $n = 2$ with $(i, k, j) = (0, 1, 2)$ because the dual jump
   $(2, 2) \Uparrow (0, 2)$ is omitted (`duality_literal_jump_set_counterexample`, witnessed by a
   strictly positive probability distribution). With the symmetric jump set ($i \le k < j$,
   matching `main.tex:236`, Theorem 3.2, and $D_n'$), both the shortest-path equivalence
   (`isLeast_pathWeight`, `isLeast_reducedPathWeight`) and Theorem 3.2 (`duality_theorem`) hold in
   full generality.

3. **Communication-round formula $E$ (`main.tex:446`, `arXiv:2207.06083`)**:
   At the final fragmentation level $l = k$, the $2\lceil f(p)/2\rceil \times 2\lceil f(p)/2\rceil$
   grid spans $2\lceil f(p)/2\rceil + 1 = f(p) + (f(p) \bmod 2) + 1$ diagonals (including the
   transition diagonal from level $k - 1$), matching `totalDiagonals p k = f(p) + k(\lceil f(p)/2\rceil + 1)`
   (`main.tex:357`). Consequently `commRoundsExact p k = commRoundsPaperFormula p k + 1` for all
   $p \ge 1, k \ge 1$ (`commRoundsExact_eq_paperFormula_add_one`), and both satisfy the stated
   $\mathcal{O}(k\sqrt{p})$ upper bound (`≤ 24 k √p`, proved by `commRoundsExact_le` and
   `commRoundsPaperFormula_le`).
