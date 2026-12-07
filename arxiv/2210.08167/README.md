# Combinations Without Specified Separations (`arXiv:2210.08167v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Combinations without specified separations*
- **Author(s)**: Michael A. Allen
- **Copyright**: Copyright © 2026 Michael A. Allen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08167 (`arXiv:2210.08167v3`, `2026-07-07`, `Comb_R1.tex`); DOI: https://doi.org/10.22049/CCO.2024.29370.1959; Communications in Combinatorics and Optimization, Vol.11, No.2, p.695-711 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and concrete examples of the compiled source `Comb_R1.tex` (`arXiv:2210.08167v3`, `2026-07-07`). Every theorem is proved strictly inside `namespace Papers.arxiv_2210_08167` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where `Comb_R1.tex` omits a guard or prints a shifted index (five statement discrepancies documented in [Formalization Notes](#formalization-notes) and disproved on genuine carriers in [`Errata.lean`](Papers/arxiv_2210_08167/Errata.lean)), the main recurrence and example theorems formalize the repaired statements alongside explicit counterexamples to the printed expressions. Note that Theorem 7 (`Comb_R1.tex:840–862`) was fixed by the author in `v3` from `4l` to `q + 1` shifts, and the earlier preprint sections on strongly restricted permutations and binary-word overlaps were split to `arXiv:2409.00624` in `v3`. The prose discussion in Section 5 (`Comb_R1.tex:967–995`) contains no formal theorem claims; an auxiliary board-size monotonicity lemma `sepFreeSubsets_mono_board` is included in [`Defs.lean`](Papers/arxiv_2210_08167/Defs.lean).

Canonical shared carriers reused from `Mathlib` and `PaperLib` include `PaperLib.Combinatorics.BoardTiling.{Basic,Counting}` (`Finpartition.boardTilings`, `Finpartition.boardTilingCount`), `SimpleGraph.indepSetFinset`, `PowerSeries`, `Finpartition`, and `Nat.fib`.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2210_08167/Defs.lean) | Core definitions (`IsSepFree`, `sepFreeSubsets`, `sepFreeKSubsets`, `sepFreeCount`, `sepFreeKCount`, `maxSep`, `allowedDiffs`, `allowedDiffList`, `IsWellBased`, `Comb`), Sec. 1 & Sec. 2 (`Q = ∅`), monotonicity |
| [`CombSetEquiv.lean`](Papers/arxiv_2210_08167/CombSetEquiv.lean) | Comb occupied cell masks, bijection `combEquivNonemptyPosSet` between combs and nonempty positive sets, first/last tooth formulas, well-based cardinality-3 classification |
| [`PathSchemes.lean`](Papers/arxiv_2210_08167/PathSchemes.lean) | Sec. 2 special cases (`Q = {1}` Kaplansky & `{1, 2}`-board tiling bijections, `Q = {1, …, q}`), path-scheme independent sets (`SimpleGraph.indepSetFinset`) |
| [`RestrictedTilings.lean`](Papers/arxiv_2210_08167/RestrictedTilings.lean) | Restricted-overlap comb tilings (`RestrictedOverlapTiling`), Theorem 1, Theorem 2, Lemma 1 (Equation `(1)` generating function), `(1, m - 1; j + 1)`-comb characterization |
| [`Metatiles.lean`](Papers/arxiv_2210_08167/Metatiles.lean) | Sec. 3 cuts, irreducible metatiles (`HasCut`, `IsMetatile`, `Metatile`), Lemma 2 characterizing finiteness (`gaps = [] ∨ q ≤ 2r`) |
| [`MetatileDigraph.lean`](Papers/arxiv_2210_08167/MetatileDigraph.lean) | Metatile generating digraph (`TileStep`, `MetatileState`, `combMask`, `nextState`, `IsFirstReturnWalk`, `stateCovered_nextState`), `(l, 1, r)`-comb examples |
| [`MetatileWalks.lean`](Papers/arxiv_2210_08167/MetatileWalks.lean) | Bijection `walkEquivMetatile` between first-return digraph walks and irreducible metatiles |
| [`TilingRecurrences.lean`](Papers/arxiv_2210_08167/TilingRecurrences.lean) | Metatile decomposition equivalence and Lemma 3 (Equations `(2a)` and `(2b)`) finite/bounded recurrence relations for `B_n` and `B_{n,k}` |
| [`TwoToothRecurrences.lean`](Papers/arxiv_2210_08167/TwoToothRecurrences.lean) | `(1, l)`-bonacci numbers (`Finpartition.boardTilingCount`), Theorem 3 two-tooth recurrences, and the post-Theorem-3 finite-metatile `2r ≥ q` remark |
| [`CommonNodePaths.lean`](Papers/arxiv_2210_08167/CommonNodePaths.lean) | Digraph walk traces, reachability from `0`, simple walks, cycle walks, inner/outer cycles, common nodes, common circuits, and finiteness |
| [`CommonNodeDecomposition.lean`](Papers/arxiv_2210_08167/CommonNodeDecomposition.lean) | Common-node walk decomposition `firstReturnWalkEquivCommonNode` and finite-set measure common-node criteria |
| [`CommonNodeAlgebra.lean`](Papers/arxiv_2210_08167/CommonNodeAlgebra.lean) | Multinomial Pascal identities and algebraic generating/recurrence reduction for Theorem 4 |
| [`CommonNodeBridge.lean`](Papers/arxiv_2210_08167/CommonNodeBridge.lean) | Complete proof of Theorem 4 (Equations `(3a)` and `(3b)`) via `firstReturnWalkEquivCommonNode` and `CommonNodeAlgebra` |
| [`WellBasedRecurrences.lean`](Papers/arxiv_2210_08167/WellBasedRecurrences.lean) | Digraph `sigmaState` API, Theorem 5 (Equations `(5a)` and `(5b)`), and Corollary 1 (Equation `(6)`) rational generating function over arbitrary commutative rings/fields |
| [`OneArcFamily.lean`](Papers/arxiv_2210_08167/OneArcFamily.lean) | `01^r` node, Lemma 4 (repaired), bitwise-OR shift equivalence, Theorem 6 (Equation `(7)`, repaired), Classes `(i)–(iv)`, `q ≤ 9` exhaustion, `a = 1` coincidence |
| [`FourLSubOneFamily.lean`](Papers/arxiv_2210_08167/FourLSubOneFamily.lean) | Common-node digraph at `01^{q - 2l}`, Theorem 7 (Equation `(8)`, `v3` `q + 1` formulation), case `(a)` specialization, and `q ≤ 9` examples |
| [`TwoShiftCommonNodeFamily.lean`](Papers/arxiv_2210_08167/TwoShiftCommonNodeFamily.lean) | Common-node digraph at `σ_1`, Theorem 8 (Equation `(9)`, repaired), case `(i)` specialization, and all 16 `q ≤ 8` examples |
| [`SpecialCommonNodeFamilies.lean`](Papers/arxiv_2210_08167/SpecialCommonNodeFamilies.lean) | End-of-Section-4 exhaustive classification (`all_allowedDiffs_card_le_two_covered`) covering all nonempty positive `Q` with `a = #(allowedDiffs Q) ≤ 2` |
| [`Examples.lean`](Papers/arxiv_2210_08167/Examples.lean) | Concrete `Comb_R1.tex` examples for `{1, 2, 4}` / `{1, 4}`, `{2}` (with repaired `B_{n-3,k-1}` / `S_{n-3,k-1}` indices), `{1, 3, 5}`, `{2, 4}`, and `{3}` |
| [`Errata.lean`](Papers/arxiv_2210_08167/Errata.lean) | Explicit genuine-carrier counterexamples proving all five compiled `Comb_R1.tex` discrepancies |

## Formalization Notes

This section records the mathematical statement discrepancies found in the compiled source `Comb_R1.tex` (`arXiv:2210.08167v3`, `2026-07-07`, Michael A. Allen, *Combinations without specified separations*, *Commun. Comb. Optim.* 11(2) (2026), 695–711). Every discrepancy below is witnessed by an explicit, compiling counterexample on genuine domain carriers in [`Errata.lean`](Papers/arxiv_2210_08167/Errata.lean), proved under standard Lean axioms.

### 1. Unguarded Kitaev–Valyuzhenich Characterization (`Comb_R1.tex:131–135`)

- **Compiled claim**: Section 1 summarizes Kitaev's characterization of a well-based sequence $q_1 < q_2 < \dots$ as requiring that for every $q_j > 1$ and every $\Delta \in \{1, \dots, q_j - 1\}$, there exists $q_i \in \mathcal{Q}$ with $q_j = q_i + \Delta$, omitting the guard $\Delta \notin \mathcal{Q}$.
- **Counterexample (`kitaev_unguarded_counterexample`)**: The set $\mathcal{Q} = \{1, 2, 4\}$ satisfies `IsWellBased {1, 2, 4}` (since $\mathbb{N}_4 \setminus \mathcal{Q} = \{3\}$ and $3 + 3 = 6 \notin \mathcal{Q}$), yet $q = 4 \in \mathcal{Q}$ and $\Delta = 1 \in \{1, 2, 3\}$ admit no $q' \in \mathcal{Q}$ with $4 = q' + 1$.
- **Repaired formalization**: `isWellBased_iff_kitaev` in [`Defs.lean`](Papers/arxiv_2210_08167/Defs.lean) restores the guard $\Delta \notin \mathcal{Q}$ (equivalently $\Delta \in \mathcal{Q} \lor q_j - \Delta \in \mathcal{Q}$ in `isWellBased_iff_mem_or_sub_mem`).

### 2. `{2}` Example Printed Shift `B_{n-2,k-1}` and `S_{n-2,k-1}` vs `B_{n-3,k-1}` and `S_{n-3,k-1}` (`Comb_R1.tex:468–473`)

- **Compiled claim**: For $\mathcal{Q} = \{2\}$ ($q = 2$, $l = 1$, $r = 1$), `Comb_R1.tex:471` prints $B_{n,k} = \delta_{n,0}\delta_{k,0} + B_{n-1,k} + B_{n-2,k-1} + B_{n-4,k-2}$ and `Comb_R1.tex:473` prints $S_{n,k} = \delta_{n,-2}\delta_{k,0} + S_{n-1,k} + S_{n-2,k-1} + S_{n-4,k-2}$, whereas Theorem 3 (`Comb_R1.tex:441–442`) gives the shift $n - q - 1 = n - 3$ rather than $n - 2$ (yielding $B_{n-3,k-1}$ and $S_{n-3,k-1}$).
- **Counterexample (`example_two_printed_counterexample`)**: For $\mathcal{Q} = \{2\}$ ($C$ is the $(1, 1, 1)$-comb with `C.firstTooth = 1`, `C.lastTooth = 1`, `maxSep {2} = 2`), the printed $B_{n,k}$ formula fails at $(n, k) = (2, 1)$ (`tilingKCount C 2 1 = 0`, whereas `printedB21 = 1` and `repairedB21 = 0`), and the printed $S_{n,k}$ formula fails both at $(n, k) = (0, 1)$ under $S_{n,k} = B_{n+2,k}$ (`tilingKCount C (0 + 2) 1 = 0` vs `printedS01 = 1`) and directly on `sepFreeKCount` at $(n, k) = (4, 2)$ (`sepFreeKCount {2} 4 2 = 4`, whereas `printedSep42 = 5` and `repairedSep42 = 4`).
- **Repaired formalization**: `example_two_tilingKCount_eq`, `example_two_shifted_sepFreeKCount_eq`, and `example_two_sepFreeKCount_eq` in [`Examples.lean`](Papers/arxiv_2210_08167/Examples.lean) formalize the true `B_{n-3,k-1}` and `S_{n-3,k-1}` recurrences.

### 3. Lemma 4(b) Missing `q > 2r + 1` (`Comb_R1.tex:742–748`)

- **Compiled claim**: Lemma 4(b) states that a 1-arc inner cycle containing the $01^r$ node exists if and only if either (a) $q = 2r + 1$ or (b) the final gap has unit width and the penultimate tooth has width at least $q - 2r - 1$, omitting the condition $q > 2r + 1$ in part (b) (which appears in the proof at line 758).
- **Counterexample (`lemma_1arc_unguarded_counterexample`)**: For $\mathcal{Q} = \{2\}$, the corresponding $(1, 1, 1)$-comb $C$ has `C.gaps = [1]`, `r = C.lastTooth = 1`, `q = maxSep {2} = 2 = 2r`, and penultimate tooth width $1 \ge q - 2r - 1$ (whether evaluated in $\mathbb{N}$ or $\mathbb{Z}$), yet placing a second comb at cell $1$ fills $\{0, 1, 2, 3\}$ with zero squares, every $2$-comb tiling of a $4$-board leaves zero squares, and `tilingKCount C 5 3 = 0`.
- **Repaired formalization**: `lemma_1arc_iff_cells` and `lemma_1arc` in [`OneArcFamily.lean`](Papers/arxiv_2210_08167/OneArcFamily.lean) include `2 * r + 1 < q` in disjunct (b).

### 4. Theorem 6 Bit-Shift `p_i - 1` vs `p_i` (`Comb_R1.tex:764–779`)

- **Compiled claim**: Theorem 6 requires $\theta \mid \lfloor \theta / 2^{p_i - 1} \rfloor$ to be all ones (for $i = 1, \dots, a - 1$, after discarding leading zeros), whereas shifting a comb placed at the $p_i$-th empty cell relative to the previous comb requires right-shifting $\theta$ by $p_i$ bits ($\theta \mid \lfloor \theta / 2^{p_i} \rfloor = 2^q - 1$, equivalently $d \in \mathcal{Q} \lor p_i + d \in \mathcal{Q}$ for all $d \in \{1, \dots, q\}$).
- **Counterexamples**:
  - `theorem_min1arc_false_positive`: $\mathcal{Q} = \{1, 3, 5, 6\}$ ($a = 2$, $p = [2, 4]$, $r = 2$, $q = 6 > 2r + 1$, $1 \le p_1 \le r$) satisfies the printed shift condition $\theta \mid \lfloor \theta / 2^{2 - 1} \rfloor = 2^6 - 1$ and fails the repaired shift condition ($2 \notin \mathcal{Q}$ and $2 + 2 = 4 \notin \mathcal{Q}$); at $(n, k) = (11, 3)$, `tilingKCount C 11 3 = 1` whereas the printed Equation `(7)` right-hand side evaluates to `0`.
  - `theorem_min1arc_false_negative`: $\mathcal{Q} = \{2, 4, 5\}$ (Class `(i)` of Theorem 6, $p_1 = 1$, $r = 2$, $q = 5 = 2r + 1$) fails the printed shift condition $\theta \mid \lfloor \theta / 2^{1 - 1} \rfloor = \theta \ne 2^5 - 1$ while satisfying the repaired shift $\theta \mid \lfloor \theta / 2^1 \rfloor = 2^5 - 1$.
- **Repaired formalization**: `bitwise_or_shift_eq_all_ones_iff`, `minOneArc_tilingKCount_eq`, `minOneArc_tilingCount_eq`, and `IsOneArcFamily` in [`OneArcFamily.lean`](Papers/arxiv_2210_08167/OneArcFamily.lean) use the shift $p_i$.

### 5. Theorem 8 Hardcoded `2l + 1` and `3l + 1` Shifts vs `q + 1` and `q + l + 1` (`Comb_R1.tex:894–912`)

- **Compiled claim**: Theorem 8 prints the common-circuit shifts as $n - 2l - 1$ and $n - 3l - 1$ in both case (i) ($q = 2l$) and case (ii) ($a = 2$, $q \ge 2l$, $q \ne 2l + r$), even though Figure 6 (`dgp2.eps`) labels the transition $C_{[q+1]}$. In case (ii), the common circuits have lengths $q + 1$ and $q + l + 1$, giving shifts $n - q - 1$ and $n - q - l - 1$.
- **Counterexample (`theorem_p2_counterexample`)**: $\mathcal{Q} = \{1, 3, 4, 6\}$ satisfies case (ii) ($l = 2$, $r = 1$, $a = 2$, $p = [2, 5]$, $q = 6 \ge 2l$, $q \ne 2l + r$), yet at $(n, k) = (5, 1)$, `tilingKCount C 5 1 = 0`, whereas the printed `2l + 1` right-hand side evaluates to `1` and the repaired `q + 1`, `q + l + 1` right-hand side evaluates to `0`.
- **Repaired formalization**: `theorem_p2_tilingKCount_eq`, `theorem_p2_tilingCount_eq`, and the case (i) specialization `theorem_p2_case_i_tilingKCount_eq` in [`TwoShiftCommonNodeFamily.lean`](Papers/arxiv_2210_08167/TwoShiftCommonNodeFamily.lean).
