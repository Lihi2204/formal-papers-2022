# Tree-Based Adaptive Model Learning (`arXiv:2209.00122`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, classification-tree
subroutines, classic and incremental Kearns–Vazirani learning algorithms, correctness and
termination proofs, minimality results, and progress metric from Tiago Ferreira, Gerco van
Heerdt, and Alexandra Silva, *Tree-Based Adaptive Model Learning* (`arXiv:2209.00122`,
`main.tex`). All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with three compiled pseudocode/invariant discrepancies
documented in `## Formalization Notes` below alongside compiling counterexamples and sharp
repairs. Empirical LearnLib runtime benchmarks and plots in Section 4 and Appendix B are
outside formalization scope.

## Source & Attribution

- **Title**: *Tree-Based Adaptive Model Learning*
- **Author(s)**: Tiago Ferreira, Gerco van Heerdt, Alexandra Silva
- **Copyright**: Copyright © 2022 Tiago Ferreira, Gerco van Heerdt, Alexandra Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00122 (`arXiv:2209.00122v2`); DOI: https://doi.org/10.1007/978-3-031-15629-8_10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2209_00122` and are exported by
`Papers/arxiv_2209_00122.lean`.

- **`Papers/arxiv_2209_00122/Defs.lean`** — Minimal one-state DFAs `dfaTop` ($A_\top$) and
  `dfaBot` ($A_\bot$), `EquivalenceOracle`, `ClassificationTree`, all twelve Appendix A tree
  subroutines (`child`, `children`, `setChild`, `nodes`, `leaves`, `label`, `setLabel`,
  `outcome`, `parent`, `parentBFS`, `removeLeafPaper`, `removeLeaf`, `lca`, `split`), learning
  subroutines (`sift`, `buildHyp`, `buildHypDA`, `updateTreePaper`, `updateTree`,
  `minimizeTreePaper`, `minimizeTree`, `pruneSide`, `pruneWithRoot`), and the tree invariants
  `IsSeparating`, `RootIsNil`, `IsValidTree`, and `NodupLeaves`.
- **`Papers/arxiv_2209_00122/TreeProperties.lean`** — Separating-invariant properties,
  Myhill–Nerode leaf-count bounds (`IsSeparating.numLeaves_le_card_leftQuotient`,
  `IsSeparating.numLeaves_le_card_nerodeQuotient`, `IsSeparating.numLeaves_le_card_states`),
  Appendix A operation specifications (`NodupLeaves.split_eq_replaceLeaf`,
  `NodupLeaves.removeLeaf_eq_removeLeafPaper_of_parent_ne_root`, `NodupLeaves.lca_spec`,
  `NodupLeaves.sift_ne_at_lca`), `buildHyp` acceptance properties, and the `updateTree`
  validity and leaf-growth theorem (`IsValidTree.updateTree_spec`).
- **`Papers/arxiv_2209_00122/Pruning.lean`** — `removeLeaf` invariants, `minimizeTree`
  separating and Myhill–Nerode uniqueness theorems
  (`NodupLeaves.minimizeTree_isSeparating`, `NodupLeaves.minimizeTree_pairwise_not_nerode`),
  root preservation when both sides survive
  (`NodupLeaves.minimizeTree_isValidTree_of_surviving_leaves`), and unconditional validity and
  exact agreement of root-preserving pruning (`pruneWithRoot_isValidTree`,
  `NodupLeaves.pruneWithRoot_eq_minimizeTree`).
- **`Papers/arxiv_2209_00122/Algorithms.lean`** — `LearningResult`, `kvLoop`, Classic
  Kearns–Vazirani (`classicKVFuel`, `classicKV`), Incremental Kearns–Vazirani
  (`incrementalKVFuel`, `incrementalKV`), its root-preserving repair
  (`incrementalKVRepairedFuel`, `incrementalKVRepaired`), evolving-stream learning
  (`learnStream`), and termination, correctness, stabilization, and exact Myhill–Nerode
  minimality proofs (`kvLoop_terminates`, `classicKV_correct`, `classicKV_minimal_da`,
  `incrementalKVFuel_correct_of_rootIsNil`, `incrementalKV_correct_of_surviving_leaves`,
  `incrementalKVRepaired_correct`, `incrementalKVRepaired_minimal_da`,
  `incrementalKVRepairedFuel_eq_incrementalKVFuel`, `learnStream_correct`).
- **`Papers/arxiv_2209_00122/Progress.lean`** — Definition 1 geometric progress stream
  (`wordWeight`, `languageProgress`, `automatonProgress`, `progressStream`), summability and
  unit-sum theorem (`hasSum_wordWeight`), range proof (`progressStream_mem_Icc`),
  language-equality and complement characterizations (`automatonProgress_eq_one_iff`,
  `languageProgress_eq_zero_iff`), prefix-agreement lower bound
  (`languageProgress_ge_of_agree_lt`), and unit progress on learned streams
  (`progressStream_learnStream_eq_one`).
- **`Papers/arxiv_2209_00122/Counterexamples.lean`** — Concrete counterexamples under standard
  Lean axioms for the three source discrepancies documented below, plus joint non-vacuity
  witnesses (`repaired_incremental_witness`).

### Upstream Reuse

This formalization builds directly on canonical upstream automata and Myhill–Nerode carriers:

- `Mathlib.Computability.DFA` (`DFA`, `DFA.eval`, `DFA.accepts`, `Language.IsRegular`)
- `Mathlib.Computability.MyhillNerode` (`Language.leftQuotient`,
  `Language.IsRegular.finite_range_leftQuotient`, `Language.leftQuotient_accepts_apply`)
- `Cslib.Computability.Automata.DA.Basic` (`Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.Acceptor.language`)
- `Cslib.Computability.Languages.MyhillNerode` (`Language.NerodeCongruence`,
  `Language.NerodeQuotient`, `Language.NerodeCongruenceDA`,
  `Language.IsRegular.finite_nerodeQuotient`, `Language.dfa_num_state_ge`,
  `Language.dfa_num_state_min`, `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`)

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2: DFAs, $A_\top, A_\bot$, oracles (`main.tex:153-160`) | `DFA`, `dfaTop`, `dfaBot`, `EquivalenceOracle` |
| Section 2.1: Classification tree grammar (`main.tex:195-197`) | `ClassificationTree` |
| Subroutine 1 `sift` (`alg:sift`, `main.tex:205-215`) | `ClassificationTree.sift`, `ClassificationTree.sift_mem_leaves` |
| Subroutine 2 `buildHyp` (`alg:buildhyp`, `main.tex:222-242`) | `ClassificationTree.buildHyp`, `ClassificationTree.buildHypDA`, `RootIsNil.sift_mem_accept_iff` |
| Subroutine 3 `updateTree` (`alg:updatetree`, `main.tex:246-260`) | `ClassificationTree.updateTreePaper`, `ClassificationTree.updateTree`, `IsValidTree.updateTree_spec` |
| Algorithm 1 Classic Kearns–Vazirani (`alg:classickv`, `main.tex:285-302`) | `classicKVFuel`, `classicKV`, `classicKV_correct`, `classicKV_minimal_da` |
| Subroutine 4 `minimizeTree` (`alg:minimizetree`, `main.tex:327-341`) | `ClassificationTree.minimizeTreePaper`, `ClassificationTree.minimizeTree`, `NodupLeaves.minimizeTree_isSeparating`, `NodupLeaves.minimizeTree_pairwise_not_nerode` |
| Algorithm 2 Incremental Algorithm (`alg:incremental`, `main.tex:343-364`) | `incrementalKVFuel`, `incrementalKV`, `incrementalKVRepairedFuel`, `incrementalKVRepaired` |
| Section 3.1: Separating invariant & Myhill–Nerode bound (`main.tex:368-375`) | `ClassificationTree.IsSeparating`, `IsSeparating.numLeaves_le_card_leftQuotient`, `IsSeparating.numLeaves_le_card_nerodeQuotient`, `kvLoop_terminates`, `incrementalKVFuel_correct_of_rootIsNil`, `incrementalKVRepaired_correct` |
| Section 4, Definition 1: Progress stream (`main.tex:402-407`) | `wordWeight`, `languageProgress`, `automatonProgress`, `progressStream`, `progressStream_mem_Icc`, `automatonProgress_eq_one_iff` |
| Appendix A, Subroutines A.1–A.12 (`main.tex:539-689`) | `child`, `children`, `setChild`, `nodes`, `leaves`, `label`, `setLabel`, `outcome`, `parent`, `parentBFS`, `removeLeafPaper`, `removeLeaf`, `lca`, `split` |

## Formalization Notes

Three discrepancies between the compiled pseudocode/prose in `arXiv:2209.00122` (`main.tex`)
and the conditions needed for termination and correctness were identified during formalization.
Each is witnessed by a compiling counterexample theorem under standard Lean axioms in
`Papers/arxiv_2209_00122/Counterexamples.lean` and paired with a sharp repair:

1. **Loop upper bound in `updateTree` (Subroutine 3, `alg:updatetree`, `main.tex:252`):**
   Section 2 (`main.tex:149`) defines $w[i]$ for $0 \le i \le |w|$ as the length-$i$ prefix of
   $w$, while Subroutine 3 loops over $i \in [0 \dots \mathit{length}(c) - 1]$. On a shortest
   counterexample whose divergence occurs on its final transition, $s_i = \hat{s}_i$ holds for
   all $i < |c|$ and only $i = |c|$ separates them. In addition, line 255 writes
   $c_i \cdot \mathit{LCA}(\mathit{tree}, s_i, \hat{s}_i)$ where the classifier label
   $\mathit{label}(\mathit{LCA}(\dots))$ and the $i$-th (1-indexed) symbol of $c$ are intended.
   - *Counterexample:* `Papers.arxiv_2209_00122.updateTreePaper_misses_last_prefix` shows that
     on the valid 2-leaf tree `treeAA` for the 4-state DFA accepting $\{[a, a]\}$ and the
     length-2 counterexample $c = [a, a]$, `sift` agrees with `reach_H` at $i = 0, 1$, so
     literal `updateTreePaper` returns `treeAA` unchanged.
   - *Repair:* Extending the scan to $0 \le i \le |c|$ (`ClassificationTree.updateTree`) and
     extracting `label (lca ...)` restores leaf splitting for every counterexample of length
     $\ge 1$ (`ClassificationTree.IsValidTree.updateTree_spec`), proving termination,
     correctness, and minimality of Algorithm 1 (`classicKV_correct`, `classicKV_minimal_da`).

2. **Root-child removal in `removeLeaf` (Appendix A, Subroutine A.10, `alg:removeleaf`, `main.tex:665-667`):**
   Subroutine A.10 delegates leaf removal to
   `setChild(tree, parent(tree, node), outcome(tree, node), sibling)` where
   `node = parent(tree, l)`. When `l` is an immediate child of the root (`node = tree`),
   `parent(tree, tree)` and `outcome(tree, tree)` are both `null`, so `setChild` leaves `tree`
   unchanged instead of promoting `sibling` to the root.
   - *Counterexample:* `Papers.arxiv_2209_00122.removeLeafPaper_fails_on_root_child` shows that
     on `treeRootChild = Node ε (Leaf ε) (Leaf [a])` for the empty language, `removeLeafPaper`
     leaves `treeRootChild` unchanged and `minimizeTreePaper` fails to establish `IsSeparating`.
   - *Repair:* Promoting `sibling` to the root when `parent(tree, l) = tree`
     (`ClassificationTree.removeLeaf`) agrees with `removeLeafPaper` whenever `parent(tree, l)`
     is strictly below the root (`NodupLeaves.removeLeaf_eq_removeLeafPaper_of_parent_ne_root`)
     and ensures that `minimizeTree` always establishes the separating invariant and
     Myhill–Nerode distinctness of leaves (`NodupLeaves.minimizeTree_isSeparating`,
     `NodupLeaves.minimizeTree_pairwise_not_nerode`).

3. **Loss of root classifier $\varepsilon$ during `minimizeTree` in Algorithm 2 (Section 3, `alg:incremental`, `main.tex:343-375`):**
   Section 2.1 (`main.tex:219`) specifies that `buildHyp` marks the leaves of the $\top$-child
   of the root node as accepting because the root node has classifier $\varepsilon$. However,
   Algorithm 2 (`main.tex:353`) passes an existing tree directly to `minimizeTree` without
   preserving the root node `Node ε`, even though line 348 already computed `init = mq(ε)` and
   a distinguishing word `s = eq(init ? A_⊤ : A_⊥)`. If a mutation causes all leaves in one
   subtree of the root `Node ε` to fail their classification, `minimizeTree` deletes that entire
   subtree and removes the root `Node ε`. Section 3.1 (`main.tex:370-374`) states that the
   separating invariant alone implies that every counterexample of length $\ge 2$ increases the
   leaf count via `updateTree`; this fails once the root classifier $\varepsilon$ is lost.
   - *Counterexamples:* Starting from `treePrev`, the exact final minimal 3-leaf classification
     tree of the 3-state minimal DFA `dfaPrev`:
     - `Papers.arxiv_2209_00122.incremental_loses_root_and_stalls_on_len3_counterexample`
       mutates the target to the 5-state regular language $L_1 = \{[b], [a, a, a]\}$ (neither
       $\emptyset$ nor $A^*$). Then `tree₁ = minimizeTree treePrev mqMut` equals
       `Node [b] (Leaf [a]) (Leaf ε)`, which satisfies `IsSeparating L₁` (`main.tex:370`) yet
       violates `RootIsNil`. On the length-3 counterexample $c = [a, a, a]$, `sift` and
       `reach_H` agree at every prefix $0 \le i \le 3$, so `updateTree` performs no split.
     - `Papers.arxiv_2209_00122.incremental_stalls_for_every_counterexample` mutates the target
       to the 3-state regular language $L_1' = \{[b]\}$. Every counterexample word $w$ in
       $\mathcal{L}(H_1) \triangle L_1' = \{\varepsilon, [b]\}$ has `sift = reach_H` on all
       prefixes, so no equivalence oracle can advance Algorithm 2 past `tree₁`.
   - *Repairs:* We formalize both the conditional theorem for Algorithm 2 as written whenever
     `minimizeTree` retains a root classifier $\varepsilon$ (e.g., when at least one leaf on
     each side of the root survives pruning: `incrementalKVFuel_correct_of_rootIsNil`,
     `incrementalKV_correct_of_surviving_leaves`), and the unconditional root-preserving repair
     (`ClassificationTree.pruneWithRoot`, `incrementalKVRepaired`) that prunes the left and
     right subtrees of `Node ε` independently and substitutes the already-computed witnesses
     from line 348 only if a side becomes empty. The repaired algorithm coincides identically
     with Algorithm 2 whenever both sides survive pruning
     (`incrementalKVRepairedFuel_eq_incrementalKVFuel`) and terminates unconditionally with a
     minimal DFA for every regular language and every previous tree
     (`incrementalKVRepaired_correct`, `incrementalKVRepaired_minimal_da`, `learnStream_correct`).
