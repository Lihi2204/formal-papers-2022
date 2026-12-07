# Counting Power Domination Sets in Complete $m$-ary Trees (`arXiv:2201.09111`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified discrepancies and minor terminology clarifications encountered when formalizing *Counting Power Domination Sets in Complete m-ary Trees* (`arXiv:2201.09111`, compiled source `main.tex`). All main counting theorems (`Lemma 1`–`Lemma 4`, `Theorem 1`, `Probability Corollary`) hold as stated in the paper under standard Lean axioms; the items below concern an illustrative remark, a sequence index in Section 3, and one sentence in the proof of Lemma 3. All counterexamples and repairs compile under standard Lean axioms in [Errata.lean](Papers/arxiv_2201_09111/Errata.lean).

### 1. Remark 1 — Simultaneous Forcing Example (`main.tex`, lines 133–135)

- **Source statement**: Remark 1 in Section 1.2 states that a vertex may be forced by more than one vertex, giving as an example the 3-vertex path graph $G$ on $\{x, x', y\}$ with edges $\{x, y\}$ and $\{x', y\}$ and $S = \{x, x'\}$, claiming $x \xrightarrow{G,S} y$ and $x' \xrightarrow{G,S} y$.
- **Note**: By Definition 1, $\mathcal{P}_G^0(S) = N_G[S] = \{x, x', y\} = V(G)$, whereas Definition 2 (Forcing Pairs) requires $N_G(u) \setminus \mathcal{P}_G^k(S) = \{y\}$ for some $k \ge 0$ (which entails $y \notin \mathcal{P}_G^k(S)$). Since $y$ is already observed in $\mathcal{P}_G^0(S)$, neither $x$ nor $x'$ forces $y$.
- **Formal counterexample & repair ([Errata.lean](Papers/arxiv_2201_09111/Errata.lean))**:
  - `not_powerForces_of_mem_setClosedNeighborSet` proves generally for every simple graph $G$ and $S \subseteq V(G)$ that no vertex $y \in N_G[S]$ can be power-forced by any $x$.
  - `remark1_counterexample_pathGraph_three` formally verifies on `SimpleGraph.pathGraph 3` with $S = \{0, 2\}$ and $y = 1$ that `powerDomStep {0, 2} 0 = Set.univ` and neither `0` nor `2` power-forces `1`.
  - `simultaneous_powerForces_repair_pathGraph_five` records the minimal subdivision repair on `SimpleGraph.pathGraph 5` with $S = \{0, 4\}$, where $N[S] = \{0, 1, 3, 4\}$ leaves `2` unobserved and both `1` and `3` simultaneously power-force `2`.

### 2. Section 3 — Total-Count Sequence Lower Index (`main.tex`, lines 564–566)

- **Source statement**: In Section 3, lines 564–566 write
  $$\left\{\sum_k N(2, h, k)\right\}_{h \ge 1} = \{1, 7, 94, 19192, \ldots\}.$$
- **Note**: Starting at $h = 0$, the exact values of $\sum_k N(2, h, k)$ are $1, 7, 94, 19192, \ldots$, whereas starting at $h = 1$ yields $\{7, 94, 19192, \ldots\}$ (with $\sum_k N(2, 1, k) = 7 \ne 1$, corresponding to the empty-root subsets $\{r_0, r_1\}$, $\{r_0\}$, $\{r_1\}$ together with all $4$ subsets containing the root $r$ of $T_{2,1}$).
- **Formal verification ([Errata.lean](Papers/arxiv_2201_09111/Errata.lean))**:
  - `totalPowerDomCount_zero`, `totalHelpCount_odd`/`totalHelpCount_even`, `totalExitCount_odd`/`totalExitCount_even`, `totalPowerDomCount_even_eq`, and `totalPowerDomCount_odd_eq` derive exact recurrences for total counts over all subset cardinalities.
  - `totalPowerDomCount_two_sequence` proves `totalPowerDomCount 2 0 = 1`, `totalPowerDomCount 2 1 = 7`, `totalPowerDomCount 2 2 = 94`, and `totalPowerDomCount 2 3 = 19192`, and `section3_indexing_counterexample` records `totalPowerDomCount 2 1 ≠ 1 ∧ totalPowerDomCount 2 1 = 7`.

### 3. Lemma 3 Proof Clarification — Power Domination vs. Domination (`main.tex`, line 325)

- **Source passage**: In Case 1 of the proof of Lemma 3 (, line 325), the authors deduce that $r_i \xrightarrow{G, S \cup \{r\}} q_{i, j_i}$ for each $i \in [m]$ and conclude "so that $S \cup \{r\}$ is a dominating set for $G$".
- **Clarification**: The statement of Lemma 3 (`helpCount_two`, `exitCount_two`) is completely accurate. In Case 1, each omitted grandchild $q_{i, j_i}$ lies at distance $2$ from $r$ and has no neighbor in $S \cup \{r\}$ (since $r_i \notin S$ and $q_{i, j_i} \notin S$), so $S \cup \{r\}$ is a *power dominating* set for $T^+_{m,2}$ (and similarly $S \cup \{r'\}$ power-dominates $T^+_{m,2}$, making $S$ Type II), rather than a dominating set.
- **Formal witness ([Errata.lean](Papers/arxiv_2201_09111/Errata.lean))**: `lemma3Case1Set` and `lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet` exhibit the Case 1 set $\{r, q_{0,1}, q_{1,1}\}$ on `extCompleteMaryTree 2 2` and prove that it is not a dominating set while it is a power dominating set.

## Source & Attribution

- **Title**: *Counting Power Domination Sets in Complete m-ary Trees*
- **Author(s)**: Sviatlana Kniahnitskaya, Michele Ortiz, Olivia Ramirez, Katharine Shultis, Hays Whitlatch
- **Copyright**: Copyright © 2022 Sviatlana Kniahnitskaya, Michele Ortiz, Olivia Ramirez, Katharine Shultis, Hays Whitlatch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09111 (`arXiv:2201.09111v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, notations, observations, lemmas, propositions, Theorem 1, the Uniform Probability Corollary, Example 1 and Figure 2, and the partition-tree and dynamic-programming $2^{O(k)}$ complexity analysis from `main.tex` (`arXiv:2201.09111`, compiled lines 1–597). All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

Key highlights of the formalization:
- **Canonical shared carriers**: graph power domination (`SimpleGraph.powerDomStep`, `powerDomClosure`, `IsPowerDominatingSet`, `PowerForces`, `IsPowerForcingChain`, `powerDomNumber`, `powerDomCount`), complete and extended $m$-ary trees (`CompleteMaryVert`, `completeMaryTree`, `extCompleteMaryTree`), balanced-tree isomorphism (`SimpleGraph.IsTree.IsBalancedTree`), fixed-length integer partitions (`Nat.Partition.exactPartsCount`), and uniform probability measures (`MeasureTheory.Measure.uniformOfFinset`, `ProbabilityTheory.uniformOn`).
- **Generalization of Theorem 1**: `powerDomCount_completeMaryTree` proves the recursive counting formula for all $m \ge 2$ and $h \ge 1$ (strictly extending the paper's $h \ge 2$ hypothesis to $h = 1$), and `powerDomCount_of_isBalancedTree` transfers it across graph isomorphisms to any finite balanced $m$-ary tree.
- **Constructive evaluators and complexity**: computable dynamic-programming counters (`helpCountComp`, `exitCountComp`, `bracketSumComp`, `powerDomCountComp`) are verified against the specification counts (`helpCountComp_eq`, etc.), and the partition-tree recursion bound (`partitionRecSteps_lt_two_pow`) and operation-count bounds (`bracketEvalAlgCost_le_exp`, `powerDomRecAlgCost_le_exp`) are proved explicitly.
- **Documented source discrepancies**: two minor statement discrepancies (Remark 1's 3-vertex path forcing example and Section 3's total-count sequence indexing) and one proof wording clarification (Lemma 3 Case 1) are formally verified with constructive counterexamples and repairs in [Errata.lean](Papers/arxiv_2201_09111/Errata.lean) and documented in `## Formalization Notes`. Section 3's Questions 1–3 are open research problems posed by the authors rather than assertions to prove.

## Architecture & Module Map

### Shared Library Foundations (`PaperLib` & `Mathlib`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/PowerDomination/Basic.lean` | Power domination process (`powerDomStep`, `powerDomClosure`, `IsPowerDominatingSet`), `PowerForces`, `IsPowerForcingChain`, `powerDomNumber`, `powerDomCount`, `Iso` invariance, isolating-stem transfer, and concrete path witnesses |
| `PaperLib/Combinatorics/PowerDomination/CompleteMaryTree.lean` | `CompleteMaryVert`, `completeMaryTree` ($T_{m,h}$), `extCompleteMaryTree` ($T^+_{m,h}$), treehood, balanced-tree isomorphism, isolating subtree embeddings, and bijective branch-subset decompositions |
| `PaperLib/Combinatorics/Partition/Restricted.lean` | Fixed-length integer partitions (`Nat.Partition.exactPartsCount`) and `partitionWithPartEquiv` |
| `PaperLib/Combinatorics/SpectralGraph/BalancedTree.lean` | Canonical balanced trees (`balancedTree`) and `SimpleGraph.IsTree.IsBalancedTree` |

### Paper Formalization (`Papers.arxiv_2201_09111`)

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_2201_09111.lean](Papers/arxiv_2201_09111/) | Top-level module re-exporting all eight paper submodules |
| [Defs.lean](Papers/arxiv_2201_09111/Defs.lean) | Type I / II / 0 classification, $E_{m,h}^k$ and $H_{m,h}^k$, `ZerosPersist`, Observation 1, Lemma 2, and height-1 root remainder |
| [BracketComb.lean](Papers/arxiv_2201_09111/BracketComb.lean) | `monotonePairSum` bracket combinatorics, multiset-fiber multinomial equivalence, and `exactPartsCount_recurrence` |
| [Bracket.lean](Papers/arxiv_2201_09111/Bracket.lean) | `bracketSum`, branch-partition finsets, Lemma 1, and height-1 bracket identities |
| [StalledSubtrees.lean](Papers/arxiv_2201_09111/StalledSubtrees.lean) | Root neighborhoods, stalled-set subtree exclusions, and upward branch assembly |
| [Recurrence.lean](Papers/arxiv_2201_09111/Recurrence.lean) | Lemma 4 inductive proof, Lemma 3, and Corollary 2 |
| [MainTheorem.lean](Papers/arxiv_2201_09111/MainTheorem.lean) | Theorem 1, balanced-tree transfer, and Probability Corollary |
| [ExamplesAndComplexity.lean](Papers/arxiv_2201_09111/ExamplesAndComplexity.lean) | Example 1 ($N(2, 2, 4) = 33$), Figure 2 complement characterization, constructive evaluators, and $2^{O(k)}$ complexity |
| [Errata.lean](Papers/arxiv_2201_09111/Errata.lean) | Counterexamples and repairs for Remark 1, Lemma 3 Case 1, and Section 3 sequence indexing |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1.1 & Fig. 1 (, L66–117) | `CompleteMaryVert`, `completeMaryTree`, `extCompleteMaryTree`, `extMarySubtreeEmbed`, `marySubtreeEmbed` |
| Definition 1 (, L125–128) | `SimpleGraph.powerDomStep`, `powerDomClosure`, `IsPowerDominatingSet`, `powerDomNumber`, `powerDomCount` |
| Definition 2 (Forcing Pairs, L129–131) | `SimpleGraph.PowerForces`, `SimpleGraph.IsPowerForcingChain` |
| Remark 1 (L133–135) | `not_powerForces_of_mem_setClosedNeighborSet`, `remark1_counterexample_pathGraph_three`, `simultaneous_powerForces_repair_pathGraph_five` |
| Definition 3 (Type I / II / 0, $E_{m,h}^k$, $H_{m,h}^k$, L140–148) | `IsTypeI`, `IsTypeII`, `IsTypeZero`, `typeIFinsets`, `typeIIFinsets`, `exitCount`, `helpCount` |
| Notation 1 (, L152–156) | `SimpleGraph.powerDomClosure` |
| Proposition 1 (, L158–170) | `powerDomClosure_insert_none_insert_root`, `isPowerDominatingSet_extSubtree_of_ext`, `isPowerDominatingSet_subtree_of_complete`, `isTypeI_or_isTypeII_branch_of_ext`, `isTypeI_or_isTypeII_branch_of_complete` |
| Notation 2 (bracket notation, L182–187) | `monotonePairFinset`, `monotonePairSum`, `bracketSum` |
| Lemma 1 (, L189–200) | `card_extSubtreeBracketFinsets`, `card_extRootBracketFinsets`, `card_maryNoRootBracketFinsets`, `card_maryRootBracketFinsets` |
| Observation 1 ($H_{m,0}^k$, $E_{m,0}^k$, L202–219) | `isTypeI_zero_iff`, `isTypeII_zero_iff`, `helpCount_zero`, `exitCount_zero` |
| Lemma 2 (, L220–236) | `isTypeI_one_iff`, `isTypeII_one_iff`, `helpCount_one`, `exitCount_one` |
| Corollary 1 (L237–271) | `closedNeighborSet_root_sdiff_powerDomClosure_one`, `helpCount_one_eq_bracketSum`, `exitCount_one_eq_bracketSum` |
| Lemma 3 (, L273–342) | `helpCount_two`, `exitCount_two`, `lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet` |
| Corollary 2 (L343–355) | `closedNeighborSet_root_sdiff_powerDomClosure_two`, `helpCount_two`, `exitCount_two` |
| Lemma 4 (, L368–431) | `closedNeighborSet_root_sdiff_powerDomClosure_odd`, `closedNeighborSet_root_sdiff_powerDomClosure_even`, `helpCount_odd`, `helpCount_even`, `helpCount_recurrence`, `exitCount_odd`, `exitCount_even`, `exitCount_recurrence` |
| Theorem 1 (, L433–464) | `powerDomCount_completeMaryTree_even`, `powerDomCount_completeMaryTree_odd`, `powerDomCount_completeMaryTree`, `powerDomCount_of_isBalancedTree` |
| Probability Corollary (L466–468) | `card_completeMaryVert_eq_div`, `uniformOfFinset_isPowerDominatingSet_completeMaryTree`, `uniformOn_isPowerDominatingSet_completeMaryTree`, `uniformOfFinset_isPowerDominatingSet_completeMaryTree_real`, `uniformOfFinset_isPowerDominatingSet_completeMaryTree_recurrence`, `uniformOfFinset_isPowerDominatingSet_completeMaryTree_prob` |
| Example 1 & Figure 2 (L470–549) | `bracketSum_two_one_*`, `powerDomCount_completeMaryTree_two_two_four`, `prob_completeMaryTree_two_two_four`, `fig2BadSet`, `not_isPowerDominatingSet_fig2BadSet`, `powerDominatingSetsOfCard_completeMaryTree_two_two_four`, `powerDomCount_completeMaryTree_two_two_four_via_complement` |
| Complexity Analysis (L551–555) | `exactPartsCount_recurrence`, `partitionList`, `length_partitionList_eq_exactPartsCount`, `partitionRecSteps_lt_two_pow`, `card_partition_le_two_pow_pred`, `card_monotonePairFinset_eq_partitionList`, `card_monotonePairFinset_le`, `powerDomCountComp_eq`, `powerDomBracketCalls_le`, `bracketEvalAlgCost_le_exp`, `powerDomRecAlgCost_le_exp` |
| Section 3 Sequence Claim (L564–566) | `totalPowerDomCount_even_eq`, `totalPowerDomCount_odd_eq`, `totalPowerDomCount_two_sequence`, `section3_indexing_counterexample` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2201_09111'
```
