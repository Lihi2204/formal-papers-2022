# Hierarchical Decompositions of Implicational Bases (`arXiv:2202.05536`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lhouari Nourine and Simon Vilmin, *"Hierarchical decompositions of
implicational bases for the enumeration of meet-irreducible elements"*, `arXiv:2202.05536`
(`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023).

## Formalization Notes

The notes below record minor statement and example discrepancies encountered while formalizing
Lhouari Nourine and Simon Vilmin, *"Hierarchical decompositions of implicational bases for the
enumeration of meet-irreducible elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`,
*Theoretical Computer Science*, 2023, staged in `arxiv.tex`). Each
item below is accompanied by a machine-checked counterexample on the paper's finite closure-system
and implicational-base carriers satisfying all standing assumptions, together with the verified
amended statement.

### 1. Omission of `{3}` among the meet-irreducible elements in Example 1

- **Source location**: `arxiv.tex`, Section 2, Example 1 (line 753 and Figure 2).
- **Source text**: For $V = \{1, 2, 3, 4\}$ and $\Sigma = \{12 \to 3, 23 \to 4, 4 \to 1\}$, line
  753 states *"The meet-irreducible elements of $\mathcal{C}$ are $2, 14, 13$ and $134$."*
- **Note**: The associated standard closure system has eight closed sets
  $\mathcal{C} = \{\emptyset, \{1\}, \{2\}, \{3\}, \{1, 3\}, \{1, 4\}, \{1, 3, 4\}, \{1, 2, 3, 4\}\}$.
  In $(\mathcal{C}, \subseteq)$, the closed set $\{3\}$ has strict closed supersets $\{1, 3\}$,
  $\{1, 3, 4\}$, and $\{1, 2, 3, 4\}$, so $\{1, 3\}$ is its unique upper cover and $\{3\}$ is also
  meet-irreducible (equivalently, the intersection of the listed supersets of $\{3\}$ in
  $\{\{2\}, \{1, 4\}, \{1, 3\}, \{1, 3, 4\}\}$ is $\{1, 3\} \neq \{3\}$).
- **Lean verification** (`Papers/arxiv_2202_05536/ImplicationalBase.lean`):
  - Standing-assumption checks: `ClosureSystem.exampleIntroBase_isStandardBase`,
    `ClosureSystem.exampleIntroBase_closureSystem_isStandard`.
  - Counterexample: `ClosureSystem.mem_meetIrreds_three_exampleIntroBase` and
    `ClosureSystem.exampleIntroBase_meetIrreds_ne`.
  - Amended identity: `ClosureSystem.exampleIntroBase_meetIrreds`
    (`exampleIntroBase.closureSystem.meetIrreds = {{2}, {3}, {1, 4}, {1, 3}, {1, 3, 4}}`).

### 2. Typographical `{3}` for `{6}` in Example 9

- **Source location**: `arxiv.tex`, Section 2.3, Example 9 (line 1478).
- **Source text**: For $V = \{1, 2, 3, 4, 5, 6\}$ and
  $\Sigma = \{45 \to 1, 12 \to 3, 23 \to 1, 13 \to 2, 3 \to 6, 1 \to 4\}$, line 1478 writes *"its
  premise-connected components are $\{4, 5\}$, $\{1, 2, 3\}$ and $\{3\}$."*
- **Note**: Vertex $3$ already belongs to the premise-connected component
  $\{1, 2, 3\}$, whereas vertex $6 \in V$ appears in no multi-element premise (consistent with leaf
  $6$ on the right of Figure 9). Thus $\{3\}$ is not a
  premise-connected component and the third premise-connected component is the singleton $\{6\}$.
- **Lean verification** (`Papers/arxiv_2202_05536/HFactorDecomposition.lean`):
  - Standing-assumption checks: `ImplicationalBase.exampleHFactorsBase_isStandardBase`,
    `ImplicationalBase.exampleHFactorsBase_isLoopFree`,
    `ImplicationalBase.exampleHFactorsBase_closureSystem_isStandard`.
  - Counterexample: `ImplicationalBase.three_notMem_exampleHFactorsBase_premiseComponents` and
    `ImplicationalBase.exampleHFactorsBase_premiseComponents_ne`.
  - Amended identity: `ImplicationalBase.exampleHFactorsBase_premiseComponents`
    (`exampleHFactorsBase.premiseComponents = {{4, 5}, {1, 2, 3}, {6}}`).

### 3. Extensions of `{6}` vs. extension traces in the Section 3.1 running example

- **Source location**: `arxiv.tex`, Section 3.1, Running
  example (line 2217).
- **Source text**: For $V = \{1, 2, 3, 4, 5, 6\}$, $V_1 = \{1, 2, 3\}$, $V_2 = \{4, 5, 6\}$, and
  $\Sigma = \{12 \to 3, 13 \to 4, 23 \to 5, 2 \to 4, 1 \to 5, 5 \to 6, 4 \to 6\}$, line 2217
  writes *"For instance, the extensions of $6$ are $\emptyset$ and $36$."*
- **Note**: By definition (`arxiv.tex`, lines 1847–1859), an extension
  $C \in \mathrm{Ext}(C_2)$ satisfies $C \in \mathcal{C}$ and $C \cap V_2 = C_2$. Since
  $\emptyset \cap \{4, 5, 6\} = \emptyset \neq \{6\}$, the extensions of $\{6\}$ in $\mathcal{C}$
  are $\{6\}$ and $\{3, 6\}$ (as depicted in Figure 16), whose traces
  on $V_1$ are $\mathrm{Ext}(\{6\}) : V_1 = \{\emptyset, \{3\}\}$.
- **Lean verification** (`Papers/arxiv_2202_05536/AcyclicSplits.lean`):
  - Standing-assumption checks: `runningBase_isStandardBase`, `runningBase_isAcyclic`,
    `runningBase_closureSystem_isStandard`, `runningBase_isAcyclicSplit`.
  - Counterexample: `empty_notMem_runningBase_extensions_six` and
    `runningBase_extensions_six_ne`.
  - Amended identities: `runningBase_extensions_six`
    (`runningBase.closureSystem.extensions runningV₂ {6} = {{6}, {3, 6}}`) and
    `runningBase_extTrace_six`
    (`runningBase.closureSystem.extTrace runningV₁ runningV₂ {6} = {∅, {3}}`).

### 4. Topological-cut condition on strongly connected components in Section 3.3

- **Source location**: `arxiv.tex`, Section 3.3, bulleted
  acyclic-split recognition procedure (lines 2689–2693).
- **Source text**: Lines 2689–2693 state that in the directed graph on premise-connected
  components, *"an acyclic split exists if and only if there are at least two strongly connected
  components, and each non-trivial bipartition of the strongly connected components will represent
  an acyclic split."*
- **Note**: While the existence criterion (`HasAcyclicSplit` iff there are at
  least two strongly connected components) holds for every standard implicational base (since any
  sink strongly connected component $S$ yields the acyclic split $(V \setminus S, S)$), an
  arbitrary non-trivial bipartition of the strongly connected components need not be an acyclic
  split when the condensation DAG has length at least $2$. Specifically, over $V = \{1, 2, 3\}$
  with standard acyclic base $\Sigma = \{1 \to 2, 2 \to 3\}$, the three singleton
  premise-connected components $\{1\}$, $\{2\}$, $\{3\}$ form three distinct strongly connected
  components, and the bipartition $(\{1, 3\}, \{2\})$ is a split of $\Sigma$ that is not acyclic in
  either orientation ($1 \to 2$ crosses $\{1, 3\} \to \{2\}$ while $2 \to 3$ crosses
  $\{2\} \to \{1, 3\}$). A bipartition $(V_1, V_2)$ of $V$ is an acyclic split if and only if $V_1$
  is the vertex union of a non-empty proper downward-closed (initial) family of strongly connected
  components in the condensation order.
- **Lean verification** (`Papers/arxiv_2202_05536/AcyclicRecognition.lean`):
  - Standing-assumption checks: `ImplicationalBase.sccCounterexampleBase_isStandardBase`,
    `ImplicationalBase.sccCounterexampleBase_isLoopFree`,
    `ImplicationalBase.sccCounterexampleBase_isAcyclic`,
    `ImplicationalBase.sccCounterexampleBase_closureSystem_isStandard`.
  - Counterexample: `ImplicationalBase.card_sccCounterexampleBase_scc` (`= 3`),
    `ImplicationalBase.sccCounterexampleBase_isSplit_one_three_two`, and
    `ImplicationalBase.not_isAcyclicSplit_sccCounterexampleBase_one_three_two`.
  - Repaired characterizations: `ImplicationalBase.isAcyclicSplit_iff_exists_lower_scc_cut` and
    `ImplicationalBase.hasAcyclicSplit_iff_two_le_card_scc`.

## Source & Attribution

- **Title**: *Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible elements*
- **Author(s)**: Lhouari Nourine, Simon Vilmin
- **Copyright**: Copyright © 2023 Lhouari Nourine, Simon Vilmin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05536 (`arXiv:2202.05536`, `arXiv:2202.05536v2`); DOI: https://doi.org/10.1016/j.tcs.2023.114030; *Theoretical Computer Science*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, propositions, theorems, corollaries, and worked examples of
`arXiv:2202.05536v2` (`arxiv.tex`) are formalized inside
`namespace Papers.arxiv_2202_05536` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or conditional conjecture hypotheses.
Both external algorithmic ingredients used in the paper's complexity theorems — Tarjan's
inverse-Ackermann amortized complexity bound for Union-Find with union by rank and path compression
(`PaperLib.Data.DisjointSet.Potential`) and the Fredman--Khachiyan output-quasipolynomial
hypergraph dualization algorithm (`PaperLib.Combinatorics.Hypergraph.Dualization`) — are proved
from first principles under standard Lean axioms. The three research questions posed in Section 4
(`arxiv.tex`, Questions 1–3) are open discussion problems not assumed by any theorem in the paper.
Minor statement and example discrepancies identified during formalization are documented with
machine-checked counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2202_05536/`)

- `Papers/arxiv_2202_05536.lean`: top-level public umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2202_05536/ClosureSystem.lean` (Section 2 preliminaries & Section 3.2 Proposition 7):
  finite closure systems `ClosureSystem V`, closure lattice `Elem`,
  closure operator correspondence `ClosureSystem.equivClosureOperator` with `ClosureOperator`,
  traces, covering relations `ClosureSystem.Covers` (`⋖`), order ideals and filters,
  meet-irreducible elements `ClosureSystem.IsMeetIrred` (`InfIrred`) and intersection recovery
  `ClosureSystem.eq_fold_inter_meetIrredsAbove`, standard/Boolean/distributive closure systems,
  non-trivial bipartitions, direct products `ClosureSystem.prod`, and the direct-product
  meet-irreducible characterization `ClosureSystem.meetIrreds_prod`.
- `Papers/arxiv_2202_05536/ImplicationalBase.lean` (Section 2 preliminaries & Example 1):
  unit implications `Implication`, general implications `GenImplication` and unit-expansion
  `GenImplication.unitExpand`, finite implicational bases `ImplicationalBase`, forward-chaining
  closure `ImplicationalBase.forwardChain_eq_closure`, canonical bases
  `ClosureSystem.canonicalBase`, restricted and bipartite sub-bases, directed implication paths and
  acyclicity `ImplicationalBase.IsAcyclic`, acyclic convex geometries
  `ClosureSystem.IsAcyclicConvexGeometry`, and Example 1 (`ClosureSystem.exampleIntroBase`).
- `Papers/arxiv_2202_05536/Splits.lean` (Section 2.1 & Section 2.4 Theorem 3):
  split operation `ImplicationalBase.IsSplit` (Definition 1),
  three-way rule partition, premise-paths and premise-connected components bridged to
  `SimpleGraph`, Proposition 1
  (`ImplicationalBase.hasSplit_iff_not_isPremiseConnected`), Section 2.1 examples, closure-system
  split product/trace decomposition (`ImplicationalBase.IsSplit.closed_subset_prod`,
  `ImplicationalBase.IsSplit.closed_eq_prod_of_bipartite_eq_empty`,
  `ImplicationalBase.IsSplit.trace_closed_eq_of_bipartite_premise_subset_left`), and the
  parametric $3k + 4$ vs. $2^k$ exponential blow-up family `ImplicationalBase.expBlowupBase`.
- `Papers/arxiv_2202_05536/DecompositionTree.lean` (Section 2.2): full rooted binary trees
  `FullBinTree`, $\Sigma$-trees `ImplicationalBase.IsSigmaTree` (Definition 2),
  H-decomposability, Proposition 2
  (`ImplicationalBase.IsHDecomposable.not_isPremiseConnected`), tree pruning and hereditary
  H-decomposability (`ImplicationalBase.IsHDecomposable.restrict`, Proposition 3),
  Theorem 1
  (`ImplicationalBase.isHDecomposable_iff_restrict_isPremiseComponent`), Algorithm 1
  (`ImplicationalBase.buildTree`), and Theorem 2
  (`ImplicationalBase.buildTree_sound`, `ImplicationalBase.buildTree_isSome_iff`,
  `ImplicationalBase.IsSigmaTree.space_le`, `ImplicationalBase.buildTree_steps_le`).
- `Papers/arxiv_2202_05536/HFactorDecomposition.lean` (Section 2.3 & Section 2.4 Corollary 1):
  irreducible H-factors, Algorithm 2
  (`ImplicationalBase.hBuildTree`, `ImplicationalBase.isHFactorTree_hBuildTree`), Proposition 4
  (`ImplicationalBase.IsHFactorTree.leafFactorSet_eq`,
  `ImplicationalBase.IsHFactorTree.numLeaves_eq`), Example 9, Corollary 1
  (`ImplicationalBase.IsHFactorTree.closed_subset_hFactorProdClosureSystem`,
  `ImplicationalBase.hFactorSubdirectEmbedding_injective`), and subdirect irreducibility comparisons
  via `LatticeCon` on $M_3$, $\{13 \to 2, 23 \to 1\}$, the two-element chain, and $N_5$.
- `Papers/arxiv_2202_05536/AcyclicSplits.lean` (Section 3.1): acyclic splits of implicational bases
  (`ImplicationalBase.IsAcyclicSplit`) and closure systems (`ClosureSystem.IsAcyclicSplit`),
  extensions `ClosureSystem.extensions` and extension traces `ClosureSystem.extTrace`, Proposition 5
  (`ImplicationalBase.IsAcyclicSplit.union_mem_extensions_iff`), Proposition 6
  (`ImplicationalBase.IsAcyclicSplit.union_mem_extensions_of_subset`), Lemma 1
  (`ImplicationalBase.IsAcyclicSplit.extTrace_mono`), Corollary 2
  (`ClosureSystem.IsAcyclicSplit.covers_union_of_covers_right`), Theorem 4
  (`ClosureSystem.isAcyclicSplit_iff_extTrace_mono`), and the
  Section 3 running example.
- `Papers/arxiv_2202_05536/MeetIrreducibles.lean` (Section 3.2 & Section 4 examples): maximal
  extensions `ClosureSystem.maxExt`, Lemma 2
  (`ClosureSystem.IsAcyclicSplit.union_notMem_meetIrreds_of_notMem_maxExt`), Lemma 3
  (`ClosureSystem.IsAcyclicSplit.notMem_meetIrreds_of_mem_extensions_of_notMem_meetIrreds`),
  Theorem 5 (`ClosureSystem.IsAcyclicSplit.meetIrreds_eq`,
  `ClosureSystem.IsAcyclicSplit.add_card_meetIrreds_le`), Corollary 3
  (`ClosureSystem.isAcyclicSplit_iff_extTrace_mono_meetIrredsAbove`), Duquenne--Guigues canonical
  bases `ClosureSystem.duquenneGuiguesBase`, and all three Section 4 counterexamples.
- `Papers/arxiv_2202_05536/AcyclicRecognition.lean` (Section 3.3 borders & recognition): positive
  and negative antichain borders (`ClosureSystem.IsDualAntichains`, `ClosureSystem.posBorder`,
  `ClosureSystem.negBorder`), Proposition 8
  (`ImplicationalBase.IsAcyclicSplit.minSubsets_sdiff_extTrace_eq_minSubsets_extNegGenerators`),
  premise-component digraph `ImplicationalBase.premiseComponentDigraph` with `Digraph.SCC`,
  topological-cut characterization `ImplicationalBase.isAcyclicSplit_iff_exists_lower_scc_cut`, and
  existence/recognition (`ImplicationalBase.hasAcyclicSplit_iff_two_le_card_scc`,
  `ImplicationalBase.findAcyclicSplit`).
- `Papers/arxiv_2202_05536/CcmAlgorithm.lean` (Section 3.3 `CCM` & Theorem 6): Boolean
  `MaxExt` reduction `ImplicationalBase.booleanMaxExt` via `Finset.fkMaxIndep`, acyclic
  $\Sigma$-tree `CCM` (`ImplicationalBase.buildAcyclicTree`, `ImplicationalBase.sigmaTreeCcm`),
  layered implicational bases `ImplicationalBase.IsLayeredPartition`, output-quasipolynomial
  enumeration `ImplicationalBase.layeredCcm` (`ImplicationalBase.layeredCcm_fst`,
  `ImplicationalBase.layeredCcm_calls_le`), and ranked (`ImplicationalBase.IsRankedPartition`) and
  standard distributive (`ClosureSystem.exists_layered_standardBase_of_isStandard_isDistributive`)
  specializations.

### Reusable Prerequisite Modules (`PaperLib/`)

- `PaperLib/Data/DisjointSet/Basic.lean` and `PaperLib/Data/DisjointSet/Potential.lean`:
  disjoint-set forests with union by rank and path compression, inverse Ackermann hierarchy, and
  Tarjan's amortized $O((m + n)\,\alpha(m, n))$ complexity bound.
- `PaperLib/Combinatorics/Hypergraph/MutualDuality.lean` and
  `PaperLib/Combinatorics/Hypergraph/Dualization.lean`: mutually intersecting hypergraphs,
  probabilistic expectation witness search, and the Fredman--Khachiyan output-quasipolynomial
  hypergraph dualization and maximal-independent-set enumeration algorithms (`Finset.fkDualize`,
  `Finset.fkMaxIndep`).
