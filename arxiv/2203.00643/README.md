# A Lattice-Theoretic Perspective on the Persistence Map

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brendan Mallery, Adélie Garin, and Justin Curry, *A Lattice-Theoretic Perspective on the Persistence Map* (`arXiv:2203.00643v1`, 2022). All theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer strictly to the compiled text of `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`, lines 84–268).

### 1. Order-Convex "Interval" vs. Saturated Chain in the Definition of Based Path

- **Source location**: `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`, Section 2, p. 3, lines 138–139; used in Theorem 3, , lines 188–190).
- **Note**: Line 138 defines an *interval* $\mathcal{I} \subseteq P$ as an order-convex subset ($p, q \in \mathcal{I}$ and $p \preccurlyeq r \preccurlyeq q \implies r \in \mathcal{I}$), and line 139 defines a *path* $\gamma$ to be "a chain that is also an interval." In any poset $P$ that is not linearly ordered—and in particular in the subset lattice $\Pi_n$ for $n \ge 2$—no chain can contain two elements $p \prec q$ separated by two incomparable intermediate elements (for example, $\emptyset \subset \{1\} \subset \{1, 2\}$ and $\emptyset \subset \{2\} \subset \{1, 2\}$ in $\Pi_2$), because order-convexity forces both intermediate elements into $\gamma$. Under literal order-convexity in $P$, no based path in $\tilde{\Pi}_2$ reaches $\{1, 2\}$, so $\mathcal{PCB}_2 \not\simeq \tilde{\Pi}_2$.
- **Lean counterexample**: `Papers.arxiv_2203_00643.not_exists_ordConnected_chain_top_subsetLattice_two` in [`MainTheorem.lean`](Papers/arxiv_2203_00643/MainTheorem.lean) (specializing `Order.not_exists_ordConnected_chain_top_finset_fin_two` in `PaperLib.Order.Chain.BasedPath`) proves that no subset $C \subseteq \Pi_2$ is simultaneously a chain, order-convex (`Set.OrdConnected`), has least element $\emptyset$, and contains $\top$.
- **Amended formalization**: Following the proof of Theorem 3 (line 193, where paths correspond to sequences of covering steps in the Hasse diagram), based paths are formalized as finite *saturated* chains anchored at $x_0$—chains in which every consecutive pair $p < q$ is a covering relation $p \lessdot q$ in $P$ (`Order.BasedPath` and `Order.BotPath` in `PaperLib.Order.Chain.BasedPath`). With this definition, `partialBarcodeOrderIso n` and `partialMergeTreeOrderIso n` hold for all $n \in \mathbb{N}$.

### 2. Uniqueness of Lifts for Arbitrary Monotone Maps

- **Source location**: `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`, Section 2, p. 3, line 139).
- **Note**: Line 139 states that if $f : P \to Q$ is any monotone map of posets with unique least elements $\hat{0}$, "there is a unique map $\tilde{f} : \tilde{P} \to \tilde{Q}$ such that $f \circ \pi_P = \pi_Q \circ \tilde{f}$." Even when $f$ preserves $\hat{0}$ (and even when $f$ is a bounded lattice homomorphism), if $f$ maps a covering relation $a \lessdot b$ to a non-covering strict inequality $f(a) < f(b)$, then $f(\gamma)$ is not a saturated path and multiple distinct monotone lifts $g_1 \ne g_2 : \tilde{P} \to \tilde{Q}$ satisfy $\pi_Q \circ g_i = f \circ \pi_P$.
- **Lean counterexample**: `Papers.arxiv_2203_00643.exists_ne_monotone_lift_subsetLattice_one_two` in [`MainTheorem.lean`](Papers/arxiv_2203_00643/MainTheorem.lean) constructs a bounded lattice homomorphism $f : \Pi_1 \to \Pi_2$ ($f(\emptyset) = \emptyset$, $f(\{1\}) = \{1, 2\}$) admitting two distinct monotone lifts $g_1 \ne g_2 : \tilde{\Pi}_1 \to \tilde{\Pi}_2$ with $\pi_{\Pi_2} \circ g_i = f \circ \pi_{\Pi_1}$.
- **Amended formalization**: Assuming $f(\hat{0}_P) = \hat{0}_Q$ and the *cover-or-collapse* condition ($a \lessdot b \implies f(a) = f(b) \lor f(a) \lessdot f(b)$), the image map $\tilde{f}(\gamma) = f(\gamma)$ is the unique monotone lift satisfying $\pi_Q \circ \tilde{f} = f \circ \pi_P$ (`Order.BasedPath.map` and `Order.BasedPath.eq_map_of_endpoint_eq` in `PaperLib.Order.Chain.BasedPath`). The Elder-Rule map $H : \mathcal{P}_n \to \Pi_n$ satisfies cover-or-collapse (`elderSubsetMap_covBy` in [`ElderMap.lean`](Papers/arxiv_2203_00643/ElderMap.lean)), so its lift $\tilde{H}$ (`liftElderSubsetMap n`) is uniquely determined.

## Source & Attribution

- **Title**: *A Lattice-Theoretic Perspective on the Persistence Map*
- **Author(s)**: Brendan Mallery, Adélie Garin, Justin Curry
- **Copyright**: Copyright © 2022 Brendan Mallery, Adélie Garin, Justin Curry (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2203.00643 (`arXiv:2203.00643v1`); arXiv math.AT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, and results of `arXiv:2203.00643v1` (Sections 1–2):

- **Combinatorial Barcodes, Merge Trees, and Filtrations**: The subset lattice $\Pi_n = \mathcal{P}([n])$, the partition lattice $\mathcal{P}_n$ on $\mathbf{n} = \{0, 1, \dots, n\}$, combinatorial barcodes $S_n$ and partial combinatorial barcodes $\mathcal{PCB}_n$, and combinatorial merge trees and partial combinatorial merge trees $\mathcal{PCT}_n$ with stage filtrations and leaf connected-component partitions.
- **Poset Order Isomorphisms and Maximal Chains**: The canonical order isomorphisms $\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$ and $\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$ onto the posets of saturated based paths, together with the bijections identifying full combinatorial barcodes and full combinatorial merge trees with maximal based paths and maximal flags in $\Pi_n$ and $\mathcal{P}_n$.
- **The Elder-Rule Map, Path Lift, and Persistence Map**: The monotone cover-preserving surjection $H : \mathcal{P}_n \to \Pi_n$ sending $\{U_1, \dots, U_k\}$ to $\bigcup_i (U_i \setminus \{\min U_i\})$, its unique cover-preserving based-path lift $\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$, and the Elder-Rule persistence map $\mathcal{PCT}_n \to \mathcal{PCB}_n$ (along with its full-tree specialization).
- **Natural Isomorphism Square & Fiber Witnesses**: The commuting diagram $\tilde{H} \circ \Phi_{\mathcal{PCT}_n} = \Phi_{\mathcal{PCB}_n} \circ \mathrm{pers}$ (Theorem 3, ), surjectivity of the persistence map, recovery of barcode pairs from successive differences of the birth-set filtration, and concrete $n = 2$ merge trees exhibiting a nontrivial persistence-map fiber of size at least $2$.

Two minor statement discrepancies in Section 2 of `arXiv:2203.00643v1` (concerning order-convexity vs. saturation in the definition of based paths and uniqueness of lifts without the cover-or-collapse condition) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2203_00643.lean`](Papers/arxiv_2203_00643/): Root export module re-exporting all formalization modules under `namespace Papers.arxiv_2203_00643`.
- [`Papers/arxiv_2203_00643/Defs.lean`](Papers/arxiv_2203_00643/Defs.lean): Definitions and structural properties of `FinPos n` ($[n]$), `SubsetLattice n` ($\Pi_n$), `PartitionLattice n` ($\mathcal{P}_n$), `CombBarcode n`, `PartialBarcode n` ($\mathcal{PCB}_n$), `CombMergeTree n`, `PartialMergeTree n` ($\mathcal{PCT}_n$), and connected-component leaf partitions `PartialMergeTree.leafPartition`.
- [`Papers/arxiv_2203_00643/ElderMap.lean`](Papers/arxiv_2203_00643/ElderMap.lean): The Elder-Rule subset map `elderSubsetMap n` ($H$), its unique based-path lift `liftElderSubsetMap n` ($\tilde{H}$), internal-node dying leaves `PartialMergeTree.dyingLeaf`, the persistence map `persistenceMap n : PartialMergeTree n →o PartialBarcode n`, and full-tree persistence `CombMergeTree.persistence`.
- [`Papers/arxiv_2203_00643/PosetIsos.lean`](Papers/arxiv_2203_00643/PosetIsos.lean): Order isomorphisms `partialBarcodeOrderIso n` ($\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$) and `partialMergeTreeOrderIso n` ($\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$), plus maximal-chain and maximal-flag bijections (`combBarcodeEquivMaxBotPath`, `combBarcodeEquivFlag`, `combMergeTreeEquivMaxBotPath`, `combMergeTreeEquivFlag`).
- [`Papers/arxiv_2203_00643/MainTheorem.lean`](Papers/arxiv_2203_00643/MainTheorem.lean): Main commuting natural-isomorphism theorem (`liftElderSubsetMap_comp_partialMergeTreeOrderIso`), surjectivity (`liftElderSubsetMap_surjective`, `persistenceMap_surjective`, `combMergeTree_persistence_surjective`), maximal-flag compatibility, successive-difference bar recovery (`CombBarcode.sdiff_birthSet_partialStage`), concrete $n = 2$ fiber witnesses (`canonicalTreeTwo`, `altTreeTwo`, `swapTreeTwo`), and compiling counterexamples for the Section 2 discrepancies.
- `## Formalization Notes`: Formalization notes and counterexamples for Section 2 of `arXiv:2203.00643v1`.

General order-theoretic prerequisites used by this formalization reside in `PaperLib.Order.Partition.Join` (the order isomorphism `Finpartition s ≃o Setoid ↥s` and bounded lattice structure on finite set partitions) and `PaperLib.Order.Chain.BasedPath` (saturated based paths `Order.BasedPath`, endpoint projections, and cover-or-collapse poset lifts).
