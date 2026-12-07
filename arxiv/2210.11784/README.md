# A Simple Deterministic Distributed Low-Diameter Clustering (`arXiv:2210.11784`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Václav Rozhoň, Bernhard Haeupler, and Christoph
Grunau, *"A Simple Deterministic Distributed Low-Diameter Clustering"* (`arXiv:2210.11784v1`),
verified under standard Lean axioms with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Simple Deterministic Distributed Low-Diameter Clustering*
- **Author(s)**: Václav Rozhoň, Bernhard Haeupler, Christoph Grunau
- **Copyright**: Copyright © 2022 Václav Rozhoň, Bernhard Haeupler, Christoph Grunau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11784 (`arXiv:2210.11784v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization models both the combinatorial rooted-forest algorithm and its full
bandwidth-bounded synchronous **CONGEST** implementation on arbitrary finite simple graphs
`G : SimpleGraph V` equipped with injective `b`-bit vertex identifiers `id : V → ℕ`
(`∀ v, id v < 2 ^ b`):

- **Distributed CONGEST carrier**: Protocols are instantiated directly on
  `Cslib.Distributed.LocalGraph.BroadcastProtocol` (from
  `CslibFrontier.Computability.Distributed.LocalGraph.Basic`) with explicit fixed-width
  `BitVec (5 * b + 10)` messages (`O(log n)` bits per edge per round when `b = O(log n)`), and
  lifted identically to `Cslib.Distributed.LocalGraph.PortProtocol` on every `PortNumbering G` via
  `BroadcastProtocol.toPortProtocol_run`.
- **Strong-diameter graph metric**: Cluster diameters use Mathlib's `SimpleGraph.ediam` in `ℕ∞`
  on induced subgraphs `G.induce C` (ensuring disconnected clusters have diameter `⊤` rather than
  a totalized `0`), together with `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric` for BFS tree distances.
- **Complete proof chain**: The deterministic `b`-phase algorithm executes a bounded-depth BFS
  followed by `2 b²` subtree-proposing red/blue growing-and-deletion steps per phase, yielding:
  - strong diameter at most `8 b³ = O(log³ n)`,
  - at least `|V| / 2` clustered vertices in `clusteringRounds b ≤ 50 b⁶ = O(log⁶ n)` CONGEST
    rounds (`clusteringProtoOfId b`), and
  - a `(b + 1) = O(log n)`-color strong-diameter network decomposition in
    `ndRounds b ≤ 102 b⁷ = O(log⁷ n)` CONGEST rounds (`ndProto b`).
- **Concrete non-vacuity**: `cycle4_nontrivial`, `cycle4_clustering_witness`, and
  `cycle4_network_decomposition_witness` jointly instantiate all hypotheses and conclusions of the
  explicit and asymptotic theorems on the concrete 4-cycle `C₄`.

## Formalized Results

Every compiled definition, claim, theorem, and corollary in the source paper (`arXiv:2210.11784v1`)
is formalized in `namespace Papers.arxiv_2210_11784`:

| Source item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (Low Diameter Clustering) & weak diameter | `IsClustering`, `IsLowDiameterClustering`, `IsLowDiameterClustering.two_le_edist`, `IsWeakDiameterClustering`, `IsLowDiameterClustering.toWeak` | `Defs.lean` |
| Definition 1.2 (Network Decomposition) | `inducedComponents`, `IsNetworkDecomposition`, `isLowDiameterClustering_inducedComponents_of_clustering` | `Defs.lean` |
| Theorem 1.3 | `main_clustering_theorem` | `Main.lean` |
| Corollary 1.4 | `network_decomposition_explicit`, `network_decomposition_theorem`, `main_network_decomposition`, `ndProto_isNetworkDecomposition` | `CongestSim.lean`, `Main.lean` |
| Theorem 2.1 (Clustering Theorem) | `clustering_theorem_explicit`, `clustering_theorem`, `clusteringProtoOfId_run`, `runPhases_isLowDiameterClustering` | `Analysis.lean`, `CongestSim.lean`, `Main.lean` |
| Definition 2.2 (Ruling set) & Invariants I–III | `IsRulingSet`, `PhaseInvariants`, `runPhases_invariants` | `Defs.lean`, `Analysis.lean` |
| Claim 2.3 (Ruling Claim) | `ruling_claim` | `Analysis.lean` |
| Claim 2.4 (Separation Claim) | `separation_claim` | `Analysis.lean` |
| Claim 2.5 (Deletion Claim) | `deletion_claim_nat`, `deletion_claim` | `Analysis.lean` |

### Module Layout

- `Papers/arxiv_2210_11784/Defs.lean`: clusterings, network decompositions, ruling sets, rooted
  forest carrier (`ForestState`, `ValidForest`, `subtreeFinset`), and `BroadcastProtocol`
  combinators (`seqEndo`, `iterEndo`, `encodeProtocol`).
- `Papers/arxiv_2210_11784/BFS.lean`: deterministic bounded-depth BFS forest (`bfsForest`) and
  exact tree/distance properties (`bfsForest_properties`).
- `Papers/arxiv_2210_11784/ForestStep.lean`: red/blue subtree-proposing growth and deletion
  semantics (`stepForest`, `runPhase`, `runPhases`) and forest validity preservation.
- `Papers/arxiv_2210_11784/Analysis.lean`: growth bound, Ruling Claim, Separation Claim, Deletion
  Claim, phase invariants, and the combinatorial clustering theorem.
- `Papers/arxiv_2210_11784/CongestMsg.lean`: `BitVec (5 * b + 10)` message encoding/decoding,
  micro-stage protocols (`bfsProto`, `stage2A`–`stage2FDown`), round bounds (`clusteringRounds_le`,
  `ndRounds_le`), and composed protocols `clusteringProtoOfId` and `ndProto`.
- `Papers/arxiv_2210_11784/CongestStages.lean`: multiset fold/sum helpers, validity preservation,
  and lockstep simulation of `bfsProto`.
- `Papers/arxiv_2210_11784/CongestStepA.lean`: lockstep simulation of Stages 2A–2D and subtree
  proposal weight accumulation.
- `Papers/arxiv_2210_11784/CongestStep.lean`: lockstep simulation of Stages 2E-up, 2E-down,
  2F-notify, 2F-down, and the full step protocol `stepProto`.
- `Papers/arxiv_2210_11784/CongestSim.lean`: phase, multi-phase, clustering (`clusteringProtoOfId`),
  and iterated network-decomposition (`ndProto`) protocol simulations.
- `Papers/arxiv_2210_11784/Main.lean`: explicit and asymptotic CONGEST Clustering and Network
  Decomposition theorems plus concrete `C₄` non-vacuity witnesses.
- `Papers/arxiv_2210_11784.lean`: root export module.

### Upstream Declarations Reused

- `CslibFrontier.Computability.Distributed.LocalGraph.Basic`:
  `Cslib.Distributed.LocalGraph.BroadcastProtocol`, `PortNumbering`, `PortProtocol`,
  `BroadcastProtocol.toPortProtocol`, `BroadcastProtocol.toPortProtocol_run`,
  `BroadcastProtocol.comapInput`, `BroadcastProtocol.comapInput_run`,
  `BroadcastProtocol.state`, `BroadcastProtocol.run`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`:
  `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`.
- `Mathlib`: `SimpleGraph`, `SimpleGraph.induce`, `SimpleGraph.edist`, `SimpleGraph.ediam`,
  `SimpleGraph.ConnectedComponent`, `Real.log`, `Real.exp_one_lt_d9`.
