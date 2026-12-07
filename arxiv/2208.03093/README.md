# A Gaze into the Internal Logic of Graph Neural Networks, with Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Gaze into the Internal Logic of Graph Neural Networks, with Logic*
- **Author(s)**: Paul Tarau
- **Copyright**: Copyright © 2022 Paul Tarau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03093 (`arXiv:2208.03093v1`); DOI: https://doi.org/10.4204/EPTCS.364.9; EPTCS 364, 2022, pp. 93–106
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems or unproven conjecture hypotheses.

- **Formalized mathematical content**:
  - Inductive ground Prolog terms, structural size invariants (`nodeCount`, `edgeCount`, `compoundCount`, `termSize0`, `subtermWeight`), subterm occurrence counts, Gorn tree addresses, explicit equivalences with finite ordered rooted trees (`OrderedTree`) and isomorphism classes of canonical hash-consed shared-subterm DAGs (`SubtermSharedDAG`), and the Section 2.3 text-DAG example (`paragraphExampleTerm`).
  - Citation-network fact databases (`at/5`), `{tr, va, te}` dataset splits, raw and test-masked citation digraphs (`toDigraph`, `toInferenceDigraph`), key-grouped weighted voting (`voteGroups`, `sumGroup`, `voteForBestLabel`) with permutation invariance and plurality equivalence under uniform weights, diverse peer selection (`selectDiversePeers`), the three-stage inference cascade (`inferredLabel?`), classification accuracy (`accuracy`), and non-leakage invariance (`inferredLabel?_congr_of_trainer_eq`, `accuracy_stripTestCitations`).
  - Relational and executable DCG semantics for `shared_path/3` and `shared_path/4` (`EmitAtomRel`, `SharedPathRel`, `rawSharedPaths`, `sharedPaths`, `sharedPathSimilarity`), depth-split `forestPathSimilarity`, bilinear subterm-sharing `termletSimilarity`, Jaccard similarity and distance on node-symbol and edge-label sets (`jaccardNodeSimilarity`, `jaccardEdgeSimilarity`, `jaccardNodeDist`, `jaccardEdgeDist`) built on `Finset.jaccardSimilarity` and `Finset.jaccardDist`, constant `mockSimilarity`, `MetricSpace` structures on finite feature sets and `PseudoMetricSpace` pullbacks on `GroundTerm`, and proofs that none of the ground-term similarity relations induces a separating `MetricSpace` on `GroundTerm String`.
  - Section 6 explainer analyses: monotonicity of `selectDiversePeers` and `peerCandidates` in the per-label peer budget, homophily optimality under `NeighborKind.any` versus multiplicity collapse under `NeighborKind.diverse`, the structural neighbor-guessability upper bound `networkGuessableRatio` and its attainment by `oracleNeighborPred`, content-threshold reachability versus false-positive vote dilution, two-hop neighbor dilution (`twoHopAccuracy`), and isolated-node fallback invariance.
- **Outside formal theorem scope**:
  - Empirical accuracy evaluations and runtime benchmarks on the `ogbn-arxiv` dataset reported in Tables 1–2 and Sections 5–6 (`nodeprop.tex`).

## Module Structure & Section Correspondence

- **`PaperLib.Topology.MetricSpace.JaccardMetric`**: General universe-polymorphic formalization of Jaccard similarity $J_s(A, B)$ and Jaccard distance $J_d(A, B) = 1 - J_s(A, B)$ on `Finset α`, proving the triangle inequality, constructing `Finset.jaccardMetricSpace`, `Finset.JaccardSpace`, and pullback pseudometrics/metrics along feature maps.
- **`Papers.arxiv_2208_03093.GroundTerm`** (`nodeprop.tex`, Sections 2.2–2.3 and Section 4): Ground Prolog terms `GroundTerm`, structural size identities, subterm occurrence multisets/finsets, `OrderedTree` equivalence `termEquivOrderedTree`, canonical shared-subterm DAG equivalence `termEquivSharedDAGQuotient`, and `paragraphExampleTerm`.
- **`Papers.arxiv_2208_03093.Database`** (`nodeprop.tex`, Sections 2.1 and 3): Dataset splits (`{tr, va, te}`), `NodeFact` (`at/5`) / `NodeDatabase`, non-leaking citation digraph `toInferenceDigraph`, and key-grouped weighted voting `voteForBestLabel` with permutation invariance and plurality equivalence.
- **`Papers.arxiv_2208_03093.Inference`** (`nodeprop.tex`, Section 3): Diverse peer preselection `selectDiversePeers`, neighbor/peer candidate selection (`neighborCandidates`, `peerCandidates`), the three-stage inference cascade `inferredLabel?`, test-set `accuracy`, and test-citation non-leakage theorems.
- **`Papers.arxiv_2208_03093.Similarity`** (`nodeprop.tex`, Sections 4 and 5): DCG pathlet relations and evaluators (`EmitAtomRel`, `SharedPathRel`, `sharedPathSimilarity`), `forestPathSimilarity`, `termletSimilarity`, node/edge Jaccard similarities and pseudometrics, `mockSimilarity`, and non-separation / unboundedness results.
- **`Papers.arxiv_2208_03093.Explainer`** (`nodeprop.tex`, Section 6): Peer-budget monotonicity, neighbor diversity vs. homophily, `networkGuessableRatio` upper bound and oracle tightness, content-threshold reachability vs. vote dilution, two-hop dilution, and isolated fallback invariance.
- **`Papers.arxiv_2208_03093`**: Top-level module re-exporting all five paper modules.

## Building

```bash
lake build
```
