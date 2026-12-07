# Complete Minors and Average Degree — A Short Proof (`arXiv:2202.08530`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization (using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of the paper *"Complete minors and average degree -- a short proof"* by Noga Alon, Michael Krivelevich, and Benny Sudakov (`arXiv:2202.08530`).

## Source & Attribution

- **Title**: *Complete minors and average degree: A short proof*
- **Author(s)**: Noga Alon, Michael Krivelevich, Benny Sudakov
- **Copyright**: Copyright © 2023 Noga Alon, Michael Krivelevich, Benny Sudakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08530 (`arXiv:2202.08530v2`); DOI: https://doi.org/10.1002/jgt.22937; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled statements in `main.tex` (Theorem 1 and Lemma 1, together with the deterministic extremal-minor, connectivity, diameter, and component-linking lemmas in the proof of Theorem 1) are formalized faithfully on `SimpleGraph` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Probabilistic Dominating Transversal Lemma (`ProbabilisticLemma.lean`)**:
   - `Papers.arxiv_2202_08530.exists_dominating_transversal_subset`: For all sufficiently large `n`, any finite graph `H` on at most `n` vertices with minimum degree `H.minDegree ≥ n / 6` and any family of `t ≤ n / sqrt (log n)` vertex subsets `A j` each of cardinality at most `n * exp (-sqrt (log n) / 3)` admits a vertex subset `B` of cardinality at most `3.1 * sqrt (log n)` whose closed neighborhood dominates all but at most `n * exp (-sqrt (log n) / 3)` vertices, which meets `V \ A j` for every `j`, and whose induced subgraph `H.induce B` has at most `6` connected components.

2. **Extremal Minimal Minors, Connectivity, and Diameter Bounds (`MinimalMinor.lean`)**:
   - `Papers.arxiv_2202_08530.exists_minor_subgraph_minDegree`: Any nonempty finite graph `G` with `|E(G)| / |V(G)| ≥ d` (`d ≥ 1`) contains a minor `H` on `1 ≤ m ≤ 2 * d` vertices with `H.minDegree ≥ d`, obtained by minimizing `|V'| + |E'|` among nonempty dense minors and passing to the neighborhood of a low-degree vertex.
   - `Papers.arxiv_2202_08530.exists_vertexConnected_inducedSubgraph`: Every finite graph `H` on `1 ≤ |V| ≤ 2 * d` vertices with `H.minDegree ≥ d` contains a minor `H₁` on `1 ≤ m₁ ≤ 2 * d` vertices that is `((d + 2) / 3)`-vertex-connected with `3 * H₁.minDegree ≥ 2 * d`.
   - `Papers.arxiv_2202_08530.dist_le_fourteen_of_minDegree`: Every connected finite graph on at most `2 * d` vertices with `3 * G.minDegree > d` has diameter at most `14`.
   - `Papers.arxiv_2202_08530.exists_connected_superset_of_components_le_six`: Any nonempty vertex set `B` inducing at most `6` connected components in a connected finite graph of diameter at most `14` extends to a connected superset `B'` with `B'.ncard ≤ B.ncard + 65`.

3. **Main Theorem (`Main.lean`)**:
   - `Papers.arxiv_2202_08530.exists_cliqueMinor_of_avgDegree_ge`: There exists `D : ℕ` such that for every integer `d ≥ D`, every finite simple graph `G` satisfying `|E(G)| / |V(G)| ≥ d` contains a complete minor `K_k` with `k ≥ d / (10 * sqrt (log d))`.
   - `Papers.arxiv_2202_08530.exists_completeGraph_avgDegree_ge`: Intended-domain non-vacuity check verifying that for every `d ≥ 1`, `completeGraph (Fin (2 * d + 1))` is nonempty and satisfies `|E(G)| / |V(G)| ≥ d`.
