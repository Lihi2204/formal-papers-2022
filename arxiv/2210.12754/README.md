# Formalization of *Largest subgraph from a hereditary property in a random graph* (`arXiv:2210.12754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical statement discrepancies requiring hypothesis changes were encountered while formalizing `arXiv:2210.12754v1` (`exher8.tex`). Every numbered theorem, proposition, lemma, and corollary in the compiled source holds as stated on canonical finite simple graph and binomial random graph carriers.

### Minor Exposition Notes (Non-Mathematical)

- **Notation switch $c \leftrightarrow \mu$ in Lemma 2.4 (`exher8.tex:241–245`)**: Line 241 introduces the expected number of induced copies of $H$ containing a fixed edge of $G = G(n, p)$ as $c = c(H, n, p)$, whereas line 245 and the proof (`exher8.tex:252, 265–266`) write $\mu$ for the same quantity. In `Papers/arxiv_2210_12754/EdgeInducedCopies.lean`, this conditional expectation is denoted uniformly by `expectedInducedCopiesThrough H n p`.
- **Single-edge $2$-density convention (`exher8.tex:166–169`)**: Line 169 states $m_2(K_2) = 1/2$ after defining $m_2(L)$ for graphs with at least two edges. Following standard random-graph convention for nonempty graphs that may also include isolated vertices alongside a single edge, `SimpleGraph.twoDensity` sets $m_2(L) = 1/2$ whenever $|E(L)| = 1$ (agreeing with $m_2(K_2) = 1/2$ and ensuring $m_2(L) \ge 1/2$ for every finite graph $L$ with $E(L) \neq \emptyset$).

## Source & Attribution

- **Title**: *Largest subgraph from a hereditary property in a random graph*
- **Author(s)**: Noga Alon, Michael Krivelevich, Wojciech Samotij
- **Copyright**: Copyright © 2022 Noga Alon, Michael Krivelevich, Wojciech Samotij (arXiv preprint; published version © 2023, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12754v1 (`arXiv:2210.12754v1`, submitted 2022-10-23); published version: *Discrete Mathematics* 346 (2023), Paper No. 113480, DOI: https://doi.org/10.1016/j.disc.2023.113480
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the definitions, intermediate bounds, propositions, lemmas, corollaries, and main theorem of `arXiv:2210.12754v1` (`exher8.tex`) inside `namespace Papers.arxiv_2210_12754` on canonical `SimpleGraph` and binomial random graph `G(Fin n, p)` carriers — including hereditary property definitions, minimum missing chromatic number $k(\mathcal{P}) \ge 2$, and the high-probability lower bound Equation (1) (`Defs.lean`); edge-exposure concentration of induced subgraph copies containing a fixed edge (Lemma 2.4, `EdgeInducedCopies.lean`); the supersaturated random Turán upper-bound argument; and non-monotone hereditary property witnesses (odd-hole-free graphs $\mathcal{F}_{C_5}$ and $\mathcal{F}_{C_{57}}$, fixed-order induced edge-count avoidance, and even-cycle-free graphs $\mathcal{F}_{C_{2m}}$) with their exact chromatic thresholds (`Examples.lean`).

## Module Structure & Source Correspondence

| Module | Source correspondence (`exher8.tex`) | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_12754/Defs.lean` | Section 1 (`L95–109`), Section 2 Equation (1) (`L148–162`) | Hereditary and non-trivial hereditary graph families (`IsHereditaryGraphFamily`, `MemGraphFamily`, `IsNontrivialHereditary`), extremal edge count $\mathrm{ex}(G, \mathcal{P})$ (`extremalEdges`), minimum missing chromatic number $k(\mathcal{P}) \ge 2$ (`minMissingChromatic`, `two_le_minMissingChromatic`), high-probability lower bound (`tendsto_binomialRandom_extremalEdges_ge`), and induced-$L$-free family $\mathcal{F}_L$ (`inducedFreeFamily`). |
| `Papers/arxiv_2210_12754/SparseInducedTuran.lean` | Proposition 2.1, Theorem 2.2, Corollary 2.3 | Supersaturated sparse Turán (`supersaturated_turan`), strict-supergraph copy comparison and Markov tail bound (`copyCount_le_sum_strictSupergraph_labelledCopyCount`, `binomialRandom_real_sum_strictSupergraph_gt_le_sqrt`), sparse induced Turán upper bound (`tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le`), and deterministic witness graph existence (`exists_graph_extremalEdges_lt`). |
| `Papers/arxiv_2210_12754/EdgeInducedCopies.lean` | Lemma 2.4 (`L237–269`), double-counting sums (`L283–309`) | Unlabelled induced copy counts (`inducedSubgraphCopies`, `inducedCopyCount`, `inducedCopyCountThrough`), conditional expectation given an edge (`expectedInducedCopiesGivenEdge`, `expectedInducedCopiesThrough`), bounded-difference concentration via McDiarmid/Azuma, and Lemma 2.4 (`tendsto_binomialRandom_inducedCopyCountThrough`). |
| `Papers/arxiv_2210_12754/Examples.lean` | Section 1 (`L128–139`), Section 3 (`L358–368`) | Monotone vs. hereditary families (`IsMonotoneGraphFamily`), exact values of $k(\mathcal{P})$ on clique-free ($\mathcal{F}_{K_r}$), odd-hole-free ($\mathcal{F}_{C_{2m+1}}$, $\mathcal{F}_{C_5}$, $\mathcal{F}_{C_{57}}$), and even-cycle-free ($\mathcal{F}_{C_{2m}}$) families, fixed-order induced edge-count avoidance, and clique-cover obstructions for $C_{2m}$. |
| `Papers/arxiv_2210_12754/MainTheorem.lean` | Theorem 1.1 (`L104–115`), Section 2 proof Equations (2)–(4) (`L271–329`), Section 3 (`L348–350`) | Double-counting pair bounds (`card_edgeInducedPairs_ge`, `card_edgeInducedPairs_le`, `inducedCopyCount_mul_edgeSet_ncard_le`), high-probability upper bound (`tendsto_binomialRandom_extremalEdges_le`), Theorem 1.1 (`tendsto_binomialRandom_extremalEdges`), bipartite $o(n^2)$ corollary (`tendsto_binomialRandom_extremalEdges_of_misses_bipartite`), and concrete specialization to $\mathcal{F}_{C_5}$. |
| `Papers/arxiv_2210_12754.lean` | Full paper (`arXiv:2210.12754v1`) | Umbrella module re-exporting all modules of `Papers.arxiv_2210_12754`. |
