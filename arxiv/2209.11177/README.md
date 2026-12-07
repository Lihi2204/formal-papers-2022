# Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antoine Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed
Graph Queries"* (`arXiv:2209.11177`, ICDT 2023), verified solely under standard Lean axioms.

## Source & Attribution

- **Title**: *Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries*
- **Author(s)**: Antoine Amarilli
- **Copyright**: \Copyright{Antoine Amarilli}
- **Source**: https://arxiv.org/abs/2209.11177 (`arXiv:2209.11177v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open Conjecture 1.2 (`UniformReliabilityDichotomyConjecture`) is formalized purely as a `Prop`
definition and is not assumed in any unconditional theorem.

## Module Structure

- `Papers/arxiv_2209_11177/Defs.lean`: Section 2 relational database instances, homomorphisms,
  homomorphism-closed queries, subinstance-minimal models, UCQ equivalence vs. unboundedness,
  probabilistic query evaluation (`pqe`), uniform reliability (`uniformReliability`), polynomial-time
  instance encodings, and the parsimonious reduction from general unary/binary arity-two signatures
  (`ArityTwoQuery`, `arityTwoUniformReliability`).
- `Papers/arxiv_2209_11177/TightEdges.lean`: Section 3 covering facts, directional edge types, edge
  copying (Example 3.1), dissociation and extended dissociation (Claim 3.3), tight edges, and
  Theorem 3.4 (`exists_tightEdge_of_isUnbounded`).
- `Papers/arxiv_2209_11177/TwoCNFGraph.lean`: Graph-theoretic independent-set characterization of
  positive two-clause CNF formulas and polynomial-time finite-graph/formula transformation helpers.
- `Papers/arxiv_2209_11177/HardPP2DNF.lean`: Definition 2.1 (`BipartiteGraph`, `pp2dnfProb`) and
  Proposition 2.2 (`pp2dnfProb_sharpPHard`) reducing `SharpTwoSAT` to `PP2DNF` via rational Lagrange
  interpolation.
- `Papers/arxiv_2209_11177/ProbUSTCON.lean`: Definition 2.3 (`ProbUSTCONInput`, `ustconProb`) and
  the length-2 series-parallel edge-subdivision transformation preserving `(r, s)`-connectivity.
- `Papers/arxiv_2209_11177/HardUSTCONEdge.lean`: Proposition 2.6 (`ustconProb_one_sharpPHard`)
  proving `#P`-hardness of `1,η-U-ST-CON` for every rational `0 < η < 1` (Provan–Ball reduction).
- `Papers/arxiv_2209_11177/HardUSTCON.lean`: Proposition 2.7 (`ustconProb_edgeOne_sharpPHard`),
  rational edge-saturation bounds, Proposition 2.5 (`ustconProb_sharpPHard_le`), and Proposition 2.4
  (`ustconProb_sharpPHard`) proving `#P`-hardness of `φ,η-U-ST-CON` for all rational `0 < φ ≤ 1`
  and `0 < η < 1`.
- `Papers/arxiv_2209_11177/CriticalWeights.lean`: Section 4 edge weight (Definition 4.1), extra
  weight (Definitions 4.6, 4.9, 4.10, 4.11), lexicographic weight (Definition 4.14), clean edges
  (Definition 4.3), Claims 4.4, 4.13, 4.15, Examples 4.2, 4.5, 4.7, 4.12, and dangling edge
  extensions (`DanglingExt`).
- `Papers/arxiv_2209_11177/CriticalModels.lean`: Section 4 Claim 4.8 (`Query.exists_clean_tightEdge`),
  Lemma 4.18 (`subinstance_weight_step`), Definition 4.16 (`CriticalModel`), and Proposition 4.17
  (`Query.exists_criticalModel`).
- `Papers/arxiv_2209_11177/SaturatedCoding.lean`: Section 5 Definition 5.1
  (`CriticalModel.iteration`, `IsIterable`, `IsNonIterable`), Definition 5.4
  (`CriticalModel.saturatedCoding`), Proposition 5.5 (`not_query_of_isIllFormed`), Definition 5.6
  and Lemma 5.7 (`exists_satPoly_invalid_lt`), Definition 5.8, and Proposition 5.9
  (`hasHom_of_isGoodSat`).
- `Papers/arxiv_2209_11177/SaturatedBad.lean`: Section 5 Proposition 5.10 (`not_query_of_isBadSat`)
  proving that every bad well-formed subinstance of the saturated coding violates `Q`.
- `Papers/arxiv_2209_11177/NonIterable.lean`: Section 5 exact good-subinstance count, polynomial-time
  computability of `saturatedCoding`, and Proposition 5.3
  (`uniformReliability_sharpPHard_of_nonIterable`).
- `Papers/arxiv_2209_11177/FineDissoc.lean`: Section 6 Definition 6.2 and Claim 6.3
  (`CriticalModel.fineDissoc`, `not_query_fineDissoc`), and Claim 6.4
  (`exists_nonIterable_of_criticalExtraWeight_pos`,
  `criticalExtraWeight_eq_zero_of_forall_iterable`).
- `Papers/arxiv_2209_11177/PureBipartite.lean`: Section 6 pure critical models (`Ξ = 0`),
  `PureBipSpec` bipartite extension engine, and Definition 6.11 and Lemma 6.12
  (`CriticalModel.explosion`, `not_query_explosion`).
- `Papers/arxiv_2209_11177/IterableModel.lean`: Section 6 Definition 6.5 and Proposition 6.6
  (`CriticalModel.nStepIteration`, `nStepIteration_isSubinstanceMinimal`).
- `Papers/arxiv_2209_11177/GraphCoding.lean`: Section 6 Definition 6.7
  (`CriticalModel.graphCoding`), Claim 6.8 (`not_query_of_isIllFormedIter`), and Claim 6.9
  (`hasHom_nStepIteration_of_completeWalk`, `query_of_isGoodIter`).
- `Papers/arxiv_2209_11177/Iterable.lean`: Section 6 Claim 6.10 (`not_query_of_isBadIter`) and
  Proposition 6.1 (`uniformReliability_sharpPHard_of_forall_iterable`).
- `Papers/arxiv_2209_11177/Main.lean`: Theorem 1.3 (`uniformReliability_sharpPHard`,
  `arityTwoUniformReliability_sharpPHard`), tight-edge dichotomy
  (`uniformReliability_sharpPHard_of_hasTightEdge`), `P = NP` collapse corollary
  (`uniformReliability_polyTime_implies_P_eq_NP`), Lemma 2.8 (`prob_saturation_lt`), Conjecture 1.2
  (`UniformReliabilityDichotomyConjecture`, `UnboundedUniformReliabilityConjecture`), and concrete
  non-degenerate joint non-vacuity witnesses (`stReachQuery_sharpPHard`,
  `nonIterReachQuery_sharpPHard`).

Shared computational complexity infrastructure for polynomial-time rational counting Turing
reductions, non-adaptive polynomial-time batch reductions, and exact univariate rational Lagrange
interpolation is formalized in `PaperLib/Computability/Complexity/RatCountingTuring.lean` on top of
`CslibFrontier.Computability.Complexity.Reduction.CountingTuring` and
`CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT`.

## Main Results Correspondence

| Paper statement | Lean declaration |
| :--- | :--- |
| Conjecture 1.2 (`con:goal`) | `Papers.arxiv_2209_11177.UniformReliabilityDichotomyConjecture` |
| Theorem 1.3 (`thm:main`, binary signature) | `Papers.arxiv_2209_11177.uniformReliability_sharpPHard` |
| Theorem 1.3 (`thm:main`, unary/binary signature) | `Papers.arxiv_2209_11177.arityTwoUniformReliability_sharpPHard` |
| Proposition 2.2 (`prp:pp2dnfhard`) | `Papers.arxiv_2209_11177.pp2dnfProb_sharpPHard` |
| Proposition 2.4 (`prp:stconhard`) | `Papers.arxiv_2209_11177.ustconProb_sharpPHard` |
| Proposition 2.5 (`prp:stconhard2`) | `Papers.arxiv_2209_11177.ustconProb_sharpPHard_le` |
| Proposition 2.6 (`prp:stcon1hard`) | `Papers.arxiv_2209_11177.ustconProb_one_sharpPHard` |
| Proposition 2.7 (`prp:stcon2hard`) | `Papers.arxiv_2209_11177.ustconProb_edgeOne_sharpPHard` |
| Lemma 2.8 (`lem:proba`) | `Papers.arxiv_2209_11177.prob_saturation_lt` |
| Claim 3.3 (`clm:dissochom`) | `Papers.arxiv_2209_11177.dissoc_hasHom`, `extDissoc_hasHom` |
| Theorem 3.4 (`thm:tight`) | `Papers.arxiv_2209_11177.exists_tightEdge_of_isUnbounded` |
| Claims 4.4, 4.13, 4.15 | `Query.dissoc_of_edgeWeight_lt`, `Query.dissoc_of_extraWeight_lt`, `Query.dissoc_of_lexWeight_lt` |
| Claim 4.8 (`clm:clean`) | `Papers.arxiv_2209_11177.Query.exists_clean_tightEdge` |
| Proposition 4.17 (`prp:critical`) | `Papers.arxiv_2209_11177.Query.exists_criticalModel` |
| Lemma 4.18 (`lem:fctremove`) | `Papers.arxiv_2209_11177.subinstance_weight_step` |
| Proposition 5.3 (`prp:pp2dnf2`) | `Papers.arxiv_2209_11177.uniformReliability_sharpPHard_of_nonIterable` |
| Proposition 5.5 (`prp:badill2`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_of_isIllFormed` |
| Lemma 5.7 (`lem:negligible`) | `Papers.arxiv_2209_11177.CriticalModel.exists_satPoly_invalid_lt` |
| Proposition 5.9 (`prp:good2`) | `Papers.arxiv_2209_11177.CriticalModel.hasHom_of_isGoodSat` |
| Proposition 5.10 (`prp:bad2`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_of_isBadSat` |
| Proposition 6.1 (`prp:ustcon`) | `Papers.arxiv_2209_11177.uniformReliability_sharpPHard_of_forall_iterable` |
| Claim 6.3 (`clm:finedissoc`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_fineDissoc` |
| Claim 6.4 (`clm:pure`) | `Papers.arxiv_2209_11177.exists_nonIterable_of_criticalExtraWeight_pos` |
| Proposition 6.6 (`prp:iterability`) | `Papers.arxiv_2209_11177.CriticalModel.nStepIteration_isSubinstanceMinimal` |
| Claim 6.8 (`clm:ill3`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_of_isIllFormedIter` |
| Claim 6.9 (`clm:good3`) | `Papers.arxiv_2209_11177.CriticalModel.hasHom_nStepIteration_of_completeWalk` |
| Claim 6.10 (`clm:bad3`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_of_isBadIter` |
| Lemma 6.12 (`lem:lopsided`) | `Papers.arxiv_2209_11177.CriticalModel.not_query_explosion` |
