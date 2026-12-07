# Formalization of arXiv:2205.02296 — *Counterexample to a conjecture of Aharoni and Korman*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Dominic van der Zypen, *Counterexample to a conjecture of Aharoni and Korman*
(`main.tex`, `arXiv:2205.02296`, posted 2022-05-04).  
**Umbrella Target**: `Papers.arxiv_2205_02296` (`Papers/arxiv_2205_02296.lean`).  
**Scope**: Complete, `sorry`-free formalization in Lean 4 using standard axioms (`propext`,
`Classical.choice`, `Quot.sound` only), built on `Mathlib` and
`PaperLib.Combinatorics.Hypergraph.EdgeCover`.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Counterexample to a conjecture of Aharoni and Korman*
- **Author(s)**: Dominic van der Zypen
- **Source**: [https://arxiv.org/abs/2205.02296](https://arxiv.org/abs/2205.02296) (`arXiv:2205.02296v1`, posted 2022-05-04)
- **Copyright**: Copyright © 2022 Dominic van der Zypen (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2205_02296.lean` and `Papers/arxiv_2205_02296/Counterexample.lean`) and accompanying `README.md` files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, observation, lemma, and conjecture were translated into Lean 4 declarations with machine-checked proofs.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Mathematical Overview

- **Hypergraphs, Edge Covers, and Strong Minimality (`PaperLib.Combinatorics.Hypergraph.EdgeCover`)**:
  - Formalizes finite-edge hypergraphs (`Hypergraph.HasFiniteEdges`), the hypergraph of all finite
    subsets of a vertex set (`Hypergraph.finiteSubsetsOn`), edge covers (`Hypergraph.IsEdgeCover`),
    inclusion-minimal edge covers (`Hypergraph.IsMinimalEdgeCover`), and strongly minimal edge
    covers (`Hypergraph.IsStronglyMinimalEdgeCover`).
  - Proves that strongly minimal edge covers are inclusion-minimal
    (`Hypergraph.IsStronglyMinimalEdgeCover.isMinimalEdgeCover`), antichain and union-exclusion
    properties of inclusion-minimal edge covers (`Hypergraph.IsMinimalEdgeCover.not_subset_of_ne`,
    `Hypergraph.IsMinimalEdgeCover.union_notMem`), and finite existence and witness results.
- **Counterexample and Refutation (`Papers.arxiv_2205_02296.Counterexample`, in
  `namespace Papers.arxiv_2205_02296`)**:
  - Recalls Observation 1.1 as
    `Papers.arxiv_2205_02296.isMinimalEdgeCover_of_isStronglyMinimalEdgeCover`.
  - Constructs `Papers.arxiv_2205_02296.omegaFiniteHypergraph := finiteSubsetsOn (Set.univ : Set ℕ)`,
    verifies that it has finite edges
    (`Papers.arxiv_2205_02296.omegaFiniteHypergraph_hasFiniteEdges`), covers `ℕ`
    (`Papers.arxiv_2205_02296.sUnion_edgeSet_omegaFiniteHypergraph`), and genuinely admits an
    inclusion-minimal edge cover via singletons
    (`Papers.arxiv_2205_02296.isMinimalEdgeCover_singletons_omegaFiniteHypergraph`).
  - Proves Lemma 2.1: every edge cover of a finite-edge hypergraph with an
    infinite vertex set contains two distinct edges
    (`Papers.arxiv_2205_02296.exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges`), and for
    any inclusion-minimal edge cover `M` of `finiteSubsetsOn s` (with `s.Infinite`), replacing
    `{a, b}` by `{a ∪ b}` yields an edge cover `K` with `#(K \ M) = 1 < 2 = #(M \ K)`
    (`Papers.arxiv_2205_02296.exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn`),
    ruling out strongly minimal edge covers
    (`Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite`,
    `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`,
    `Papers.arxiv_2205_02296.not_exists_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`).
  - Formulates Conjecture 5.4 of Aharoni and Korman
    (`Papers.arxiv_2205_02296.AharoniKormanConjecture`, requiring no isolated vertices
    `⋃₀ E(H) = V(H)` so the hypothesis is non-vacuous) and refutes it at every universe level
    (`Papers.arxiv_2205_02296.not_aharoniKormanConjecture`) as well as directly at universe
    level `0` (`Papers.arxiv_2205_02296.not_aharoniKormanConjecture_type0`).

## Source Correspondence

| Source location (`main.tex`) | Module | Lean declarations |
|:--- |:--- |:--- |
| Section 1 (`Introduction`, lines 41–51) | `Mathlib.Combinatorics.Hypergraph.Basic`, `PaperLib.Combinatorics.Hypergraph.EdgeCover` | `Hypergraph`, `Hypergraph.HasFiniteEdges`, `Hypergraph.IsEdgeCover`, `Hypergraph.IsMinimalEdgeCover`, `Hypergraph.IsStronglyMinimalEdgeCover` |
| Section 1 (Observation 1.1 `\label{minobs}`, lines 53–59) | `Papers.arxiv_2205_02296.Counterexample` | `Papers.arxiv_2205_02296.isMinimalEdgeCover_of_isStronglyMinimalEdgeCover` |
| Section 2 (Conjecture 5.4 of Aharoni and Korman, lines 63–65) | `Papers.arxiv_2205_02296.Counterexample` | `Papers.arxiv_2205_02296.AharoniKormanConjecture`, `Papers.arxiv_2205_02296.aharoniKormanConjecture_def`, `Papers.arxiv_2205_02296.not_aharoniKormanConjecture`, `Papers.arxiv_2205_02296.not_aharoniKormanConjecture_type0` |
| Section 2 (Lemma 2.1 `\label{mainlemma}`, lines 66–87) | `Papers.arxiv_2205_02296.Counterexample` | `Papers.arxiv_2205_02296.omegaFiniteHypergraph`, `Papers.arxiv_2205_02296.omegaFiniteHypergraph_hasFiniteEdges`, `Papers.arxiv_2205_02296.sUnion_edgeSet_omegaFiniteHypergraph`, `Papers.arxiv_2205_02296.isMinimalEdgeCover_singletons_omegaFiniteHypergraph`, `Papers.arxiv_2205_02296.exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges`, `Papers.arxiv_2205_02296.exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn`, `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite`, `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`, `Papers.arxiv_2205_02296.not_exists_isStronglyMinimalEdgeCover_omegaFiniteHypergraph` |
