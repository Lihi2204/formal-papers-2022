# The Complexity of Contracting Bipartite Graphs into Small Cycles (`arXiv:2206.07358`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Complexity of Contracting Bipartite Graphs into Small Cycles*
- **Author(s)**: R. Krithika, Roohani Sharma, Prafullkumar Tale
- **Copyright**: Copyright © 2022 R. Krithika, Roohani Sharma, Prafullkumar Tale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07358 (`arXiv:2206.07358`); DOI: https://doi.org/10.46298/dmtcs.14658; Discrete Mathematics & Theoretical Computer Science, vol. 27:3, Graph Theory (December 3, 2025) dmtcs:14658
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary

This package provides a complete Lean 4 formalization under standard Lean axioms of
*"The Complexity of Contracting Bipartite Graphs into Small Cycles"* by R. Krithika, Roohani
Sharma, and Prafullkumar Tale (`arXiv:2206.07358`, DMTCS 27:3, 2025). Using the canonical
multi-tape Turing-machine complexity framework (`Cslib.Complexity.NP`, `Cslib.Complexity.P`,
`Cslib.Complexity.NPComplete`, `Cslib.Complexity.PromiseNP`,
`Cslib.Complexity.PromiseProblem.NPHard`, `Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`,
and `Cslib.Complexity.encCNF`) and Mathlib's `SimpleGraph` (`cycleGraph`,
`completeBipartiteGraph`, `IsBipartite`, `CliqueFree`, `ediam`, `diam`), every definition,
observation, lemma, theorem, and the concluding `K_{p,q}` remark generalization is proved without
extra axioms or unproved assumptions, in both decision-language and promise-problem formulations.

## Module Structure

- `Papers/arxiv_2206_07358.lean`: Top-level umbrella re-exporting all modules of
  `Papers.arxiv_2206_07358`.
- `Papers/arxiv_2206_07358/Defs.lean`: Section 2 preliminaries, Definition 2.1
  (`IsContractionMap`, `IsWitnessStructure`, `IsContractibleTo`), decision and promise problem
  definitions, positive NAE-SAT incidence bridge, cycle automorphisms, and witness-structure
  obstruction lemmas.
- `Papers/arxiv_2206_07358/BipartiteC5.lean`: Section 3 construction of `H` and `G`, selective
  edge-subdivision equivalence (Lemma 1), witness-structure properties (Observations 1–2, Lemma 2),
  satisfiability equivalence (Lemmas 3–4), polynomial-time reduction `toBipartiteC5`, and
  Theorem 1 (`bipartite_c5_contractibility_npComplete`,
  `bipartite_c5_contractibility_promise_npHard`, `c5_contractibility_npComplete`).
- `Papers/arxiv_2206_07358/BipartiteC4.lean`: Section 4 construction of the self-dual bipartite
  graph `G`, Definition 4.1 (`IsNiceC4WitnessStructure`), existence and base separation of nice
  `C_4`-witness structures (Lemmas 5–6), satisfiability equivalence (Lemmas 7–8), polynomial-time
  reduction `toBipartiteC4`, and Theorem 2 (`bipartite_c4_contractibility_npComplete`,
  `bipartite_c4_contractibility_promise_npHard`, `c4_contractibility_npComplete`).
- `Papers/arxiv_2206_07358/K4FreeDiam2.lean`: Section 5 construction of the `K_4`-free diameter-`2`
  reduction graph for `K_{p,q}` (`p, q ≥ 2`) and `C_4 ≅ K_{2,2}`, polynomial-time reduction
  `toK4FreeDiam2`, Theorem 3 (`k4Free_diam2_c4_contractibility_npComplete`,
  `k4Free_diam2_nat_c4_contractibility_npComplete`,
  `k4Free_diam2_c4_contractibility_promise_npHard`), and the Remark generalization
  (`k4Free_diam2_biclique_contractibility_npComplete`,
  `k4Free_diam2_biclique_contractibility_promise_npHard`).

Shared textbook-general theory lives in `PaperLib.Combinatorics.SimpleGraph.Contractibility`
(surjective contraction maps, witness structures, degree-two rerouting, stepwise single-edge
contractibility, invariants, and cycle classification),
`PaperLib.Computability.Complexity.PositiveNAESAT` (`NP`-completeness of positive NAE-SAT variants
and set splitting), and `PaperLib.Computability.Complexity.GraphContractibility` (`NP` membership
of fixed-pattern `H`-contractibility and restricted-class completeness transfer).

## Source Correspondence

| Source item (`main-arXiv.tex`) | Lean declaration(s) in `Papers.arxiv_2206_07358` |
| :--- | :--- |
| Theorem 1 | `bipartite_c5_contractibility_npComplete`, `bipartite_c5_contractibility_promise_npHard`, `c5_contractibility_npComplete` |
| Theorem 2 | `bipartite_c4_contractibility_npComplete`, `bipartite_c4_contractibility_promise_npHard`, `c4_contractibility_npComplete` |
| Definition 2.1 | `IsContractionMap`, `IsWitnessStructure`, `IsContractibleTo`, `isContractibleTo_iff_witnessStructure` |
| Lemma 1 | `c5HGraph_contractible_iff_c5GGraph`, `c5GGraph_isContractibleTo_c5HGraph`, `restrict_c5GGraph_to_c5HGraph` |
| Observation 1 | `obs_c5_bipart` |
| Observation 2 | `obs_c5H_prop` |
| Lemma 2 | `c5H_base_pairwise_diff_witness`, `c5G_base_pairwise_diff_witness` |
| Lemma 3 | `c5HGraph_contractible_of_posNAESat` |
| Lemma 4 | `posNAESat_of_c5HGraph_contractible` |
| Definition 4.1 (nice `C_4`-witness structure) | `IsNiceC4WitnessStructure`, `c4PairFamily` |
| Lemma 5 | `exists_isNiceC4WitnessStructure` |
| Lemma 6 | `IsNiceC4WitnessStructure.base_pairwise_diff` |
| Lemma 7 | `c4BipGraph_contractible_of_posNAESat` |
| Lemma 8 | `posNAESat_of_c4BipGraph_contractible` |
| Theorem 3 | `k4Free_diam2_c4_contractibility_npComplete`, `k4Free_diam2_nat_c4_contractibility_npComplete`, `k4Free_diam2_c4_contractibility_promise_npHard` |
| Remark (Section 5.1, `K_{p,q}` for `p, q ≥ 2`) | `k4Free_diam2_biclique_contractibility_npComplete`, `k4Free_diam2_biclique_contractibility_promise_npHard` |

## Formalization Notes

All compiled theorems, lemmas, observations, definitions, and the Section 5.1 remark generalization
in `arXiv:2206.07358` hold as stated under standard Lean axioms. For completeness, each restricted
`NP`-completeness theorem is provided both as a decision language on `Cslib.Complexity.Graph`
(requiring membership in the restricted graph class together with cycle or biclique
contractibility) and as a restricted promise problem in `Cslib.Complexity.PromiseNP` proved
`Cslib.Complexity.PromiseProblem.NPHard`; for Theorem 3, diameter `2` is stated using both
non-totalized extended diameter `SimpleGraph.ediam = 2` and `SimpleGraph.diam = 2` (which are
equivalent since `2 ≠ 0`). Lemma 2 is proved both for `H` (as analyzed in the paper's proof) and
for `G` (as written in the lemma statement, for `N ≥ 1`).
