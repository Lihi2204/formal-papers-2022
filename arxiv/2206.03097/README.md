# Locality-Sensitive Bucketing Functions for the Edit Distance (`arXiv:2206.03097`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ke Chen and Mingfu Shao, *Locality-sensitive bucketing
functions for the edit distance* (`arXiv:2206.03097`, WABI 2022). All definitions, algorithms,
lemmas, theorems, summary corollaries, and theoretical remarks of Sections 2–5 and 7 are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing
the canonical Levenshtein edit distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`
from `CslibFrontier` and Hamming distance from `Mathlib`.

## Source & Attribution

- **Title**: *Locality-sensitive bucketing functions for the edit distance*
- **Author(s)**: Ke Chen, Mingfu Shao
- **Copyright**: Copyright © 2022 Ke Chen, Mingfu Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03097 (`arXiv:2206.03097v2`); DOI: https://doi.org/10.4230/LIPIcs.WABI.2022.22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Conventions

- **Sequences and edit distance**: Length-`n` sequences over a finite alphabet `α` (`|α| > 1` as
  the standing hypothesis of Section 2) are represented by `Fin n → α`, with edit distance
  `seqEditDist s t := editDist Costs.unit (List.ofFn s) (List.ofFn t)` reusing
  `CslibFrontier.Algorithms.Lean.EditDistance.Basic`. Positive sequence length (`0 < n`, or
  `n + 1` in the recursive Section 4.3 construction) is stated explicitly where required, matching
  the paper's convention (`n = 1` base case and `|Σ|^{n-1}` counts).
- **Open Conjecture (Section 4.2)**: The conjecture that every `(r, r)`-guaranteed subset is
  `(r + 1, r + 1)`-guaranteed (`main.tex:675-677`) is defined purely as a `Prop`
  (`Papers.arxiv_2206_03097.GuaranteedMonotoneConjecture`), never as an axiom, and its `r = 1`
  case is proved unconditionally (`guaranteedMonotoneConjecture_one`).
- **Empirical simulations (Section 6)**: Section 6 reports empirical Monte Carlo frequencies over
  100,000 random pairs of length-20 sequences (not formal theorems) and restates the theoretical
  odd-`r` gap analysis (`main.tex:1189-1198`); the theoretical gap characterization and an explicit
  witness pair are formalized in `GuaranteedSubsets.lean`.

## Module Structure

- `Papers/arxiv_2206_03097.lean`: Root re-export module for `Papers.arxiv_2206_03097`.
- `Papers/arxiv_2206_03097/Defs.lean`: Metric laws and script-splitting theory for
  `editDist Costs.unit`, equal-length edit/Hamming distance bridge, `r`-neighborhoods `N_n^r(s)`,
  `(d₁, d₂)`-sensitivity (`IsLSB`), Lemma 1 (`lem:ind-set2`), neighborhood bucketing `f^r_B`, and
  `(d₁, r)`-guaranteed subsets (`IsGuaranteed`).
- `Papers/arxiv_2206_03097/OptimalOneTwo.lean`: Section 3 lower bounds (Lemmas 2–3), Algorithm H,
  optimality and sensitivity proofs (Lemmas 4–5), and Theorem 1 (`thm:ints-1`).
- `Papers/arxiv_2206_03097/GuaranteedSubsets.lean`: Sections 4.1–4.2 — full-space guarantees
  (Lemma 6), exact odd-`r` gap characterization and witness, Section 4.2 Conjecture, hierarchy
  results (Lemmas 7–8), and `(1, 1)`-guaranteed lower bounds (Lemma 9).
- `Papers/arxiv_2206_03097/ConstructionAndThreeFive.lean`: Sections 4.3–4.4, 5, and 7 — recursive
  partition `B_{n+1}^i`, linear-time backward-scan membership query, optimality proofs
  (Lemmas 10–11), Theorem 2 (`thm:h2c`), Table 1 summary corollaries, maximal independent set
  characterization, and concrete DNA-alphabet (`Fin 4`) witnesses.

## Result Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2206_03097.*`) |
| :--- | :--- |
| Section 2, equations (1)–(2) (L211–217) | `IsLSB`, `isLSB_iff` |
| Section 2, nonempty bucket sets (L232–235) | `IsLSB.nonempty` |
| Section 2, `N_n^d(s)` (L264–267) | `neighborhood`, `card_neighborhood_one` |
| Lemma 1 (`lem:ind-set2`, L286–302) | `IsLSB.card_ge_of_pairwise_dist` |
| Lemma 2 (`lem:int-1-fs-minimum`, L317–330) | `IsLSB.card_ge_length` |
| Lemma 3 (`lem:int-1-minimum`, L333–368) | `IsLSB.card_buckets_ge` |
| Algorithm H (L381–398) | `algHRun`, `algH`, `mem_algH_iff` |
| Lemma 4 (`lem:int-1-optimal`, L454–481) | `algH_optimal` |
| Lemma 5 (`lem:int-1-sensitive`, L484–504) | `algH_isLSB` |
| Theorem 1 (`thm:ints-1`, L512–516) | `exists_optimal_one_two_lsb` |
| Section 4, `f^r_B` and `(d₁, r)`-guaranteed (L531–570) | `neighborhoodBucketing`, `IsGuaranteed`, `isLSB_neighborhoodBucketing_iff` |
| Lemma 6 (`lem:int-1-injective`, L580–618) | `univ_isGuaranteed_even`, `univ_isGuaranteed_odd`, `isLSB_neighborhoodBucketing_univ_even`, `isLSB_neighborhoodBucketing_univ_odd` |
| Section 4.1 / Section 6, odd-`r` gap at `2r` (L642–645, L1189–1198) | `inter_neighborhood_nonempty_odd_gap_iff`, `exists_odd_gap_pair` |
| Conjecture (Section 4.2, L675–677) | `GuaranteedMonotoneConjecture`, `guaranteedMonotoneConjecture_one` |
| Lemma 7 (`lem:r-implies-rplus2`, L680–701) | `IsGuaranteed.add_two` |
| Lemma 8 (`lem:1-implies-all`, L704–737) | `IsGuaranteed.of_one_one` |
| Lemma 9 (`lem:tau1`, L748–785) | `IsGuaranteed.card_inter_neighborhood_one_ge`, `IsGuaranteed.card_ge_pow_sub_one`, `IsGuaranteed.card_alphabet_mul_card_ge` |
| Section 4.3, recursive partition `B_n^i` (L808–883) | `partitionSet`, `partitionSet_disjoint`, `biUnion_partitionSet`, `card_partitionSet` |
| Lemma 10 (`lem:1-construction`, L885–929) | `partitionSet_isMinimumGuaranteed`, `exists_optimal_one_one_guaranteed` |
| Lemma 11 (`lem:1-fs`, L942–989) | `card_neighborhood_one_inter_partitionSet`, `card_neighborhoodBucketing_one_partitionSet` |
| Section 4.3, `O(n)` membership query (L997–1026) | `backwardScanIndex`, `mem_partitionSet_iff_backwardScanIndex` |
| Theorem 2 (`thm:h2c`, L1074–1111) | `isLSB_three_five_of_one_one` |
| Section 5, Table 1 summary bounds (L1126–1155) | `isLSB_partitionSet_three_five`, `isLSB_partitionSet_r` |
| Section 7, maximal independent set in `G_n^1` (L1333–1336) | `partitionSet_isMaximalIndependent` |
| Section 4.3, DNA examples `n = 2, 3` (L841–857) | `dna_len2_partitionSet_witness`, `dna_len3_partitionSet_witness` |
