# Take-Away Impartial Combinatorial Games on Hypergraphs (`arXiv:2203.09696`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T. H. Molena, *Take-Away Impartial Combinatorial Games on Hypergraphs
and Other Related Geometric and Discrete Structures* (`arXiv:2203.09696`). Three compiled Section 2
claims (**Lemma 4**, **Lemma 6**, and **Theorem 7**) fail for an overlooked sixth subcategory
combination (**Group VI**) and are formally refuted and sharply repaired (see
[## Formalization Notes](#formalization-notes)), while all sound results and downstream theorems
(**Theorems 8–10** and Part 3 applications) are proved in full.

## Source & Attribution

- **Title**: *Take-Away Impartial Combinatorial Games on Hypergraphs and Other Related Geometric and Discrete Structures*
- **Author(s)**: T. H. Molena
- **Copyright**: Copyright © 2022 T. H. Molena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09696 (`arXiv:2203.09696`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Section 2 Refutations and Sharp Repairs

Three compiled claims in Section 2 of `research.tex` (`arXiv:2203.09696v1`)
overlook the sixth subcategory combination **Group VI** (`subcatA = ∅`, `subcatB ≠ ∅`, `subcatC ≠ ∅`),
which is inhabited under all standing Section 1 requirements by the minimal `Fin 5` special
hypergraph `Papers.arxiv_2203_09696.groupVIWitnessFinFive`
(`Papers.arxiv_2203_09696.groupVIWitnessFinFive_isSpecial`,
`Papers.arxiv_2203_09696.groupVIWitnessFinFive_isGroupVI`). Each claim is refuted by a public
zero-`sorry` theorem under standard Lean axioms only and sharply repaired:

- **Lemma 4 (`research.tex:320-337`, `arXiv:2203.09696v1`)**: refuted by
  `Papers.arxiv_2203_09696.lemma4_refuted` (via `Papers.arxiv_2203_09696.groupVIWitnessFinFive`)
  and sharply repaired in `Papers.arxiv_2203_09696.lemma4_repaired`.
- **Lemma 6 / Corollary 6 (`research.tex:362-376`, `arXiv:2203.09696v1`)**: refuted by
  `Papers.arxiv_2203_09696.lemma6_refuted` and sharply repaired in
  `Papers.arxiv_2203_09696.lemma6_repaired` and `Papers.arxiv_2203_09696.groups_pairwise_disjoint`.
- **Theorem 7 (`research.tex:378-668`, `arXiv:2203.09696v1`)**: refuted by
  `Papers.arxiv_2203_09696.theorem7_refuted` (with
  `Papers.arxiv_2203_09696.theorem7_counterexample_grundy` proving `takeAwayGrundy = 0` on
  `groupVIWitnessFinFive`) and sharply repaired in `Papers.arxiv_2203_09696.theorem7_repaired`.

Every downstream result (`Papers.arxiv_2203_09696.theorem8`, `Papers.arxiv_2203_09696.theorem9`,
`Papers.arxiv_2203_09696.theorem10`, `Papers.arxiv_2203_09696.groupVI_even_takeAwayGrundy`,
`Papers.arxiv_2203_09696.isPPosition_iff_of_isSpecialHypergraph`,
`Papers.arxiv_2203_09696.isNPosition_iff_of_isSpecialHypergraph`, and Part 3 applications) remains
true under all standing hypotheses and is formalized in full without conditional wrappers.

### Proof and Statement Details

Formal verification of `research.tex` (`arXiv:2203.09696v1`)
identified three mathematical discrepancies in Section 2 stemming from the overlooked sixth
subcategory combination **Group VI** (`A = ∅`, `B ≠ ∅`, `C ≠ ∅`), together with two minor
typographical slips inside the inductive proofs of Theorems 9 and 10:

- **Lemma 4 (`research.tex:320-337`, `arXiv:2203.09696v1`)**: The compiled statement asserts that no
  special hypergraph has `V(CatX) ⊆ B ∪ C` with both `B ≠ ∅` and `C ≠ ∅`. In the proof
  (`research.tex:333-334`), Lemma 2 (`|E(CatY)| = |V(CatX)|` when `V(CatX) ⊆ B`) is applied as if
  it held whenever `V(CatY)` contains only `S` and `B`, whereas double counting gives
  `|E(CatY)| = |B|`, leaving `|C| = |V(CatX)| - |B|` unconstrained and possibly positive. On
  `V = {0, 1, 2, 3, 4}` with special vertex `S = 4`, Category X hyperedge `{0, 1, 2, 3}`, and
  Category Y hyperedges `{{4, 0, 1}, {4, 1, 2}, {4, 2, 0}}` (`groupVIWitnessFinFive` on `Fin 5`),
  every Section 1 requirement holds with `A = ∅`, `B = {0, 1, 2} ≠ ∅`, and `C = {3} ≠ ∅`
  (`lemma4_refuted`). The sharp repair `lemma4_repaired` proves that whenever `subcatA H = ∅`,
  `|E(CatY)| = |B|` and `3 ≤ |E(CatY)|` when `B` is nonempty.
- **Lemma 6 / Corollary 6 and Remark (`research.tex:362-376`, `arXiv:2203.09696v1`)**: Because Lemma 4
  does not rule out Group VI (`A = ∅`, `B ≠ ∅`, `C ≠ ∅`), there are six pairwise-disjoint groups
  rather than five, and `subcatA H` is nonempty outside Groups II and VI (`lemma6_refuted`,
  repaired in `lemma6_repaired` and `groups_pairwise_disjoint`).
- **Theorem 7 (`research.tex:378-668`, `arXiv:2203.09696v1`)**: The inductive proof
  (`research.tex:492-493, 573-574`) relies on Lemma 6 to assume `A ≠ ∅`. For a Group VI hypergraph
  with odd `|E(CatY)|`, deleting `S` yields `2`, deleting `v ∈ B ∪ C` yields `3`, deleting the
  Category X edge yields `2`, and deleting any Category Y edge enters Group IV or V with even
  `|E(CatY)|` (value `4`), giving option values `{2, 3, 4}` and `g(T) = 0 ≠ 1`
  (`theorem7_counterexample_grundy`, `theorem7_refuted`). The sharp repair `theorem7_repaired`
  proves that for odd `|E(CatY)|`, `T.takeAwayGrundy = 1` when `subcatA T` is nonempty and
  `T.takeAwayGrundy = 0` when `subcatA T = ∅` (Group VI).
- **Downstream impact on Theorems 8–10**: Theorem 8 (`g(T) = 4` for Groups III/IV/V with positive
  even `|E(CatY)|`) remains true as stated: in Case 6 (`research.tex:763-770, 857-866`), even when
  deleting a Category Y edge enters Group VI (value `0` instead of `1`), `{0, 1, 2, 3}` are
  already attained by the remaining options, so `mex` remains `4`. For completeness,
  `groupVI_even_takeAwayGrundy` proves `g(T) = 3` for Group VI hypergraphs with positive even
  `|E(CatY)|`, and `isPPosition_iff_of_isSpecialHypergraph` /
  `isNPosition_iff_of_isSpecialHypergraph` give the full six-group P/N classification.
- **Minor proof-text typos in Theorems 9 and 10**: In Theorem 9 (`research.tex:951`), the
  inductive step writes `"Prove that g(T) = 4."` instead of `"g(T) = 0."`; the statement
  (`research.tex:873-874`) and calculation (`mex {2, 3, 1, 1} = 0`) are unaffected (`theorem9`).
  In Theorem 10 (`research.tex:1093`), the inductive hypothesis writes `"g(T) = 4"` instead of
  `"g(T) = 3"`; the statement (`research.tex:1019-1020`) and calculation (`mex {2, 0, 1, 1} = 3`)
  are unaffected (`theorem10`).

## Module Structure

- [Papers/arxiv_2203_09696.lean](Papers/arxiv_2203_09696/): root export module.
- [Defs.lean](Papers/arxiv_2203_09696/Defs.lean): Category X and Category Y hyperedge/vertex definitions,
  `IsSpecialHypergraph`, canonical `catXEdge` and `specialVertex`, subcategories `A`, `B`, `C`,
  double-counting identity (`|A| + 2|B| = 2|E(CatY)|`), six-group classification (`IsGroupI`
  through `IsGroupVI`), Take-Away move-transition formulas, and `groupVIWitnessFinFive`.
- [StructuralLemmas.lean](Papers/arxiv_2203_09696/StructuralLemmas.lean): Lemmas 1–3 and 5, refutations and repairs of
  Lemmas 4 and 6, pairwise disjointness of the six groups, and finite non-vacuity witnesses for
  all six groups (including Figure 3 examples).
- [GrundyValues.lean](Papers/arxiv_2203_09696/GrundyValues.lean): simultaneous strong induction across all six groups
  (`takeAwayGrundy_of_isSpecialHypergraph`), refutation and repair of Theorem 7, Theorems 8–10,
  `groupVI_even_takeAwayGrundy`, full P/N-position characterization, embedding/isomorphism
  transfer, and `2 * k`-gonal pyramid face hypergraphs (`pyramidFaceHypergraph`).

## Source Correspondence

| Paper item (`research.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 1 (`78-248`) | `catXEdges`, `catYEdges`, `IsSpecialHypergraph`, `subcatA/B/C` | Double counting in `subcatA_ncard_add_two_mul_subcatB_ncard` |
| Barnard Thm 2.4 & 2.8 (`247`) | `Hypergraph.takeAwayGrundy_of_forall_odd_ncard`, `takeAwayGrundy_of_edgeSet_eq_singleton` | Proved under standard Lean axioms in `PaperLib` |
| Lemma 1 (`253-264`) | `Papers.arxiv_2203_09696.lemma1` | Proved |
| Lemma 2 (`270-279`) | `Papers.arxiv_2203_09696.lemma2` | Proved |
| Lemma 3 (`289-310`) | `Papers.arxiv_2203_09696.lemma3` | Proved |
| Lemma 4 (`320-337`) | `lemma4_refuted`, `lemma4_repaired` | Refuted on `Fin 5` and sharply repaired (see Formalization Notes) |
| Lemma 5 (`339-360`) | `Papers.arxiv_2203_09696.lemma5` | Proved |
| Lemma 6 (`362-376`) | `lemma6_refuted`, `lemma6_repaired`, `groups_pairwise_disjoint` | Refuted (omits Group VI) and repaired (see Formalization Notes) |
| Theorem 7 (`378-668`) | `theorem7_counterexample_grundy`, `theorem7_refuted`, `theorem7_repaired` | Refuted on `Fin 5` (`g = 0`) and sharply repaired (see Formalization Notes) |
| Theorem 8 (`670-869`) | `Papers.arxiv_2203_09696.theorem8` | Proved as stated (`g = 4`) |
| Theorem 9 (`871-1014`) | `Papers.arxiv_2203_09696.theorem9` | Proved as stated (`g = 0`; proof text note in Formalization Notes) |
| Theorem 10 (`1017-1157`) | `Papers.arxiv_2203_09696.theorem10` | Proved as stated (`g = 3`; proof text note in Formalization Notes) |
| Group VI even parity | `groupVI_even_takeAwayGrundy`, `isPPosition_iff_of_isSpecialHypergraph` | Full 6-group P/N classification |
| Part 3 Applications (`1159-1172`) | `takeAwayGrundy_image_equiv_of_isSpecial`, `pyramidFaceHypergraph_takeAwayGrundy` | Isomorphism transfer and `2 * k`-gonal pyramid realization (`k ≥ 2`) |
