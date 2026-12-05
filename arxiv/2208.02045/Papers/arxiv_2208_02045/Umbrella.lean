module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import Papers.arxiv_2208_02045.SidorenkoUnions
public import Papers.arxiv_2208_02045.OddGirth
public import Papers.arxiv_2208_02045.KFourObstruction
public import Papers.arxiv_2208_02045.Multicolor
public import Papers.arxiv_2208_02045.FlagAlgebras
public import Papers.arxiv_2208_02045.ErrataCounterexamples
public import Papers.arxiv_2208_02045.FlagClasses
public import Papers.arxiv_2208_02045.FlagHalfCert
public import Papers.arxiv_2208_02045.FlagThirdCert

/-!
# Common Pairs of Graphs (`arXiv:2208.02045`)

Formalization in Lean 4 of Natalie Behague, Natasha Morrison, and Jonathan A. Noel,
*Common Pairs of Graphs* (`arXiv:2208.02045`, published in *Combinatorics, Probability and
Computing*, 2025, DOI `10.1017/s0963548325000094`), together with reusable graph-limit and
girth-Ramsey foundations in `PaperLib`.

## Main declarations

- `Papers.arxiv_2208_02045.IsCommonPair`, `Papers.arxiv_2208_02045.commonSet`: off-diagonal
  `(p₁, p₂)`-commonality and commonality set `π(H₁, H₂)`.
- `Papers.arxiv_2208_02045.isCommonPair_of_isSidorenko`,
  `Papers.arxiv_2208_02045.isCommonPair_sigmaGraph`,
  `Papers.arxiv_2208_02045.isCommonPair_replicateGraph`: commonality of Sidorenko pairs and
  disjoint unions.
- `Papers.arxiv_2208_02045.odd_girth_necessary_of_isCommonPair`,
  `Papers.arxiv_2208_02045.commonPair_cycleGraph_odd_iff`,
  `Papers.arxiv_2208_02045.eq_div_add_one_of_isCommonPair_odd_girth`: odd-girth necessary
  conditions and uniqueness of `p`.
- `Papers.arxiv_2208_02045.cliqueFree_four_of_isCommonPair`: every `(p₁, p₂)`-common pair
  consists of `K₄`-free graphs.
- `Papers.arxiv_2208_02045.not_isCommonPair_cycleGraph_four_five`,
  `Papers.arxiv_2208_02045.isCommonPair_cycleGraph_four_five_half`,
  `Papers.arxiv_2208_02045.isCommonPair_cycleGraph_four_five_third`: non-commonality of
  `(C₄, C₅)` for `p > 0.518` and flag-algebra commonality certificates at `p = 1/2` and `p = 1/3`.
- `Papers.arxiv_2208_02045.printedThirdMatrix_not_posSemidef`: counterexamples refuting the
  positive semidefiniteness of the four printed `(1/3, 2/3)` certificate matrices in Section 5.
- `Papers.arxiv_2208_02045.not_isCommonTuple_succ_of_not_isCommonTuple`,
  `Papers.arxiv_2208_02045.not_isCommonTuple_three_of_odd_min_girth`: multicolour commonality
  obstructions.

## Source correspondence

See `Papers/arxiv_2208_02045/README.md` for the full theorem-by-theorem mapping against
`common1.tex` (`arXiv:2208.02045`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2208_02045/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2208_02045

/-- `(C₄, C₅)` is both `(1/2, 1/2)`-common and `(1/3, 2/3)`-common (`th:Flag`). -/
theorem isCommonPair_cycleGraph_four_five_half_and_third :
    IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) (1 / 2) (1 / 2) ∧
      IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) (1 / 3) (2 / 3) :=
  ⟨isCommonPair_cycleGraph_four_five_half, isCommonPair_cycleGraph_four_five_third⟩

end Papers.arxiv_2208_02045
