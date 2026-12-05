module

/- Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
  word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
  https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
  under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
  (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
  statements and proofs translated and formalized in Lean 4; no endorsement by the original
  authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14762.SubgraphS33

/-!
# Appendix: 100-Line Refutation Certificate for the Subgraph `S` of `S(3, 3)`

This module encodes the exact 100-line branching refutation proof from the Appendix of Petyuk,
*On word-representability of simplified de Bruijn graphs* (arXiv:2210.14762), showing that the
17-vertex induced subgraph `S` of `S(3, 3)` (Figure 2) admits no semi-transitive orientation
with vertex 13 (`12 : Fin 17`, word `211`) as a source.

Each helper `copyZ` (`Z = 1..100`) corresponds verbatim to the Appendix line starting at Copy `Z`
(with vertex labels `1..17` shifted to `0..16 : Fin 17`), and `checkTree_appendixRefutationTree`
verifies the entire 100-branch certificate inside the Lean kernel via `decide`.
-/

namespace Papers.arxiv_2210_14762

private abbrev br (u v : Fin 17) (right left : RefutationTree) : RefutationTree :=
  .branch u v left right

private abbrev tr := RefutationTree.forceTri

private abbrev cf (cyc : List (Fin 17)) (next : RefutationTree) : RefutationTree :=
  .forceCycle cyc true next

private abbrev cb (cyc : List (Fin 17)) (next : RefutationTree) : RefutationTree :=
  .forceCycle cyc false next

private abbrev sc := RefutationTree.shortcut

private def copy100 : RefutationTree :=
  tr 14 11 13 <| cb [11, 14, 15, 12] <| cf [1, 16, 14, 11, 3] <| cb [13, 15, 16, 14] <|
  cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy99 : RefutationTree :=
  cb [11, 14, 15, 12] <| cf [11, 14, 13, 12] <| cb [13, 15, 16, 14] <| cf [1, 16, 14, 11, 3] <|
  cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <|
  cf [5, 9, 8, 6] <|
  cf [5, 10, 9, 6] <| sc [7, 6, 9, 8]

private def copy98 : RefutationTree :=
  cf [6, 9, 8, 7] <| cf [5, 10, 9, 6] <| cb [5, 9, 8, 6] <| cf [1, 5, 6, 7, 2] <|
  br 11 14 copy100 <|
  cf [11, 14, 13, 12] <| tr 15 13 14 <| cb [13, 15, 16, 14] <| cf [1, 16, 14, 11, 3] <|
  cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy97 : RefutationTree :=
  tr 14 11 13 <| cb [11, 14, 15, 12] <| cf [1, 16, 14, 11, 3] <| cb [13, 15, 16, 14] <|
  cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy96 : RefutationTree :=
  cb [11, 14, 15, 12] <| cf [11, 14, 13, 12] <| cb [13, 15, 16, 14] <| cf [1, 16, 14, 11, 3] <|
  cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy95 : RefutationTree :=
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| cf [2, 7, 8, 10, 4] <|
  br 11 14 copy97 <|
  cf [11, 14, 13, 12] <| tr 15 13 14 <| cb [13, 15, 16, 14] <| cf [1, 16, 14, 11, 3] <|
  cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy94 : RefutationTree :=
  tr 9 5 10 <| cf [5, 10, 8, 9] <| br 7 8 copy98 <| cf [2, 7, 8, 10, 4] <| br 14 15 copy99 <|
  tr 14 15 13 <| cf [11, 14, 13, 12] <| cf [1, 16, 14, 11, 3] <| cb [13, 15, 16, 14] <|
  cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <|
  cf [5, 9, 8, 6] <|
  cf [5, 10, 9, 6] <| sc [7, 6, 9, 8]

private def copy93 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy92 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy91 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy90 : RefutationTree :=
  cb [1, 16, 15, 12, 2] <| cb [13, 15, 16, 14] <| br 6 9 copy92 <| tr 6 9 5 <| tr 6 9 8 <|
  cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  sc [12, 15, 0, 2]

private def copy89 : RefutationTree :=
  cb [11, 14, 15, 12] <| cf [11, 14, 13, 12] <| cb [13, 15, 16, 14] <| cb [1, 16, 15, 12, 2] <|
  br 6 9 copy93 <| tr 6 9 5 <| tr 6 9 8 <| cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <|
  cb [0, 6, 5, 1] <|
  cf [0, 15, 16, 1] <| sc [12, 15, 0, 2]

private def copy88 : RefutationTree :=
  cf [6, 9, 8, 7] <| cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 6, 7, 2] <|
  cb [0, 15, 12, 2] <|
  cf [0, 15, 16, 1] <| cb [5, 9, 8, 6] <| cb [13, 15, 16, 14] <| cf [11, 14, 13, 12] <|
  sc [1, 16, 14, 11, 3]

private def copy87 : RefutationTree :=
  cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <| cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <|
  cf [5, 10, 8, 6] <|
  sc [2, 7, 8, 10, 4]

private def copy86 : RefutationTree :=
  tr 9 5 10 <| cf [5, 10, 8, 9] <| br 7 8 copy88 <| cf [2, 7, 8, 10, 4] <| br 14 15 copy89 <|
  tr 14 15 13 <| cf [11, 14, 13, 12] <| br 1 16 copy90 <| cf [1, 16, 14, 11, 3] <|
  cb [13, 15, 16, 14] <| br 6 9 copy91 <| tr 6 9 5 <| tr 6 9 8 <| cf [6, 9, 8, 7] <|
  cf [0, 6, 7, 2] <|
  cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| sc [12, 15, 0, 2]

private def copy85 : RefutationTree :=
  cb [1, 5, 4, 2] <| cf [1, 3, 4, 2] <| br 5 9 copy94 <| cb [4, 10, 9, 5] <| cf [5, 10, 9, 6] <|
  br 6 7 copy95 <| cf [1, 5, 6, 7, 2] <| br 14 15 copy96 <| tr 14 15 13 <| cf [11, 14, 13, 12] <|
  cf [1, 16, 14, 11, 3] <| cb [13, 15, 16, 14] <| cf [0, 15, 16, 1] <| cb [0, 6, 5, 1] <|
  cf [0, 6, 7, 2] <| sc [12, 15, 0, 2]

private def copy84 : RefutationTree :=
  cb [0, 6, 5, 1] <| cf [5, 9, 8, 6] <| cf [5, 10, 9, 6] <| cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <|
  sc [10, 4, 2, 7, 8]

private def copy83 : RefutationTree :=
  tr 10 9 8 <| br 0 6 copy84 <| cf [0, 6, 5, 1] <| tr 9 5 6 <| cf [0, 6, 7, 2] <|
  cb [5, 9, 8, 6] <|
  cf [6, 9, 8, 7] <| sc [10, 4, 2, 7, 8]

private def copy82 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [4, 10, 9, 5] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <|
  cf [6, 9, 8, 7] <|
  sc [4, 2, 7, 8, 10]

private def copy81 : RefutationTree :=
  cb [0, 6, 5, 1] <| cf [5, 10, 8, 6] <| cf [5, 10, 9, 6] <| cb [4, 10, 9, 5] <|
  cb [5, 9, 8, 6] <|
  cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <| sc [4, 2, 7, 8, 10]

private def copy80 : RefutationTree :=
  cf [5, 12, 11, 10] <| cb [3, 11, 10, 4] <| cb [4, 10, 9, 5] <| br 8 9 copy83 <|
  cb [5, 9, 8, 6] <|
  cf [0, 6, 5, 1] <| cf [5, 10, 8, 6] <| cf [5, 10, 9, 6] <| cf [2, 7, 8, 10, 4] <|
  cf [0, 6, 7, 2] <|
  sc [8, 7, 6, 9]

private def copy79 : RefutationTree :=
  cb [13, 15, 16, 14] <| cf [11, 14, 13, 12] <| sc [16, 14, 11, 3, 1]

private def copy78 : RefutationTree :=
  br 15 16 copy79 <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| br 5 10 copy80 <| tr 4 5 10 <|
  cb [3, 11, 10, 4] <| br 0 6 copy81 <| cf [0, 6, 5, 1] <| cf [0, 6, 7, 2] <| br 6 9 copy82 <|
  tr 5 6 9 <| cb [4, 10, 9, 5] <| cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <|
  sc [4, 2, 7, 8, 10]

private def copy77 : RefutationTree :=
  cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| sc [12, 15, 0, 2]

private def copy76 : RefutationTree :=
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| cb [1, 5, 6, 7, 2] <|
  sc [7, 8, 10, 4, 2]

private def copy75 : RefutationTree :=
  cf [5, 10, 9, 6] <| br 6 7 copy76 <| br 2 7 copy77 <| cf [2, 7, 8, 10, 4] <| cf [5, 10, 8, 6] <|
  cb [5, 9, 8, 6] <| sc [6, 9, 8, 7]

private def copy74 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy73 : RefutationTree :=
  cf [6, 9, 8, 7] <| cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy72 : RefutationTree :=
  tr 9 5 10 <| cf [5, 10, 8, 9] <| br 7 8 copy73 <| cf [2, 7, 8, 10, 4] <| br 6 9 copy74 <|
  tr 6 9 5 <|
  tr 6 9 8 <| cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  sc [12, 15, 0, 2]

private def copy71 : RefutationTree :=
  cf [5, 12, 11, 10] <| cb [3, 11, 10, 4] <| cb [4, 10, 9, 5] <| br 5 6 copy75 <| tr 9 5 6 <|
  cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <|
  cb [5, 9, 8, 6] <|
  tr 10 9 8 <| cf [6, 9, 8, 7] <| sc [10, 4, 2, 7, 8]

private def copy70 : RefutationTree :=
  cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| sc [12, 15, 0, 2]

private def copy69 : RefutationTree :=
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| cb [1, 5, 6, 7, 2] <|
  sc [7, 8, 10, 4, 2]

private def copy68 : RefutationTree :=
  cf [5, 10, 9, 6] <| br 6 7 copy69 <| br 2 7 copy70 <| cf [2, 7, 8, 10, 4] <| cf [5, 10, 8, 6] <|
  cb [5, 9, 8, 6] <| sc [6, 9, 8, 7]

private def copy67 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy66 : RefutationTree :=
  cf [6, 9, 8, 7] <| cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy65 : RefutationTree :=
  tr 9 5 10 <| cf [5, 10, 8, 9] <| br 7 8 copy66 <| cf [2, 7, 8, 10, 4] <| br 6 9 copy67 <|
  tr 6 9 5 <|
  tr 6 9 8 <| cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  sc [12, 15, 0, 2]

private def copy64 : RefutationTree :=
  cf [5, 12, 11, 10] <| cb [3, 11, 10, 4] <| cb [4, 10, 9, 5] <| br 5 6 copy68 <| tr 9 5 6 <|
  cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <|
  cb [5, 9, 8, 6] <|
  tr 10 9 8 <| cf [6, 9, 8, 7] <| sc [10, 4, 2, 7, 8]

private def copy63 : RefutationTree :=
  cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| sc [12, 15, 0, 2]

private def copy62 : RefutationTree :=
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| cb [1, 5, 6, 7, 2] <|
  sc [7, 8, 10, 4, 2]

private def copy61 : RefutationTree :=
  cf [5, 10, 9, 6] <| br 6 7 copy62 <| br 2 7 copy63 <| cf [2, 7, 8, 10, 4] <| cf [5, 10, 8, 6] <|
  cb [5, 9, 8, 6] <| sc [6, 9, 8, 7]

private def copy60 : RefutationTree :=
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy59 : RefutationTree :=
  cf [6, 9, 8, 7] <| cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  cf [0, 6, 7, 2] <|
  sc [12, 15, 0, 2]

private def copy58 : RefutationTree :=
  tr 9 5 10 <| cf [5, 10, 8, 9] <| br 7 8 copy59 <| cf [2, 7, 8, 10, 4] <| br 6 9 copy60 <|
  tr 6 9 5 <|
  tr 6 9 8 <| cf [6, 9, 8, 7] <| cf [0, 6, 7, 2] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <|
  sc [12, 15, 0, 2]

private def copy57 : RefutationTree :=
  cf [5, 12, 11, 10] <| cb [3, 11, 10, 4] <| cb [4, 10, 9, 5] <| br 5 6 copy61 <| tr 9 5 6 <|
  cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <|
  cb [5, 9, 8, 6] <|
  tr 10 9 8 <| cf [6, 9, 8, 7] <| sc [10, 4, 2, 7, 8]

private def copy56 : RefutationTree :=
  tr 15 16 14 <| cb [11, 14, 15, 12] <| cf [11, 14, 13, 12] <| br 5 10 copy64 <| tr 4 5 10 <|
  cb [3, 11, 10, 4] <| br 5 9 copy65 <| cb [4, 10, 9, 5] <| cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <|
  cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [0, 6, 7, 2] <| cf [6, 9, 8, 7] <|
  cb [5, 9, 8, 6] <|
  cf [5, 10, 8, 6] <| sc [4, 2, 7, 8, 10]

private def copy55 : RefutationTree :=
  cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| cb [13, 15, 16, 14] <| cf [11, 14, 13, 12] <|
  sc [1, 16, 14, 11, 3]

private def copy54 : RefutationTree :=
  cb [1, 16, 15, 12, 2] <| cb [13, 15, 16, 14] <| cf [11, 14, 13, 12] <| cb [11, 14, 15, 12] <|
  br 5 10 copy71 <| tr 4 5 10 <| cb [3, 11, 10, 4] <| br 5 9 copy72 <| cb [4, 10, 9, 5] <|
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <|
  cf [0, 6, 7, 2] <|
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| sc [4, 2, 7, 8, 10]

private def copy53 : RefutationTree :=
  cb [1, 5, 4, 2] <| cf [1, 3, 4, 2] <| br 1 16 copy78 <| cf [1, 16, 15, 12, 2] <|
  cf [1, 16, 14, 11, 3] <| cf [11, 14, 13, 12] <| sc [15, 13, 14, 16]

private def copy52 : RefutationTree :=
  cf [2, 12, 5, 4] <| cb [2, 12, 3, 4] <| cb [3, 11, 10, 4] <| cf [5, 12, 11, 10] <|
  br 1 5 copy85 <|
  cf [1, 5, 4, 2] <| cb [1, 3, 4, 2] <| br 5 9 copy86 <| cb [4, 10, 9, 5] <| cf [5, 10, 9, 6] <|
  cb [0, 6, 5, 1] <| br 0 15 copy87 <| cf [0, 15, 16, 1] <| cf [0, 15, 12, 2] <|
  cb [13, 15, 16, 14] <|
  cf [11, 14, 13, 12] <| sc [1, 16, 14, 11, 3]

private def copy51 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy50 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| br 6 9 copy51 <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy49 : RefutationTree :=
  cf [4, 10, 9, 5] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cf [0, 15, 12, 2] <|
  cb [0, 6, 7, 2] <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <|
  sc [10, 8, 7, 2, 4]

private def copy48 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| cb [5, 10, 8, 6] <| cf [5, 9, 8, 6] <| sc [7, 8, 9, 6]

private def copy47 : RefutationTree :=
  br 2 7 copy48 <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| sc [12, 2, 0, 15]

private def copy46 : RefutationTree :=
  tr 6 5 9 <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| cb [0, 6, 7, 2] <|
  cf [5, 9, 8, 6] <| tr 8 9 10 <| cb [6, 9, 8, 7] <| sc [8, 7, 2, 4, 10]

private def copy45 : RefutationTree :=
  tr 10 5 4 <| cf [3, 11, 10, 4] <| br 5 9 copy49 <| tr 10 5 9 <| cb [5, 10, 8, 9] <|
  br 7 8 copy50 <|
  cb [6, 9, 8, 7] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <|
  sc [12, 2, 0, 15]

private def copy44 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy43 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| br 6 9 copy44 <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy42 : RefutationTree :=
  cf [4, 10, 9, 5] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cf [0, 15, 12, 2] <|
  cb [0, 6, 7, 2] <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <|
  sc [10, 8, 7, 2, 4]

private def copy41 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| cb [5, 10, 8, 6] <| cf [5, 9, 8, 6] <| sc [7, 8, 9, 6]

private def copy40 : RefutationTree :=
  br 2 7 copy41 <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| sc [12, 2, 0, 15]

private def copy39 : RefutationTree :=
  tr 6 5 9 <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| cb [0, 6, 7, 2] <|
  cf [5, 9, 8, 6] <| tr 8 9 10 <| cb [6, 9, 8, 7] <| sc [8, 7, 2, 4, 10]

private def copy38 : RefutationTree :=
  tr 10 5 4 <| cf [3, 11, 10, 4] <| br 5 9 copy42 <| tr 10 5 9 <| cb [5, 10, 8, 9] <|
  br 7 8 copy43 <|
  cb [6, 9, 8, 7] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <|
  sc [12, 2, 0, 15]

private def copy37 : RefutationTree :=
  cf [13, 15, 16, 14] <| cb [11, 14, 13, 12] <| cf [11, 14, 15, 12] <| br 5 10 copy45 <|
  cb [5, 12, 11, 10] <| cf [3, 11, 10, 4] <| cf [4, 10, 9, 5] <| br 5 6 copy46 <|
  cb [5, 10, 9, 6] <|
  br 6 7 copy47 <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <| cf [1, 5, 6, 7, 2] <|
  sc [2, 4, 10, 8, 7]

private def copy36 : RefutationTree :=
  br 14 16 copy37 <| tr 14 16 15 <| cf [11, 14, 15, 12] <| cb [11, 14, 13, 12] <|
  br 5 10 copy38 <|
  cb [5, 12, 11, 10] <| cf [3, 11, 10, 4] <| cf [4, 10, 9, 5] <| br 5 6 copy39 <|
  cb [5, 10, 9, 6] <|
  br 6 7 copy40 <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <| cf [1, 5, 6, 7, 2] <|
  sc [2, 4, 10, 8, 7]

private def copy35 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy34 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| br 6 9 copy35 <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy33 : RefutationTree :=
  cf [4, 10, 9, 5] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cf [0, 15, 12, 2] <|
  cb [0, 6, 7, 2] <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <|
  sc [10, 8, 7, 2, 4]

private def copy32 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| cb [5, 10, 8, 6] <| cf [5, 9, 8, 6] <| sc [7, 8, 9, 6]

private def copy31 : RefutationTree :=
  br 2 7 copy32 <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| sc [12, 2, 0, 15]

private def copy30 : RefutationTree :=
  tr 6 5 9 <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| cb [0, 6, 7, 2] <|
  cf [5, 9, 8, 6] <| tr 8 9 10 <| cb [6, 9, 8, 7] <| sc [8, 7, 2, 4, 10]

private def copy29 : RefutationTree :=
  tr 10 5 4 <| cf [3, 11, 10, 4] <| br 5 9 copy33 <| tr 10 5 9 <| cb [5, 10, 8, 9] <|
  br 7 8 copy34 <|
  cb [6, 9, 8, 7] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <|
  sc [12, 2, 0, 15]

private def copy28 : RefutationTree :=
  br 15 16 copy36 <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [13, 15, 16, 14] <|
  cb [11, 14, 13, 12] <| sc [3, 11, 14, 16, 1]

private def copy27 : RefutationTree :=
  tr 9 6 5 <| cf [4, 10, 9, 5] <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <|
  sc [10, 8, 7, 2, 4]

private def copy26 : RefutationTree :=
  cb [0, 6, 5, 1] <| cb [0, 6, 7, 2] <| br 6 9 copy27 <| cb [5, 10, 9, 6] <| cf [4, 10, 9, 5] <|
  cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <| cb [6, 9, 8, 7] <| sc [10, 8, 7, 2, 4]

private def copy25 : RefutationTree :=
  cb [0, 6, 5, 1] <| tr 6 5 9 <| cb [0, 6, 7, 2] <| cf [5, 9, 8, 6] <| cb [6, 9, 8, 7] <|
  sc [8, 7, 2, 4, 10]

private def copy24 : RefutationTree :=
  cf [5, 9, 8, 6] <| cb [0, 6, 5, 1] <| cb [5, 10, 8, 6] <| cb [5, 10, 9, 6] <|
  cb [2, 7, 8, 10, 4] <|
  cb [0, 6, 7, 2] <| sc [9, 6, 7, 8]

private def copy23 : RefutationTree :=
  tr 10 5 4 <| cf [3, 11, 10, 4] <| br 0 6 copy26 <| cf [0, 6, 5, 1] <| cb [5, 10, 8, 6] <|
  cb [5, 10, 9, 6] <| cf [4, 10, 9, 5] <| cf [5, 9, 8, 6] <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <|
  sc [10, 8, 7, 2, 4]

private def copy22 : RefutationTree :=
  cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| br 5 10 copy23 <| cb [5, 12, 11, 10] <|
  cf [3, 11, 10, 4] <| cf [4, 10, 9, 5] <| br 8 9 copy24 <| tr 8 9 10 <| br 0 6 copy25 <|
  cf [0, 6, 5, 1] <| cb [5, 9, 8, 6] <| cb [5, 10, 9, 6] <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <|
  sc [8, 7, 2, 4, 10]

private def copy21 : RefutationTree :=
  cb [1, 16, 15, 12, 2] <| cb [1, 16, 14, 11, 3] <| cb [11, 14, 13, 12] <| sc [16, 14, 13, 15]

private def copy20 : RefutationTree :=
  cb [1, 5, 4, 2] <| cf [1, 3, 4, 2] <| br 1 16 copy28 <| cf [1, 16, 15, 12, 2] <|
  cf [13, 15, 16, 14] <| cb [11, 14, 13, 12] <| cf [11, 14, 15, 12] <| br 5 10 copy29 <|
  cb [5, 12, 11, 10] <| cf [3, 11, 10, 4] <| cf [4, 10, 9, 5] <| br 5 6 copy30 <|
  cb [5, 10, 9, 6] <|
  br 6 7 copy31 <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <| cf [1, 5, 6, 7, 2] <|
  sc [2, 4, 10, 8, 7]

private def copy19 : RefutationTree :=
  cb [0, 15, 16, 1] <| cb [0, 15, 12, 2] <| cf [13, 15, 16, 14] <| cb [11, 14, 13, 12] <|
  sc [3, 11, 14, 16, 1]

private def copy18 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy17 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy16 : RefutationTree :=
  cb [1, 16, 14, 11, 3] <| cf [13, 15, 16, 14] <| br 6 9 copy18 <| cb [5, 10, 9, 6] <|
  cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy15 : RefutationTree :=
  tr 5 9 6 <| tr 8 9 6 <| cb [6, 9, 8, 7] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  sc [12, 2, 0, 15]

private def copy14 : RefutationTree :=
  tr 13 15 14 <| cb [11, 14, 13, 12] <| br 1 16 copy16 <| cf [1, 16, 15, 12, 2] <|
  cf [13, 15, 16, 14] <| br 6 9 copy17 <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <|
  cb [0, 15, 16, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy13 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| br 14 15 copy14 <| cf [11, 14, 15, 12] <| cb [11, 14, 13, 12] <|
  cf [13, 15, 16, 14] <| cf [1, 16, 15, 12, 2] <| br 6 9 copy15 <| cb [5, 10, 9, 6] <|
  cf [0, 6, 5, 1] <| cb [0, 15, 16, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy12 : RefutationTree :=
  cf [4, 10, 9, 5] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| br 0 15 copy19 <|
  cf [0, 15, 12, 2] <|
  cb [0, 6, 7, 2] <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <| cb [5, 10, 8, 6] <|
  sc [4, 10, 8, 7, 2]

private def copy11 : RefutationTree :=
  tr 13 15 14 <| cb [11, 14, 13, 12] <| cb [1, 16, 14, 11, 3] <| cf [13, 15, 16, 14] <|
  cb [0, 15, 16, 1] <| cf [0, 6, 5, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy10 : RefutationTree :=
  cb [11, 14, 13, 12] <| tr 14 13 15 <| cf [13, 15, 16, 14] <| cb [1, 16, 14, 11, 3] <|
  cb [0, 15, 16, 1] <| cf [0, 6, 5, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy9 : RefutationTree :=
  cb [1, 5, 6, 7, 2] <| br 14 15 copy11 <| cf [11, 14, 15, 12] <| cb [11, 14, 13, 12] <|
  cf [13, 15, 16, 14] <| cb [1, 16, 14, 11, 3] <| cb [0, 15, 16, 1] <| cf [0, 6, 5, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy8 : RefutationTree :=
  tr 13 15 14 <| cb [11, 14, 13, 12] <| cb [1, 16, 14, 11, 3] <| cf [13, 15, 16, 14] <|
  cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <| cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <|
  cb [5, 9, 8, 6] <|
  cb [5, 10, 9, 6] <| sc [8, 9, 6, 7]

private def copy7 : RefutationTree :=
  cb [11, 14, 13, 12] <| tr 14 13 15 <| cf [13, 15, 16, 14] <| cb [1, 16, 14, 11, 3] <|
  cb [0, 15, 16, 1] <| cf [0, 6, 5, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy6 : RefutationTree :=
  cb [2, 7, 8, 10, 4] <| br 14 15 copy8 <| cf [11, 14, 15, 12] <| cb [11, 14, 13, 12] <|
  cf [13, 15, 16, 14] <| cb [1, 16, 14, 11, 3] <| cb [0, 15, 16, 1] <| cf [0, 15, 12, 2] <|
  cb [0, 6, 7, 2] <| cf [0, 6, 5, 1] <| cb [5, 9, 8, 6] <| cb [5, 10, 9, 6] <| sc [8, 9, 6, 7]

private def copy5 : RefutationTree :=
  cf [4, 10, 9, 5] <| cb [5, 10, 9, 6] <| br 6 7 copy9 <| cb [6, 9, 8, 7] <| cf [5, 9, 8, 6] <|
  cb [5, 10, 8, 6] <| cb [2, 7, 8, 10, 4] <| br 11 14 copy10 <| tr 13 11 14 <|
  cf [11, 14, 15, 12] <|
  cb [1, 16, 14, 11, 3] <| cf [13, 15, 16, 14] <| cb [0, 15, 16, 1] <| cf [0, 6, 5, 1] <|
  cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

private def copy4 : RefutationTree :=
  cb [1, 5, 4, 2] <| cf [1, 3, 4, 2] <| br 5 9 copy12 <| tr 10 5 9 <| cb [5, 10, 8, 9] <|
  br 7 8 copy13 <| cb [6, 9, 8, 7] <| cb [5, 10, 9, 6] <| cf [0, 6, 5, 1] <| cb [0, 6, 7, 2] <|
  cf [0, 15, 12, 2] <| cb [0, 15, 16, 1] <| cf [5, 9, 8, 6] <| cf [13, 15, 16, 14] <|
  cb [11, 14, 13, 12] <| sc [3, 11, 14, 16, 1]

private def copy3 : RefutationTree :=
  cf [2, 12, 5, 4] <| cb [2, 12, 3, 4] <| br 1 5 copy20 <| cf [1, 5, 4, 2] <| cb [1, 3, 4, 2] <|
  br 1 16 copy21 <| br 15 16 copy22 <| cf [13, 15, 16, 14] <| cb [11, 14, 13, 12] <|
  sc [1, 3, 11, 14, 16]

private def copy2 : RefutationTree :=
  cb [11, 13, 15, 12] <| cb [3, 12, 13, 11] <| br 4 5 copy52 <| cb [2, 12, 5, 4] <|
  cf [2, 12, 3, 4] <|
  br 1 5 copy53 <| cf [1, 5, 4, 2] <| cb [1, 3, 4, 2] <| br 1 16 copy54 <| br 15 16 copy55 <|
  br 14 16 copy56 <| cb [13, 15, 16, 14] <| cf [11, 14, 13, 12] <| cb [11, 14, 15, 12] <|
  br 5 10 copy57 <| tr 4 5 10 <| cb [3, 11, 10, 4] <| br 5 9 copy58 <| cb [4, 10, 9, 5] <|
  cf [5, 10, 9, 6] <| cb [0, 6, 5, 1] <| cf [0, 15, 16, 1] <| cb [0, 15, 12, 2] <|
  cf [0, 6, 7, 2] <|
  cf [6, 9, 8, 7] <| cb [5, 9, 8, 6] <| cf [5, 10, 8, 6] <| sc [4, 2, 7, 8, 10]

private def copy1 : RefutationTree :=
  br 13 15 copy2 <| cf [11, 13, 15, 12] <| cf [3, 12, 13, 11] <| br 4 5 copy3 <|
  cb [2, 12, 5, 4] <|
  cf [2, 12, 3, 4] <| cf [3, 11, 10, 4] <| cb [5, 12, 11, 10] <| br 1 5 copy4 <|
  cf [1, 5, 4, 2] <|
  cb [1, 3, 4, 2] <| br 5 9 copy5 <| tr 10 5 9 <| cb [5, 10, 8, 9] <| br 7 8 copy6 <|
  cb [6, 9, 8, 7] <|
  cb [5, 10, 9, 6] <| cf [5, 9, 8, 6] <| cb [1, 5, 6, 7, 2] <| br 11 14 copy7 <| tr 13 11 14 <|
  cf [11, 14, 15, 12] <| cb [1, 16, 14, 11, 3] <| cf [13, 15, 16, 14] <| cb [0, 15, 16, 1] <|
  cf [0, 6, 5, 1] <| cb [0, 6, 7, 2] <| sc [12, 2, 0, 15]

public section

/-- The complete 100-line Appendix refutation tree for `graphS` starting from source vertex 13
(`12 : Fin 17`, word `211`). -/
def appendixRefutationTree : RefutationTree := copy1

/-- Kernel verification of the 100-line Appendix proof certificate for `graphS`. -/
theorem checkTree_appendixRefutationTree :
  checkTree initSource13Arcs appendixRefutationTree = true := by
  decide

end

end Papers.arxiv_2210_14762
