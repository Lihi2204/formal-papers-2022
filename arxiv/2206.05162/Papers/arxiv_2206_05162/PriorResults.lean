module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.Liu2013
public import Papers.arxiv_2206_05162.WHLM2021

/-!
# Section 1 Prior Results and Discrepancy Witnesses (`arXiv:2206.05162`)

Re-exports the Section 1 prior-work formalizations and discrepancy witnesses from
`Papers.arxiv_2206_05162.Liu2013` and `Papers.arxiv_2206_05162.WHLM2021`:

- `liu2013_part1`, `liu2013_part2_counterexample` (`Liu2013`),
- `whlmG1`, `whlmG2`, `whlmB0`, `whlmThreshold`, `whlmCase1Cond`–`whlmCase4Cond`,
  `whlmCase1Val`–`whlmCase4Val`, `whlmTwoLeafStar`, `whlm_formula_overlap_witness`,
  `whlm_formula_overlap_contradicts_piecewise`, `whlm_formula_gap_witness` (`WHLM2021`).
-/
