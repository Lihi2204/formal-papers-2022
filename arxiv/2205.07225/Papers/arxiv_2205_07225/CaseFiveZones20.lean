module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveChecker

/-!
# Exhaustive Combinatorial Verification for `k = 5` (Slice 20 of 22)

This module verifies `checkZoneLayout 5 true` on balanced slice 20 of 22 of
`allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFiveSlice20`: boundary-zone slice 20 of 22 (15 layouts).
- `Papers.arxiv_2205_07225.checkZones_five_20`: kernel verification of slice 20.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 5$, slice 20/22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Balanced `k = 5` boundary-zone slice 20 of 22 (15 layouts). -/
def zonesFiveSlice20 : List (List ℕ) :=
  [[0, 0, 0, 4], [0, 0, 7, 8], [0, 2, 4, 4], [0, 3, 5, 8], [1, 2, 2, 8], [1, 2, 3, 8],
   [1, 2, 4, 4], [1, 2, 4, 5], [1, 3, 6, 6], [1, 4, 5, 7], [2, 2, 2, 4], [2, 3, 4, 4],
   [2, 4, 4, 7], [2, 4, 8, 8], [4, 5, 6, 7]]

/-- Verification of `checkZoneLayout 5 true` on `zonesFiveSlice20`. -/
theorem checkZones_five_20 : checkZonesList 5 true zonesFiveSlice20 = true := by
  rfl

end Papers.arxiv_2205_07225
