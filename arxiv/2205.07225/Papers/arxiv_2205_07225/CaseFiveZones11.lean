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
# Exhaustive Combinatorial Verification for `k = 5` (Slice 11 of 22)

This module verifies `checkZoneLayout 5 true` on balanced slice 11 of 22 of
`allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFiveSlice11`: boundary-zone slice 11 of 22 (16 layouts).
- `Papers.arxiv_2205_07225.checkZones_five_11`: kernel verification of slice 11.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 5$, slice 11/22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Balanced `k = 5` boundary-zone slice 11 of 22 (16 layouts). -/
def zonesFiveSlice11 : List (List ℕ) :=
  [[0, 1, 2, 2], [0, 1, 2, 3], [0, 2, 3, 4], [0, 2, 4, 5], [0, 3, 4, 5], [0, 5, 6, 8],
   [0, 8, 8, 8], [1, 2, 8, 8], [1, 3, 4, 6], [1, 3, 6, 8], [2, 2, 5, 7], [2, 3, 6, 8],
   [3, 4, 5, 8], [4, 7, 8, 8], [6, 6, 7, 8], [6, 7, 8, 8]]

/-- Verification of `checkZoneLayout 5 true` on `zonesFiveSlice11`. -/
theorem checkZones_five_11 : checkZonesList 5 true zonesFiveSlice11 = true := by
  rfl

end Papers.arxiv_2205_07225
