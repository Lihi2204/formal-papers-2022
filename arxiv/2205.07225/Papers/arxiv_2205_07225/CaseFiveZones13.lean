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
# Exhaustive Combinatorial Verification for `k = 5` (Slice 13 of 22)

This module verifies `checkZoneLayout 5 true` on balanced slice 13 of 22 of
`allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFiveSlice13`: boundary-zone slice 13 of 22 (15 layouts).
- `Papers.arxiv_2205_07225.checkZones_five_13`: kernel verification of slice 13.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 5$, slice 13/22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Balanced `k = 5` boundary-zone slice 13 of 22 (15 layouts). -/
def zonesFiveSlice13 : List (List ℕ) :=
  [[0, 0, 0, 5], [0, 0, 1, 4], [0, 2, 4, 6], [0, 2, 5, 6], [0, 3, 8, 8], [0, 4, 6, 6],
   [1, 4, 4, 8], [1, 4, 5, 8], [1, 5, 6, 7], [2, 2, 2, 5], [2, 2, 8, 8], [2, 7, 8, 8],
   [3, 5, 6, 8], [4, 6, 6, 8], [5, 6, 8, 8]]

/-- Verification of `checkZoneLayout 5 true` on `zonesFiveSlice13`. -/
theorem checkZones_five_13 : checkZonesList 5 true zonesFiveSlice13 = true := by
  rfl

end Papers.arxiv_2205_07225
