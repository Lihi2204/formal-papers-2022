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
# Exhaustive Combinatorial Verification for `k = 5` (Slice 10 of 22)

This module verifies `checkZoneLayout 5 true` on balanced slice 10 of 22 of
`allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFiveSlice10`: boundary-zone slice 10 of 22 (15 layouts).
- `Papers.arxiv_2205_07225.checkZones_five_10`: kernel verification of slice 10.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 5$, slice 10/22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Balanced `k = 5` boundary-zone slice 10 of 22 (15 layouts). -/
def zonesFiveSlice10 : List (List ℕ) :=
  [[0, 0, 0, 2], [0, 0, 1, 8], [0, 0, 4, 4], [0, 0, 4, 8], [0, 1, 4, 6], [0, 2, 6, 7],
   [0, 6, 6, 8], [1, 2, 2, 4], [1, 3, 4, 7], [1, 4, 6, 7], [2, 2, 4, 7], [2, 3, 6, 6],
   [2, 4, 5, 6], [3, 4, 4, 5], [6, 6, 6, 8]]

/-- Verification of `checkZoneLayout 5 true` on `zonesFiveSlice10`. -/
theorem checkZones_five_10 : checkZonesList 5 true zonesFiveSlice10 = true := by
  rfl

end Papers.arxiv_2205_07225
