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
# Exhaustive Combinatorial Verification for `k = 5` (Slice 18 of 22)

This module verifies `checkZoneLayout 5 true` on balanced slice 18 of 22 of
`allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFiveSlice18`: boundary-zone slice 18 of 22 (16 layouts).
- `Papers.arxiv_2205_07225.checkZones_five_18`: kernel verification of slice 18.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 5$, slice 18/22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Balanced `k = 5` boundary-zone slice 18 of 22 (16 layouts). -/
def zonesFiveSlice18 : List (List ℕ) :=
  [[0, 0, 8, 8], [0, 1, 6, 6], [0, 2, 7, 8], [0, 2, 8, 8], [0, 4, 4, 7], [0, 4, 6, 8],
   [0, 5, 6, 7], [1, 2, 2, 7], [1, 3, 5, 7], [2, 2, 6, 8], [2, 3, 4, 5], [2, 3, 4, 7],
   [2, 3, 7, 8], [2, 4, 4, 4], [2, 4, 4, 5], [4, 6, 6, 7]]

/-- Verification of `checkZoneLayout 5 true` on `zonesFiveSlice18`. -/
theorem checkZones_five_18 : checkZonesList 5 true zonesFiveSlice18 = true := by
  rfl

end Papers.arxiv_2205_07225
