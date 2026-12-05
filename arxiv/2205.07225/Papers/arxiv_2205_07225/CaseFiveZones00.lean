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
# Exhaustive Combinatorial Verification for `k = 4`

This module verifies `checkZoneLayout 4 true` on all 63 minimal ordered boundary-zone layouts of
`allZoneLists 7 3 0` (`arXiv:2205.07225v1`, Section 2, Theorem 1.3 for $k = 4$).

## Main declarations

- `Papers.arxiv_2205_07225.zonesFourPartA`, `Papers.arxiv_2205_07225.zonesFourPartB`:
  exact two-part partition of `allZoneLists 7 3 0`.
- `Papers.arxiv_2205_07225.checkZones_four_a`, `Papers.arxiv_2205_07225.checkZones_four_b`,
  `Papers.arxiv_2205_07225.checkAllZones_four`: exhaustive verification for $k = 4$.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (case $k = 4$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- First half of the `k = 4` minimal ordered boundary-zone layouts. -/
def zonesFourPartA : List (List ℕ) :=
  [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 1, 2],
   [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5],
   [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 4], [0, 4, 5], [0, 4, 6], [0, 5, 6],
   [0, 6, 6], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 3, 4], [1, 3, 5]]

/-- Second half of the `k = 4` minimal ordered boundary-zone layouts. -/
def zonesFourPartB : List (List ℕ) :=
  [[1, 3, 6], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 5, 6], [1, 6, 6], [2, 2, 2], [2, 2, 3],
   [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 4], [2, 4, 5],
   [2, 4, 6], [2, 5, 6], [2, 6, 6], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 5, 6], [3, 6, 6],
   [4, 4, 4], [4, 4, 5], [4, 4, 6], [4, 5, 6], [4, 6, 6], [5, 6, 6], [6, 6, 6]]

/-- Verification of `checkZoneLayout 4 true` on `zonesFourPartA`. -/
theorem checkZones_four_a : checkZonesList 4 true zonesFourPartA = true := by
  rfl

/-- Verification of `checkZoneLayout 4 true` on `zonesFourPartB`. -/
theorem checkZones_four_b : checkZonesList 4 true zonesFourPartB = true := by
  rfl

/-- Exhaustive combinatorial verification for `k = 4` (`allZoneLists 7 3 0`). -/
theorem checkAllZones_four :
    ∀ z ∈ allZoneLists 7 3 0, checkZoneLayout 4 true z = true := by
  have hpart : ∀ z ∈ allZoneLists 7 3 0, z ∈ zonesFourPartA ∨ z ∈ zonesFourPartB := by
    decide
  intro z hz
  rcases hpart z hz with hA | hB
  · exact allTree_eq_true checkZones_four_a z hA
  · exact allTree_eq_true checkZones_four_b z hB

end Papers.arxiv_2205_07225
