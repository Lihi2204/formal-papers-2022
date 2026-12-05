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
public import Papers.arxiv_2205_07225.CaseFiveZones01
public import Papers.arxiv_2205_07225.CaseFiveZones02
public import Papers.arxiv_2205_07225.CaseFiveZones03
public import Papers.arxiv_2205_07225.CaseFiveZones04
public import Papers.arxiv_2205_07225.CaseFiveZones05
public import Papers.arxiv_2205_07225.CaseFiveZones06
public import Papers.arxiv_2205_07225.CaseFiveZones07
public import Papers.arxiv_2205_07225.CaseFiveZones08
public import Papers.arxiv_2205_07225.CaseFiveZones09
public import Papers.arxiv_2205_07225.CaseFiveZones10
public import Papers.arxiv_2205_07225.CaseFiveZones11
public import Papers.arxiv_2205_07225.CaseFiveZones12
public import Papers.arxiv_2205_07225.CaseFiveZones13
public import Papers.arxiv_2205_07225.CaseFiveZones14
public import Papers.arxiv_2205_07225.CaseFiveZones15
public import Papers.arxiv_2205_07225.CaseFiveZones16
public import Papers.arxiv_2205_07225.CaseFiveZones17
public import Papers.arxiv_2205_07225.CaseFiveZones18
public import Papers.arxiv_2205_07225.CaseFiveZones19
public import Papers.arxiv_2205_07225.CaseFiveZones20
public import Papers.arxiv_2205_07225.CaseFiveZones21
public import Papers.arxiv_2205_07225.CaseFiveZones22

/-!
# Union Coverage Theorem for `k = 5` Boundary-Zone Slices

This module combines the 22 parallel slice verifications `CaseFiveZones01`..`CaseFiveZones22` into a
single exhaustive theorem over `allZoneLists 9 4 0` (`arXiv:2205.07225v1`, Section 1, Theorem 1.3),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07225.checkAllZones_five`: every boundary-zone layout in
  `allZoneLists 9 4 0` passes `checkZoneLayout 5 true`.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Section 1, Theorem 1.3 and Section 2, Remark 2.9 (combinatorial exhaustion for $k = 5$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

private def memNatList (z : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | x :: xs => (z == x) || memNatList z xs

private lemma mem_of_memNatList {z : List ℕ} {zs : List (List ℕ)} (h : memNatList z zs = true) :
    z ∈ zs := by
  induction zs with
  | nil => simp [memNatList] at h
  | cons x xs ih =>
    simp only [memNatList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hxs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih hxs)

private def allZonesInSlices (slices : List (List (List ℕ))) : Bool :=
  allTree (fun z ↦ slices.any (fun s ↦ memNatList z s)) (allZoneLists 9 4 0)

private lemma mem_five_slices_eval :
    allZonesInSlices
      [zonesFiveSlice01, zonesFiveSlice02, zonesFiveSlice03, zonesFiveSlice04,
       zonesFiveSlice05, zonesFiveSlice06, zonesFiveSlice07, zonesFiveSlice08,
       zonesFiveSlice09, zonesFiveSlice10, zonesFiveSlice11, zonesFiveSlice12,
       zonesFiveSlice13, zonesFiveSlice14, zonesFiveSlice15, zonesFiveSlice16,
       zonesFiveSlice17, zonesFiveSlice18, zonesFiveSlice19, zonesFiveSlice20,
       zonesFiveSlice21, zonesFiveSlice22] = true := by
  rfl

/-- Exhaustive combinatorial verification for `k = 5` across all 321 minimal ordered boundary-zone
layouts of `allZoneLists 9 4 0`. -/
theorem checkAllZones_five :
    ∀ z ∈ allZoneLists 9 4 0, checkZoneLayout 5 true z = true := by
  intro z hz
  have hmem := allTree_eq_true mem_five_slices_eval z hz
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hmem
  rcases hmem with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact allTree_eq_true checkZones_five_01 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_02 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_03 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_04 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_05 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_06 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_07 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_08 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_09 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_10 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_11 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_12 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_13 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_14 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_15 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_16 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_17 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_18 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_19 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_20 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_21 z (mem_of_memNatList h)
  · exact allTree_eq_true checkZones_five_22 z (mem_of_memNatList h)

end Papers.arxiv_2205_07225
