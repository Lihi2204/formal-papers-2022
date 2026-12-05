/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony D. Forbes, "Group divisible designs
   with block size five: direct constructions", arXiv:2211.14124,
   https://arxiv.org/abs/2211.14124. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.CyclicGroupDivisible


/-!
# Direct `5`-GDD Constructions of Types `g^u m^1` (`g ∈ {9, 10, 11}`)

Direct component-wise cyclic-shift constructions for designs 91–102 of Theorem 1.1 in Anthony D.
Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `9^8 1^1` on `73` points (Theorem 1.1). -/
theorem exists_5GDD_9_8_1_1 : ExistsGDD 5 (gddType [(9, 8), (1, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(72, 8), (1, 1)])
    (C := [(72, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (72, [0, 1, 5, 28, 35]), (72, [0, 2, 13, 19, 22]), (72, [0, 10, 25, 39, 51]),
      (18, [0, 18, 36, 54, 72])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{12} 13^1` on `121` points (Theorem 1.1). -/
theorem exists_5GDD_9_12_13_1 : ExistsGDD 5 (gddType [(9, 12), (13, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(108, 12), (13, 1)])
    (C := [(108, 1), (12, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (108, [0, 1, 4, 6, 94]), (108, [0, 7, 37, 45, 68]), (108, [0, 13, 57, 79, 109]),
      (108, [0, 10, 62, 97, 117]), (108, [0, 9, 28, 67, 83]), (108, [0, 17, 49, 82, 111]),
      (27, [0, 27, 54, 81, 120])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{16} 5^1` on `149` points (Theorem 1.1). -/
theorem exists_5GDD_9_16_5_1 : ExistsGDD 5 (gddType [(9, 16), (5, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 16), (5, 1)])
    (C := [(144, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (144, [77, 25, 52, 19, 82]), (144, [20, 43, 30, 34, 22]), (144, [0, 1, 50, 91, 144]),
      (144, [0, 17, 45, 83, 105]), (144, [0, 3, 43, 62, 77]), (144, [0, 18, 47, 73, 93]),
      (144, [0, 7, 31, 42, 107]), (36, [0, 36, 72, 108, 148])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{16} 25^1` on `169` points (Theorem 1.1). -/
theorem exists_5GDD_9_16_25_1 : ExistsGDD 5 (gddType [(9, 16), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 16), (25, 1)])
    (C := [(144, 1), (24, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (144, [162, 118, 115, 88, 28]), (144, [86, 159, 75, 12, 131]),
      (144, [99, 26, 57, 79, 112]), (144, [0, 4, 9, 50, 129]), (144, [0, 7, 75, 85, 162]),
      (144, [0, 2, 14, 97, 118]), (144, [0, 6, 35, 43, 163]), (144, [0, 1, 18, 52, 154]),
      (144, [0, 23, 62, 100, 165]), (36, [0, 36, 72, 108, 168])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{20} 17^1` on `197` points (Theorem 1.1). -/
theorem exists_5GDD_9_20_17_1 : ExistsGDD 5 (gddType [(9, 20), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 20), (17, 1)])
    (C := [(180, 1), (16, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (180, [51, 81, 35, 37, 166]), (180, [104, 187, 125, 15, 42]), (180, [27, 20, 88, 136, 62]),
      (180, [0, 1, 79, 82, 181]), (180, [0, 5, 15, 38, 180]), (180, [0, 6, 19, 37, 182]),
      (180, [0, 4, 43, 54, 127]), (180, [0, 8, 36, 113, 122]), (180, [0, 17, 69, 93, 125]),
      (180, [0, 12, 34, 59, 151]), (45, [0, 45, 90, 135, 196])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{20} 29^1` on `209` points (Theorem 1.1). -/
theorem exists_5GDD_9_20_29_1 : ExistsGDD 5 (gddType [(9, 20), (29, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 20), (29, 1)])
    (C := [(180, 1), (28, 7), (1, 1)]) (k := 5)
    (baseBlocks := [
      (180, [180, 33, 46, 103, 152]), (180, [25, 150, 204, 8, 111]),
      (180, [114, 10, 22, 146, 64]), (180, [82, 68, 109, 205, 47]), (180, [0, 3, 25, 34, 186]),
      (180, [0, 10, 47, 73, 182]), (180, [0, 15, 33, 102, 181]), (180, [0, 4, 11, 79, 95]),
      (180, [0, 1, 59, 65, 67]), (180, [0, 30, 81, 127, 185]), (180, [0, 5, 28, 137, 156]),
      (45, [0, 45, 90, 135, 208]), (36, [0, 36, 72, 108, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{20} 37^1` on `217` points (Theorem 1.1). -/
theorem exists_5GDD_9_20_37_1 : ExistsGDD 5 (gddType [(9, 20), (37, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 20), (37, 1)])
    (C := [(180, 1), (36, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (180, [0, 174, 37, 52, 189]), (180, [53, 17, 114, 121, 168]), (180, [46, 113, 94, 2, 180]),
      (180, [0, 134, 193, 24, 101]), (180, [94, 85, 169, 83, 156]), (180, [0, 8, 57, 95, 129]),
      (180, [0, 1, 99, 177, 187]), (180, [0, 5, 130, 158, 213]), (180, [0, 12, 150, 166, 204]),
      (180, [0, 10, 31, 63, 207]), (180, [0, 23, 64, 89, 202]), (180, [0, 17, 56, 162, 201]),
      (45, [0, 45, 90, 135, 216])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{20} 49^1` on `229` points (Theorem 1.1). -/
theorem exists_5GDD_9_20_49_1 : ExistsGDD 5 (gddType [(9, 20), (49, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 20), (49, 1)])
    (C := [(180, 1), (36, 1), (12, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (180, [66, 60, 114, 64, 165]), (180, [59, 219, 26, 82, 75]),
      (180, [118, 115, 215, 87, 21]), (180, [74, 193, 95, 28, 10]),
      (180, [69, 86, 190, 160, 108]), (180, [0, 5, 13, 76, 223]), (180, [0, 1, 27, 62, 227]),
      (180, [0, 10, 133, 148, 192]), (180, [0, 12, 41, 65, 209]), (180, [0, 14, 84, 121, 199]),
      (180, [0, 11, 69, 161, 195]), (180, [0, 38, 93, 136, 181]), (180, [0, 9, 34, 112, 211]),
      (45, [0, 45, 90, 135, 228]), (36, [0, 36, 72, 108, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `9^{28} 1^1` on `253` points (Theorem 1.1). -/
theorem exists_5GDD_9_28_1_1 : ExistsGDD 5 (gddType [(9, 28), (1, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 28), (1, 1)])
    (C := [(252, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (252, [126, 140, 248, 179, 153]), (252, [81, 244, 212, 152, 234]),
      (252, [204, 146, 58, 65, 100]), (252, [6, 234, 73, 37, 22]),
      (252, [168, 220, 135, 215, 211]), (252, [0, 1, 18, 151, 174]), (252, [0, 6, 54, 103, 186]),
      (252, [0, 8, 20, 118, 143]), (252, [0, 2, 61, 64, 138]), (252, [0, 11, 41, 111, 218]),
      (252, [0, 21, 50, 94, 187]), (252, [0, 19, 57, 147, 184]), (63, [0, 63, 126, 189, 252])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `10^{10} 18^1` on `118` points (Theorem 1.1). -/
theorem exists_5GDD_10_10_18_1 : ExistsGDD 5 (gddType [(10, 10), (18, 1)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(90, 9), (10, 1), (18, 1)])
    (C := [(90, 2), (10, 2), (18, 2)]) (k := 5)
    (baseBlocks := [
      (45, [23, 19, 29, 81, 16]), (45, [24, 20, 30, 82, 17]), (45, [53, 101, 36, 48, 99]),
      (45, [54, 102, 37, 49, 90]), (45, [109, 48, 4, 64, 15]), (45, [0, 8, 43, 90, 111]),
      (45, [0, 26, 59, 75, 94]), (45, [1, 15, 35, 61, 115]), (45, [0, 21, 22, 61, 113]),
      (45, [0, 1, 20, 76, 114]), (45, [0, 2, 50, 69, 100]), (45, [0, 23, 31, 66, 95]),
      (45, [0, 37, 79, 97, 106]), (45, [0, 29, 51, 53, 108])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero, ← add_assoc, ← Multiset.replicate_add])
    (by decide +kernel)

/-- Existence of a `5`-GDD of type `10^{20} 38^1` on `238` points (Theorem 1.1). -/
theorem exists_5GDD_10_20_38_1 : ExistsGDD 5 (gddType [(10, 20), (38, 1)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(190, 19), (10, 1), (38, 1)])
    (C := [(190, 1), (10, 1), (38, 1)]) (k := 5)
    (baseBlocks := [
      (190, [150, 141, 128, 72, 168]), (190, [108, 150, 9, 191, 134]),
      (190, [236, 60, 106, 188, 143]), (190, [71, 174, 206, 36, 8]),
      (190, [82, 155, 154, 187, 232]), (190, [118, 200, 149, 63, 74]),
      (190, [0, 2, 5, 142, 178]), (190, [0, 23, 77, 120, 205]), (190, [0, 8, 74, 198, 225]),
      (190, [0, 6, 21, 132, 201]), (190, [0, 7, 68, 156, 216]), (190, [0, 25, 92, 131, 210]),
      (190, [0, 4, 143, 199, 219]), (190, [0, 10, 30, 90, 119])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero, ← add_assoc, ← Multiset.replicate_add])
    (by decide +kernel)

/-- Existence of a `5`-GDD of type `11^{20} 19^1` on `239` points (Theorem 1.1). -/
theorem exists_5GDD_11_20_19_1 : ExistsGDD 5 (gddType [(11, 20), (19, 1)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(209, 19), (11, 1), (19, 1)])
    (C := [(209, 1), (11, 1), (19, 1)]) (k := 5)
    (baseBlocks := [
      (209, [200, 139, 116, 210, 225]), (209, [237, 31, 127, 141, 191]),
      (209, [94, 164, 203, 0, 35]), (209, [97, 113, 215, 101, 10]),
      (209, [111, 131, 162, 140, 167]), (209, [220, 89, 135, 122, 37]),
      (209, [0, 10, 25, 166, 210]), (209, [0, 7, 67, 104, 130]), (209, [0, 8, 40, 128, 222]),
      (209, [0, 21, 92, 175, 232]), (209, [0, 1, 18, 66, 108]), (209, [0, 11, 69, 93, 147]),
      (209, [0, 2, 30, 74, 77])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero, ← add_assoc, ← Multiset.replicate_add])
    (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `12` `5`-GDD type specifications verified in this module. -/
def typeNineToElevenSpecs : List (List (ℕ × ℕ)) := [
  [(9, 8), (1, 1)], [(9, 12), (13, 1)], [(9, 16), (5, 1)], [(9, 16), (25, 1)],
  [(9, 20), (17, 1)], [(9, 20), (29, 1)], [(9, 20), (37, 1)], [(9, 20), (49, 1)],
  [(9, 28), (1, 1)], [(10, 10), (18, 1)], [(10, 20), (38, 1)], [(11, 20), (19, 1)]
]

end

public section

/-- Every type specification in `typeNineToElevenSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeNineToElevenSpecs :
    ∀ spec ∈ typeNineToElevenSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeNineToElevenSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_9_8_1_1
  · exact exists_5GDD_9_12_13_1
  · exact exists_5GDD_9_16_5_1
  · exact exists_5GDD_9_16_25_1
  · exact exists_5GDD_9_20_17_1
  · exact exists_5GDD_9_20_29_1
  · exact exists_5GDD_9_20_37_1
  · exact exists_5GDD_9_20_49_1
  · exact exists_5GDD_9_28_1_1
  · exact exists_5GDD_10_10_18_1
  · exact exists_5GDD_10_20_38_1
  · exact exists_5GDD_11_20_19_1

end

end Papers.arxiv_2211_14124
