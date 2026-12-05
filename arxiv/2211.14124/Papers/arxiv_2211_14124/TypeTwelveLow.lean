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
# Direct `5`-GDD Constructions of Types `12^u m^1` (`5 ≤ u ≤ 17`)

Direct component-wise cyclic-shift constructions for designs 103–122 of Theorem 1.1 in Anthony
D. Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `12^5 8^1` on `68` points (Theorem 1.1). -/
theorem exists_5GDD_12_5_8_1 : ExistsGDD 5 (gddType [(12, 5), (8, 1)]) :=
  existsGDD_of_verifyTwoFamilyCyclicGDD (P := [(60, 5), (8, 1)])
    (C₁ := [(60, 4), (5, 1), (3, 1)]) (C₂ := [(60, 1), (5, 1), (3, 1)])
    (k := 5) (M := 60) (d := 12)
    (baseBlocks₁ := [
      (15, [0, 2, 49, 51, 64]), (15, [0, 1, 7, 33, 59]), (15, [0, 4, 38, 41, 57]),
      (15, [0, 18, 19, 26, 32]), (15, [0, 9, 13, 31, 62]), (15, [0, 3, 6, 17, 65]),
      (15, [0, 8, 22, 29, 60]), (15, [0, 11, 42, 58, 61]), (15, [1, 18, 22, 39, 55]),
      (15, [1, 2, 30, 53, 66]), (15, [0, 16, 39, 43, 67]), (15, [1, 15, 34, 43, 61])
    ])
    (baseBlocks₂ := [
      (12, [0, 12, 24, 36, 48])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{10} 8^1` on `128` points (Theorem 1.1). -/
theorem exists_5GDD_12_10_8_1 : ExistsGDD 5 (gddType [(12, 10), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 10), (8, 1)])
    (C := [(120, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (120, [21, 125, 79, 46, 64]), (120, [105, 124, 66, 107, 112]), (120, [0, 8, 19, 36, 107]),
      (120, [0, 1, 23, 27, 86]), (120, [0, 3, 12, 54, 68]), (120, [0, 6, 37, 53, 82]),
      (24, [0, 24, 48, 72, 96])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{10} 16^1` on `136` points (Theorem 1.1). -/
theorem exists_5GDD_12_10_16_1 : ExistsGDD 5 (gddType [(12, 10), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 10), (16, 1)])
    (C := [(120, 1), (16, 2)]) (k := 5)
    (baseBlocks := [
      (120, [49, 118, 74, 134, 37]), (120, [69, 129, 56, 83, 65]), (120, [0, 5, 28, 73, 120]),
      (120, [0, 2, 36, 101, 125]), (120, [0, 3, 32, 38, 49]), (120, [0, 1, 43, 59, 67]),
      (120, [0, 7, 22, 63, 94])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{10} 28^1` on `148` points (Theorem 1.1). -/
theorem exists_5GDD_12_10_28_1 : ExistsGDD 5 (gddType [(12, 10), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 10), (28, 1)])
    (C := [(120, 1), (24, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (120, [119, 25, 77, 78, 84]), (120, [109, 138, 92, 90, 34]), (120, [0, 3, 25, 34, 144]),
      (120, [0, 5, 18, 92, 139]), (120, [0, 12, 69, 83, 138]), (120, [0, 8, 23, 99, 132]),
      (120, [0, 4, 36, 47, 135]), (120, [0, 16, 54, 81, 122]), (24, [0, 24, 48, 72, 96])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{11} 20^1` on `152` points (Theorem 1.1). -/
theorem exists_5GDD_12_11_20_1 : ExistsGDD 5 (gddType [(12, 11), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(132, 11), (20, 1)])
    (C := [(132, 1), (20, 5)]) (k := 5)
    (baseBlocks := [
      (132, [17, 144, 63, 128, 86]), (132, [34, 151, 0, 113, 107]), (132, [0, 1, 51, 58, 132]),
      (132, [0, 5, 14, 119, 135]), (132, [0, 15, 45, 62, 133]), (132, [0, 3, 38, 64, 92]),
      (132, [0, 2, 12, 95, 103]), (132, [0, 4, 24, 84, 100])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{12} 4^1` on `148` points (Theorem 1.1). -/
theorem exists_5GDD_12_12_4_1 : ExistsGDD 5 (gddType [(12, 12), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 12), (4, 1)])
    (C := [(144, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (144, [145, 26, 49, 15, 12]), (144, [104, 62, 16, 77, 97]), (144, [0, 1, 55, 65, 71]),
      (144, [0, 4, 25, 33, 91]), (144, [0, 9, 28, 50, 68]), (144, [0, 2, 32, 49, 101]),
      (144, [0, 5, 31, 44, 82])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{12} 24^1` on `168` points (Theorem 1.1). -/
theorem exists_5GDD_12_12_24_1 : ExistsGDD 5 (gddType [(12, 12), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 12), (24, 1)])
    (C := [(144, 1), (24, 1)]) (k := 5)
    (baseBlocks := [
      (144, [89, 110, 157, 118, 87]), (144, [154, 46, 61, 122, 66]),
      (144, [113, 33, 47, 162, 79]), (144, [0, 1, 101, 134, 151]), (144, [0, 19, 71, 109, 157]),
      (144, [0, 17, 70, 119, 147]), (144, [0, 6, 13, 22, 63]), (144, [0, 4, 30, 69, 97]),
      (144, [0, 3, 40, 58, 85])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{13} 8^1` on `164` points (Theorem 1.1). -/
theorem exists_5GDD_12_13_8_1 : ExistsGDD 5 (gddType [(12, 13), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(156, 13), (8, 1)])
    (C := [(156, 1), (8, 2)]) (k := 5)
    (baseBlocks := [
      (156, [17, 151, 107, 23, 126]), (156, [105, 87, 90, 94, 151]), (156, [0, 1, 34, 43, 157]),
      (156, [0, 23, 54, 81, 156]), (156, [0, 2, 40, 76, 108]), (156, [0, 5, 21, 35, 94]),
      (156, [0, 10, 55, 79, 96]), (156, [0, 8, 20, 71, 127])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{13} 28^1` on `184` points (Theorem 1.1). -/
theorem exists_5GDD_12_13_28_1 : ExistsGDD 5 (gddType [(12, 13), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(156, 13), (28, 1)])
    (C := [(156, 1), (24, 2), (4, 1)]) (k := 5)
    (baseBlocks := [
      (156, [56, 119, 9, 42, 110]), (156, [16, 152, 65, 60, 166]), (156, [73, 164, 30, 104, 62]),
      (156, [0, 1, 128, 135, 170]), (156, [0, 6, 25, 111, 180]), (156, [0, 2, 12, 96, 120]),
      (156, [0, 4, 27, 61, 165]), (156, [0, 17, 35, 76, 106]), (156, [0, 3, 103, 119, 175]),
      (156, [0, 8, 83, 98, 171])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{14} 32^1` on `200` points (Theorem 1.1). -/
theorem exists_5GDD_12_14_32_1 : ExistsGDD 5 (gddType [(12, 14), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 14), (32, 1)])
    (C := [(168, 1), (24, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (168, [189, 166, 52, 157, 107]), (168, [148, 4, 140, 115, 100]),
      (168, [84, 95, 189, 111, 20]), (168, [115, 117, 41, 138, 80]), (168, [0, 1, 31, 117, 180]),
      (168, [0, 5, 41, 67, 189]), (168, [0, 12, 34, 80, 99]), (168, [0, 6, 44, 89, 188]),
      (168, [0, 18, 61, 108, 175]), (168, [0, 20, 49, 115, 196]), (168, [0, 3, 7, 158, 197])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{15} 8^1` on `188` points (Theorem 1.1). -/
theorem exists_5GDD_12_15_8_1 : ExistsGDD 5 (gddType [(12, 15), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 15), (8, 1)])
    (C := [(180, 1), (8, 2)]) (k := 5)
    (baseBlocks := [
      (180, [175, 18, 106, 11, 128]), (180, [67, 66, 149, 153, 94]), (180, [0, 2, 5, 11, 181]),
      (180, [0, 13, 62, 127, 180]), (180, [0, 19, 44, 100, 151]), (180, [0, 8, 18, 39, 148]),
      (180, [0, 12, 26, 64, 138]), (180, [0, 24, 57, 103, 146]), (180, [0, 17, 37, 78, 113]),
      (36, [0, 36, 72, 108, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{15} 16^1` on `196` points (Theorem 1.1). -/
theorem exists_5GDD_12_15_16_1 : ExistsGDD 5 (gddType [(12, 15), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 15), (16, 1)])
    (C := [(180, 1), (12, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (180, [59, 19, 60, 172, 189]), (180, [193, 133, 171, 140, 54]),
      (180, [9, 133, 18, 15, 141]), (180, [72, 150, 179, 91, 187]),
      (180, [0, 10, 109, 137, 184]), (180, [0, 5, 47, 111, 134]), (180, [0, 11, 33, 77, 91]),
      (180, [0, 4, 20, 145, 163]), (180, [0, 2, 26, 98, 130]), (180, [0, 12, 25, 61, 95])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{15} 28^1` on `208` points (Theorem 1.1). -/
theorem exists_5GDD_12_15_28_1 : ExistsGDD 5 (gddType [(12, 15), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 15), (28, 1)])
    (C := [(180, 1), (28, 7)]) (k := 5)
    (baseBlocks := [
      (180, [203, 2, 113, 132, 103]), (180, [8, 15, 188, 122, 161]),
      (180, [170, 161, 200, 43, 48]), (180, [29, 205, 116, 67, 46]), (180, [0, 1, 3, 98, 183]),
      (180, [0, 13, 54, 115, 185]), (180, [0, 23, 74, 117, 180]), (180, [0, 6, 31, 140, 154]),
      (180, [0, 4, 22, 125, 160]), (180, [0, 8, 64, 76, 92]), (180, [0, 11, 44, 91, 143]),
      (36, [0, 36, 72, 108, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{15} 36^1` on `216` points (Theorem 1.1). -/
theorem exists_5GDD_12_15_36_1 : ExistsGDD 5 (gddType [(12, 15), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 15), (36, 1)])
    (C := [(180, 1), (36, 1)]) (k := 5)
    (baseBlocks := [
      (180, [197, 72, 69, 70, 47]), (180, [160, 173, 78, 127, 71]),
      (180, [210, 65, 105, 129, 36]), (180, [141, 68, 200, 60, 136]),
      (180, [8, 174, 181, 42, 73]), (180, [0, 11, 62, 83, 125]), (180, [0, 17, 36, 54, 74]),
      (180, [0, 6, 58, 67, 188]), (180, [0, 10, 80, 164, 215]), (180, [0, 4, 43, 152, 198]),
      (180, [0, 27, 77, 121, 183]), (180, [0, 12, 47, 139, 196])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{15} 48^1` on `228` points (Theorem 1.1). -/
theorem exists_5GDD_12_15_48_1 : ExistsGDD 5 (gddType [(12, 15), (48, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 15), (48, 1)])
    (C := [(180, 1), (36, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (180, [86, 149, 8, 196, 54]), (180, [164, 96, 77, 148, 221]),
      (180, [79, 123, 56, 190, 39]), (180, [157, 219, 132, 153, 160]),
      (180, [124, 137, 115, 5, 202]), (180, [11, 38, 92, 222, 58]), (180, [0, 1, 104, 122, 185]),
      (180, [0, 29, 64, 143, 192]), (180, [0, 11, 49, 73, 138]), (180, [0, 5, 55, 129, 181]),
      (180, [0, 6, 86, 98, 180]), (180, [0, 14, 57, 83, 215]), (180, [0, 2, 33, 172, 205]),
      (36, [0, 36, 72, 108, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{16} 20^1` on `212` points (Theorem 1.1). -/
theorem exists_5GDD_12_16_20_1 : ExistsGDD 5 (gddType [(12, 16), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 16), (20, 1)])
    (C := [(192, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (192, [193, 106, 109, 79, 37]), (192, [7, 209, 109, 96, 134]),
      (192, [45, 34, 171, 163, 88]), (192, [204, 35, 87, 182, 66]), (192, [0, 1, 34, 36, 207]),
      (192, [0, 37, 87, 136, 200]), (192, [0, 12, 40, 59, 151]), (192, [0, 7, 17, 77, 148]),
      (192, [0, 5, 67, 106, 124]), (192, [0, 4, 24, 82, 170]), (192, [0, 6, 15, 29, 113])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{16} 40^1` on `232` points (Theorem 1.1). -/
theorem exists_5GDD_12_16_40_1 : ExistsGDD 5 (gddType [(12, 16), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 16), (40, 1)])
    (C := [(192, 1), (32, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (192, [11, 53, 203, 121, 42]), (192, [2, 228, 36, 150, 131]),
      (192, [95, 103, 90, 164, 83]), (192, [63, 206, 101, 3, 91]),
      (192, [153, 96, 215, 180, 139]), (192, [152, 87, 153, 223, 15]),
      (192, [0, 6, 153, 162, 229]), (192, [0, 17, 109, 134, 202]), (192, [0, 15, 37, 77, 136]),
      (192, [0, 2, 103, 107, 220]), (192, [0, 18, 53, 159, 205]), (192, [0, 3, 49, 70, 197]),
      (192, [0, 23, 47, 73, 163])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{17} 4^1` on `208` points (Theorem 1.1). -/
theorem exists_5GDD_12_17_4_1 : ExistsGDD 5 (gddType [(12, 17), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 17), (4, 1)])
    (C := [(204, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (204, [136, 64, 203, 52, 12]), (204, [81, 42, 4, 11, 167]),
      (204, [152, 107, 106, 103, 133]), (204, [200, 59, 204, 150, 5]),
      (204, [0, 15, 35, 71, 161]), (204, [0, 11, 25, 98, 160]), (204, [0, 16, 37, 112, 144]),
      (204, [0, 2, 10, 111, 140]), (204, [0, 6, 28, 89, 122]), (204, [0, 5, 23, 47, 104])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{17} 24^1` on `228` points (Theorem 1.1). -/
theorem exists_5GDD_12_17_24_1 : ExistsGDD 5 (gddType [(12, 17), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 17), (24, 1)])
    (C := [(204, 1), (24, 2)]) (k := 5)
    (baseBlocks := [
      (204, [188, 218, 134, 75, 37]), (204, [58, 221, 176, 62, 192]),
      (204, [93, 13, 133, 165, 102]), (204, [149, 66, 113, 188, 87]),
      (204, [91, 179, 62, 18, 67]), (204, [0, 13, 48, 94, 108]), (204, [0, 2, 12, 79, 140]),
      (204, [0, 1, 19, 56, 210]), (204, [0, 3, 23, 182, 204]), (204, [0, 11, 146, 174, 211]),
      (204, [0, 8, 50, 65, 219]), (204, [0, 6, 33, 104, 111])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `12^{17} 44^1` on `248` points (Theorem 1.1). -/
theorem exists_5GDD_12_17_44_1 : ExistsGDD 5 (gddType [(12, 17), (44, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 17), (44, 1)])
    (C := [(204, 1), (36, 3), (8, 2)]) (k := 5)
    (baseBlocks := [
      (204, [119, 149, 226, 160, 141]), (204, [208, 52, 201, 121, 163]),
      (204, [137, 237, 133, 162, 84]), (204, [187, 133, 229, 69, 75]),
      (204, [82, 98, 19, 1, 203]), (204, [148, 225, 19, 180, 89]), (204, [0, 5, 45, 76, 207]),
      (204, [0, 9, 66, 139, 240]), (204, [0, 13, 27, 50, 241]), (204, [0, 3, 15, 39, 87]),
      (204, [0, 1, 61, 89, 96]), (204, [0, 44, 90, 142, 206]), (204, [0, 21, 47, 103, 230]),
      (204, [0, 10, 104, 137, 215])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `20` `5`-GDD type specifications verified in this module. -/
def typeTwelveLowSpecs : List (List (ℕ × ℕ)) := [
  [(12, 5), (8, 1)], [(12, 10), (8, 1)], [(12, 10), (16, 1)], [(12, 10), (28, 1)],
  [(12, 11), (20, 1)], [(12, 12), (4, 1)], [(12, 12), (24, 1)], [(12, 13), (8, 1)],
  [(12, 13), (28, 1)], [(12, 14), (32, 1)], [(12, 15), (8, 1)], [(12, 15), (16, 1)],
  [(12, 15), (28, 1)], [(12, 15), (36, 1)], [(12, 15), (48, 1)], [(12, 16), (20, 1)],
  [(12, 16), (40, 1)], [(12, 17), (4, 1)], [(12, 17), (24, 1)], [(12, 17), (44, 1)]
]

end

public section

/-- Every type specification in `typeTwelveLowSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeTwelveLowSpecs :
    ∀ spec ∈ typeTwelveLowSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeTwelveLowSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_12_5_8_1
  · exact exists_5GDD_12_10_8_1
  · exact exists_5GDD_12_10_16_1
  · exact exists_5GDD_12_10_28_1
  · exact exists_5GDD_12_11_20_1
  · exact exists_5GDD_12_12_4_1
  · exact exists_5GDD_12_12_24_1
  · exact exists_5GDD_12_13_8_1
  · exact exists_5GDD_12_13_28_1
  · exact exists_5GDD_12_14_32_1
  · exact exists_5GDD_12_15_8_1
  · exact exists_5GDD_12_15_16_1
  · exact exists_5GDD_12_15_28_1
  · exact exists_5GDD_12_15_36_1
  · exact exists_5GDD_12_15_48_1
  · exact exists_5GDD_12_16_20_1
  · exact exists_5GDD_12_16_40_1
  · exact exists_5GDD_12_17_4_1
  · exact exists_5GDD_12_17_24_1
  · exact exists_5GDD_12_17_44_1

end

end Papers.arxiv_2211_14124
