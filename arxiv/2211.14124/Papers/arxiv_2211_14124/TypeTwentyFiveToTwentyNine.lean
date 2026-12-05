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
# Direct `5`-GDD Constructions of Types `g^u m^1` (`g ∈ {25, 28, 29}`)

Direct component-wise cyclic-shift constructions for designs 198–212 of Theorem 1.1 in Anthony
D. Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `25^8 5^1` on `205` points (Theorem 1.1). -/
theorem exists_5GDD_25_8_5_1 : ExistsGDD 5 (gddType [(25, 8), (5, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 8), (5, 1)])
    (C := [(200, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (200, [112, 76, 6, 185, 50]), (200, [4, 15, 42, 97, 46]), (200, [0, 1, 3, 194, 200]),
      (200, [0, 13, 43, 66, 103]), (200, [0, 14, 33, 68, 85]), (200, [0, 20, 61, 83, 142]),
      (200, [0, 10, 25, 111, 123]), (200, [0, 18, 46, 75, 151]), (200, [0, 5, 39, 84, 131]),
      (50, [0, 50, 100, 150, 204])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `25^8 45^1` on `245` points (Theorem 1.1). -/
theorem exists_5GDD_25_8_45_1 : ExistsGDD 5 (gddType [(25, 8), (45, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 8), (45, 1)])
    (C := [(200, 1), (40, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (200, [30, 202, 57, 120, 188]), (200, [43, 78, 232, 37, 199]),
      (200, [189, 212, 28, 81, 174]), (200, [104, 79, 180, 161, 74]),
      (200, [21, 31, 207, 19, 86]), (200, [0, 9, 22, 83, 230]), (200, [0, 17, 51, 98, 240]),
      (200, [0, 4, 33, 142, 200]), (200, [0, 20, 97, 125, 237]), (200, [0, 1, 37, 60, 86]),
      (200, [0, 7, 18, 129, 222]), (200, [0, 3, 46, 130, 209]), (200, [0, 14, 148, 169, 219]),
      (50, [0, 50, 100, 150, 244])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^6 20^1` on `188` points (Theorem 1.1). -/
theorem exists_5GDD_28_6_20_1 : ExistsGDD 5 (gddType [(28, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 6), (20, 1)])
    (C := [(168, 1), (12, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (168, [64, 77, 36, 146, 67]), (168, [165, 100, 56, 17, 178]), (168, [0, 1, 33, 35, 52]),
      (168, [0, 9, 23, 49, 130]), (168, [0, 8, 37, 53, 64]), (168, [0, 5, 62, 105, 168]),
      (168, [0, 7, 80, 101, 172]), (168, [0, 15, 70, 92, 180]), (168, [0, 4, 97, 122, 187])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^6 40^1` on `208` points (Theorem 1.1). -/
theorem exists_5GDD_28_6_40_1 : ExistsGDD 5 (gddType [(28, 6), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 6), (40, 1)])
    (C := [(168, 1), (28, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (168, [207, 30, 39, 17, 1]), (168, [24, 91, 63, 110, 58]), (168, [193, 164, 22, 57, 133]),
      (168, [132, 58, 61, 188, 81]), (168, [0, 7, 75, 131, 198]), (168, [0, 1, 64, 81, 197]),
      (168, [0, 2, 10, 55, 175]), (168, [0, 14, 79, 141, 180]), (168, [0, 15, 40, 125, 174]),
      (168, [0, 4, 50, 99, 182]), (168, [0, 11, 32, 109, 181])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^7 16^1` on `212` points (Theorem 1.1). -/
theorem exists_5GDD_28_7_16_1 : ExistsGDD 5 (gddType [(28, 7), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(196, 7), (16, 1)])
    (C := [(196, 1), (16, 4)]) (k := 5)
    (baseBlocks := [
      (196, [206, 16, 82, 189, 183]), (196, [201, 68, 130, 27, 177]),
      (196, [204, 27, 133, 12, 94]), (196, [0, 1, 3, 186, 199]), (196, [0, 5, 27, 79, 165]),
      (196, [0, 4, 37, 54, 162]), (196, [0, 8, 20, 65, 143]), (196, [0, 9, 68, 92, 111]),
      (196, [0, 18, 44, 69, 99]), (196, [0, 16, 64, 96, 136])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^7 36^1` on `232` points (Theorem 1.1). -/
theorem exists_5GDD_28_7_36_1 : ExistsGDD 5 (gddType [(28, 7), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(196, 7), (36, 1)])
    (C := [(196, 1), (28, 1), (8, 2)]) (k := 5)
    (baseBlocks := [
      (196, [216, 39, 5, 72, 108]), (196, [96, 16, 160, 17, 116]),
      (196, [113, 167, 63, 94, 197]), (196, [215, 176, 42, 27, 164]), (196, [0, 2, 5, 27, 224]),
      (196, [0, 11, 29, 150, 225]), (196, [0, 16, 87, 110, 197]), (196, [0, 17, 43, 83, 131]),
      (196, [0, 4, 13, 89, 128]), (196, [0, 10, 55, 145, 213]), (196, [0, 6, 30, 38, 212]),
      (196, [0, 37, 95, 155, 204])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^8 12^1` on `236` points (Theorem 1.1). -/
theorem exists_5GDD_28_8_12_1 : ExistsGDD 5 (gddType [(28, 8), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 8), (12, 1)])
    (C := [(224, 1), (8, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (224, [174, 16, 169, 138, 181]), (224, [10, 129, 189, 231, 99]),
      (224, [91, 92, 6, 113, 45]), (224, [100, 193, 152, 114, 142]), (224, [0, 2, 27, 189, 232]),
      (224, [0, 6, 19, 116, 149]), (224, [0, 15, 76, 99, 133]), (224, [0, 3, 73, 77, 126]),
      (224, [0, 17, 109, 159, 224]), (224, [0, 9, 63, 146, 166]), (224, [0, 11, 29, 55, 124])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^8 32^1` on `256` points (Theorem 1.1). -/
theorem exists_5GDD_28_8_32_1 : ExistsGDD 5 (gddType [(28, 8), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 8), (32, 1)])
    (C := [(224, 1), (32, 1)]) (k := 5)
    (baseBlocks := [
      (224, [254, 6, 196, 24, 199]), (224, [230, 180, 197, 30, 58]),
      (224, [222, 209, 168, 167, 130]), (224, [156, 237, 206, 176, 75]),
      (224, [104, 214, 15, 203, 228]), (224, [0, 27, 60, 130, 165]), (224, [0, 5, 12, 83, 129]),
      (224, [0, 10, 161, 205, 244]), (224, [0, 21, 82, 108, 147]), (224, [0, 14, 67, 90, 254]),
      (224, [0, 6, 15, 133, 155]), (224, [0, 2, 45, 158, 237]), (224, [0, 4, 51, 166, 233])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^8 52^1` on `276` points (Theorem 1.1). -/
theorem exists_5GDD_28_8_52_1 : ExistsGDD 5 (gddType [(28, 8), (52, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 8), (52, 1)])
    (C := [(224, 1), (28, 1), (16, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (224, [238, 47, 96, 11, 9]), (224, [152, 99, 7, 89, 230]), (224, [35, 213, 44, 267, 49]),
      (224, [153, 227, 131, 48, 77]), (224, [111, 44, 115, 41, 141]),
      (224, [11, 22, 133, 243, 145]), (224, [40, 228, 131, 165, 166]),
      (224, [0, 7, 27, 68, 240]), (224, [0, 31, 108, 177, 248]), (224, [0, 17, 42, 131, 271]),
      (224, [0, 13, 86, 143, 272]), (224, [0, 15, 43, 66, 118]), (224, [0, 18, 39, 205, 258]),
      (224, [0, 6, 50, 165, 265]), (224, [0, 33, 95, 140, 253])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^9 8^1` on `260` points (Theorem 1.1). -/
theorem exists_5GDD_28_9_8_1 : ExistsGDD 5 (gddType [(28, 9), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 9), (8, 1)])
    (C := [(252, 1), (8, 2)]) (k := 5)
    (baseBlocks := [
      (252, [253, 165, 162, 131, 24]), (252, [258, 190, 153, 112, 155]),
      (252, [147, 29, 118, 103, 53]), (252, [165, 83, 213, 226, 97]),
      (252, [139, 244, 188, 39, 51]), (252, [0, 4, 25, 30, 83]), (252, [0, 1, 20, 132, 230]),
      (252, [0, 6, 46, 110, 201]), (252, [0, 8, 60, 92, 185]), (252, [0, 16, 33, 71, 166]),
      (252, [0, 11, 39, 124, 190]), (252, [0, 7, 76, 172, 182])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^9 48^1` on `300` points (Theorem 1.1). -/
theorem exists_5GDD_28_9_48_1 : ExistsGDD 5 (gddType [(28, 9), (48, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 9), (48, 1)])
    (C := [(252, 1), (36, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (252, [295, 196, 78, 81, 103]), (252, [290, 45, 84, 22, 151]),
      (252, [289, 5, 76, 110, 187]), (252, [225, 46, 76, 128, 177]),
      (252, [208, 272, 70, 15, 134]), (252, [11, 282, 165, 243, 226]),
      (252, [17, 10, 85, 2, 258]), (252, [54, 82, 240, 38, 140]), (252, [0, 10, 43, 130, 286]),
      (252, [0, 2, 214, 228, 285]), (252, [0, 13, 60, 89, 173]), (252, [0, 12, 31, 140, 265]),
      (252, [0, 1, 5, 211, 263]), (252, [0, 6, 116, 201, 260]), (252, [0, 11, 91, 156, 278]),
      (252, [0, 21, 53, 148, 217])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^{10} 4^1` on `284` points (Theorem 1.1). -/
theorem exists_5GDD_28_10_4_1 : ExistsGDD 5 (gddType [(28, 10), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(280, 10), (4, 1)])
    (C := [(280, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (280, [216, 62, 138, 251, 5]), (280, [30, 107, 144, 168, 23]),
      (280, [6, 181, 152, 269, 184]), (280, [158, 163, 31, 47, 202]),
      (280, [87, 75, 22, 266, 194]), (280, [0, 43, 106, 165, 280]), (280, [0, 11, 26, 188, 239]),
      (280, [0, 8, 74, 112, 205]), (280, [0, 1, 22, 28, 47]), (280, [0, 9, 23, 71, 207]),
      (280, [0, 13, 55, 194, 212]), (280, [0, 2, 33, 97, 226]), (280, [0, 4, 49, 128, 186])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `28^{10} 24^1` on `304` points (Theorem 1.1). -/
theorem exists_5GDD_28_10_24_1 : ExistsGDD 5 (gddType [(28, 10), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(280, 10), (24, 1)])
    (C := [(280, 1), (20, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (280, [97, 188, 273, 146, 145]), (280, [164, 160, 78, 66, 125]),
      (280, [203, 240, 18, 95, 34]), (280, [174, 243, 293, 81, 95]),
      (280, [184, 241, 246, 157, 208]), (280, [205, 26, 91, 183, 250]),
      (280, [222, 276, 298, 253, 170]), (280, [0, 15, 117, 158, 300]),
      (280, [0, 18, 64, 96, 183]), (280, [0, 6, 17, 72, 181]), (280, [0, 9, 28, 53, 177]),
      (280, [0, 2, 73, 246, 293]), (280, [0, 7, 75, 88, 151]), (280, [0, 3, 29, 142, 286]),
      (280, [0, 8, 134, 155, 289])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `29^8 1^1` on `233` points (Theorem 1.1). -/
theorem exists_5GDD_29_8_1_1 : ExistsGDD 5 (gddType [(29, 8), (1, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(232, 8), (1, 1)])
    (C := [(232, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (232, [8, 230, 117, 135, 146]), (232, [43, 17, 13, 168, 174]),
      (232, [207, 108, 169, 2, 0]), (232, [0, 3, 22, 39, 76]), (232, [0, 9, 21, 52, 66]),
      (232, [0, 7, 53, 122, 150]), (232, [0, 1, 42, 93, 183]), (232, [0, 5, 20, 79, 134]),
      (232, [0, 33, 67, 111, 197]), (232, [0, 13, 60, 83, 145]), (58, [0, 58, 116, 174, 232])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `29^8 21^1` on `253` points (Theorem 1.1). -/
theorem exists_5GDD_29_8_21_1 : ExistsGDD 5 (gddType [(29, 8), (21, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(232, 8), (21, 1)])
    (C := [(232, 1), (16, 2), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (232, [231, 3, 233, 82, 220]), (232, [238, 46, 74, 188, 123]), (232, [20, 14, 89, 66, 71]),
      (232, [212, 138, 141, 121, 182]), (232, [0, 1, 36, 43, 239]), (232, [0, 2, 31, 137, 248]),
      (232, [0, 9, 63, 133, 238]), (232, [0, 13, 34, 145, 164]), (232, [0, 12, 26, 85, 110]),
      (232, [0, 22, 60, 115, 165]), (232, [0, 33, 78, 140, 179]), (232, [0, 10, 37, 119, 166]),
      (58, [0, 58, 116, 174, 252])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `15` `5`-GDD type specifications verified in this module. -/
def typeTwentyFiveToTwentyNineSpecs : List (List (ℕ × ℕ)) := [
  [(25, 8), (5, 1)], [(25, 8), (45, 1)], [(28, 6), (20, 1)], [(28, 6), (40, 1)],
  [(28, 7), (16, 1)], [(28, 7), (36, 1)], [(28, 8), (12, 1)], [(28, 8), (32, 1)],
  [(28, 8), (52, 1)], [(28, 9), (8, 1)], [(28, 9), (48, 1)], [(28, 10), (4, 1)],
  [(28, 10), (24, 1)], [(29, 8), (1, 1)], [(29, 8), (21, 1)]
]

end

public section

/-- Every type specification in `typeTwentyFiveToTwentyNineSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeTwentyFiveToTwentyNineSpecs :
    ∀ spec ∈ typeTwentyFiveToTwentyNineSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeTwentyFiveToTwentyNineSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact exists_5GDD_25_8_5_1
  · exact exists_5GDD_25_8_45_1
  · exact exists_5GDD_28_6_20_1
  · exact exists_5GDD_28_6_40_1
  · exact exists_5GDD_28_7_16_1
  · exact exists_5GDD_28_7_36_1
  · exact exists_5GDD_28_8_12_1
  · exact exists_5GDD_28_8_32_1
  · exact exists_5GDD_28_8_52_1
  · exact exists_5GDD_28_9_8_1
  · exact exists_5GDD_28_9_48_1
  · exact exists_5GDD_28_10_4_1
  · exact exists_5GDD_28_10_24_1
  · exact exists_5GDD_29_8_1_1
  · exact exists_5GDD_29_8_21_1

end

end Papers.arxiv_2211_14124
