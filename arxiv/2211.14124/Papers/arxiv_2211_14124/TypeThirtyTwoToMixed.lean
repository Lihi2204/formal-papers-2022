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
# Direct `5`-GDD Constructions of Types `g^u m^1` (`g ≥ 32`) and Mixed Multi-Group Types

Direct component-wise cyclic-shift constructions for designs 213–233 of Theorem 1.1 in Anthony
D. Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `32^6 20^1` on `212` points (Theorem 1.1). -/
theorem exists_5GDD_32_6_20_1 : ExistsGDD 5 (gddType [(32, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 6), (20, 1)])
    (C := [(192, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (192, [47, 32, 21, 127, 156]), (192, [128, 72, 187, 160, 3]),
      (192, [40, 156, 119, 201, 85]), (192, [0, 1, 14, 119, 208]), (192, [0, 17, 50, 81, 139]),
      (192, [0, 7, 16, 62, 101]), (192, [0, 10, 92, 141, 195]), (192, [0, 28, 75, 127, 202]),
      (192, [0, 2, 5, 43, 172]), (192, [0, 4, 23, 44, 204])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^6 40^1` on `232` points (Theorem 1.1). -/
theorem exists_5GDD_32_6_40_1 : ExistsGDD 5 (gddType [(32, 6), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 6), (40, 1)])
    (C := [(192, 1), (32, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (192, [158, 106, 42, 121, 15]), (192, [115, 222, 106, 107, 141]),
      (192, [226, 137, 116, 43, 63]), (192, [133, 64, 229, 129, 179]),
      (192, [150, 164, 198, 1, 148]), (192, [0, 19, 75, 107, 130]), (192, [0, 5, 87, 134, 219]),
      (192, [0, 13, 38, 135, 206]), (192, [0, 11, 33, 100, 202]), (192, [0, 7, 17, 68, 222]),
      (192, [0, 3, 44, 83, 207]), (192, [0, 28, 121, 161, 217])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^7 4^1` on `228` points (Theorem 1.1). -/
theorem exists_5GDD_32_7_4_1 : ExistsGDD 5 (gddType [(32, 7), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 7), (4, 1)])
    (C := [(224, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (224, [151, 127, 189, 5, 142]), (224, [198, 40, 209, 161, 1]),
      (224, [6, 101, 142, 113, 19]), (224, [0, 1, 6, 199, 224]), (224, [0, 22, 45, 89, 188]),
      (224, [0, 4, 34, 120, 152]), (224, [0, 2, 59, 92, 111]), (224, [0, 8, 18, 83, 163]),
      (224, [0, 3, 54, 74, 127]), (224, [0, 17, 60, 110, 156])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^7 24^1` on `248` points (Theorem 1.1). -/
theorem exists_5GDD_32_7_24_1 : ExistsGDD 5 (gddType [(32, 7), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 7), (24, 1)])
    (C := [(224, 1), (16, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (224, [39, 203, 6, 242, 5]), (224, [225, 166, 223, 116, 184]),
      (224, [246, 216, 173, 108, 78]), (224, [42, 219, 157, 67, 134]),
      (224, [57, 102, 44, 38, 54]), (224, [0, 9, 20, 103, 144]), (224, [0, 8, 40, 171, 186]),
      (224, [0, 2, 54, 71, 150]), (224, [0, 4, 101, 106, 234]), (224, [0, 22, 73, 104, 231]),
      (224, [0, 29, 66, 110, 165]), (224, [0, 12, 36, 149, 232])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^7 44^1` on `268` points (Theorem 1.1). -/
theorem exists_5GDD_32_7_44_1 : ExistsGDD 5 (gddType [(32, 7), (44, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 7), (44, 1)])
    (C := [(224, 1), (32, 1), (8, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (224, [140, 71, 230, 121, 136]), (224, [147, 117, 94, 179, 155]),
      (224, [187, 196, 262, 104, 198]), (224, [220, 98, 266, 97, 123]),
      (224, [66, 14, 259, 132, 183]), (224, [41, 145, 186, 36, 233]), (224, [0, 3, 13, 99, 180]),
      (224, [0, 17, 46, 110, 170]), (224, [0, 12, 87, 146, 244]), (224, [0, 16, 88, 204, 243]),
      (224, [0, 34, 73, 176, 249]), (224, [0, 6, 37, 95, 241]), (224, [0, 33, 76, 144, 246]),
      (224, [0, 18, 45, 202, 238])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^8 8^1` on `264` points (Theorem 1.1). -/
theorem exists_5GDD_32_8_8_1 : ExistsGDD 5 (gddType [(32, 8), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(256, 8), (8, 1)])
    (C := [(256, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (256, [16, 150, 20, 119, 97]), (256, [250, 41, 188, 5, 231]), (256, [28, 80, 86, 77, 177]),
      (256, [93, 55, 161, 122, 256]), (256, [154, 262, 140, 161, 166]),
      (256, [0, 1, 35, 124, 178]), (256, [0, 17, 63, 148, 181]), (256, [0, 23, 94, 121, 163]),
      (256, [0, 2, 20, 57, 174]), (256, [0, 15, 60, 110, 197]), (256, [0, 10, 61, 86, 151]),
      (256, [0, 13, 41, 142, 186])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^8 28^1` on `284` points (Theorem 1.1). -/
theorem exists_5GDD_32_8_28_1 : ExistsGDD 5 (gddType [(32, 8), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(256, 8), (28, 1)])
    (C := [(256, 1), (16, 1), (8, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (256, [218, 6, 145, 120, 244]), (256, [162, 275, 49, 119, 99]),
      (256, [23, 100, 141, 283, 222]), (256, [223, 186, 216, 140, 137]),
      (256, [256, 99, 120, 154, 255]), (256, [68, 80, 221, 134, 49]), (256, [0, 1, 90, 92, 279]),
      (256, [0, 6, 28, 39, 187]), (256, [0, 5, 131, 145, 259]), (256, [0, 15, 62, 211, 266]),
      (256, [0, 36, 74, 197, 265]), (256, [0, 23, 52, 105, 214]), (256, [0, 4, 13, 71, 106]),
      (256, [0, 10, 27, 137, 205])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `32^9 12^1` on `300` points (Theorem 1.1). -/
theorem exists_5GDD_32_9_12_1 : ExistsGDD 5 (gddType [(32, 9), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(288, 9), (12, 1)])
    (C := [(288, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (288, [62, 286, 91, 191, 297]), (288, [232, 46, 255, 254, 194]),
      (288, [149, 182, 138, 99, 123]), (288, [45, 10, 143, 40, 111]),
      (288, [3, 194, 141, 16, 13]), (288, [288, 273, 216, 160, 167]),
      (288, [0, 31, 82, 119, 292]), (288, [0, 6, 14, 91, 218]), (288, [0, 28, 74, 114, 179]),
      (288, [0, 19, 67, 92, 213]), (288, [0, 16, 58, 192, 226]), (288, [0, 4, 47, 115, 170]),
      (288, [0, 12, 116, 136, 157]), (288, [0, 2, 89, 141, 158])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `36^6 20^1` on `236` points (Theorem 1.1). -/
theorem exists_5GDD_36_6_20_1 : ExistsGDD 5 (gddType [(36, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(216, 6), (20, 1)])
    (C := [(216, 1), (12, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (216, [153, 113, 187, 198, 14]), (216, [83, 195, 18, 223, 205]),
      (216, [62, 27, 229, 77, 138]), (216, [95, 150, 16, 175, 176]), (216, [0, 2, 69, 73, 230]),
      (216, [0, 3, 8, 49, 101]), (216, [0, 7, 23, 195, 218]), (216, [0, 31, 89, 152, 221]),
      (216, [0, 9, 22, 125, 163]), (216, [0, 17, 37, 146, 165]), (216, [0, 14, 47, 106, 133])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `36^6 40^1` on `256` points (Theorem 1.1). -/
theorem exists_5GDD_36_6_40_1 : ExistsGDD 5 (gddType [(36, 6), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(216, 6), (40, 1)])
    (C := [(216, 1), (36, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (216, [141, 222, 44, 70, 42]), (216, [74, 70, 24, 231, 29]),
      (216, [80, 242, 165, 168, 133]), (216, [179, 195, 116, 221, 10]),
      (216, [92, 141, 130, 37, 210]), (216, [0, 1, 15, 22, 252]), (216, [0, 33, 94, 146, 232]),
      (216, [0, 23, 62, 130, 231]), (216, [0, 13, 40, 140, 165]), (216, [0, 8, 67, 141, 223]),
      (216, [0, 20, 135, 179, 239]), (216, [0, 9, 143, 160, 236]), (216, [0, 10, 29, 87, 121])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `36^7 12^1` on `264` points (Theorem 1.1). -/
theorem exists_5GDD_36_7_12_1 : ExistsGDD 5 (gddType [(36, 7), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 7), (12, 1)])
    (C := [(252, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (252, [261, 210, 176, 149, 243]), (252, [262, 161, 176, 242, 205]),
      (252, [263, 148, 97, 59, 180]), (252, [147, 30, 50, 125, 33]),
      (252, [12, 7, 219, 132, 85]), (252, [0, 2, 41, 144, 194]), (252, [0, 4, 68, 150, 156]),
      (252, [0, 9, 57, 122, 181]), (252, [0, 1, 24, 55, 200]), (252, [0, 10, 46, 72, 183]),
      (252, [0, 8, 19, 93, 109]), (252, [0, 12, 25, 148, 234])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `36^7 32^1` on `284` points (Theorem 1.1). -/
theorem exists_5GDD_36_7_32_1 : ExistsGDD 5 (gddType [(36, 7), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 7), (32, 1)])
    (C := [(252, 1), (24, 2), (8, 2)]) (k := 5)
    (baseBlocks := [
      (252, [281, 11, 248, 237, 134]), (252, [280, 226, 111, 176, 193]),
      (252, [267, 129, 36, 109, 28]), (252, [16, 92, 48, 150, 189]),
      (252, [174, 176, 2, 147, 258]), (252, [256, 123, 248, 154, 191]),
      (252, [0, 3, 22, 186, 268]), (252, [0, 34, 87, 162, 275]), (252, [0, 5, 45, 211, 271]),
      (252, [0, 6, 16, 152, 204]), (252, [0, 4, 59, 71, 89]), (252, [0, 1, 24, 96, 132]),
      (252, [0, 13, 38, 148, 191]), (252, [0, 9, 60, 122, 169])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `36^8 24^1` on `312` points (Theorem 1.1). -/
theorem exists_5GDD_36_8_24_1 : ExistsGDD 5 (gddType [(36, 8), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(288, 8), (24, 1)])
    (C := [(288, 1), (24, 1)]) (k := 5)
    (baseBlocks := [
      (288, [237, 80, 107, 274, 302]), (288, [180, 282, 214, 265, 149]),
      (288, [151, 221, 82, 225, 4]), (288, [168, 293, 126, 124, 42]),
      (288, [127, 254, 77, 240, 153]), (288, [14, 131, 106, 240, 25]), (288, [0, 1, 7, 10, 22]),
      (288, [0, 5, 35, 54, 183]), (288, [0, 38, 93, 146, 191]), (288, [0, 18, 188, 265, 304]),
      (288, [0, 57, 123, 181, 309]), (288, [0, 13, 59, 268, 301]), (288, [0, 29, 89, 132, 227]),
      (288, [0, 36, 173, 225, 307]), (288, [0, 28, 75, 114, 197])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `40^6 20^1` on `260` points (Theorem 1.1). -/
theorem exists_5GDD_40_6_20_1 : ExistsGDD 5 (gddType [(40, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(240, 6), (20, 1)])
    (C := [(240, 1), (20, 1)]) (k := 5)
    (baseBlocks := [
      (240, [93, 62, 47, 114, 245]), (240, [229, 143, 202, 152, 153]),
      (240, [233, 130, 74, 57, 254]), (240, [238, 96, 21, 246, 104]),
      (240, [0, 2, 109, 237, 256]), (240, [0, 7, 104, 178, 253]), (240, [0, 33, 68, 115, 155]),
      (240, [0, 11, 37, 116, 160]), (240, [0, 13, 38, 58, 101]), (240, [0, 19, 89, 111, 140]),
      (240, [0, 14, 53, 183, 199]), (240, [0, 4, 32, 145, 179])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `44^6 20^1` on `284` points (Theorem 1.1). -/
theorem exists_5GDD_44_6_20_1 : ExistsGDD 5 (gddType [(44, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(264, 6), (20, 1)])
    (C := [(264, 1), (12, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (264, [278, 238, 169, 215, 26]), (264, [283, 105, 109, 176, 186]),
      (264, [127, 122, 23, 213, 96]), (264, [129, 118, 13, 271, 74]),
      (264, [197, 163, 214, 195, 270]), (264, [0, 3, 65, 79, 271]), (264, [0, 16, 45, 103, 227]),
      (264, [0, 15, 83, 130, 194]), (264, [0, 8, 41, 141, 166]), (264, [0, 20, 63, 113, 172]),
      (264, [0, 7, 28, 135, 170]), (264, [0, 1, 39, 119, 208]), (264, [0, 9, 22, 49, 176])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `44^6 40^1` on `304` points (Theorem 1.1). -/
theorem exists_5GDD_44_6_40_1 : ExistsGDD 5 (gddType [(44, 6), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(264, 6), (40, 1)])
    (C := [(264, 1), (40, 5)]) (k := 5)
    (baseBlocks := [
      (264, [270, 83, 205, 54, 249]), (264, [285, 170, 21, 179, 175]),
      (264, [266, 199, 261, 154, 30]), (264, [264, 177, 78, 131, 31]),
      (264, [6, 73, 89, 194, 166]), (264, [108, 110, 125, 145, 28]), (264, [0, 7, 75, 245, 279]),
      (264, [0, 10, 71, 163, 301]), (264, [0, 8, 31, 87, 232]), (264, [0, 1, 58, 128, 131]),
      (264, [0, 13, 34, 125, 213]), (264, [0, 39, 89, 148, 272]), (264, [0, 11, 25, 52, 302]),
      (264, [0, 22, 65, 103, 298]), (264, [0, 49, 123, 178, 288])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `44^7 8^1` on `316` points (Theorem 1.1). -/
theorem exists_5GDD_44_7_8_1 : ExistsGDD 5 (gddType [(44, 7), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(308, 7), (8, 1)])
    (C := [(308, 1), (8, 2)]) (k := 5)
    (baseBlocks := [
      (308, [73, 46, 126, 6, 131]), (308, [310, 73, 86, 148, 103]),
      (308, [107, 55, 214, 220, 173]), (308, [223, 207, 121, 113, 131]),
      (308, [44, 291, 313, 21, 190]), (308, [185, 253, 289, 0, 257]),
      (308, [0, 11, 48, 135, 192]), (308, [0, 9, 97, 179, 208]), (308, [0, 12, 90, 163, 227]),
      (308, [0, 20, 74, 134, 229]), (308, [0, 1, 3, 25, 131]), (308, [0, 15, 46, 187, 258]),
      (308, [0, 34, 103, 142, 186]), (308, [0, 26, 59, 176, 219])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `48^6 20^1` on `308` points (Theorem 1.1). -/
theorem exists_5GDD_48_6_20_1 : ExistsGDD 5 (gddType [(48, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(288, 6), (20, 1)])
    (C := [(288, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (288, [304, 76, 167, 165, 210]), (288, [140, 289, 245, 237, 226]),
      (288, [224, 84, 149, 172, 301]), (288, [272, 299, 125, 120, 33]),
      (288, [76, 269, 110, 123, 79]), (288, [221, 171, 301, 55, 54]),
      (288, [0, 7, 16, 219, 278]), (288, [0, 14, 77, 123, 178]), (288, [0, 27, 83, 157, 208]),
      (288, [0, 22, 93, 133, 206]), (288, [0, 29, 64, 182, 249]), (288, [0, 15, 115, 143, 176]),
      (288, [0, 4, 25, 57, 251]), (288, [0, 20, 58, 139, 209])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{16} 9^5` on `61` points (Theorem 1.1). -/
theorem exists_5GDD_1_16_9_5 : ExistsGDD 5 (gddType [(1, 16), (9, 5)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(45, 5), (16, 16)])
    (C := [(45, 3), (15, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (15, [0, 14, 16, 17, 58]), (15, [0, 1, 8, 46, 60]), (15, [0, 11, 32, 50, 52]),
      (15, [0, 29, 38, 45, 55]), (15, [1, 5, 17, 23, 57]), (15, [0, 13, 31, 44, 59]),
      (15, [0, 26, 34, 37, 43]), (15, [0, 2, 6, 24, 28]), (15, [0, 3, 36, 48, 54]),
      (15, [0, 7, 19, 49, 56]), (15, [1, 22, 48, 51, 52])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero]; exact add_comm _ _)
    (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{46} 5^3` on `61` points (Theorem 1.1). -/
theorem exists_5GDD_1_46_5_3 : ExistsGDD 5 (gddType [(1, 46), (5, 3)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(46, 46), (15, 3)])
    (C := [(45, 3), (1, 1), (15, 1)]) (k := 5)
    (baseBlocks := [
      (15, [16, 42, 32, 13, 18]), (15, [27, 9, 11, 24, 32]), (15, [0, 1, 33, 37, 46]),
      (15, [0, 9, 31, 51, 55]), (15, [0, 6, 44, 49, 59]), (15, [0, 17, 20, 58, 60]),
      (15, [0, 25, 26, 45, 56]), (15, [0, 10, 28, 34, 53]), (15, [0, 7, 11, 41, 54]),
      (15, [1, 13, 41, 47, 55]), (15, [1, 8, 14, 16, 26]), (15, [1, 23, 32, 53, 54])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `4^5 8^5` on `60` points (Theorem 1.1). -/
theorem exists_5GDD_4_5_8_5 : ExistsGDD 5 (gddType [(4, 5), (8, 5)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(40, 5), (20, 5)])
    (C := [(40, 2), (20, 1)]) (k := 5)
    (baseBlocks := [
      (20, [0, 2, 21, 33, 51]), (20, [0, 1, 7, 9, 54]), (20, [1, 5, 27, 45, 49]),
      (20, [0, 13, 37, 44, 46]), (20, [0, 29, 47, 53, 56]), (20, [0, 4, 27, 28, 57]),
      (20, [0, 3, 26, 32, 58]), (20, [0, 18, 41, 48, 49])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero]; exact add_comm _ _)
    (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `21` `5`-GDD type specifications verified in this module. -/
def typeThirtyTwoToMixedSpecs : List (List (ℕ × ℕ)) := [
  [(32, 6), (20, 1)], [(32, 6), (40, 1)], [(32, 7), (4, 1)], [(32, 7), (24, 1)],
  [(32, 7), (44, 1)], [(32, 8), (8, 1)], [(32, 8), (28, 1)], [(32, 9), (12, 1)],
  [(36, 6), (20, 1)], [(36, 6), (40, 1)], [(36, 7), (12, 1)], [(36, 7), (32, 1)],
  [(36, 8), (24, 1)], [(40, 6), (20, 1)], [(44, 6), (20, 1)], [(44, 6), (40, 1)],
  [(44, 7), (8, 1)], [(48, 6), (20, 1)], [(1, 16), (9, 5)], [(1, 46), (5, 3)], [(4, 5), (8, 5)]
]

end

public section

/-- Every type specification in `typeThirtyTwoToMixedSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeThirtyTwoToMixedSpecs :
    ∀ spec ∈ typeThirtyTwoToMixedSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeThirtyTwoToMixedSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_32_6_20_1
  · exact exists_5GDD_32_6_40_1
  · exact exists_5GDD_32_7_4_1
  · exact exists_5GDD_32_7_24_1
  · exact exists_5GDD_32_7_44_1
  · exact exists_5GDD_32_8_8_1
  · exact exists_5GDD_32_8_28_1
  · exact exists_5GDD_32_9_12_1
  · exact exists_5GDD_36_6_20_1
  · exact exists_5GDD_36_6_40_1
  · exact exists_5GDD_36_7_12_1
  · exact exists_5GDD_36_7_32_1
  · exact exists_5GDD_36_8_24_1
  · exact exists_5GDD_40_6_20_1
  · exact exists_5GDD_44_6_20_1
  · exact exists_5GDD_44_6_40_1
  · exact exists_5GDD_44_7_8_1
  · exact exists_5GDD_48_6_20_1
  · exact exists_5GDD_1_16_9_5
  · exact exists_5GDD_1_46_5_3
  · exact exists_5GDD_4_5_8_5

end

end Papers.arxiv_2211_14124
