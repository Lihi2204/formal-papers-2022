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
# Direct `5`-GDD Constructions of Types `8^u m^1`

Direct component-wise cyclic-shift constructions for designs 68–90 of Theorem 1.1 in Anthony D.
Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `8^8 12^1` on `76` points (Theorem 1.1). -/
theorem exists_5GDD_8_8_12_1 : ExistsGDD 5 (gddType [(8, 8), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(64, 8), (12, 1)])
    (C := [(64, 1), (8, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (64, [49, 48, 72, 18, 31]), (64, [55, 48, 50, 12, 69]), (64, [20, 26, 29, 40, 68]),
      (64, [0, 4, 19, 29, 41])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{10} 16^1` on `96` points (Theorem 1.1). -/
theorem exists_5GDD_8_10_16_1 : ExistsGDD 5 (gddType [(8, 10), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 10), (16, 1)])
    (C := [(80, 1), (16, 1)]) (k := 5)
    (baseBlocks := [
      (80, [0, 1, 4, 6, 23]), (80, [0, 8, 42, 51, 90]), (80, [0, 11, 26, 44, 89]),
      (80, [0, 7, 21, 56, 91]), (80, [0, 12, 25, 53, 81]), (16, [0, 16, 32, 48, 64])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{10} 20^1` on `100` points (Theorem 1.1). -/
theorem exists_5GDD_8_10_20_1 : ExistsGDD 5 (gddType [(8, 10), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 10), (20, 1)])
    (C := [(80, 2), (20, 1)]) (k := 5)
    (baseBlocks := [
      (40, [90, 78, 79, 50, 76]), (40, [86, 50, 6, 55, 17]), (40, [63, 46, 11, 40, 29]),
      (40, [0, 4, 12, 79, 96]), (40, [0, 7, 14, 33, 84]), (40, [0, 18, 56, 77, 88]),
      (40, [0, 9, 25, 34, 86]), (40, [0, 22, 53, 65, 98]), (40, [0, 15, 37, 39, 82]),
      (40, [0, 13, 57, 61, 95]), (40, [0, 27, 35, 41, 93]), (8, [0, 16, 32, 48, 64])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{14} 28^1` on `140` points (Theorem 1.1). -/
theorem exists_5GDD_8_14_28_1 : ExistsGDD 5 (gddType [(8, 14), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(112, 14), (28, 1)])
    (C := [(112, 1), (28, 1)]) (k := 5)
    (baseBlocks := [
      (112, [127, 27, 96, 108, 35]), (112, [1, 112, 16, 26, 102]), (112, [0, 1, 94, 110, 119]),
      (112, [0, 4, 68, 75, 116]), (112, [0, 13, 45, 91, 130]), (112, [0, 9, 38, 58, 136]),
      (112, [0, 6, 30, 53, 135]), (112, [0, 5, 27, 60, 77])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{15} 4^1` on `124` points (Theorem 1.1). -/
theorem exists_5GDD_8_15_4_1 : ExistsGDD 5 (gddType [(8, 15), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 15), (4, 1)])
    (C := [(120, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (120, [101, 53, 15, 51, 9]), (120, [23, 1, 112, 2, 120]), (120, [0, 4, 43, 61, 68]),
      (120, [0, 3, 17, 29, 100]), (120, [0, 8, 41, 54, 73]), (120, [0, 5, 16, 40, 67])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{15} 16^1` on `136` points (Theorem 1.1). -/
theorem exists_5GDD_8_15_16_1 : ExistsGDD 5 (gddType [(8, 15), (16, 1)]) :=
  existsGDD_of_verifyTwoFamilyCyclicGDD (P := [(120, 15), (16, 1)])
    (C₁ := [(120, 1), (16, 2)]) (C₂ := [(120, 1), (16, 4)])
    (k := 5) (M := 120) (d := 24)
    (baseBlocks₁ := [
      (120, [0, 1, 4, 6, 110]), (120, [0, 7, 39, 47, 56]), (120, [0, 12, 62, 89, 122]),
      (120, [0, 18, 53, 86, 128]), (120, [0, 26, 55, 92, 121]), (120, [0, 13, 36, 57, 82]),
      (120, [0, 19, 78, 98, 131])
    ])
    (baseBlocks₂ := [
      (24, [0, 24, 48, 72, 96])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{15} 24^1` on `144` points (Theorem 1.1). -/
theorem exists_5GDD_8_15_24_1 : ExistsGDD 5 (gddType [(8, 15), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 15), (24, 1)])
    (C := [(120, 1), (24, 1)]) (k := 5)
    (baseBlocks := [
      (120, [136, 16, 113, 110, 36]), (120, [67, 140, 31, 99, 14]), (120, [0, 1, 6, 10, 102]),
      (120, [0, 8, 22, 70, 91]), (120, [0, 12, 59, 93, 128]), (120, [0, 16, 57, 82, 139]),
      (120, [0, 7, 40, 71, 134]), (120, [0, 2, 13, 78, 138])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{15} 36^1` on `156` points (Theorem 1.1). -/
theorem exists_5GDD_8_15_36_1 : ExistsGDD 5 (gddType [(8, 15), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 15), (36, 1)])
    (C := [(120, 1), (24, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (120, [80, 58, 155, 119, 54]), (120, [74, 24, 129, 66, 101]), (120, [0, 1, 3, 114, 154]),
      (120, [0, 14, 33, 54, 152]), (120, [0, 5, 36, 88, 125]), (120, [0, 11, 62, 82, 128]),
      (120, [0, 10, 63, 86, 136]), (120, [0, 17, 46, 64, 132]), (120, [0, 12, 25, 104, 131]),
      (24, [0, 24, 48, 72, 96])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{16} 20^1` on `148` points (Theorem 1.1). -/
theorem exists_5GDD_8_16_20_1 : ExistsGDD 5 (gddType [(8, 16), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(128, 16), (20, 1)])
    (C := [(128, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (128, [21, 31, 76, 89, 27]), (128, [21, 74, 105, 139, 54]), (128, [0, 1, 3, 110, 144]),
      (128, [0, 8, 71, 101, 131]), (128, [0, 9, 34, 90, 137]), (128, [0, 5, 17, 59, 105]),
      (128, [0, 11, 26, 50, 87]), (128, [0, 7, 92, 106, 132])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{17} 16^1` on `152` points (Theorem 1.1). -/
theorem exists_5GDD_8_17_16_1 : ExistsGDD 5 (gddType [(8, 17), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(136, 17), (16, 1)])
    (C := [(136, 1), (16, 2)]) (k := 5)
    (baseBlocks := [
      (136, [82, 29, 94, 18, 126]), (136, [60, 24, 102, 87, 40]), (136, [0, 2, 5, 24, 45]),
      (136, [0, 8, 38, 56, 69]), (136, [0, 7, 57, 66, 140]), (136, [0, 1, 26, 55, 148]),
      (136, [0, 4, 103, 126, 137]), (136, [0, 6, 52, 101, 143])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{18} 32^1` on `176` points (Theorem 1.1). -/
theorem exists_5GDD_8_18_32_1 : ExistsGDD 5 (gddType [(8, 18), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 18), (32, 1)])
    (C := [(144, 1), (32, 2)]) (k := 5)
    (baseBlocks := [
      (144, [60, 54, 100, 156, 135]), (144, [162, 11, 60, 77, 3]),
      (144, [45, 116, 139, 25, 155]), (144, [0, 1, 3, 27, 152]), (144, [0, 13, 51, 113, 160]),
      (144, [0, 10, 32, 96, 111]), (144, [0, 9, 21, 37, 76]), (144, [0, 4, 29, 88, 167]),
      (144, [0, 5, 19, 102, 155]), (144, [0, 7, 41, 52, 171])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{20} 44^1` on `204` points (Theorem 1.1). -/
theorem exists_5GDD_8_20_44_1 : ExistsGDD 5 (gddType [(8, 20), (44, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(160, 20), (44, 1)])
    (C := [(160, 1), (40, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (160, [98, 87, 68, 183, 84]), (160, [59, 81, 116, 162, 15]), (160, [22, 86, 53, 159, 77]),
      (160, [174, 126, 134, 152, 73]), (160, [43, 201, 85, 0, 154]), (160, [0, 1, 29, 113, 164]),
      (160, [0, 2, 67, 88, 180]), (160, [0, 25, 62, 133, 170]), (160, [0, 4, 50, 147, 177]),
      (160, [0, 12, 70, 104, 186]), (160, [0, 5, 41, 150, 199]), (160, [0, 7, 39, 122, 191])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{21} 20^1` on `188` points (Theorem 1.1). -/
theorem exists_5GDD_8_21_20_1 : ExistsGDD 5 (gddType [(8, 21), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 21), (20, 1)])
    (C := [(168, 1), (16, 2), (4, 1)]) (k := 5)
    (baseBlocks := [
      (168, [127, 171, 77, 36, 42]), (168, [145, 58, 180, 136, 11]), (168, [48, 0, 33, 29, 103]),
      (168, [0, 1, 3, 146, 172]), (168, [0, 5, 18, 67, 175]), (168, [0, 7, 38, 89, 184]),
      (168, [0, 11, 27, 122, 142]), (168, [0, 12, 64, 92, 109]), (168, [0, 10, 40, 54, 112]),
      (168, [0, 8, 32, 68, 107])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{21} 40^1` on `208` points (Theorem 1.1). -/
theorem exists_5GDD_8_21_40_1 : ExistsGDD 5 (gddType [(8, 21), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 21), (40, 1)])
    (C := [(168, 1), (36, 3), (4, 1)]) (k := 5)
    (baseBlocks := [
      (168, [178, 42, 76, 70, 122]), (168, [116, 191, 138, 85, 21]),
      (168, [88, 174, 58, 47, 45]), (168, [142, 189, 125, 109, 55]),
      (168, [0, 1, 103, 165, 192]), (168, [0, 7, 57, 86, 204]), (168, [0, 12, 48, 72, 109]),
      (168, [0, 8, 27, 47, 85]), (168, [0, 10, 25, 100, 181]), (168, [0, 18, 67, 112, 175]),
      (168, [0, 23, 92, 136, 194]), (168, [0, 5, 14, 40, 191])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{22} 16^1` on `192` points (Theorem 1.1). -/
theorem exists_5GDD_8_22_16_1 : ExistsGDD 5 (gddType [(8, 22), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(176, 22), (16, 1)])
    (C := [(176, 1), (16, 1)]) (k := 5)
    (baseBlocks := [
      (176, [191, 130, 134, 128, 107]), (176, [62, 112, 77, 15, 44]),
      (176, [152, 57, 89, 37, 106]), (176, [0, 1, 8, 11, 104]), (176, [0, 5, 36, 75, 123]),
      (176, [0, 16, 57, 76, 121]), (176, [0, 14, 42, 98, 136]), (176, [0, 13, 37, 146, 179]),
      (176, [0, 25, 59, 150, 176]), (176, [0, 9, 99, 111, 187])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{22} 36^1` on `212` points (Theorem 1.1). -/
theorem exists_5GDD_8_22_36_1 : ExistsGDD 5 (gddType [(8, 22), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(176, 22), (36, 1)])
    (C := [(176, 1), (32, 2), (4, 1)]) (k := 5)
    (baseBlocks := [
      (176, [40, 88, 91, 38, 130]), (176, [114, 49, 105, 31, 205]),
      (176, [101, 198, 162, 127, 115]), (176, [58, 13, 205, 68, 30]), (176, [0, 1, 6, 31, 208]),
      (176, [0, 4, 15, 122, 181]), (176, [0, 29, 75, 127, 189]), (176, [0, 8, 32, 99, 112]),
      (176, [0, 23, 105, 139, 204]), (176, [0, 16, 36, 57, 133]), (176, [0, 7, 40, 113, 180]),
      (176, [0, 19, 81, 108, 176])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{23} 32^1` on `216` points (Theorem 1.1). -/
theorem exists_5GDD_8_23_32_1 : ExistsGDD 5 (gddType [(8, 23), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(184, 23), (32, 1)])
    (C := [(184, 1), (32, 4)]) (k := 5)
    (baseBlocks := [
      (184, [120, 119, 172, 2, 29]), (184, [186, 180, 73, 182, 101]),
      (184, [24, 20, 209, 54, 98]), (184, [205, 142, 18, 152, 116]), (184, [0, 3, 20, 25, 190]),
      (184, [0, 7, 15, 39, 102]), (184, [0, 13, 29, 112, 149]), (184, [0, 9, 49, 80, 137]),
      (184, [0, 21, 76, 146, 204]), (184, [0, 6, 139, 172, 192]), (184, [0, 19, 61, 119, 187]),
      (184, [0, 11, 73, 141, 215])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{24} 28^1` on `220` points (Theorem 1.1). -/
theorem exists_5GDD_8_24_28_1 : ExistsGDD 5 (gddType [(8, 24), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 24), (28, 1)])
    (C := [(192, 1), (24, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (192, [187, 133, 147, 68, 180]), (192, [56, 62, 106, 44, 87]),
      (192, [119, 111, 25, 91, 182]), (192, [186, 3, 118, 134, 206]),
      (192, [71, 75, 174, 92, 175]), (192, [0, 2, 15, 57, 216]), (192, [0, 29, 74, 143, 198]),
      (192, [0, 5, 107, 158, 200]), (192, [0, 32, 70, 116, 205]), (192, [0, 3, 26, 56, 67]),
      (192, [0, 22, 58, 133, 204]), (192, [0, 10, 105, 165, 211])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{25} 4^1` on `204` points (Theorem 1.1). -/
theorem exists_5GDD_8_25_4_1 : ExistsGDD 5 (gddType [(8, 25), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 25), (4, 1)])
    (C := [(200, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (200, [61, 123, 191, 58, 177]), (200, [126, 154, 132, 152, 9]),
      (200, [127, 42, 131, 95, 173]), (200, [0, 1, 30, 35, 200]), (200, [0, 9, 27, 91, 107]),
      (200, [0, 13, 58, 79, 153]), (200, [0, 8, 19, 52, 160]), (200, [0, 15, 38, 101, 144]),
      (200, [0, 7, 17, 104, 176]), (200, [0, 12, 49, 88, 139])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{25} 24^1` on `224` points (Theorem 1.1). -/
theorem exists_5GDD_8_25_24_1 : ExistsGDD 5 (gddType [(8, 25), (24, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 25), (24, 1)])
    (C := [(200, 1), (20, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (200, [67, 86, 68, 183, 121]), (200, [178, 59, 217, 68, 12]),
      (200, [168, 154, 37, 26, 63]), (200, [77, 163, 14, 183, 50]),
      (200, [159, 205, 181, 24, 183]), (200, [0, 3, 10, 161, 220]), (200, [0, 5, 21, 129, 141]),
      (200, [0, 6, 46, 79, 107]), (200, [0, 8, 23, 52, 112]), (200, [0, 4, 74, 122, 217]),
      (200, [0, 13, 30, 68, 200]), (200, [0, 32, 77, 134, 208])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{26} 20^1` on `228` points (Theorem 1.1). -/
theorem exists_5GDD_8_26_20_1 : ExistsGDD 5 (gddType [(8, 26), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(208, 26), (20, 1)])
    (C := [(208, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (208, [216, 58, 130, 112, 1]), (208, [222, 17, 139, 34, 5]), (208, [164, 68, 27, 115, 70]),
      (208, [201, 173, 31, 176, 195]), (208, [55, 203, 199, 78, 71]),
      (208, [0, 9, 30, 115, 224]), (208, [0, 5, 51, 82, 152]), (208, [0, 1, 40, 195, 210]),
      (208, [0, 10, 65, 181, 213]), (208, [0, 8, 67, 99, 135]), (208, [0, 11, 35, 69, 119]),
      (208, [0, 15, 48, 90, 110])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{27} 16^1` on `232` points (Theorem 1.1). -/
theorem exists_5GDD_8_27_16_1 : ExistsGDD 5 (gddType [(8, 27), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(216, 27), (16, 1)])
    (C := [(216, 1), (12, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (216, [133, 29, 73, 120, 195]), (216, [49, 198, 23, 126, 6]),
      (216, [127, 75, 109, 38, 43]), (216, [206, 212, 198, 177, 70]),
      (216, [136, 26, 187, 111, 220]), (216, [0, 1, 39, 138, 228]), (216, [0, 2, 48, 59, 63]),
      (216, [0, 16, 36, 118, 183]), (216, [0, 12, 40, 70, 123]), (216, [0, 3, 119, 209, 226]),
      (216, [0, 19, 42, 87, 143]), (216, [0, 9, 31, 95, 219])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `8^{28} 12^1` on `236` points (Theorem 1.1). -/
theorem exists_5GDD_8_28_12_1 : ExistsGDD 5 (gddType [(8, 28), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(224, 28), (12, 1)])
    (C := [(224, 1), (8, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (224, [136, 105, 86, 206, 54]), (224, [235, 68, 221, 2, 115]),
      (224, [228, 146, 220, 144, 143]), (224, [48, 75, 36, 207, 153]),
      (224, [200, 86, 222, 11, 5]), (224, [0, 4, 126, 137, 231]), (224, [0, 10, 48, 103, 144]),
      (224, [0, 18, 42, 86, 181]), (224, [0, 8, 33, 67, 97]), (224, [0, 15, 52, 73, 109]),
      (224, [0, 16, 79, 124, 141]), (224, [0, 9, 23, 49, 69])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `23` `5`-GDD type specifications verified in this module. -/
def typeEightSpecs : List (List (ℕ × ℕ)) := [
  [(8, 8), (12, 1)], [(8, 10), (16, 1)], [(8, 10), (20, 1)], [(8, 14), (28, 1)],
  [(8, 15), (4, 1)], [(8, 15), (16, 1)], [(8, 15), (24, 1)], [(8, 15), (36, 1)],
  [(8, 16), (20, 1)], [(8, 17), (16, 1)], [(8, 18), (32, 1)], [(8, 20), (44, 1)],
  [(8, 21), (20, 1)], [(8, 21), (40, 1)], [(8, 22), (16, 1)], [(8, 22), (36, 1)],
  [(8, 23), (32, 1)], [(8, 24), (28, 1)], [(8, 25), (4, 1)], [(8, 25), (24, 1)],
  [(8, 26), (20, 1)], [(8, 27), (16, 1)], [(8, 28), (12, 1)]
]

end

public section

/-- Every type specification in `typeEightSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeEightSpecs :
    ∀ spec ∈ typeEightSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeEightSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_8_8_12_1
  · exact exists_5GDD_8_10_16_1
  · exact exists_5GDD_8_10_20_1
  · exact exists_5GDD_8_14_28_1
  · exact exists_5GDD_8_15_4_1
  · exact exists_5GDD_8_15_16_1
  · exact exists_5GDD_8_15_24_1
  · exact exists_5GDD_8_15_36_1
  · exact exists_5GDD_8_16_20_1
  · exact exists_5GDD_8_17_16_1
  · exact exists_5GDD_8_18_32_1
  · exact exists_5GDD_8_20_44_1
  · exact exists_5GDD_8_21_20_1
  · exact exists_5GDD_8_21_40_1
  · exact exists_5GDD_8_22_16_1
  · exact exists_5GDD_8_22_36_1
  · exact exists_5GDD_8_23_32_1
  · exact exists_5GDD_8_24_28_1
  · exact exists_5GDD_8_25_4_1
  · exact exists_5GDD_8_25_24_1
  · exact exists_5GDD_8_26_20_1
  · exact exists_5GDD_8_27_16_1
  · exact exists_5GDD_8_28_12_1

end

end Papers.arxiv_2211_14124
