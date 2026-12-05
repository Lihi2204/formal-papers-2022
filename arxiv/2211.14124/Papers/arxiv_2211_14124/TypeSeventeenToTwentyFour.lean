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
# Direct `5`-GDD Constructions of Types `g^u m^1` (`g ∈ {17, 20, 21, 23, 24}`)

Direct component-wise cyclic-shift constructions for designs 172–197 of Theorem 1.1 in Anthony
D. Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `17^8 13^1` on `149` points (Theorem 1.1). -/
theorem exists_5GDD_17_8_13_1 : ExistsGDD 5 (gddType [(17, 8), (13, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(136, 8), (13, 1)])
    (C := [(136, 1), (8, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (136, [16, 60, 71, 83, 34]), (136, [29, 36, 94, 136, 122]), (136, [0, 1, 84, 98, 137]),
      (136, [0, 2, 31, 35, 77]), (136, [0, 5, 20, 41, 111]), (136, [0, 10, 27, 89, 144]),
      (136, [0, 3, 9, 22, 85]), (34, [0, 34, 68, 102, 148])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `17^8 33^1` on `169` points (Theorem 1.1). -/
theorem exists_5GDD_17_8_33_1 : ExistsGDD 5 (gddType [(17, 8), (33, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(136, 8), (33, 1)])
    (C := [(136, 1), (32, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (136, [160, 126, 98, 97, 123]), (136, [80, 75, 58, 45, 151]),
      (136, [93, 27, 132, 111, 141]), (136, [0, 2, 51, 61, 167]), (136, [0, 12, 45, 95, 160]),
      (136, [0, 4, 11, 82, 149]), (136, [0, 15, 89, 109, 142]), (136, [0, 6, 43, 79, 98]),
      (136, [0, 9, 76, 122, 166]), (34, [0, 34, 68, 102, 168])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `17^{12} 9^1` on `213` points (Theorem 1.1). -/
theorem exists_5GDD_17_12_9_1 : ExistsGDD 5 (gddType [(17, 12), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 12), (9, 1)])
    (C := [(204, 1), (8, 2), (1, 1)]) (k := 5)
    (baseBlocks := [
      (204, [1, 60, 100, 21, 56]), (204, [135, 193, 4, 58, 198]), (204, [27, 28, 164, 25, 139]),
      (204, [0, 6, 13, 187, 204]), (204, [0, 21, 47, 154, 205]), (204, [0, 14, 45, 130, 148]),
      (204, [0, 16, 38, 138, 167]), (204, [0, 9, 41, 87, 98]), (204, [0, 19, 52, 80, 161]),
      (204, [0, 8, 42, 91, 118]), (51, [0, 51, 102, 153, 212])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `17^{12} 29^1` on `233` points (Theorem 1.1). -/
theorem exists_5GDD_17_12_29_1 : ExistsGDD 5 (gddType [(17, 12), (29, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 12), (29, 1)])
    (C := [(204, 1), (24, 2), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (204, [42, 170, 151, 184, 222]), (204, [110, 120, 30, 148, 33]),
      (204, [205, 105, 187, 40, 128]), (204, [66, 159, 132, 19, 58]),
      (204, [230, 193, 20, 83, 118]), (204, [0, 1, 6, 79, 164]), (204, [0, 15, 49, 107, 149]),
      (204, [0, 7, 44, 61, 219]), (204, [0, 13, 56, 81, 225]), (204, [0, 4, 26, 71, 224]),
      (204, [0, 2, 11, 32, 186]), (204, [0, 16, 69, 121, 206]), (51, [0, 51, 102, 153, 232])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `17^{12} 49^1` on `253` points (Theorem 1.1). -/
theorem exists_5GDD_17_12_49_1 : ExistsGDD 5 (gddType [(17, 12), (49, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(204, 12), (49, 1)])
    (C := [(204, 1), (48, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (204, [217, 113, 190, 93, 162]), (204, [114, 152, 243, 178, 147]),
      (204, [195, 95, 168, 89, 216]), (204, [92, 180, 237, 79, 18]),
      (204, [223, 122, 35, 192, 32]), (204, [36, 1, 164, 18, 40]), (204, [0, 7, 37, 119, 230]),
      (204, [0, 1, 53, 189, 221]), (204, [0, 9, 19, 142, 235]), (204, [0, 25, 75, 164, 222]),
      (204, [0, 14, 113, 172, 214]), (204, [0, 8, 29, 63, 86]), (204, [0, 2, 45, 111, 248]),
      (204, [0, 11, 94, 148, 224]), (51, [0, 51, 102, 153, 252])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `17^{16} 5^1` on `277` points (Theorem 1.1). -/
theorem exists_5GDD_17_16_5_1 : ExistsGDD 5 (gddType [(17, 16), (5, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(272, 16), (5, 1)])
    (C := [(272, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (272, [205, 145, 41, 174, 122]), (272, [242, 172, 52, 144, 6]),
      (272, [91, 167, 30, 12, 65]), (272, [74, 40, 87, 205, 117]),
      (272, [145, 160, 187, 201, 138]), (272, [0, 9, 20, 110, 181]), (272, [0, 2, 87, 145, 272]),
      (272, [0, 6, 39, 51, 105]), (272, [0, 4, 44, 113, 130]), (272, [0, 10, 65, 84, 179]),
      (272, [0, 1, 25, 150, 200]), (272, [0, 3, 8, 124, 213]), (272, [0, 21, 78, 115, 153]),
      (68, [0, 68, 136, 204, 276])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `20^8 40^1` on `200` points (Theorem 1.1). -/
theorem exists_5GDD_20_8_40_1 : ExistsGDD 5 (gddType [(20, 8), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(160, 8), (40, 1)])
    (C := [(160, 1), (40, 1)]) (k := 5)
    (baseBlocks := [
      (160, [103, 29, 18, 52, 78]), (160, [27, 46, 189, 128, 13]), (160, [109, 26, 168, 20, 11]),
      (160, [71, 147, 66, 8, 161]), (160, [0, 1, 44, 143, 196]), (160, [0, 12, 105, 125, 189]),
      (160, [0, 4, 91, 133, 198]), (160, [0, 2, 30, 52, 180]), (160, [0, 7, 36, 46, 167]),
      (160, [0, 3, 41, 95, 166]), (160, [0, 13, 70, 107, 199])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `20^9 40^1` on `220` points (Theorem 1.1). -/
theorem exists_5GDD_20_9_40_1 : ExistsGDD 5 (gddType [(20, 9), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 9), (40, 1)])
    (C := [(180, 1), (40, 2)]) (k := 5)
    (baseBlocks := [
      (180, [208, 7, 2, 168, 111]), (180, [64, 16, 207, 114, 107]),
      (180, [191, 57, 140, 115, 91]), (180, [74, 209, 82, 7, 76]),
      (180, [157, 170, 105, 183, 128]), (180, [0, 22, 68, 141, 187]),
      (180, [0, 20, 53, 84, 140]), (180, [0, 15, 70, 100, 121]), (180, [0, 10, 26, 88, 200]),
      (180, [0, 1, 4, 143, 218]), (180, [0, 11, 77, 163, 196]), (180, [0, 12, 47, 148, 182])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `20^{10} 36^1` on `236` points (Theorem 1.1). -/
theorem exists_5GDD_20_10_36_1 : ExistsGDD 5 (gddType [(20, 10), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(180, 9), (20, 1), (36, 1)])
    (C := [(180, 1), (20, 1), (36, 1)]) (k := 5)
    (baseBlocks := [
      (180, [30, 181, 74, 177, 99]), (180, [85, 54, 70, 158, 119]),
      (180, [135, 134, 235, 40, 64]), (180, [197, 34, 32, 233, 87]),
      (180, [199, 70, 225, 59, 13]), (180, [0, 3, 7, 13, 181]), (180, [0, 5, 22, 197, 220]),
      (180, [0, 23, 137, 196, 233]), (180, [0, 14, 35, 93, 119]), (180, [0, 19, 60, 116, 213]),
      (180, [0, 8, 121, 151, 229]), (180, [0, 40, 91, 138, 200]), (180, [0, 20, 48, 148, 223]),
      (180, [0, 12, 74, 142, 226])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero, ← add_assoc, ← Multiset.replicate_add])
    (by decide +kernel)

/-- Existence of a `5`-GDD of type `20^{10} 40^1` on `240` points (Theorem 1.1). -/
theorem exists_5GDD_20_10_40_1 : ExistsGDD 5 (gddType [(20, 10), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 10), (40, 1)])
    (C := [(200, 1), (40, 1)]) (k := 5)
    (baseBlocks := [
      (200, [156, 194, 172, 208, 11]), (200, [103, 104, 137, 168, 89]),
      (200, [186, 202, 130, 52, 89]), (200, [47, 173, 212, 122, 54]),
      (200, [175, 3, 90, 151, 102]), (200, [0, 2, 45, 108, 114]), (200, [0, 19, 42, 147, 228]),
      (200, [0, 18, 116, 141, 221]), (200, [0, 3, 47, 171, 218]), (200, [0, 11, 118, 154, 217]),
      (200, [0, 8, 62, 173, 202]), (200, [0, 5, 26, 109, 213]), (200, [0, 4, 13, 71, 235])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `20^{11} 40^1` on `260` points (Theorem 1.1). -/
theorem exists_5GDD_20_11_40_1 : ExistsGDD 5 (gddType [(20, 11), (40, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(220, 11), (40, 1)])
    (C := [(220, 1), (40, 2)]) (k := 5)
    (baseBlocks := [
      (220, [64, 183, 200, 118, 225]), (220, [138, 69, 180, 89, 76]),
      (220, [121, 242, 27, 78, 113]), (220, [166, 141, 18, 226, 48]),
      (220, [162, 91, 199, 31, 109]), (220, [136, 133, 228, 137, 105]),
      (220, [0, 2, 47, 164, 252]), (220, [0, 23, 57, 182, 226]), (220, [0, 6, 46, 70, 146]),
      (220, [0, 10, 26, 85, 243]), (220, [0, 15, 96, 137, 239]), (220, [0, 21, 128, 191, 237]),
      (220, [0, 5, 19, 152, 251]), (220, [0, 9, 36, 48, 115])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `21^8 9^1` on `177` points (Theorem 1.1). -/
theorem exists_5GDD_21_8_9_1 : ExistsGDD 5 (gddType [(21, 8), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 8), (9, 1)])
    (C := [(168, 1), (8, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (168, [51, 90, 4, 158, 141]), (168, [150, 51, 56, 171, 106]), (168, [0, 1, 3, 21, 175]),
      (168, [0, 9, 22, 37, 71]), (168, [0, 6, 29, 65, 108]), (168, [0, 7, 19, 52, 77]),
      (168, [0, 11, 38, 92, 133]), (168, [0, 4, 30, 105, 115]), (42, [0, 42, 84, 126, 176])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `21^8 29^1` on `197` points (Theorem 1.1). -/
theorem exists_5GDD_21_8_29_1 : ExistsGDD 5 (gddType [(21, 8), (29, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 8), (29, 1)])
    (C := [(168, 1), (28, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (168, [103, 33, 76, 91, 0]), (168, [94, 129, 155, 56, 77]), (168, [43, 93, 100, 56, 186]),
      (168, [0, 1, 3, 140, 149]), (168, [0, 4, 55, 66, 172]), (168, [0, 10, 46, 85, 185]),
      (168, [0, 18, 81, 115, 179]), (168, [0, 6, 47, 114, 193]), (168, [0, 14, 100, 123, 180]),
      (168, [0, 5, 30, 79, 183]), (42, [0, 42, 84, 126, 196])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `21^{12} 17^1` on `269` points (Theorem 1.1). -/
theorem exists_5GDD_21_12_17_1 : ExistsGDD 5 (gddType [(21, 12), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(252, 12), (17, 1)])
    (C := [(252, 1), (12, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (252, [263, 44, 4, 183, 189]), (252, [245, 24, 242, 85, 124]),
      (252, [219, 212, 184, 17, 31]), (252, [214, 64, 102, 189, 219]),
      (252, [35, 31, 101, 234, 205]), (252, [0, 43, 94, 141, 264]), (252, [0, 11, 26, 177, 236]),
      (252, [0, 17, 54, 190, 262]), (252, [0, 8, 88, 146, 169]), (252, [0, 1, 19, 21, 124]),
      (252, [0, 13, 45, 89, 122]), (252, [0, 9, 55, 65, 258]), (252, [0, 22, 74, 115, 184]),
      (63, [0, 63, 126, 189, 268])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `23^8 7^1` on `191` points (Theorem 1.1). -/
theorem exists_5GDD_23_8_7_1 : ExistsGDD 5 (gddType [(23, 8), (7, 1)]) :=
  existsGDD_of_verifyCyclicGDD_eq (P := [(161, 7), (23, 1), (7, 1)])
    (C := [(161, 1), (23, 1), (7, 1)]) (k := 5)
    (baseBlocks := [
      (161, [26, 114, 126, 6, 185]), (161, [185, 85, 88, 165, 10]), (161, [56, 34, 19, 73, 74]),
      (161, [0, 2, 6, 11, 115]), (161, [0, 10, 33, 69, 95]), (161, [0, 19, 44, 116, 180]),
      (161, [0, 13, 93, 123, 166]), (161, [0, 29, 96, 130, 177]), (161, [0, 16, 87, 134, 163]),
      (161, [0, 8, 32, 111, 183])
    ])
    (by simp only [resIntervalTypeSpec_cons, resIntervalTypeSpec_nil, gddType_cons,
      gddType_nil, add_zero, ← add_assoc, ← Multiset.replicate_add])
    (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^6 20^1` on `164` points (Theorem 1.1). -/
theorem exists_5GDD_24_6_20_1 : ExistsGDD 5 (gddType [(24, 6), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(144, 6), (20, 1)])
    (C := [(144, 1), (16, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (144, [26, 82, 11, 156, 78]), (144, [112, 163, 105, 7, 50]), (144, [0, 1, 3, 38, 118]),
      (144, [0, 9, 25, 112, 122]), (144, [0, 5, 13, 63, 74]), (144, [0, 21, 49, 100, 148]),
      (144, [0, 14, 33, 124, 151]), (144, [0, 17, 40, 85, 157])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^7 8^1` on `176` points (Theorem 1.1). -/
theorem exists_5GDD_24_7_8_1 : ExistsGDD 5 (gddType [(24, 7), (8, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 7), (8, 1)])
    (C := [(168, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (168, [135, 1, 159, 70, 81]), (168, [13, 63, 15, 54, 32]), (168, [159, 28, 29, 3, 114]),
      (168, [107, 162, 91, 87, 55]), (168, [127, 17, 12, 173, 104]),
      (168, [115, 161, 55, 88, 155]), (168, [90, 16, 24, 120, 133]), (168, [0, 3, 18, 47, 170])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^7 28^1` on `196` points (Theorem 1.1). -/
theorem exists_5GDD_24_7_28_1 : ExistsGDD 5 (gddType [(24, 7), (28, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(168, 7), (28, 1)])
    (C := [(168, 1), (28, 1)]) (k := 5)
    (baseBlocks := [
      (168, [25, 23, 54, 80, 140]), (168, [114, 132, 181, 136, 18]),
      (168, [48, 133, 93, 136, 127]), (168, [0, 1, 62, 67, 75]), (168, [0, 15, 39, 59, 171]),
      (168, [0, 10, 58, 131, 192]), (168, [0, 25, 90, 122, 180]), (168, [0, 12, 76, 99, 187]),
      (168, [0, 11, 38, 138, 176]), (168, [0, 16, 132, 151, 169])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^8 16^1` on `208` points (Theorem 1.1). -/
theorem exists_5GDD_24_8_16_1 : ExistsGDD 5 (gddType [(24, 8), (16, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 8), (16, 1)])
    (C := [(192, 1), (16, 1)]) (k := 5)
    (baseBlocks := [
      (192, [148, 196, 26, 35, 23]), (192, [17, 163, 10, 108, 167]),
      (192, [32, 73, 53, 54, 163]), (192, [0, 2, 60, 65, 75]), (192, [0, 13, 43, 121, 158]),
      (192, [0, 28, 85, 154, 195]), (192, [0, 23, 52, 139, 207]), (192, [0, 25, 51, 143, 197]),
      (192, [0, 6, 17, 103, 165]), (192, [0, 14, 45, 138, 156])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^8 36^1` on `228` points (Theorem 1.1). -/
theorem exists_5GDD_24_8_36_1 : ExistsGDD 5 (gddType [(24, 8), (36, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(192, 8), (36, 1)])
    (C := [(192, 1), (32, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (192, [132, 183, 69, 206, 14]), (192, [52, 205, 106, 112, 102]),
      (192, [82, 64, 131, 166, 93]), (192, [3, 169, 88, 30, 206]),
      (192, [187, 143, 37, 84, 184]), (192, [0, 5, 62, 71, 224]), (192, [0, 2, 95, 164, 222]),
      (192, [0, 1, 14, 172, 212]), (192, [0, 25, 77, 156, 206]), (192, [0, 15, 46, 83, 116]),
      (192, [0, 17, 127, 170, 204]), (192, [0, 7, 105, 180, 216])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^9 4^1` on `220` points (Theorem 1.1). -/
theorem exists_5GDD_24_9_4_1 : ExistsGDD 5 (gddType [(24, 9), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(216, 9), (4, 1)])
    (C := [(216, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (216, [216, 87, 44, 46, 61]), (216, [186, 30, 167, 179, 99]),
      (216, [96, 19, 83, 144, 138]), (216, [0, 1, 4, 146, 186]), (216, [0, 8, 86, 110, 124]),
      (216, [0, 10, 56, 115, 150]), (216, [0, 21, 50, 103, 154]), (216, [0, 11, 33, 58, 131]),
      (216, [0, 5, 28, 44, 93]), (216, [0, 20, 57, 109, 141])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^9 44^1` on `260` points (Theorem 1.1). -/
theorem exists_5GDD_24_9_44_1 : ExistsGDD 5 (gddType [(24, 9), (44, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(216, 9), (44, 1)])
    (C := [(216, 1), (24, 1), (12, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (216, [71, 158, 242, 129, 109]), (216, [171, 218, 194, 28, 62]),
      (216, [231, 54, 47, 148, 158]), (216, [18, 58, 192, 124, 136]),
      (216, [136, 33, 184, 57, 182]), (216, [91, 168, 221, 97, 152]),
      (216, [0, 3, 11, 131, 157]), (216, [0, 1, 15, 52, 253]), (216, [0, 19, 41, 188, 259]),
      (216, [0, 30, 83, 116, 218]), (216, [0, 5, 44, 119, 229]), (216, [0, 25, 60, 184, 235]),
      (216, [0, 21, 64, 95, 248]), (216, [0, 4, 80, 203, 246])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^{10} 4^1` on `244` points (Theorem 1.1). -/
theorem exists_5GDD_24_10_4_1 : ExistsGDD 5 (gddType [(24, 10), (4, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(240, 10), (4, 1)])
    (C := [(240, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (240, [147, 152, 199, 120, 58]), (240, [162, 215, 231, 143, 158]),
      (240, [94, 223, 230, 7, 81]), (240, [70, 64, 179, 241, 61]), (240, [0, 1, 42, 174, 185]),
      (240, [0, 14, 39, 117, 203]), (240, [0, 21, 59, 82, 127]), (240, [0, 8, 36, 54, 155]),
      (240, [0, 2, 31, 126, 207]), (240, [0, 26, 75, 138, 182]), (240, [0, 12, 34, 77, 169]),
      (48, [0, 48, 96, 144, 192])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^{10} 12^1` on `252` points (Theorem 1.1). -/
theorem exists_5GDD_24_10_12_1 : ExistsGDD 5 (gddType [(24, 10), (12, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(240, 10), (12, 1)])
    (C := [(240, 1), (12, 1)]) (k := 5)
    (baseBlocks := [
      (240, [200, 73, 167, 56, 141]), (240, [182, 127, 64, 145, 229]),
      (240, [216, 227, 174, 175, 129]), (240, [126, 180, 246, 55, 209]),
      (240, [233, 208, 229, 201, 210]), (240, [0, 5, 44, 108, 121]), (240, [0, 12, 43, 79, 178]),
      (240, [0, 3, 61, 95, 109]), (240, [0, 22, 91, 184, 242]), (240, [0, 27, 65, 191, 248]),
      (240, [0, 8, 24, 97, 112]), (240, [0, 6, 57, 139, 174])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^{10} 32^1` on `272` points (Theorem 1.1). -/
theorem exists_5GDD_24_10_32_1 : ExistsGDD 5 (gddType [(24, 10), (32, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(240, 10), (32, 1)])
    (C := [(240, 1), (24, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (240, [50, 26, 152, 17, 24]), (240, [249, 210, 183, 195, 161]),
      (240, [43, 252, 64, 82, 218]), (240, [252, 57, 100, 89, 223]),
      (240, [188, 106, 191, 90, 125]), (240, [26, 224, 77, 264, 238]),
      (240, [0, 6, 75, 194, 271]), (240, [0, 5, 59, 88, 146]), (240, [0, 38, 127, 183, 254]),
      (240, [0, 25, 62, 143, 252]), (240, [0, 8, 53, 84, 249]), (240, [0, 23, 64, 131, 167]),
      (240, [0, 1, 48, 92, 163]), (240, [0, 4, 17, 72, 133])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `24^{11} 20^1` on `284` points (Theorem 1.1). -/
theorem exists_5GDD_24_11_20_1 : ExistsGDD 5 (gddType [(24, 11), (20, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(264, 11), (20, 1)])
    (C := [(264, 1), (12, 1), (8, 1)]) (k := 5)
    (baseBlocks := [
      (264, [268, 176, 101, 175, 85]), (264, [158, 9, 282, 250, 167]),
      (264, [188, 121, 95, 85, 229]), (264, [13, 1, 30, 213, 263]),
      (264, [23, 189, 140, 227, 224]), (264, [5, 78, 136, 83, 262]), (264, [0, 4, 19, 221, 282]),
      (264, [0, 20, 48, 109, 160]), (264, [0, 24, 56, 96, 218]), (264, [0, 8, 105, 135, 274]),
      (264, [0, 13, 114, 182, 270]), (264, [0, 6, 27, 45, 145]), (264, [0, 34, 71, 157, 222]),
      (264, [0, 25, 79, 136, 195])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `26` `5`-GDD type specifications verified in this module. -/
def typeSeventeenToTwentyFourSpecs : List (List (ℕ × ℕ)) := [
  [(17, 8), (13, 1)], [(17, 8), (33, 1)], [(17, 12), (9, 1)], [(17, 12), (29, 1)],
  [(17, 12), (49, 1)], [(17, 16), (5, 1)], [(20, 8), (40, 1)], [(20, 9), (40, 1)],
  [(20, 10), (36, 1)], [(20, 10), (40, 1)], [(20, 11), (40, 1)], [(21, 8), (9, 1)],
  [(21, 8), (29, 1)], [(21, 12), (17, 1)], [(23, 8), (7, 1)], [(24, 6), (20, 1)],
  [(24, 7), (8, 1)], [(24, 7), (28, 1)], [(24, 8), (16, 1)], [(24, 8), (36, 1)],
  [(24, 9), (4, 1)], [(24, 9), (44, 1)], [(24, 10), (4, 1)], [(24, 10), (12, 1)],
  [(24, 10), (32, 1)], [(24, 11), (20, 1)]
]

end

public section

/-- Every type specification in `typeSeventeenToTwentyFourSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeSeventeenToTwentyFourSpecs :
    ∀ spec ∈ typeSeventeenToTwentyFourSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeSeventeenToTwentyFourSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_17_8_13_1
  · exact exists_5GDD_17_8_33_1
  · exact exists_5GDD_17_12_9_1
  · exact exists_5GDD_17_12_29_1
  · exact exists_5GDD_17_12_49_1
  · exact exists_5GDD_17_16_5_1
  · exact exists_5GDD_20_8_40_1
  · exact exists_5GDD_20_9_40_1
  · exact exists_5GDD_20_10_36_1
  · exact exists_5GDD_20_10_40_1
  · exact exists_5GDD_20_11_40_1
  · exact exists_5GDD_21_8_9_1
  · exact exists_5GDD_21_8_29_1
  · exact exists_5GDD_21_12_17_1
  · exact exists_5GDD_23_8_7_1
  · exact exists_5GDD_24_6_20_1
  · exact exists_5GDD_24_7_8_1
  · exact exists_5GDD_24_7_28_1
  · exact exists_5GDD_24_8_16_1
  · exact exists_5GDD_24_8_36_1
  · exact exists_5GDD_24_9_4_1
  · exact exists_5GDD_24_9_44_1
  · exact exists_5GDD_24_10_4_1
  · exact exists_5GDD_24_10_12_1
  · exact exists_5GDD_24_10_32_1
  · exact exists_5GDD_24_11_20_1

end

end Papers.arxiv_2211_14124
