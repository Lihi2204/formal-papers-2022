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
# Direct `5`-GDD Constructions of Types `g^u m^1` (`g ∈ {2, 3, 5, 6}`)

Direct component-wise cyclic-shift constructions for designs 49–67 of Theorem 1.1 in Anthony D.
Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `2^{32} 14^1` on `78` points (Theorem 1.1). -/
theorem exists_5GDD_2_32_14_1 : ExistsGDD 5 (gddType [(2, 32), (14, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(64, 32), (14, 1)])
    (C := [(64, 2), (8, 1), (4, 1), (2, 1)]) (k := 5)
    (baseBlocks := [
      (32, [0, 11, 20, 53, 65]), (32, [0, 1, 7, 62, 76]), (32, [0, 4, 30, 43, 69]),
      (32, [0, 23, 59, 63, 64]), (32, [0, 12, 49, 57, 66]), (32, [0, 6, 16, 24, 41]),
      (32, [0, 5, 21, 31, 51]), (32, [0, 14, 42, 61, 73]), (32, [0, 15, 27, 29, 75])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `2^{40} 6^1` on `86` points (Theorem 1.1). -/
theorem exists_5GDD_2_40_6_1 : ExistsGDD 5 (gddType [(2, 40), (6, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 40), (6, 1)])
    (C := [(80, 2), (6, 3)]) (k := 5)
    (baseBlocks := [
      (40, [51, 31, 63, 50, 27]), (40, [4, 7, 69, 34, 71]), (40, [0, 2, 7, 73, 80]),
      (40, [0, 6, 49, 75, 82]), (40, [0, 20, 41, 51, 79]), (40, [0, 11, 45, 62, 81]),
      (40, [0, 8, 17, 23, 64]), (40, [0, 19, 27, 52, 77]), (40, [0, 4, 14, 46, 58])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `2^{48} 18^1` on `114` points (Theorem 1.1). -/
theorem exists_5GDD_2_48_18_1 : ExistsGDD 5 (gddType [(2, 48), (18, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(96, 48), (18, 1)])
    (C := [(96, 2), (12, 1), (6, 1)]) (k := 5)
    (baseBlocks := [
      (48, [111, 83, 60, 53, 38]), (48, [15, 79, 50, 48, 84]), (48, [80, 3, 98, 19, 57]),
      (48, [0, 5, 32, 58, 79]), (48, [0, 1, 3, 9, 108]), (48, [0, 6, 39, 82, 112]),
      (48, [0, 8, 65, 80, 93]), (48, [0, 41, 51, 75, 87]), (48, [0, 7, 66, 83, 101]),
      (48, [1, 5, 57, 83, 107]), (48, [0, 11, 12, 52, 97]), (48, [0, 10, 59, 78, 105]),
      (48, [0, 4, 46, 71, 98])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `2^{52} 14^1` on `118` points (Theorem 1.1). -/
theorem exists_5GDD_2_52_14_1 : ExistsGDD 5 (gddType [(2, 52), (14, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(104, 52), (14, 1)])
    (C := [(104, 2), (14, 7)]) (k := 5)
    (baseBlocks := [
      (52, [55, 54, 97, 0, 15]), (52, [26, 87, 56, 109, 29]), (52, [112, 30, 83, 65, 20]),
      (52, [16, 83, 11, 27, 95]), (52, [0, 2, 9, 103, 108]), (52, [0, 5, 39, 86, 104]),
      (52, [0, 13, 17, 46, 93]), (52, [0, 25, 51, 70, 106]), (52, [0, 21, 81, 87, 95]),
      (52, [0, 27, 29, 42, 107]), (52, [0, 14, 33, 83, 110]), (52, [0, 4, 41, 72, 96]),
      (52, [0, 6, 26, 66, 82])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `2^{56} 10^1` on `122` points (Theorem 1.1). -/
theorem exists_5GDD_2_56_10_1 : ExistsGDD 5 (gddType [(2, 56), (10, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(112, 56), (10, 1)])
    (C := [(112, 2), (8, 1), (2, 1)]) (k := 5)
    (baseBlocks := [
      (56, [120, 105, 88, 79, 102]), (56, [20, 107, 10, 52, 16]), (56, [20, 78, 116, 105, 45]),
      (56, [67, 72, 116, 26, 31]), (56, [0, 1, 2, 92, 116]), (56, [0, 15, 37, 49, 113]),
      (56, [0, 8, 26, 61, 77]), (56, [0, 9, 29, 48, 82]), (56, [0, 7, 44, 72, 96]),
      (56, [0, 12, 43, 45, 74]), (56, [0, 13, 19, 63, 101]), (56, [0, 11, 57, 65, 105]),
      (56, [0, 67, 95, 99, 109])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `2^{60} 6^1` on `126` points (Theorem 1.1). -/
theorem exists_5GDD_2_60_6_1 : ExistsGDD 5 (gddType [(2, 60), (6, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 60), (6, 1)])
    (C := [(120, 2), (6, 1)]) (k := 5)
    (baseBlocks := [
      (60, [15, 81, 4, 83, 10]), (60, [39, 123, 56, 22, 109]), (60, [80, 73, 102, 77, 8]),
      (60, [20, 102, 124, 98, 105]), (60, [62, 54, 52, 34, 43]), (60, [0, 15, 55, 93, 122]),
      (60, [0, 12, 36, 63, 68]), (60, [0, 14, 30, 59, 80]), (60, [0, 1, 21, 37, 74]),
      (60, [0, 25, 33, 39, 57]), (60, [0, 23, 49, 62, 97]), (60, [0, 19, 31, 41, 75]),
      (60, [0, 13, 43, 44, 105])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `3^{20} 11^1` on `71` points (Theorem 1.1). -/
theorem exists_5GDD_3_20_11_1 : ExistsGDD 5 (gddType [(3, 20), (11, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(60, 20), (11, 1)])
    (C := [(60, 2), (10, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (30, [0, 3, 11, 38, 61]), (30, [0, 1, 5, 7, 44]), (30, [0, 13, 29, 55, 69]),
      (30, [0, 2, 10, 37, 51]), (30, [0, 9, 31, 59, 63]), (30, [0, 4, 43, 46, 68]),
      (30, [0, 6, 34, 53, 67]), (15, [0, 15, 30, 45, 70]), (6, [0, 12, 24, 36, 48]),
      (6, [1, 13, 25, 37, 49])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `3^{28} 7^1` on `91` points (Theorem 1.1). -/
theorem exists_5GDD_3_28_7_1 : ExistsGDD 5 (gddType [(3, 28), (7, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(84, 28), (7, 1)])
    (C := [(84, 2), (7, 1)]) (k := 5)
    (baseBlocks := [
      (42, [0, 60, 9, 82, 50]), (42, [9, 15, 19, 49, 58]), (42, [0, 1, 8, 59, 78]),
      (42, [0, 19, 57, 71, 79]), (42, [0, 16, 53, 55, 90]), (42, [0, 3, 38, 64, 69]),
      (42, [0, 12, 27, 30, 86]), (42, [0, 47, 67, 83, 88]), (42, [0, 4, 17, 29, 40]),
      (21, [0, 21, 42, 63, 84])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `3^{32} 11^1` on `107` points (Theorem 1.1). -/
theorem exists_5GDD_3_32_11_1 : ExistsGDD 5 (gddType [(3, 32), (11, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(96, 32), (11, 1)])
    (C := [(96, 2), (10, 5), (1, 1)]) (k := 5)
    (baseBlocks := [
      (48, [99, 75, 72, 57, 14]), (48, [8, 101, 2, 55, 21]), (48, [23, 86, 91, 0, 35]),
      (48, [0, 1, 2, 27, 98]), (48, [0, 14, 31, 77, 97]), (48, [0, 18, 87, 89, 100]),
      (48, [0, 37, 41, 57, 79]), (48, [0, 7, 59, 67, 73]), (48, [0, 4, 15, 26, 60]),
      (48, [0, 8, 20, 29, 50]), (48, [0, 16, 55, 65, 68]), (12, [0, 24, 48, 72, 106]),
      (12, [1, 25, 49, 73, 106])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `3^{36} 15^1` on `123` points (Theorem 1.1). -/
theorem exists_5GDD_3_36_15_1 : ExistsGDD 5 (gddType [(3, 36), (15, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(108, 36), (15, 1)])
    (C := [(108, 2), (12, 2), (2, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (54, [104, 7, 20, 0, 75]), (54, [13, 24, 37, 14, 7]), (54, [100, 78, 116, 32, 81]),
      (54, [54, 42, 70, 107, 85]), (54, [0, 1, 6, 39, 120]), (54, [0, 8, 38, 56, 85]),
      (54, [0, 14, 59, 87, 111]), (54, [0, 2, 63, 66, 119]), (54, [0, 5, 21, 25, 115]),
      (54, [0, 9, 57, 71, 83]), (54, [0, 26, 67, 76, 118]), (54, [0, 17, 35, 74, 93]),
      (54, [1, 3, 11, 67, 116]), (27, [0, 27, 54, 81, 122])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{24} 25^1` on `145` points (Theorem 1.1). -/
theorem exists_5GDD_5_24_25_1 : ExistsGDD 5 (gddType [(5, 24), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(120, 24), (25, 1)])
    (C := [(120, 1), (24, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (120, [2, 54, 94, 116, 13]), (120, [78, 105, 69, 112, 134]), (120, [109, 31, 121, 5, 96]),
      (120, [0, 8, 61, 71, 123]), (120, [0, 2, 21, 85, 97]), (120, [0, 5, 20, 38, 131]),
      (120, [0, 1, 32, 46, 120]), (120, [0, 3, 69, 73, 130]), (30, [0, 30, 60, 90, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{28} 25^1` on `165` points (Theorem 1.1). -/
theorem exists_5GDD_5_28_25_1 : ExistsGDD 5 (gddType [(5, 28), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(140, 28), (25, 1)])
    (C := [(140, 1), (20, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (140, [41, 28, 158, 75, 14]), (140, [107, 154, 33, 108, 65]), (140, [50, 0, 145, 137, 46]),
      (140, [0, 2, 17, 39, 160]), (140, [0, 12, 38, 83, 154]), (140, [0, 6, 25, 58, 158]),
      (140, [0, 5, 16, 36, 116]), (140, [0, 7, 30, 51, 92]), (140, [0, 8, 18, 72, 81]),
      (35, [0, 35, 70, 105, 164])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{32} 25^1` on `185` points (Theorem 1.1). -/
theorem exists_5GDD_5_32_25_1 : ExistsGDD 5 (gddType [(5, 32), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(160, 32), (25, 1)])
    (C := [(160, 1), (20, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (160, [35, 27, 136, 171, 2]), (160, [75, 90, 104, 22, 176]),
      (160, [69, 129, 50, 123, 107]), (160, [0, 1, 3, 10, 180]), (160, [0, 11, 31, 86, 130]),
      (160, [0, 12, 36, 83, 133]), (160, [0, 21, 58, 93, 171]), (160, [0, 28, 70, 104, 167]),
      (160, [0, 5, 23, 117, 165]), (160, [0, 4, 17, 69, 115]), (40, [0, 40, 80, 120, 184])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{32} 45^1` on `205` points (Theorem 1.1). -/
theorem exists_5GDD_5_32_45_1 : ExistsGDD 5 (gddType [(5, 32), (45, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(160, 32), (45, 1)])
    (C := [(160, 1), (40, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (160, [169, 28, 2, 16, 88]), (160, [186, 137, 94, 89, 124]), (160, [139, 173, 28, 56, 80]),
      (160, [95, 170, 32, 26, 116]), (160, [0, 1, 3, 10, 200]), (160, [0, 4, 15, 109, 180]),
      (160, [0, 8, 46, 62, 93]), (160, [0, 18, 41, 133, 188]), (160, [0, 19, 53, 135, 171]),
      (160, [0, 17, 56, 127, 166]), (160, [0, 20, 81, 123, 163]), (160, [0, 22, 58, 87, 186]),
      (40, [0, 40, 80, 120, 204])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{36} 45^1` on `225` points (Theorem 1.1). -/
theorem exists_5GDD_5_36_45_1 : ExistsGDD 5 (gddType [(5, 36), (45, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(180, 36), (45, 1)])
    (C := [(180, 1), (45, 1)]) (k := 5)
    (baseBlocks := [
      (180, [99, 71, 104, 57, 34]), (180, [9, 73, 88, 219, 164]), (180, [99, 130, 190, 16, 67]),
      (180, [75, 86, 214, 8, 92]), (180, [96, 109, 2, 28, 185]), (180, [0, 1, 4, 160, 162]),
      (180, [0, 35, 93, 141, 223]), (180, [0, 10, 59, 134, 203]), (180, [0, 8, 60, 100, 207]),
      (180, [0, 30, 71, 125, 186]), (180, [0, 9, 38, 136, 209]), (180, [0, 16, 43, 77, 185]),
      (180, [0, 7, 118, 130, 222]), (45, [0, 45, 90, 135, 180])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{40} 45^1` on `245` points (Theorem 1.1). -/
theorem exists_5GDD_5_40_45_1 : ExistsGDD 5 (gddType [(5, 40), (45, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(200, 40), (45, 1)])
    (C := [(200, 1), (40, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (200, [100, 67, 95, 19, 199]), (200, [230, 112, 88, 70, 186]),
      (200, [98, 88, 61, 104, 210]), (200, [243, 153, 6, 75, 36]), (200, [75, 0, 94, 12, 23]),
      (200, [213, 125, 34, 36, 94]), (200, [0, 4, 17, 107, 205]), (200, [0, 1, 46, 55, 231]),
      (200, [0, 15, 47, 88, 221]), (200, [0, 8, 34, 70, 95]), (200, [0, 3, 38, 67, 210]),
      (200, [0, 7, 92, 151, 227]), (200, [0, 14, 65, 86, 209]), (200, [0, 22, 79, 156, 233]),
      (50, [0, 50, 100, 150, 244])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{44} 25^1` on `245` points (Theorem 1.1). -/
theorem exists_5GDD_5_44_25_1 : ExistsGDD 5 (gddType [(5, 44), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(220, 44), (25, 1)])
    (C := [(220, 1), (20, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (220, [48, 152, 234, 101, 49]), (220, [20, 181, 213, 144, 38]),
      (220, [216, 27, 93, 118, 135]), (220, [14, 148, 158, 184, 156]),
      (220, [142, 119, 231, 176, 17]), (220, [0, 3, 9, 14, 240]), (220, [0, 22, 62, 127, 162]),
      (220, [0, 13, 33, 54, 146]), (220, [0, 4, 16, 64, 153]), (220, [0, 15, 99, 145, 223]),
      (220, [0, 7, 63, 101, 148]), (220, [0, 29, 68, 138, 239]), (220, [0, 19, 49, 196, 236]),
      (55, [0, 55, 110, 165, 244])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `5^{44} 45^1` on `265` points (Theorem 1.1). -/
theorem exists_5GDD_5_44_45_1 : ExistsGDD 5 (gddType [(5, 44), (45, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(220, 44), (45, 1)])
    (C := [(220, 1), (44, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (220, [238, 107, 38, 100, 124]), (220, [144, 135, 226, 109, 104]),
      (220, [54, 151, 223, 214, 102]), (220, [4, 72, 260, 33, 1]),
      (220, [64, 164, 250, 202, 148]), (220, [258, 218, 11, 21, 135]),
      (220, [230, 134, 123, 53, 33]), (220, [0, 12, 65, 117, 145]), (220, [0, 8, 164, 178, 233]),
      (220, [0, 30, 89, 146, 252]), (220, [0, 15, 37, 73, 235]), (220, [0, 4, 111, 129, 240]),
      (220, [0, 33, 67, 118, 159]), (220, [0, 1, 77, 79, 122]), (220, [0, 6, 25, 72, 199]),
      (55, [0, 55, 110, 165, 264])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `6^{16} 10^1` on `106` points (Theorem 1.1). -/
theorem exists_5GDD_6_16_10_1 : ExistsGDD 5 (gddType [(6, 16), (10, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(96, 16), (10, 1)])
    (C := [(96, 2), (8, 1), (2, 1)]) (k := 5)
    (baseBlocks := [
      (48, [105, 17, 83, 38, 28]), (48, [20, 99, 63, 48, 94]), (48, [95, 58, 60, 11, 84]),
      (48, [0, 1, 4, 7, 40]), (48, [0, 9, 18, 52, 103]), (48, [0, 29, 31, 51, 58]),
      (48, [0, 12, 66, 83, 91]), (48, [0, 5, 6, 33, 88]), (48, [0, 19, 61, 76, 96]),
      (48, [1, 11, 35, 61, 102]), (48, [0, 21, 59, 73, 77])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `19` `5`-GDD type specifications verified in this module. -/
def typeTwoToSixSpecs : List (List (ℕ × ℕ)) := [
  [(2, 32), (14, 1)], [(2, 40), (6, 1)], [(2, 48), (18, 1)], [(2, 52), (14, 1)],
  [(2, 56), (10, 1)], [(2, 60), (6, 1)], [(3, 20), (11, 1)], [(3, 28), (7, 1)],
  [(3, 32), (11, 1)], [(3, 36), (15, 1)], [(5, 24), (25, 1)], [(5, 28), (25, 1)],
  [(5, 32), (25, 1)], [(5, 32), (45, 1)], [(5, 36), (45, 1)], [(5, 40), (45, 1)],
  [(5, 44), (25, 1)], [(5, 44), (45, 1)], [(6, 16), (10, 1)]
]

end

public section

/-- Every type specification in `typeTwoToSixSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeTwoToSixSpecs :
    ∀ spec ∈ typeTwoToSixSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeTwoToSixSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_2_32_14_1
  · exact exists_5GDD_2_40_6_1
  · exact exists_5GDD_2_48_18_1
  · exact exists_5GDD_2_52_14_1
  · exact exists_5GDD_2_56_10_1
  · exact exists_5GDD_2_60_6_1
  · exact exists_5GDD_3_20_11_1
  · exact exists_5GDD_3_28_7_1
  · exact exists_5GDD_3_32_11_1
  · exact exists_5GDD_3_36_15_1
  · exact exists_5GDD_5_24_25_1
  · exact exists_5GDD_5_28_25_1
  · exact exists_5GDD_5_32_25_1
  · exact exists_5GDD_5_32_45_1
  · exact exists_5GDD_5_36_45_1
  · exact exists_5GDD_5_40_45_1
  · exact exists_5GDD_5_44_25_1
  · exact exists_5GDD_5_44_45_1
  · exact exists_5GDD_6_16_10_1

end

end Papers.arxiv_2211_14124
