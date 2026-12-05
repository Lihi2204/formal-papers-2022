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
# Direct `5`-GDD Constructions of Types `1^u m^1` (`48 ≤ u ≤ 132`)

Direct component-wise cyclic-shift constructions for designs 1–24 of Theorem 1.1 in Anthony D.
Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`).
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

public section

/-- Existence of a `5`-GDD of type `1^{48} 9^1` on `57` points (Theorem 1.1). -/
theorem exists_5GDD_1_48_9_1 : ExistsGDD 5 (gddType [(1, 48), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(48, 48), (9, 1)])
    (C := [(48, 1), (8, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (48, [0, 1, 3, 11, 32]), (48, [0, 4, 18, 43, 52]), (48, [0, 6, 13, 28, 51]),
      (12, [0, 12, 24, 36, 56])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{60} 9^1` on `69` points (Theorem 1.1). -/
theorem exists_5GDD_1_60_9_1 : ExistsGDD 5 (gddType [(1, 60), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(60, 60), (9, 1)])
    (C := [(60, 2), (6, 1), (2, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (30, [0, 1, 7, 58, 66]), (30, [0, 5, 39, 41, 44]), (30, [0, 8, 31, 43, 59]),
      (30, [0, 4, 17, 37, 50]), (30, [0, 11, 22, 42, 60]), (30, [0, 6, 25, 32, 62]),
      (30, [1, 5, 15, 23, 65]), (15, [0, 15, 30, 45, 68]), (6, [0, 12, 24, 36, 48])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{60} 13^1` on `73` points (Theorem 1.1). -/
theorem exists_5GDD_1_60_13_1 : ExistsGDD 5 (gddType [(1, 60), (13, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(60, 60), (13, 1)])
    (C := [(60, 2), (12, 2), (1, 1)]) (k := 5)
    (baseBlocks := [
      (30, [0, 2, 34, 59, 61]), (30, [0, 10, 21, 23, 67]), (30, [0, 1, 35, 41, 65]),
      (30, [0, 3, 12, 19, 55]), (30, [0, 5, 16, 36, 53]), (30, [0, 6, 39, 52, 66]),
      (30, [0, 4, 22, 31, 68]), (30, [1, 5, 15, 43, 60]), (15, [0, 15, 30, 45, 72])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{68} 9^1` on `77` points (Theorem 1.1). -/
theorem exists_5GDD_1_68_9_1 : ExistsGDD 5 (gddType [(1, 68), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(68, 68), (9, 1)])
    (C := [(68, 2), (8, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (34, [0, 1, 7, 66, 69]), (34, [0, 5, 15, 62, 71]), (34, [0, 10, 41, 67, 70]),
      (34, [0, 19, 33, 38, 68]), (34, [0, 4, 12, 26, 44]), (34, [0, 20, 43, 55, 59]),
      (34, [0, 25, 27, 47, 65]), (34, [0, 13, 37, 45, 52]), (17, [0, 17, 34, 51, 76])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{72} 17^1` on `89` points (Theorem 1.1). -/
theorem exists_5GDD_1_72_17_1 : ExistsGDD 5 (gddType [(1, 72), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(72, 72), (17, 1)])
    (C := [(72, 1), (12, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (72, [0, 1, 3, 66, 84]), (72, [0, 5, 17, 27, 51]), (72, [0, 8, 39, 52, 76]),
      (72, [0, 14, 30, 49, 83]), (72, [0, 4, 15, 47, 78]), (18, [0, 18, 36, 54, 88])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{80} 9^1` on `89` points (Theorem 1.1). -/
theorem exists_5GDD_1_80_9_1 : ExistsGDD 5 (gddType [(1, 80), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 80), (9, 1)])
    (C := [(80, 2), (8, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (40, [0, 47, 51, 59, 80]), (40, [0, 1, 74, 78, 82]), (40, [0, 5, 19, 70, 87]),
      (40, [0, 21, 45, 58, 86]), (40, [0, 8, 34, 65, 71]), (40, [0, 9, 35, 62, 79]),
      (40, [0, 12, 25, 36, 50]), (40, [0, 11, 33, 49, 52]), (40, [0, 23, 41, 73, 75]),
      (10, [0, 20, 40, 60, 88]), (10, [1, 21, 41, 61, 88]), (8, [0, 16, 32, 48, 64])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{80} 13^1` on `93` points (Theorem 1.1). -/
theorem exists_5GDD_1_80_13_1 : ExistsGDD 5 (gddType [(1, 80), (13, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 80), (13, 1)])
    (C := [(80, 1), (8, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (80, [0, 1, 3, 74, 88]), (80, [0, 4, 21, 47, 52]), (80, [0, 8, 22, 35, 64]),
      (80, [0, 10, 46, 65, 82]), (80, [0, 11, 23, 41, 86]), (20, [0, 20, 40, 60, 92])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{80} 25^1` on `105` points (Theorem 1.1). -/
theorem exists_5GDD_1_80_25_1 : ExistsGDD 5 (gddType [(1, 80), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(80, 80), (25, 1)])
    (C := [(80, 1), (20, 1), (5, 1)]) (k := 5)
    (baseBlocks := [
      (80, [0, 5, 38, 49, 98]), (80, [0, 1, 4, 23, 102]), (80, [0, 6, 52, 73, 96]),
      (80, [0, 9, 26, 50, 91]), (80, [0, 2, 14, 29, 88]), (80, [0, 8, 18, 43, 95]),
      (20, [0, 20, 40, 60, 100]), (16, [0, 16, 32, 48, 64])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{84} 21^1` on `105` points (Theorem 1.1). -/
theorem exists_5GDD_1_84_21_1 : ExistsGDD 5 (gddType [(1, 84), (21, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(84, 84), (21, 1)])
    (C := [(84, 1), (21, 1)]) (k := 5)
    (baseBlocks := [
      (84, [0, 1, 4, 6, 91]), (84, [0, 7, 15, 29, 96]), (84, [0, 9, 28, 40, 60]),
      (84, [0, 11, 37, 54, 94]), (84, [0, 10, 35, 48, 86]), (84, [0, 16, 39, 66, 95]),
      (21, [0, 21, 42, 63, 84])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{88} 9^1` on `97` points (Theorem 1.1). -/
theorem exists_5GDD_1_88_9_1 : ExistsGDD 5 (gddType [(1, 88), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(88, 88), (9, 1)])
    (C := [(88, 1), (8, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (88, [0, 1, 3, 11, 15]), (88, [0, 7, 23, 42, 63]), (88, [0, 9, 27, 47, 64]),
      (88, [0, 5, 31, 59, 88]), (88, [0, 6, 45, 58, 92]), (22, [0, 22, 44, 66, 96])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{92} 17^1` on `109` points (Theorem 1.1). -/
theorem exists_5GDD_1_92_17_1 : ExistsGDD 5 (gddType [(1, 92), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(92, 92), (17, 1)])
    (C := [(92, 2), (16, 8), (1, 1)]) (k := 5)
    (baseBlocks := [
      (46, [65, 107, 64, 78, 59]), (46, [102, 21, 10, 51, 48]), (46, [51, 44, 104, 53, 54]),
      (46, [71, 97, 29, 0, 86]), (46, [0, 2, 15, 49, 95]), (46, [0, 17, 34, 55, 98]),
      (46, [0, 18, 51, 61, 92]), (46, [0, 25, 39, 50, 93]), (46, [0, 5, 31, 40, 70]),
      (46, [0, 4, 16, 64, 72]), (46, [0, 19, 37, 59, 66]), (46, [1, 5, 17, 65, 73]),
      (23, [0, 23, 46, 69, 108])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{96} 25^1` on `121` points (Theorem 1.1). -/
theorem exists_5GDD_1_96_25_1 : ExistsGDD 5 (gddType [(1, 96), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(96, 96), (25, 1)])
    (C := [(96, 1), (24, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (96, [44, 80, 52, 55, 98]), (96, [100, 72, 73, 11, 15]), (96, [0, 2, 12, 53, 108]),
      (96, [0, 6, 15, 80, 101]), (96, [0, 7, 21, 40, 104]), (96, [0, 13, 30, 67, 111]),
      (96, [0, 5, 23, 49, 69]), (24, [0, 24, 48, 72, 120])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{100} 9^1` on `109` points (Theorem 1.1). -/
theorem exists_5GDD_1_100_9_1 : ExistsGDD 5 (gddType [(1, 100), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(100, 100), (9, 1)])
    (C := [(100, 2), (8, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (50, [53, 101, 75, 76, 18]), (50, [30, 96, 11, 92, 43]), (50, [75, 64, 103, 38, 29]),
      (50, [0, 1, 7, 98, 100]), (50, [0, 23, 70, 97, 102]), (50, [0, 16, 55, 68, 85]),
      (50, [0, 5, 33, 44, 93]), (50, [0, 6, 14, 24, 78]), (50, [0, 12, 43, 79, 95]),
      (50, [0, 29, 63, 71, 73]), (50, [0, 21, 41, 45, 59]), (25, [0, 25, 50, 75, 108]),
      (10, [0, 20, 40, 60, 80])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{100} 13^1` on `113` points (Theorem 1.1). -/
theorem exists_5GDD_1_100_13_1 : ExistsGDD 5 (gddType [(1, 100), (13, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(100, 100), (13, 1)])
    (C := [(100, 1), (12, 3), (1, 1)]) (k := 5)
    (baseBlocks := [
      (100, [107, 32, 94, 3, 9]), (100, [5, 105, 91, 32, 10]), (100, [0, 1, 43, 46, 100]),
      (100, [0, 2, 10, 26, 66]), (100, [0, 4, 32, 53, 65]), (100, [0, 7, 18, 70, 87]),
      (25, [0, 25, 50, 75, 112])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{100} 25^1` on `125` points (Theorem 1.1). -/
theorem exists_5GDD_1_100_25_1 : ExistsGDD 5 (gddType [(1, 100), (25, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(100, 100), (25, 1)])
    (C := [(100, 1), (25, 1)]) (k := 5)
    (baseBlocks := [
      (100, [104, 90, 92, 3, 36]), (100, [49, 71, 13, 97, 103]), (100, [0, 1, 6, 83, 111]),
      (100, [0, 9, 43, 90, 117]), (100, [0, 7, 15, 45, 86]), (100, [0, 12, 39, 63, 109]),
      (100, [0, 3, 68, 72, 116]), (25, [0, 25, 50, 75, 100]), (20, [0, 20, 40, 60, 80])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{104} 21^1` on `125` points (Theorem 1.1). -/
theorem exists_5GDD_1_104_21_1 : ExistsGDD 5 (gddType [(1, 104), (21, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(104, 104), (21, 1)])
    (C := [(104, 1), (20, 5), (1, 1)]) (k := 5)
    (baseBlocks := [
      (104, [22, 57, 113, 43, 56]), (104, [56, 121, 102, 71, 93]), (104, [0, 2, 5, 43, 105]),
      (104, [0, 7, 25, 54, 107]), (104, [0, 11, 30, 53, 104]), (104, [0, 6, 16, 33, 65]),
      (104, [0, 4, 28, 40, 48]), (26, [0, 26, 52, 78, 124])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{108} 9^1` on `117` points (Theorem 1.1). -/
theorem exists_5GDD_1_108_9_1 : ExistsGDD 5 (gddType [(1, 108), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(108, 108), (9, 1)])
    (C := [(108, 1), (8, 2), (1, 1)]) (k := 5)
    (baseBlocks := [
      (108, [83, 81, 102, 40, 111]), (108, [69, 60, 98, 112, 47]), (108, [0, 1, 5, 31, 49]),
      (108, [0, 8, 28, 42, 53]), (108, [0, 3, 15, 39, 76]), (108, [0, 6, 16, 23, 56]),
      (27, [0, 27, 54, 81, 116])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{108} 29^1` on `137` points (Theorem 1.1). -/
theorem exists_5GDD_1_108_29_1 : ExistsGDD 5 (gddType [(1, 108), (29, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(108, 108), (29, 1)])
    (C := [(108, 1), (12, 1), (16, 4), (1, 1)]) (k := 5)
    (baseBlocks := [
      (108, [37, 103, 12, 124, 30]), (108, [98, 55, 126, 104, 53]),
      (108, [76, 127, 71, 102, 105]), (108, [0, 9, 19, 30, 121]), (108, [0, 4, 62, 75, 112]),
      (108, [0, 8, 20, 48, 84]), (108, [0, 1, 15, 56, 114]), (108, [0, 16, 39, 86, 119]),
      (27, [0, 27, 54, 81, 136])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{112} 17^1` on `129` points (Theorem 1.1). -/
theorem exists_5GDD_1_112_17_1 : ExistsGDD 5 (gddType [(1, 112), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(112, 112), (17, 1)])
    (C := [(112, 1), (16, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (112, [104, 2, 96, 103, 5]), (112, [86, 15, 27, 10, 113]), (112, [0, 2, 32, 48, 70]),
      (112, [0, 4, 19, 69, 115]), (112, [0, 6, 45, 85, 122]), (112, [0, 20, 51, 75, 124]),
      (112, [0, 9, 34, 63, 86]), (28, [0, 28, 56, 84, 128])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{124} 21^1` on `145` points (Theorem 1.1). -/
theorem exists_5GDD_1_124_21_1 : ExistsGDD 5 (gddType [(1, 124), (21, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(124, 124), (21, 1)])
    (C := [(124, 1), (20, 5), (1, 1)]) (k := 5)
    (baseBlocks := [
      (124, [64, 23, 66, 136, 117]), (124, [122, 16, 125, 119, 9]), (124, [0, 1, 6, 35, 124]),
      (124, [0, 9, 55, 70, 127]), (124, [0, 10, 23, 97, 128]), (124, [0, 16, 40, 65, 98]),
      (124, [0, 17, 39, 77, 96]), (124, [0, 4, 36, 48, 56]), (31, [0, 31, 62, 93, 144])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{128} 9^1` on `137` points (Theorem 1.1). -/
theorem exists_5GDD_1_128_9_1 : ExistsGDD 5 (gddType [(1, 128), (9, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(128, 128), (9, 1)])
    (C := [(128, 1), (8, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (128, [78, 4, 128, 66, 21]), (128, [93, 130, 34, 115, 65]), (128, [0, 1, 3, 9, 14]),
      (128, [0, 7, 34, 44, 82]), (128, [0, 4, 25, 67, 102]), (128, [0, 15, 33, 56, 85]),
      (128, [0, 16, 36, 55, 104]), (32, [0, 32, 64, 96, 136])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{128} 29^1` on `157` points (Theorem 1.1). -/
theorem exists_5GDD_1_128_29_1 : ExistsGDD 5 (gddType [(1, 128), (29, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(128, 128), (29, 1)])
    (C := [(128, 1), (16, 1), (8, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (128, [61, 62, 89, 145, 71]), (128, [120, 53, 89, 11, 128]),
      (128, [100, 104, 21, 133, 124]), (128, [0, 2, 76, 123, 145]), (128, [0, 13, 39, 98, 152]),
      (128, [0, 16, 33, 62, 106]), (128, [0, 14, 51, 72, 130]), (128, [0, 3, 11, 68, 116]),
      (128, [0, 6, 41, 94, 140]), (32, [0, 32, 64, 96, 156])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{132} 17^1` on `149` points (Theorem 1.1). -/
theorem exists_5GDD_1_132_17_1 : ExistsGDD 5 (gddType [(1, 132), (17, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(132, 132), (17, 1)])
    (C := [(132, 1), (12, 1), (4, 1), (1, 1)]) (k := 5)
    (baseBlocks := [
      (132, [102, 126, 4, 6, 64]), (132, [23, 113, 109, 92, 143]), (132, [0, 1, 23, 26, 144]),
      (132, [0, 6, 37, 55, 84]), (132, [0, 7, 20, 35, 88]), (132, [0, 8, 73, 100, 141]),
      (132, [0, 9, 50, 89, 136]), (132, [0, 5, 16, 61, 118]), (33, [0, 33, 66, 99, 148])
    ]) (by decide +kernel)

/-- Existence of a `5`-GDD of type `1^{132} 37^1` on `169` points (Theorem 1.1). -/
theorem exists_5GDD_1_132_37_1 : ExistsGDD 5 (gddType [(1, 132), (37, 1)]) :=
  existsGDD_of_verifyCyclicGDD (P := [(132, 132), (37, 1)])
    (C := [(132, 1), (33, 1), (4, 1)]) (k := 5)
    (baseBlocks := [
      (132, [29, 49, 145, 109, 99]), (132, [4, 108, 123, 2, 10]), (132, [158, 73, 72, 131, 30]),
      (132, [0, 3, 49, 54, 165]), (132, [0, 4, 69, 91, 134]), (132, [0, 7, 68, 95, 143]),
      (132, [0, 12, 30, 115, 137]), (132, [0, 21, 57, 97, 148]), (132, [0, 9, 32, 116, 155]),
      (132, [0, 14, 53, 108, 153]), (33, [0, 33, 66, 99, 132])
    ]) (by decide +kernel)

end

@[expose] public section

/-- Ordered list of the `24` `5`-GDD type specifications verified in this module. -/
def typeOneLowSpecs : List (List (ℕ × ℕ)) := [
  [(1, 48), (9, 1)], [(1, 60), (9, 1)], [(1, 60), (13, 1)], [(1, 68), (9, 1)],
  [(1, 72), (17, 1)], [(1, 80), (9, 1)], [(1, 80), (13, 1)], [(1, 80), (25, 1)],
  [(1, 84), (21, 1)], [(1, 88), (9, 1)], [(1, 92), (17, 1)], [(1, 96), (25, 1)],
  [(1, 100), (9, 1)], [(1, 100), (13, 1)], [(1, 100), (25, 1)], [(1, 104), (21, 1)],
  [(1, 108), (9, 1)], [(1, 108), (29, 1)], [(1, 112), (17, 1)], [(1, 124), (21, 1)],
  [(1, 128), (9, 1)], [(1, 128), (29, 1)], [(1, 132), (17, 1)], [(1, 132), (37, 1)]
]

end

public section

/-- Every type specification in `typeOneLowSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_typeOneLowSpecs :
    ∀ spec ∈ typeOneLowSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  simp only [typeOneLowSpecs, List.mem_cons, List.not_mem_nil, or_false] at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5GDD_1_48_9_1
  · exact exists_5GDD_1_60_9_1
  · exact exists_5GDD_1_60_13_1
  · exact exists_5GDD_1_68_9_1
  · exact exists_5GDD_1_72_17_1
  · exact exists_5GDD_1_80_9_1
  · exact exists_5GDD_1_80_13_1
  · exact exists_5GDD_1_80_25_1
  · exact exists_5GDD_1_84_21_1
  · exact exists_5GDD_1_88_9_1
  · exact exists_5GDD_1_92_17_1
  · exact exists_5GDD_1_96_25_1
  · exact exists_5GDD_1_100_9_1
  · exact exists_5GDD_1_100_13_1
  · exact exists_5GDD_1_100_25_1
  · exact exists_5GDD_1_104_21_1
  · exact exists_5GDD_1_108_9_1
  · exact exists_5GDD_1_108_29_1
  · exact exists_5GDD_1_112_17_1
  · exact exists_5GDD_1_124_21_1
  · exact exists_5GDD_1_128_9_1
  · exact exists_5GDD_1_128_29_1
  · exact exists_5GDD_1_132_17_1
  · exact exists_5GDD_1_132_37_1

end

end Papers.arxiv_2211_14124
