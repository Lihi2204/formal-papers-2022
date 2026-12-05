module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.CertEngine

/-!
# Exact Primal Uniqueness Certificates for `d ∈ {7, 9, 11}`, `n ≤ 23`

Exact uniqueness certificates verifying `HasUniquePrimalOptimum n d` for
`d = 7` (`15 ≤ n ≤ 23`), `d = 9` (`19 ≤ n ≤ 23`), and `(23, 11)`.

## Main declarations

- `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_15_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_16_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_17_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_18_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_19_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_20_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_21_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_22_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_23_7`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_19_9`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_20_9`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_21_9`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_22_9`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_23_9`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_23_11`.

## Source correspondence

Formalizes the computational LP verification cases in Section 3.5
(`\label{subsection: non-unique primal}`) of Rupert Li, *Unique Optima of the Delsarte Linear
Program*, `arXiv:2204.06090` (`unique_optimum_LP.tex`).
-/

public section

namespace Papers.arxiv_2204_06090

section SmallCasesDistHigh

private lemma certOk_15_7 :
    checkUniqueCert (krawTable 15) 15 7 1 24
      [1, 0, 0, 0, 0, 0, 0, 15, 15, 0, 0, 0, 0, 0, 0, 1]
      [24, 24, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 24]
      [7, 8, 15]
      [1, 2, 15]
      [
        [-49, -8, -105],
        [-7, -1, 0],
        [-1, 0, -1]
      ]
      [112, 14, 16] = true := by
  decide

/-- Uniqueness certificate for the `(15, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_15_7 : HasUniquePrimalOptimum 15 7 :=
  unique_primal_of_cert rfl certOk_15_7

private lemma certOk_16_7 :
    checkUniqueCert (krawTable 16) 16 7 53 106
      [53, 0, 0, 0, 0, 0, 0, 1064, 1197, 0, 0, 168, 70, 112, 24, 0, 0]
      [106, 54, 17, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 17, 54]
      [7, 8, 11, 12, 13, 14]
      [1, 2, 3, 14, 15, 16]
      [
        [-602, -270, -57, -110, -747, -3040],
        [-982, -423, -84, -31, 54, 1456],
        [-266, -70, -3, 50, 195, -160],
        [-102, 15, 12, -41, -250, -208],
        [52, 36, -3, -56, -123, -160],
        [-4, -15, -12, 41, 144, 208]
      ]
      [5088, 5088, 1696, 1696, 2544, 2544] = true := by
  decide

/-- Uniqueness certificate for the `(16, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_16_7 : HasUniquePrimalOptimum 16 7 :=
  unique_primal_of_cert rfl certOk_16_7

private lemma certOk_17_7 :
    checkUniqueCert (krawTable 17) 17 7 33 66
      [33, 0, 0, 0, 0, 0, 0, 868, 1085, 0, 0, 420, 210, 56, 16, 0, 0, 0]
      [66, 40, 14, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14, 40]
      [7, 8, 11, 12, 13, 14]
      [1, 2, 3, 15, 16, 17]
      [
        [-778, -368, -93, -159, -896, -3286],
        [-1286, -592, -141, -75, -64, 1222],
        [-398, -136, -15, 51, 128, -530],
        [-70, -8, 3, -19, -96, -26],
        [26, 52, -3, -69, -80, -106],
        [-2, -4, -15, 51, 128, 130]
      ]
      [6336, 6336, 2112, 704, 3168, 3168] = true := by
  decide

/-- Uniqueness certificate for the `(17, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_17_7 : HasUniquePrimalOptimum 17 7 :=
  unique_primal_of_cert rfl certOk_17_7

private lemma certOk_18_7 :
    checkUniqueCert (krawTable 18) 18 7 37 37
      [37, 0, 0, 0, 0, 0, 0, 1400, 1925, 0, 0, 1176, 686, 112, 40, 0, 0, 0, 0]
      [37, 29, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 29]
      [7, 8, 11, 12, 13, 14]
      [1, 2, 3, 16, 17, 18]
      [
        [-503, -238, -75, -112, -497, -1650],
        [-835, -392, -117, -80, -133, 312],
        [-277, -114, -21, 16, -3, -462],
        [-177, -48, -3, -40, -159, 8],
        [-29, 26, -3, -40, -11, -66],
        [-13, 4, -9, 28, 41, 24]
      ]
      [3552, 3552, 1184, 1184, 1776, 1776] = true := by
  decide

/-- Uniqueness certificate for the `(18, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_18_7 : HasUniquePrimalOptimum 18 7 :=
  unique_primal_of_cert rfl certOk_18_7

private lemma certOk_19_7 :
    checkUniqueCert (krawTable 19) 19 7 111 11840
      [111, 0, 0, 0, 0, 0, 0, 6650, 9975, 0, 0, 8379, 5586, 1064, 456, 0, 0, 0, 0, 35]
      [11840, 9354, 3853, 1182, 111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 516, 2262, 6283, 10434]
      [7, 8, 11, 12, 13, 14, 19]
      [1, 2, 3, 4, 16, 17, 18]
      [
        [-3568, -4159, -2288, -925, 3188, 8384, 18743],
        [-223, -105, -32, 0, -32, -105, -223],
        [-5448, -4571, -2064, -777, 2820, 8120, 18195],
        [-227, -81, -12, 0, -12, -81, -227],
        [-196, 29, -56, -37, 92, 140, 803],
        [-7, 5, -2, 0, -2, 5, -7],
        [-4088, -2075, -1168, -185, 1348, 2920, 7123]
      ]
      [28416, 1184, 18944, 1184, 7104, 592, 1079808] = true := by
  decide

/-- Uniqueness certificate for the `(19, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_19_7 : HasUniquePrimalOptimum 19 7 :=
  unique_primal_of_cert rfl certOk_19_7

private lemma certOk_20_7 :
    checkUniqueCert (krawTable 20) 20 7 43 903
      [43, 0, 0, 0, 0, 0, 0, 3888, 6318, 0, 0, 7200, 5400, 960, 480, 48, 15, 192, 32, 0, 0]
      [903, 613, 302, 114, 31, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 31, 114, 302, 613]
      [7, 8, 11, 12, 13, 14, 15, 16, 17, 18]
      [1, 2, 3, 4, 5, 16, 17, 18, 19, 20]
      [
        [-41819, -29332, -12982, -3884, -675, -976, -6593, -26828, -81706, -204660],
        [-88311, -60758, -26288, -7666, -1285, -984, -4957, -12442, -8384, 74530],
        [-21947, -12968, -4656, -1076, -125, 176, 1031, 2568, -928, -37900],
        [-53369, -23158, -5058, -314, 95, -808, -6635, -26730, -59278, -5510],
        [8674, 9326, 3945, 748, -25, -928, -4670, -11406, -13249, -7580],
        [3176, 1438, -1317, -1174, -335, 568, 4244, 14034, 24013, 19430],
        [-40345, -23780, -10950, -2740, -5, 2704, 10805, 23364, 39430, -1516],
        [-10181, 470, 3012, 2530, 845, -1864, -11015, -31302, -62740, -49010],
        [6868, 5714, 2139, 748, -25, -928, -2864, -7794, -11443, -7580],
        [114, -318, -433, -226, -85, 216, 978, 2878, 5401, 4930]
      ]
      [770560, 770560, 77056, 231168, 115584, 115584, 462336, 462336, 577920, 192640] = true := by
  decide

/-- Uniqueness certificate for the `(20, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_20_7 : HasUniquePrimalOptimum 20 7 :=
  unique_primal_of_cert rfl certOk_20_7

private lemma certOk_21_7 :
    checkUniqueCert (krawTable 21) 21 7 1 2880
      [1, 0, 0, 0, 0, 0, 0, 120, 210, 0, 0, 336, 280, 0, 0, 56, 21, 0, 0, 0, 0, 0]
      [2880, 2145, 1040, 444, 144, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 144, 444, 1040, 2145]
      [7, 8, 11, 12, 15, 16]
      [1, 2, 3, 4, 5, 17]
      [
        [1475, 2068, 636, 72, -20, -259],
        [-115, -140, -48, -8, 0, 15],
        [1675, 2428, 756, 88, -20, -315],
        [-145, -172, -56, -8, 0, 21],
        [2195, 3364, 1068, 104, -20, -435],
        [-215, -268, -96, -8, 0, 35]
      ]
      [1792, 256, 640, 128, 3840, 1280] = true := by
  decide

/-- Uniqueness certificate for the `(21, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_21_7 : HasUniquePrimalOptimum 21 7 :=
  unique_primal_of_cert rfl certOk_21_7

private lemma certOk_22_7 :
    checkUniqueCert (krawTable 22) 22 7 1 1344
      [1, 0, 0, 0, 0, 0, 0, 176, 330, 0, 0, 672, 616, 0, 0, 176, 77, 0, 0, 0, 0, 0, 0]
      [1344, 1239, 613, 277, 89, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 47, 151, 403, 798, 1344]
      [7, 8, 11, 12, 15, 16]
      [1, 2, 3, 4, 5, 22]
      [
        [-245, 50, -69, -4, -25, -770],
        [-105, -60, -39, -12, -5, 0],
        [-105, -30, -29, -4, -5, -210],
        [-105, -20, -19, -4, -5, 0],
        [-45, -14, -5, -4, -1, -66],
        [-105, 20, -31, 4, -5, 0]
      ]
      [4480, 896, 320, 320, 384, 1920] = true := by
  decide

/-- Uniqueness certificate for the `(22, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_22_7 : HasUniquePrimalOptimum 22 7 :=
  unique_primal_of_cert rfl certOk_22_7

private lemma certOk_23_7 :
    checkUniqueCert (krawTable 23) 23 7 1 4032
      [1, 0, 0, 0, 0, 0, 0, 253, 506, 0, 0, 1288, 1288, 0, 0, 506, 253, 0, 0, 0, 0, 0, 0, 1]
      [4032, 4032, 2121, 1028, 375, 124, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 204, 605, 1428,
        2646, 4032]
      [7, 8, 11, 12, 15, 16, 23]
      [1, 2, 3, 4, 5, 6, 23]
      [
        [-2695, 560, -615, -128, -235, -80, -8855],
        [-385, -245, -160, -64, -25, -5, 0],
        [-12705, -3780, -3685, -912, -605, -180, -26565],
        [-1155, -315, -220, -76, -55, -15, 0],
        [-17325, -5880, -2485, -1536, -665, -120, -26565],
        [-1155, 105, -280, -24, -35, -15, 0],
        [-21, 0, -5, 0, -1, 0, -21]
      ]
      [71680, 4480, 42240, 3520, 107520, 13440, 43008] = true := by
  decide

/-- Uniqueness certificate for the `(23, 7)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_23_7 : HasUniquePrimalOptimum 23 7 :=
  unique_primal_of_cert rfl certOk_23_7

private lemma certOk_19_9 :
    checkUniqueCert (krawTable 19) 19 9 1 32
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1]
      [32, 32, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 32]
      [9, 10, 19]
      [1, 2, 19]
      [
        [-81, -10, -171],
        [-9, -1, 0],
        [-1, 0, -1]
      ]
      [180, 18, 20] = true := by
  decide

/-- Uniqueness certificate for the `(19, 9)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_19_9 : HasUniquePrimalOptimum 19 9 :=
  unique_primal_of_cert rfl certOk_19_9

private lemma certOk_20_9 :
    checkUniqueCert (krawTable 20) 20 9 3 5760
      [3, 0, 0, 0, 0, 0, 0, 0, 0, 80, 88, 0, 0, 0, 0, 16, 5, 0, 0, 0, 0]
      [5760, 2992, 793, 111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 553, 2800]
      [9, 10, 15, 16]
      [1, 2, 3, 18]
      [
        [172, 11, -12, -11],
        [-248, -55, 0, 7],
        [172, 35, -12, -35],
        [-8, -1, 0, 1]
      ]
      [384, 480, 1920, 96] = true := by
  decide

/-- Uniqueness certificate for the `(20, 9)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_20_9 : HasUniquePrimalOptimum 20 9 :=
  unique_primal_of_cert rfl certOk_20_9

private lemma certOk_21_9 :
    checkUniqueCert (krawTable 21) 21 9 47 94
      [47, 0, 0, 0, 0, 0, 0, 0, 0, 1540, 1848, 0, 0, 420, 240, 280, 105, 0, 0, 0, 0, 0]
      [94, 46, 14, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14, 46]
      [9, 10, 13, 14, 15, 16]
      [1, 2, 3, 19, 20, 21]
      [
        [-860, -368, -99, -193, -1120, -4620],
        [-1408, -592, -147, -53, 160, 2352],
        [-420, -136, -9, 85, 240, -420],
        [-240, -24, 15, -79, -400, -240],
        [-44, 52, -9, -103, -136, -420],
        [-40, -4, -21, 73, 184, 336]
      ]
      [9024, 9024, 3008, 3008, 4512, 4512] = true := by
  decide

/-- Uniqueness certificate for the `(21, 9)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_21_9 : HasUniquePrimalOptimum 21 9 :=
  unique_primal_of_cert rfl certOk_21_9

private lemma certOk_22_9 :
    checkUniqueCert (krawTable 22) 22 9 59 59
      [59, 0, 0, 0, 0, 0, 0, 0, 0, 2520, 3276, 0, 0, 1400, 900, 560, 245, 0, 0, 0, 0, 0, 0]
      [59, 35, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 35]
      [9, 10, 13, 14, 15, 16]
      [1, 2, 3, 20, 21, 22]
      [
        [-591, -238, -81, -140, -651, -2538],
        [-963, -392, -123, -64, 21, 984],
        [-293, -114, -15, 44, 63, -470],
        [-201, -48, 3, -56, -225, -24],
        [-105, 26, -9, -68, -33, -282],
        [-57, 4, -15, 44, 63, 120]
      ]
      [5664, 5664, 1888, 1888, 2832, 2832] = true := by
  decide

/-- Uniqueness certificate for the `(22, 9)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_22_9 : HasUniquePrimalOptimum 22 9 :=
  unique_primal_of_cert rfl certOk_22_9

private lemma certOk_23_9 :
    checkUniqueCert (krawTable 23) 23 9 6 32
      [6, 0, 0, 0, 0, 0, 0, 0, 0, 385, 539, 0, 0, 315, 225, 140, 70, 0, 0, 0, 0, 0, 0, 0]
      [32, 27, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 27]
      [9, 10, 13, 14, 15, 16]
      [1, 2, 3, 21, 22, 23]
      [
        [-217, -72, -33, -49, -168, -649],
        [-347, -120, -51, -35, -24, 85],
        [-97, -40, -9, 7, -8, -177],
        [-75, -24, -3, -19, -56, 5],
        [-35, 0, -3, -11, 0, -59],
        [-19, 0, -3, 5, 0, 5]
      ]
      [1536, 1536, 512, 512, 384, 384] = true := by
  decide

/-- Uniqueness certificate for the `(23, 9)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_23_9 : HasUniquePrimalOptimum 23 9 :=
  unique_primal_of_cert rfl certOk_23_9

private lemma certOk_23_11 :
    checkUniqueCert (krawTable 23) 23 11 1 40
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
      [40, 40, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 40]
      [11, 12, 23]
      [1, 2, 23]
      [
        [-121, -12, -253],
        [-11, -1, 0],
        [-1, 0, -1]
      ]
      [264, 22, 24] = true := by
  decide

/-- Uniqueness certificate for the `(23, 11)` binary Delsarte linear program. -/
theorem hasUniquePrimalOptimum_23_11 : HasUniquePrimalOptimum 23 11 :=
  unique_primal_of_cert rfl certOk_23_11

end SmallCasesDistHigh

end Papers.arxiv_2204_06090
