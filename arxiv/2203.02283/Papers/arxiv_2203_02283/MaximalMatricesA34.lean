module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.MaximalMatricesBase

/-!
# Section 5 Maximal Square Matrices for `a = 3, 4` (`arXiv:2203.02283`)

This module decodes and verifies all 43 maximal square `(0, 1)`-matrices for `z_3(m)` (`3 ≤ m ≤ 16`)
and `z_4(m)` (`4 ≤ m ≤ 13`) cataloged in Section 5 of Jeremy Tan, *An attack on Zarankiewicz's
problem through SAT solving* (`arXiv:2203.02283`), checking admissibility, total weight, sorted
row/column sums, symmetric-presentation status, and pairwise non-isomorphism within every
multi-matrix bucket. Note: at `(3, 16)^*`, completeness is open in the paper.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-- Section 5 Base64 encoding for `(3, 3)` (`z = 8`). -/
@[expose] def b64A3M3 : String := "/wA="

/-- Section 5 maximal matrix `(3, 3)` (`z = 8`). -/
@[expose] def matA3M3 : Matrix (Fin 3) (Fin 3) Bool :=
  decodeBase64Matrix 3 3 b64A3M3

/-- Verified Section 5 specification for `matA3M3`: `(3, 3)`-admissibility,
weight `8`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_3_spec :
    IsAdmissible 3 3 matA3M3 ∧ onesCount matA3M3 = 8 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M3)) = Multiset.ofList [3, 3, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA3M3)) = Multiset.ofList [3, 3, 2] ∧
      HasSymmetricPresentation matA3M3 := by
  have h1 : IsAdmissible 3 3 matA3M3 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 3) (n := 3)
      (s := b64A3M3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 3) (n := 3) (w := 8)
    (rs := [3, 3, 2])
    (cs := [3, 3, 2]) (s := b64A3M3) (by decide)
  have hsym : HasSymmetricPresentation matA3M3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 3) (s := b64A3M3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 4)` (`z = 13`). -/
@[expose] def b64A3M4 : String := "f9s="

/-- Section 5 maximal matrix `(3, 4)` (`z = 13`). -/
@[expose] def matA3M4 : Matrix (Fin 4) (Fin 4) Bool :=
  decodeBase64Matrix 4 4 b64A3M4

/-- Verified Section 5 specification for `matA3M4`: `(3, 3)`-admissibility,
weight `13`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_4_spec :
    IsAdmissible 3 3 matA3M4 ∧ onesCount matA3M4 = 13 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M4)) = Multiset.ofList [4, 3, 3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA3M4)) = Multiset.ofList [4, 3, 3, 3] ∧
      HasSymmetricPresentation matA3M4 := by
  have h1 : IsAdmissible 3 3 matA3M4 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 4) (n := 4)
      (s := b64A3M4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 4) (n := 4) (w := 13)
    (rs := [4, 3, 3, 3])
    (cs := [4, 3, 3, 3]) (s := b64A3M4) (by decide)
  have hsym : HasSymmetricPresentation matA3M4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 4) (s := b64A3M4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 5)` (`z = 20`). -/
@[expose] def b64A3M5 : String := "7+7uAQ=="

/-- Section 5 maximal matrix `(3, 5)` (`z = 20`). -/
@[expose] def matA3M5 : Matrix (Fin 5) (Fin 5) Bool :=
  decodeBase64Matrix 5 5 b64A3M5

/-- Verified Section 5 specification for `matA3M5`: `(3, 3)`-admissibility,
weight `20`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_5_spec :
    IsAdmissible 3 3 matA3M5 ∧ onesCount matA3M5 = 20 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M5)) = Multiset.ofList [4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA3M5)) = Multiset.ofList [4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA3M5 := by
  have h1 : IsAdmissible 3 3 matA3M5 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 5) (n := 5)
      (s := b64A3M5) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 5) (n := 5) (w := 20)
    (rs := [4, 4, 4, 4, 4])
    (cs := [4, 4, 4, 4, 4]) (s := b64A3M5) (by decide)
  have hsym : HasSymmetricPresentation matA3M5 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 5) (s := b64A3M5) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 6)` (`z = 26`). -/
@[expose] def b64A3M6 : String := "vf9c6ww="

/-- Section 5 maximal matrix `(3, 6)` (`z = 26`). -/
@[expose] def matA3M6 : Matrix (Fin 6) (Fin 6) Bool :=
  decodeBase64Matrix 6 6 b64A3M6

/-- Verified Section 5 specification for `matA3M6`: `(3, 3)`-admissibility,
weight `26`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_6_spec :
    IsAdmissible 3 3 matA3M6 ∧ onesCount matA3M6 = 26 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M6)) = Multiset.ofList [5, 5, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA3M6)) = Multiset.ofList [5, 5, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA3M6 := by
  have h1 : IsAdmissible 3 3 matA3M6 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 6) (n := 6)
      (s := b64A3M6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 6) (n := 6) (w := 26)
    (rs := [5, 5, 4, 4, 4, 4])
    (cs := [5, 5, 4, 4, 4, 4]) (s := b64A3M6) (by decide)
  have hsym : HasSymmetricPresentation matA3M6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 6) (s := b64A3M6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 7)` (`z = 33`). -/
@[expose] def b64A3M7 : String := "/tu2fVx1AA=="

/-- Section 5 maximal matrix `(3, 7)` (`z = 33`). -/
@[expose] def matA3M7 : Matrix (Fin 7) (Fin 7) Bool :=
  decodeBase64Matrix 7 7 b64A3M7

/-- Verified Section 5 specification for `matA3M7`: `(3, 3)`-admissibility,
weight `33`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_7_spec :
    IsAdmissible 3 3 matA3M7 ∧ onesCount matA3M7 = 33 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M7)) = Multiset.ofList [6, 5, 5, 5, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA3M7)) = Multiset.ofList [6, 5, 5, 5, 4, 4, 4] ∧
      HasSymmetricPresentation matA3M7 := by
  have h1 : IsAdmissible 3 3 matA3M7 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 7) (n := 7)
      (s := b64A3M7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 7) (n := 7) (w := 33)
    (rs := [6, 5, 5, 5, 4, 4, 4])
    (cs := [6, 5, 5, 5, 4, 4, 4]) (s := b64A3M7) (by decide)
  have hsym : HasSymmetricPresentation matA3M7 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 7) (s := b64A3M7) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 8)` (`z = 42`). -/
@[expose] def b64A3M8 : String := "/unTp0+dO3U="

/-- Section 5 maximal matrix `(3, 8)` (`z = 42`). -/
@[expose] def matA3M8 : Matrix (Fin 8) (Fin 8) Bool :=
  decodeBase64Matrix 8 8 b64A3M8

/-- Verified Section 5 specification for `matA3M8`: `(3, 3)`-admissibility,
weight `42`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_8_spec :
    IsAdmissible 3 3 matA3M8 ∧ onesCount matA3M8 = 42 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M8)) = Multiset.ofList [7, 5, 5, 5, 5, 5, 5, 5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M8)) = Multiset.ofList [7, 5, 5, 5, 5, 5, 5, 5] ∧
      HasSymmetricPresentation matA3M8 := by
  have h1 : IsAdmissible 3 3 matA3M8 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 8) (n := 8)
      (s := b64A3M8) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 8) (n := 8) (w := 42)
    (rs := [7, 5, 5, 5, 5, 5, 5, 5])
    (cs := [7, 5, 5, 5, 5, 5, 5, 5]) (s := b64A3M8) (by decide)
  have hsym : HasSymmetricPresentation matA3M8 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 8) (s := b64A3M8)
      (p := [0, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K1 : String := "u+6o77z0sLU2PAE="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`). -/
@[expose] def matA3M9K1 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K1

/-- Verified Section 5 specification for `matA3M9K1`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_1_spec :
    IsAdmissible 3 3 matA3M9K1 ∧ onesCount matA3M9K1 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K1)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K1)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      HasSymmetricPresentation matA3M9K1 := by
  have h1 : IsAdmissible 3 3 matA3M9K1 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [6, 6, 6, 6, 5, 5, 5, 5, 5])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5]) (s := b64A3M9K1) (by decide)
  have hsym : HasSymmetricPresentation matA3M9K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A3M9K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K2 : String := "d3Z1c/dweFrLPAE="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`) (no symmetric presentation). -/
@[expose] def matA3M9K2 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K2

/-- Verified Section 5 specification for `matA3M9K2`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_2_spec :
    IsAdmissible 3 3 matA3M9K2 ∧ onesCount matA3M9K2 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K2)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K2)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      ¬ HasSymmetricPresentation matA3M9K2 := by
  have h1 : IsAdmissible 3 3 matA3M9K2 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [6, 6, 6, 6, 5, 5, 5, 5, 5])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5]) (s := b64A3M9K2) (by decide)
  have hns : ¬ HasSymmetricPresentation matA3M9K2 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 9) (s := b64A3M9K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K3 : String := "8+rq5v7h8NJWbgA="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`). -/
@[expose] def matA3M9K3 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K3

/-- Verified Section 5 specification for `matA3M9K3`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_3_spec :
    IsAdmissible 3 3 matA3M9K3 ∧ onesCount matA3M9K3 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K3)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K3)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      HasSymmetricPresentation matA3M9K3 := by
  have h1 : IsAdmissible 3 3 matA3M9K3 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [6, 6, 6, 6, 5, 5, 5, 5, 5])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5]) (s := b64A3M9K3) (by decide)
  have hsym : HasSymmetricPresentation matA3M9K3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A3M9K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K4 : String := "d3Z1c3d4aUuP8AE="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`). -/
@[expose] def matA3M9K4 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K4

/-- Verified Section 5 specification for `matA3M9K4`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_4_spec :
    IsAdmissible 3 3 matA3M9K4 ∧ onesCount matA3M9K4 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K4)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K4)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      HasSymmetricPresentation matA3M9K4 := by
  have h1 : IsAdmissible 3 3 matA3M9K4 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [6, 6, 6, 6, 5, 5, 5, 5, 5])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5]) (s := b64A3M9K4) (by decide)
  have hsym : HasSymmetricPresentation matA3M9K4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A3M9K4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K5 : String := "93Z2dbuslSf4BwE="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`) (no symmetric presentation). -/
@[expose] def matA3M9K5 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K5

/-- Verified Section 5 specification for `matA3M9K5`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_5_spec :
    IsAdmissible 3 3 matA3M9K5 ∧ onesCount matA3M9K5 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K5)) = Multiset.ofList [7, 6, 6, 6, 5, 5, 5, 5,
        4] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K5)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5,
        5] ∧
      ¬ HasSymmetricPresentation matA3M9K5 := by
  have h1 : IsAdmissible 3 3 matA3M9K5 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K5) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [7, 6, 6, 6, 5, 5, 5, 5, 4])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5]) (s := b64A3M9K5) (by decide)
  have hns : ¬ HasSymmetricPresentation matA3M9K5 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 9) (s := b64A3M9K5) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K6 : String := "+f14PnN41dKa1QA="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`). -/
@[expose] def matA3M9K6 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K6

/-- Verified Section 5 specification for `matA3M9K6`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_6_spec :
    IsAdmissible 3 3 matA3M9K6 ∧ onesCount matA3M9K6 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K6)) = Multiset.ofList [7, 6, 6, 5, 5, 5, 5, 5,
        5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K6)) = Multiset.ofList [7, 6, 6, 5, 5, 5, 5, 5,
        5] ∧
      HasSymmetricPresentation matA3M9K6 := by
  have h1 : IsAdmissible 3 3 matA3M9K6 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [7, 6, 6, 5, 5, 5, 5, 5, 5])
    (cs := [7, 6, 6, 5, 5, 5, 5, 5, 5]) (s := b64A3M9K6) (by decide)
  have hsym : HasSymmetricPresentation matA3M9K6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A3M9K6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 9)` (`z = 49`). -/
@[expose] def b64A3M9K7 : String := "/m5ubXtsVad4DgE="

/-- Section 5 maximal matrix `(3, 9)` (`z = 49`). -/
@[expose] def matA3M9K7 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A3M9K7

/-- Verified Section 5 specification for `matA3M9K7`: `(3, 3)`-admissibility,
weight `49`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_9_7_spec :
    IsAdmissible 3 3 matA3M9K7 ∧ onesCount matA3M9K7 = 49 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M9K7)) = Multiset.ofList [7, 6, 6, 6, 5, 5, 5, 5,
        4] ∧
      Multiset.ofList (List.ofFn (colSum matA3M9K7)) = Multiset.ofList [7, 6, 6, 6, 5, 5, 5, 5,
        4] ∧
      HasSymmetricPresentation matA3M9K7 := by
  have h1 : IsAdmissible 3 3 matA3M9K7 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 9) (n := 9)
      (s := b64A3M9K7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 49)
    (rs := [7, 6, 6, 6, 5, 5, 5, 5, 4])
    (cs := [7, 6, 6, 6, 5, 5, 5, 5, 4]) (s := b64A3M9K7) (by decide)
  have hsym : HasSymmetricPresentation matA3M9K7 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A3M9K7) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(3, 9)` (`7` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_3_9_pairwise_not_iso :
    ([matA3M9K1, matA3M9K2, matA3M9K3, matA3M9K4, matA3M9K5, matA3M9K6,
      matA3M9K7]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA3M9K1, matA3M9K2, matA3M9K3, matA3M9K4, matA3M9K5, matA3M9K6,
      matA3M9K7] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 9) (useTri := false)
      (ss := [b64A3M9K1, b64A3M9K2, b64A3M9K3, b64A3M9K4, b64A3M9K5, b64A3M9K6,
        b64A3M9K7]) (by decide)

/-- Section 5 Base64 encoding for `(3, 10)` (`z = 60`). -/
@[expose] def b64A3M10 : String := "zOMe97jmednLVpe+BA=="

/-- Section 5 maximal matrix `(3, 10)` (`z = 60`). -/
@[expose] def matA3M10 : Matrix (Fin 10) (Fin 10) Bool :=
  decodeBase64Matrix 10 10 b64A3M10

/-- Verified Section 5 specification for `matA3M10`: `(3, 3)`-admissibility,
weight `60`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_10_spec :
    IsAdmissible 3 3 matA3M10 ∧ onesCount matA3M10 = 60 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M10)) = Multiset.ofList [6, 6, 6, 6, 6, 6, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA3M10)) = Multiset.ofList [6, 6, 6, 6, 6, 6, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA3M10 := by
  have h1 : IsAdmissible 3 3 matA3M10 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 10) (n := 10)
      (s := b64A3M10) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 10) (n := 10) (w := 60)
    (rs := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6])
    (cs := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6]) (s := b64A3M10) (by decide)
  have hsym : HasSymmetricPresentation matA3M10 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 10) (s := b64A3M10) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 11)` (`z = 69`). -/
@[expose] def b64A3M11 : String := "Xp1nzZN/KeOtSWet4ccDAQ=="

/-- Section 5 maximal matrix `(3, 11)` (`z = 69`). -/
@[expose] def matA3M11 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A3M11

/-- Verified Section 5 specification for `matA3M11`: `(3, 3)`-admissibility,
weight `69`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_11_spec :
    IsAdmissible 3 3 matA3M11 ∧ onesCount matA3M11 = 69 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M11)) = Multiset.ofList [7, 7, 7, 7, 6, 6, 6, 6, 6,
        6, 5] ∧
      Multiset.ofList (List.ofFn (colSum matA3M11)) = Multiset.ofList [7, 7, 7, 7, 6, 6, 6, 6, 6,
        6, 5] ∧
      HasSymmetricPresentation matA3M11 := by
  have h1 : IsAdmissible 3 3 matA3M11 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 11) (n := 11)
      (s := b64A3M11) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 69)
    (rs := [7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5])
    (cs := [7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5]) (s := b64A3M11) (by decide)
  have hsym : HasSymmetricPresentation matA3M11 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 11) (s := b64A3M11) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 12)` (`z = 80`). -/
@[expose] def b64A3M12K1 : String := "DzezVZ3mlq7azAt/57ANveAH"

/-- Section 5 maximal matrix `(3, 12)` (`z = 80`). -/
@[expose] def matA3M12K1 : Matrix (Fin 12) (Fin 12) Bool :=
  decodeBase64Matrix 12 12 b64A3M12K1

/-- Verified Section 5 specification for `matA3M12K1`: `(3, 3)`-admissibility,
weight `80`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_12_1_spec :
    IsAdmissible 3 3 matA3M12K1 ∧ onesCount matA3M12K1 = 80 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M12K1)) = Multiset.ofList [7, 7, 7, 7, 7, 7, 7, 7,
        6, 6, 6, 6] ∧
      Multiset.ofList (List.ofFn (colSum matA3M12K1)) = Multiset.ofList [7, 7, 7, 7, 7, 7, 7, 7,
        6, 6, 6, 6] ∧
      HasSymmetricPresentation matA3M12K1 := by
  have h1 : IsAdmissible 3 3 matA3M12K1 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 12) (n := 12)
      (s := b64A3M12K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 12) (n := 12) (w := 80)
    (rs := [7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6])
    (cs := [7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6]) (s := b64A3M12K1) (by decide)
  have hsym : HasSymmetricPresentation matA3M12K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 12) (s := b64A3M12K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 12)` (`z = 80`). -/
@[expose] def b64A3M12K2 : String := "nneaR57j2amudD0z09RKTeMH"

/-- Section 5 maximal matrix `(3, 12)` (`z = 80`). -/
@[expose] def matA3M12K2 : Matrix (Fin 12) (Fin 12) Bool :=
  decodeBase64Matrix 12 12 b64A3M12K2

/-- Verified Section 5 specification for `matA3M12K2`: `(3, 3)`-admissibility,
weight `80`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_12_2_spec :
    IsAdmissible 3 3 matA3M12K2 ∧ onesCount matA3M12K2 = 80 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M12K2)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 7, 6,
        6, 6, 6, 6] ∧
      Multiset.ofList (List.ofFn (colSum matA3M12K2)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 7, 6,
        6, 6, 6, 6] ∧
      HasSymmetricPresentation matA3M12K2 := by
  have h1 : IsAdmissible 3 3 matA3M12K2 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 12) (n := 12)
      (s := b64A3M12K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 12) (n := 12) (w := 80)
    (rs := [8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6])
    (cs := [8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6]) (s := b64A3M12K2) (by decide)
  have hsym : HasSymmetricPresentation matA3M12K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 12) (s := b64A3M12K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(3, 12)` (`2` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_3_12_pairwise_not_iso :
    ([matA3M12K1, matA3M12K2]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA3M12K1, matA3M12K2] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 12) (useTri := false)
      (ss := [b64A3M12K1, b64A3M12K2]) (by decide)

/-- Section 5 Base64 encoding for `(3, 13)` (`z = 92`). -/
@[expose] def b64A3M13 : String := "e3jw45/O1CqrapnzsC7NWpnHpTFLAA=="

/-- Section 5 maximal matrix `(3, 13)` (`z = 92`). -/
@[expose] def matA3M13 : Matrix (Fin 13) (Fin 13) Bool :=
  decodeBase64Matrix 13 13 b64A3M13

/-- Verified Section 5 specification for `matA3M13`: `(3, 3)`-admissibility,
weight `92`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_13_spec :
    IsAdmissible 3 3 matA3M13 ∧ onesCount matA3M13 = 92 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M13)) = Multiset.ofList [8, 8, 8, 7, 7, 7, 7, 7, 7,
        7, 7, 6, 6] ∧
      Multiset.ofList (List.ofFn (colSum matA3M13)) = Multiset.ofList [8, 8, 8, 7, 7, 7, 7, 7, 7,
        7, 7, 6, 6] ∧
      HasSymmetricPresentation matA3M13 := by
  have h1 : IsAdmissible 3 3 matA3M13 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 13) (n := 13)
      (s := b64A3M13) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 13) (n := 13) (w := 92)
    (rs := [8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6])
    (cs := [8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6]) (s := b64A3M13) (by decide)
  have hsym : HasSymmetricPresentation matA3M13 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 13) (s := b64A3M13) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 14)` (`z = 105`). -/
@[expose] def b64A3M14 : String := "dHo6PZ2eTk5np6PT0Rdpy5R1wjpjHbGuCA=="

/-- Section 5 maximal matrix `(3, 14)` (`z = 105`). -/
@[expose] def matA3M14 : Matrix (Fin 14) (Fin 14) Bool :=
  decodeBase64Matrix 14 14 b64A3M14

/-- Verified Section 5 specification for `matA3M14`: `(3, 3)`-admissibility,
weight `105`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_14_spec :
    IsAdmissible 3 3 matA3M14 ∧ onesCount matA3M14 = 105 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M14)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 7, 7,
        7, 7, 7, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA3M14)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 7, 7,
        7, 7, 7, 7, 7] ∧
      HasSymmetricPresentation matA3M14 := by
  have h1 : IsAdmissible 3 3 matA3M14 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 14) (n := 14)
      (s := b64A3M14) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 14) (n := 14) (w := 105)
    (rs := [8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7])
    (cs := [8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7]) (s := b64A3M14) (by decide)
  have hsym : HasSymmetricPresentation matA3M14 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 14) (s := b64A3M14)
      (p := [6, 5, 4, 3, 2, 1, 0, 13, 12, 11, 10, 9, 8, 7]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 15)` (`z = 120`). -/
@[expose] def b64A3M15 : String := "rwmvCa8JrxmvEa8RrxOvEy8TbxNPE18TXxNfEwE="

/-- Section 5 maximal matrix `(3, 15)` (`z = 120`). -/
@[expose] def matA3M15 : Matrix (Fin 15) (Fin 15) Bool :=
  decodeBase64Matrix 15 15 b64A3M15

/-- Verified Section 5 specification for `matA3M15`: `(3, 3)`-admissibility,
weight `120`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_15_spec :
    IsAdmissible 3 3 matA3M15 ∧ onesCount matA3M15 = 120 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M15)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8, 8,
        8, 8, 8, 8, 8, 8] ∧
      Multiset.ofList (List.ofFn (colSum matA3M15)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8, 8,
        8, 8, 8, 8, 8, 8] ∧
      HasSymmetricPresentation matA3M15 := by
  have h1 : IsAdmissible 3 3 matA3M15 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 15) (n := 15)
      (s := b64A3M15) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 15) (n := 15) (w := 120)
    (rs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8])
    (cs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]) (s := b64A3M15) (by decide)
  have hsym : HasSymmetricPresentation matA3M15 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 15) (s := b64A3M15)
      (p := [0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(3, 16)` (`z = 128`). -/
@[expose] def b64A3M16 : String := "/wBVVTMzmWYPD6VawzxpaZaWPMNapfDwZpnMzKqqAP8="

/-- Section 5 maximal matrix `(3, 16)` (`z = 128`) (completeness open). -/
@[expose] def matA3M16 : Matrix (Fin 16) (Fin 16) Bool :=
  decodeBase64Matrix 16 16 b64A3M16

/-- Verified Section 5 specification for `matA3M16`: `(3, 3)`-admissibility,
weight `128`, row/column sums, and symmetric-presentation status. -/
theorem mat_3_16_spec :
    IsAdmissible 3 3 matA3M16 ∧ onesCount matA3M16 = 128 ∧
      Multiset.ofList (List.ofFn (rowSum matA3M16)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8, 8,
        8, 8, 8, 8, 8, 8, 8] ∧
      Multiset.ofList (List.ofFn (colSum matA3M16)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8, 8,
        8, 8, 8, 8, 8, 8, 8] ∧
      HasSymmetricPresentation matA3M16 := by
  have h1 : IsAdmissible 3 3 matA3M16 :=
    isAdmissible_decodeBase64_of_check (a := 3) (b := 3) (m := 16) (n := 16)
      (s := b64A3M16) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 16) (n := 16) (w := 128)
    (rs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8])
    (cs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]) (s := b64A3M16) (by decide)
  have hsym : HasSymmetricPresentation matA3M16 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 16) (s := b64A3M16) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 4)` (`z = 15`). -/
@[expose] def b64A4M4 : String := "/38="

/-- Section 5 maximal matrix `(4, 4)` (`z = 15`). -/
@[expose] def matA4M4 : Matrix (Fin 4) (Fin 4) Bool :=
  decodeBase64Matrix 4 4 b64A4M4

/-- Verified Section 5 specification for `matA4M4`: `(4, 4)`-admissibility,
weight `15`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_4_spec :
    IsAdmissible 4 4 matA4M4 ∧ onesCount matA4M4 = 15 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M4)) = Multiset.ofList [4, 4, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA4M4)) = Multiset.ofList [4, 4, 4, 3] ∧
      HasSymmetricPresentation matA4M4 := by
  have h1 : IsAdmissible 4 4 matA4M4 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 4) (n := 4)
      (s := b64A4M4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 4) (n := 4) (w := 15)
    (rs := [4, 4, 4, 3])
    (cs := [4, 4, 4, 3]) (s := b64A4M4) (by decide)
  have hsym : HasSymmetricPresentation matA4M4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 4) (s := b64A4M4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 5)` (`z = 22`). -/
@[expose] def b64A4M5 : String := "/7+7AQ=="

/-- Section 5 maximal matrix `(4, 5)` (`z = 22`). -/
@[expose] def matA4M5 : Matrix (Fin 5) (Fin 5) Bool :=
  decodeBase64Matrix 5 5 b64A4M5

/-- Verified Section 5 specification for `matA4M5`: `(4, 4)`-admissibility,
weight `22`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_5_spec :
    IsAdmissible 4 4 matA4M5 ∧ onesCount matA4M5 = 22 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M5)) = Multiset.ofList [5, 5, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA4M5)) = Multiset.ofList [5, 5, 4, 4, 4] ∧
      HasSymmetricPresentation matA4M5 := by
  have h1 : IsAdmissible 4 4 matA4M5 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 5) (n := 5)
      (s := b64A4M5) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 5) (n := 5) (w := 22)
    (rs := [5, 5, 4, 4, 4])
    (cs := [5, 5, 4, 4, 4]) (s := b64A4M5) (by decide)
  have hsym : HasSymmetricPresentation matA4M5 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 5) (s := b64A4M5) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 6)` (`z = 31`). -/
@[expose] def b64A4M6 : String := "//feew8="

/-- Section 5 maximal matrix `(4, 6)` (`z = 31`). -/
@[expose] def matA4M6 : Matrix (Fin 6) (Fin 6) Bool :=
  decodeBase64Matrix 6 6 b64A4M6

/-- Verified Section 5 specification for `matA4M6`: `(4, 4)`-admissibility,
weight `31`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_6_spec :
    IsAdmissible 4 4 matA4M6 ∧ onesCount matA4M6 = 31 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M6)) = Multiset.ofList [6, 5, 5, 5, 5, 5] ∧
      Multiset.ofList (List.ofFn (colSum matA4M6)) = Multiset.ofList [6, 5, 5, 5, 5, 5] ∧
      HasSymmetricPresentation matA4M6 := by
  have h1 : IsAdmissible 4 4 matA4M6 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 6) (n := 6)
      (s := b64A4M6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 6) (n := 6) (w := 31)
    (rs := [6, 5, 5, 5, 5, 5])
    (cs := [6, 5, 5, 5, 5, 5]) (s := b64A4M6) (by decide)
  have hsym : HasSymmetricPresentation matA4M6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 6) (s := b64A4M6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 7)` (`z = 42`). -/
@[expose] def b64A4M7 : String := "v+/7vu/7AQ=="

/-- Section 5 maximal matrix `(4, 7)` (`z = 42`). -/
@[expose] def matA4M7 : Matrix (Fin 7) (Fin 7) Bool :=
  decodeBase64Matrix 7 7 b64A4M7

/-- Verified Section 5 specification for `matA4M7`: `(4, 4)`-admissibility,
weight `42`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_7_spec :
    IsAdmissible 4 4 matA4M7 ∧ onesCount matA4M7 = 42 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M7)) = Multiset.ofList [6, 6, 6, 6, 6, 6, 6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M7)) = Multiset.ofList [6, 6, 6, 6, 6, 6, 6] ∧
      HasSymmetricPresentation matA4M7 := by
  have h1 : IsAdmissible 4 4 matA4M7 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 7) (n := 7)
      (s := b64A4M7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 7) (n := 7) (w := 42)
    (rs := [6, 6, 6, 6, 6, 6, 6])
    (cs := [6, 6, 6, 6, 6, 6, 6]) (s := b64A4M7) (by decide)
  have hsym : HasSymmetricPresentation matA4M7 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 7) (s := b64A4M7) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 8)` (`z = 51`). -/
@[expose] def b64A4M8 : String := "+/3+P1+v1+c="

/-- Section 5 maximal matrix `(4, 8)` (`z = 51`). -/
@[expose] def matA4M8 : Matrix (Fin 8) (Fin 8) Bool :=
  decodeBase64Matrix 8 8 b64A4M8

/-- Verified Section 5 specification for `matA4M8`: `(4, 4)`-admissibility,
weight `51`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_8_spec :
    IsAdmissible 4 4 matA4M8 ∧ onesCount matA4M8 = 51 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M8)) = Multiset.ofList [7, 7, 7, 6, 6, 6, 6, 6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M8)) = Multiset.ofList [7, 7, 7, 6, 6, 6, 6, 6] ∧
      HasSymmetricPresentation matA4M8 := by
  have h1 : IsAdmissible 4 4 matA4M8 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 8) (n := 8)
      (s := b64A4M8) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 8) (n := 8) (w := 51)
    (rs := [7, 7, 7, 6, 6, 6, 6, 6])
    (cs := [7, 7, 7, 6, 6, 6, 6, 6]) (s := b64A4M8) (by decide)
  have hsym : HasSymmetricPresentation matA4M8 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 8) (s := b64A4M8) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K1 : String := "/r/dnv+2757HvQA="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K1 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K1

/-- Verified Section 5 specification for `matA4M9K1`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_1_spec :
    IsAdmissible 4 4 matA4M9K1 ∧ onesCount matA4M9K1 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K1)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K1)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K1 := by
  have h1 : IsAdmissible 4 4 matA4M9K1 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 7, 7, 7, 7, 7, 6, 6, 6])
    (cs := [8, 7, 7, 7, 7, 7, 6, 6, 6]) (s := b64A4M9K1) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K2 : String := "/r/dnv+2+55XPQE="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K2 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K2

/-- Verified Section 5 specification for `matA4M9K2`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_2_spec :
    IsAdmissible 4 4 matA4M9K2 ∧ onesCount matA4M9K2 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K2)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K2)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K2 := by
  have h1 : IsAdmissible 4 4 matA4M9K2 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 7, 7, 7, 7, 7, 6, 6, 6])
    (cs := [8, 7, 7, 7, 7, 7, 6, 6, 6]) (s := b64A4M9K2) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K3 : String := "/vt+e3t79+N6ewA="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K3 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K3

/-- Verified Section 5 specification for `matA4M9K3`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_3_spec :
    IsAdmissible 4 4 matA4M9K3 ∧ onesCount matA4M9K3 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K3)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K3)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K3 := by
  have h1 : IsAdmissible 4 4 matA4M9K3 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 7, 7, 7, 7, 7, 6, 6, 6])
    (cs := [8, 7, 7, 7, 7, 7, 6, 6, 6]) (s := b64A4M9K3) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K4 : String := "/nf3vf32W711HwE="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K4 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K4

/-- Verified Section 5 specification for `matA4M9K4`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_4_spec :
    IsAdmissible 4 4 matA4M9K4 ∧ onesCount matA4M9K4 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K4)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K4)) = Multiset.ofList [8, 7, 7, 7, 7, 7, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K4 := by
  have h1 : IsAdmissible 4 4 matA4M9K4 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 7, 7, 7, 7, 7, 6, 6, 6])
    (cs := [8, 7, 7, 7, 7, 7, 6, 6, 6]) (s := b64A4M9K4) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K5 : String := "/f3/eX392c1dWwE="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K5 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K5

/-- Verified Section 5 specification for `matA4M9K5`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_5_spec :
    IsAdmissible 4 4 matA4M9K5 ∧ onesCount matA4M9K5 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K5)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K5)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K5 := by
  have h1 : IsAdmissible 4 4 matA4M9K5 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K5) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 8, 7, 7, 7, 6, 6, 6, 6])
    (cs := [8, 8, 7, 7, 7, 6, 6, 6, 6]) (s := b64A4M9K5) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K5 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K5) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K6 : String := "/f3/eX392c2d2wA="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K6 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K6

/-- Verified Section 5 specification for `matA4M9K6`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_6_spec :
    IsAdmissible 4 4 matA4M9K6 ∧ onesCount matA4M9K6 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K6)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K6)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K6 := by
  have h1 : IsAdmissible 4 4 matA4M9K6 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 8, 7, 7, 7, 6, 6, 6, 6])
    (cs := [8, 8, 7, 7, 7, 6, 6, 6, 6]) (s := b64A4M9K6) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K7 : String := "/f2/u7v74+NrewA="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K7 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K7

/-- Verified Section 5 specification for `matA4M9K7`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_7_spec :
    IsAdmissible 4 4 matA4M9K7 ∧ onesCount matA4M9K7 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K7)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K7)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K7 := by
  have h1 : IsAdmissible 4 4 matA4M9K7 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 8, 7, 7, 7, 6, 6, 6, 6])
    (cs := [8, 8, 7, 7, 7, 6, 6, 6, 6]) (s := b64A4M9K7) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K7 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K7) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K8 : String := "/f3vfnf3y57HlwE="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K8 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K8

/-- Verified Section 5 specification for `matA4M9K8`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_8_spec :
    IsAdmissible 4 4 matA4M9K8 ∧ onesCount matA4M9K8 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K8)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K8)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K8 := by
  have h1 : IsAdmissible 4 4 matA4M9K8 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K8) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 8, 7, 7, 7, 6, 6, 6, 6])
    (cs := [8, 8, 7, 7, 7, 6, 6, 6, 6]) (s := b64A4M9K8) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K8 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K8) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 9)` (`z = 61`). -/
@[expose] def b64A4M9K9 : String := "/f2/u7v7x9PL2wA="

/-- Section 5 maximal matrix `(4, 9)` (`z = 61`). -/
@[expose] def matA4M9K9 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A4M9K9

/-- Verified Section 5 specification for `matA4M9K9`: `(4, 4)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_9_9_spec :
    IsAdmissible 4 4 matA4M9K9 ∧ onesCount matA4M9K9 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M9K9)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      Multiset.ofList (List.ofFn (colSum matA4M9K9)) = Multiset.ofList [8, 8, 7, 7, 7, 6, 6, 6,
        6] ∧
      HasSymmetricPresentation matA4M9K9 := by
  have h1 : IsAdmissible 4 4 matA4M9K9 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 9) (n := 9)
      (s := b64A4M9K9) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 61)
    (rs := [8, 8, 7, 7, 7, 6, 6, 6, 6])
    (cs := [8, 8, 7, 7, 7, 6, 6, 6, 6]) (s := b64A4M9K9) (by decide)
  have hsym : HasSymmetricPresentation matA4M9K9 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A4M9K9) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(4, 9)` (`9` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_4_9_pairwise_not_iso :
    ([matA4M9K1, matA4M9K2, matA4M9K3, matA4M9K4, matA4M9K5, matA4M9K6, matA4M9K7, matA4M9K8,
      matA4M9K9]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA4M9K1, matA4M9K2, matA4M9K3, matA4M9K4, matA4M9K5, matA4M9K6,
      matA4M9K7, matA4M9K8, matA4M9K9] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 9) (useTri := false)
      (ss := [b64A4M9K1, b64A4M9K2, b64A4M9K3, b64A4M9K4, b64A4M9K5, b64A4M9K6, b64A4M9K7,
        b64A4M9K8, b64A4M9K9]) (by decide)

/-- Section 5 Base64 encoding for `(4, 10)` (`z = 74`). -/
@[expose] def b64A4M10 : String := "/vc//elPf/rTnvesBw=="

/-- Section 5 maximal matrix `(4, 10)` (`z = 74`). -/
@[expose] def matA4M10 : Matrix (Fin 10) (Fin 10) Bool :=
  decodeBase64Matrix 10 10 b64A4M10

/-- Verified Section 5 specification for `matA4M10`: `(4, 4)`-admissibility,
weight `74`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_10_spec :
    IsAdmissible 4 4 matA4M10 ∧ onesCount matA4M10 = 74 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M10)) = Multiset.ofList [9, 9, 7, 7, 7, 7, 7, 7, 7,
        7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M10)) = Multiset.ofList [9, 9, 7, 7, 7, 7, 7, 7, 7,
        7] ∧
      HasSymmetricPresentation matA4M10 := by
  have h1 : IsAdmissible 4 4 matA4M10 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 10) (n := 10)
      (s := b64A4M10) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 10) (n := 10) (w := 74)
    (rs := [9, 9, 7, 7, 7, 7, 7, 7, 7, 7])
    (cs := [9, 9, 7, 7, 7, 7, 7, 7, 7, 7]) (s := b64A4M10) (by decide)
  have hsym : HasSymmetricPresentation matA4M10 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 10) (s := b64A4M10)
      (p := [1, 0, 9, 8, 7, 6, 5, 4, 3, 2]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 11)` (`z = 86`). -/
@[expose] def b64A4M11K1 : String := "/OHzPl9+3k9fr+7ZV7/vAA=="

/-- Section 5 maximal matrix `(4, 11)` (`z = 86`). -/
@[expose] def matA4M11K1 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A4M11K1

/-- Verified Section 5 specification for `matA4M11K1`: `(4, 4)`-admissibility,
weight `86`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_11_1_spec :
    IsAdmissible 4 4 matA4M11K1 ∧ onesCount matA4M11K1 = 86 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M11K1)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8,
        8, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M11K1)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8,
        8, 7, 7] ∧
      HasSymmetricPresentation matA4M11K1 := by
  have h1 : IsAdmissible 4 4 matA4M11K1 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 11) (n := 11)
      (s := b64A4M11K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 86)
    (rs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7])
    (cs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7]) (s := b64A4M11K1) (by decide)
  have hsym : HasSymmetricPresentation matA4M11K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 11) (s := b64A4M11K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 11)` (`z = 86`). -/
@[expose] def b64A4M11K2 : String := "/fD422677ebXPffutbf+AA=="

/-- Section 5 maximal matrix `(4, 11)` (`z = 86`). -/
@[expose] def matA4M11K2 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A4M11K2

/-- Verified Section 5 specification for `matA4M11K2`: `(4, 4)`-admissibility,
weight `86`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_11_2_spec :
    IsAdmissible 4 4 matA4M11K2 ∧ onesCount matA4M11K2 = 86 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M11K2)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8,
        8, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M11K2)) = Multiset.ofList [8, 8, 8, 8, 8, 8, 8, 8,
        8, 7, 7] ∧
      HasSymmetricPresentation matA4M11K2 := by
  have h1 : IsAdmissible 4 4 matA4M11K2 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 11) (n := 11)
      (s := b64A4M11K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 86)
    (rs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7])
    (cs := [8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7]) (s := b64A4M11K2) (by decide)
  have hsym : HasSymmetricPresentation matA4M11K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 11) (s := b64A4M11K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 11)` (`z = 86`). -/
@[expose] def b64A4M11K3 : String := "/j/Pmhsf/ltffXfb7WffAA=="

/-- Section 5 maximal matrix `(4, 11)` (`z = 86`). -/
@[expose] def matA4M11K3 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A4M11K3

/-- Verified Section 5 specification for `matA4M11K3`: `(4, 4)`-admissibility,
weight `86`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_11_3_spec :
    IsAdmissible 4 4 matA4M11K3 ∧ onesCount matA4M11K3 = 86 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M11K3)) = Multiset.ofList [10, 8, 8, 8, 8, 8, 8, 7,
        7, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M11K3)) = Multiset.ofList [10, 8, 8, 8, 8, 8, 8, 7,
        7, 7, 7] ∧
      HasSymmetricPresentation matA4M11K3 := by
  have h1 : IsAdmissible 4 4 matA4M11K3 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 11) (n := 11)
      (s := b64A4M11K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 86)
    (rs := [10, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7])
    (cs := [10, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7]) (s := b64A4M11K3) (by decide)
  have hsym : HasSymmetricPresentation matA4M11K3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 11) (s := b64A4M11K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 11)` (`z = 86`). -/
@[expose] def b64A4M11K4 : String := "/v/Pm2+9+a4fb66tzVf4AQ=="

/-- Section 5 maximal matrix `(4, 11)` (`z = 86`) (no symmetric presentation). -/
@[expose] def matA4M11K4 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A4M11K4

/-- Verified Section 5 specification for `matA4M11K4`: `(4, 4)`-admissibility,
weight `86`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_11_4_spec :
    IsAdmissible 4 4 matA4M11K4 ∧ onesCount matA4M11K4 = 86 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M11K4)) = Multiset.ofList [10, 9, 8, 8, 8, 8, 7, 7,
        7, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M11K4)) = Multiset.ofList [10, 8, 8, 8, 8, 8, 8, 7,
        7, 7, 7] ∧
      ¬ HasSymmetricPresentation matA4M11K4 := by
  have h1 : IsAdmissible 4 4 matA4M11K4 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 11) (n := 11)
      (s := b64A4M11K4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 86)
    (rs := [10, 9, 8, 8, 8, 8, 7, 7, 7, 7, 7])
    (cs := [10, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7]) (s := b64A4M11K4) (by decide)
  have hns : ¬ HasSymmetricPresentation matA4M11K4 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 11) (s := b64A4M11K4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 bucket `(4, 11)` (`4` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_4_11_pairwise_not_iso :
    ([matA4M11K1, matA4M11K2, matA4M11K3, matA4M11K4]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA4M11K1, matA4M11K2, matA4M11K3, matA4M11K4] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 11) (useTri := false)
      (ss := [b64A4M11K1, b64A4M11K2, b64A4M11K3, b64A4M11K4]) (by decide)

/-- Section 5 Base64 encoding for `(4, 12)` (`z = 100`). -/
@[expose] def b64A4M12K1 : String := "97PPPe/8V33qm7e23dpefuab"

/-- Section 5 maximal matrix `(4, 12)` (`z = 100`). -/
@[expose] def matA4M12K1 : Matrix (Fin 12) (Fin 12) Bool :=
  decodeBase64Matrix 12 12 b64A4M12K1

/-- Verified Section 5 specification for `matA4M12K1`: `(4, 4)`-admissibility,
weight `100`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_12_1_spec :
    IsAdmissible 4 4 matA4M12K1 ∧ onesCount matA4M12K1 = 100 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M12K1)) = Multiset.ofList [9, 9, 9, 9, 8, 8, 8, 8,
        8, 8, 8, 8] ∧
      Multiset.ofList (List.ofFn (colSum matA4M12K1)) = Multiset.ofList [9, 9, 9, 9, 8, 8, 8, 8,
        8, 8, 8, 8] ∧
      HasSymmetricPresentation matA4M12K1 := by
  have h1 : IsAdmissible 4 4 matA4M12K1 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 12) (n := 12)
      (s := b64A4M12K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 12) (n := 12) (w := 100)
    (rs := [9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8])
    (cs := [9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8]) (s := b64A4M12K1) (by decide)
  have hsym : HasSymmetricPresentation matA4M12K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 12) (s := b64A4M12K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(4, 12)` (`z = 100`). -/
@[expose] def b64A4M12K2 : String := "/n/PO9/8V3e627lufdpbn/IW"

/-- Section 5 maximal matrix `(4, 12)` (`z = 100`). -/
@[expose] def matA4M12K2 : Matrix (Fin 12) (Fin 12) Bool :=
  decodeBase64Matrix 12 12 b64A4M12K2

/-- Verified Section 5 specification for `matA4M12K2`: `(4, 4)`-admissibility,
weight `100`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_12_2_spec :
    IsAdmissible 4 4 matA4M12K2 ∧ onesCount matA4M12K2 = 100 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M12K2)) = Multiset.ofList [11, 9, 9, 9, 8, 8, 8, 8,
        8, 8, 7, 7] ∧
      Multiset.ofList (List.ofFn (colSum matA4M12K2)) = Multiset.ofList [11, 9, 9, 9, 8, 8, 8, 8,
        8, 8, 7, 7] ∧
      HasSymmetricPresentation matA4M12K2 := by
  have h1 : IsAdmissible 4 4 matA4M12K2 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 12) (n := 12)
      (s := b64A4M12K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 12) (n := 12) (w := 100)
    (rs := [11, 9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 7])
    (cs := [11, 9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 7]) (s := b64A4M12K2) (by decide)
  have hsym : HasSymmetricPresentation matA4M12K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 12) (s := b64A4M12K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(4, 12)` (`2` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_4_12_pairwise_not_iso :
    ([matA4M12K1, matA4M12K2]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA4M12K1, matA4M12K2] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 12) (useTri := false)
      (ss := [b64A4M12K1, b64A4M12K2]) (by decide)

/-- Section 5 Base64 encoding for `(4, 13)` (`z = 117`). -/
@[expose] def b64A4M13 : String := "mr/mr/lr/pq/5q/xa/w6v84v89v8AA=="

/-- Section 5 maximal matrix `(4, 13)` (`z = 117`). -/
@[expose] def matA4M13 : Matrix (Fin 13) (Fin 13) Bool :=
  decodeBase64Matrix 13 13 b64A4M13

/-- Verified Section 5 specification for `matA4M13`: `(4, 4)`-admissibility,
weight `117`, row/column sums, and symmetric-presentation status. -/
theorem mat_4_13_spec :
    IsAdmissible 4 4 matA4M13 ∧ onesCount matA4M13 = 117 ∧
      Multiset.ofList (List.ofFn (rowSum matA4M13)) = Multiset.ofList [9, 9, 9, 9, 9, 9, 9, 9, 9,
        9, 9, 9, 9] ∧
      Multiset.ofList (List.ofFn (colSum matA4M13)) = Multiset.ofList [9, 9, 9, 9, 9, 9, 9, 9, 9,
        9, 9, 9, 9] ∧
      HasSymmetricPresentation matA4M13 := by
  have h1 : IsAdmissible 4 4 matA4M13 :=
    isAdmissible_decodeBase64_of_check (a := 4) (b := 4) (m := 13) (n := 13)
      (s := b64A4M13) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 13) (n := 13) (w := 117)
    (rs := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9])
    (cs := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]) (s := b64A4M13) (by decide)
  have hsym : HasSymmetricPresentation matA4M13 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 13) (s := b64A4M13)
      (p := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

end Papers.arxiv_2203_02283
