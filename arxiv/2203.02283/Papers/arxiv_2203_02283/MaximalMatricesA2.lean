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
# Section 5 Maximal Square Matrices for `a = 2` (`arXiv:2203.02283`)

This module decodes and verifies all 38 maximal square `(0, 1)`-matrices for `z_2(m)` (`2 ≤ m ≤ 24`)
cataloged in Section 5 of Jeremy Tan, *An attack on Zarankiewicz's problem through SAT solving*
(`arXiv:2203.02283`), checking `(2, 2)`-admissibility, total weight, sorted row/column sums,
symmetric-presentation status, and pairwise non-isomorphism within every multi-matrix bucket.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-- Section 5 Base64 encoding for `(2, 2)` (`z = 3`). -/
@[expose] def b64A2M2 : String := "Bw=="

/-- Section 5 maximal matrix `(2, 2)` (`z = 3`). -/
@[expose] def matA2M2 : Matrix (Fin 2) (Fin 2) Bool :=
  decodeBase64Matrix 2 2 b64A2M2

/-- Verified Section 5 specification for `matA2M2`: `(2, 2)`-admissibility,
weight `3`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_2_spec :
    IsAdmissible 2 2 matA2M2 ∧ onesCount matA2M2 = 3 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M2)) = Multiset.ofList [2, 1] ∧
      Multiset.ofList (List.ofFn (colSum matA2M2)) = Multiset.ofList [2, 1] ∧
      HasSymmetricPresentation matA2M2 := by
  have h1 : IsAdmissible 2 2 matA2M2 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 2) (n := 2)
      (s := b64A2M2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 2) (n := 2) (w := 3)
    (rs := [2, 1])
    (cs := [2, 1]) (s := b64A2M2) (by decide)
  have hsym : HasSymmetricPresentation matA2M2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 2) (s := b64A2M2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 3)` (`z = 6`). -/
@[expose] def b64A2M3 : String := "qwE="

/-- Section 5 maximal matrix `(2, 3)` (`z = 6`). -/
@[expose] def matA2M3 : Matrix (Fin 3) (Fin 3) Bool :=
  decodeBase64Matrix 3 3 b64A2M3

/-- Verified Section 5 specification for `matA2M3`: `(2, 2)`-admissibility,
weight `6`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_3_spec :
    IsAdmissible 2 2 matA2M3 ∧ onesCount matA2M3 = 6 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M3)) = Multiset.ofList [2, 2, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M3)) = Multiset.ofList [2, 2, 2] ∧
      HasSymmetricPresentation matA2M3 := by
  have h1 : IsAdmissible 2 2 matA2M3 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 3) (n := 3)
      (s := b64A2M3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 3) (n := 3) (w := 6)
    (rs := [2, 2, 2])
    (cs := [2, 2, 2]) (s := b64A2M3) (by decide)
  have hsym : HasSymmetricPresentation matA2M3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 3) (s := b64A2M3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 4)` (`z = 9`). -/
@[expose] def b64A2M4 : String := "PpU="

/-- Section 5 maximal matrix `(2, 4)` (`z = 9`). -/
@[expose] def matA2M4 : Matrix (Fin 4) (Fin 4) Bool :=
  decodeBase64Matrix 4 4 b64A2M4

/-- Verified Section 5 specification for `matA2M4`: `(2, 2)`-admissibility,
weight `9`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_4_spec :
    IsAdmissible 2 2 matA2M4 ∧ onesCount matA2M4 = 9 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M4)) = Multiset.ofList [3, 2, 2, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M4)) = Multiset.ofList [3, 2, 2, 2] ∧
      HasSymmetricPresentation matA2M4 := by
  have h1 : IsAdmissible 2 2 matA2M4 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 4) (n := 4)
      (s := b64A2M4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 4) (n := 4) (w := 9)
    (rs := [3, 2, 2, 2])
    (cs := [3, 2, 2, 2]) (s := b64A2M4) (by decide)
  have hsym : HasSymmetricPresentation matA2M4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 4) (s := b64A2M4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 5)` (`z = 12`). -/
@[expose] def b64A2M5K1 : String := "zY6oAA=="

/-- Section 5 maximal matrix `(2, 5)` (`z = 12`). -/
@[expose] def matA2M5K1 : Matrix (Fin 5) (Fin 5) Bool :=
  decodeBase64Matrix 5 5 b64A2M5K1

/-- Verified Section 5 specification for `matA2M5K1`: `(2, 2)`-admissibility,
weight `12`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_5_1_spec :
    IsAdmissible 2 2 matA2M5K1 ∧ onesCount matA2M5K1 = 12 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M5K1)) = Multiset.ofList [3, 3, 2, 2, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M5K1)) = Multiset.ofList [3, 3, 2, 2, 2] ∧
      HasSymmetricPresentation matA2M5K1 := by
  have h1 : IsAdmissible 2 2 matA2M5K1 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 5) (n := 5)
      (s := b64A2M5K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 5) (n := 5) (w := 12)
    (rs := [3, 3, 2, 2, 2])
    (cs := [3, 3, 2, 2, 2]) (s := b64A2M5K1) (by decide)
  have hsym : HasSymmetricPresentation matA2M5K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 5) (s := b64A2M5K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 5)` (`z = 12`). -/
@[expose] def b64A2M5K2 : String := "fpQUAQ=="

/-- Section 5 maximal matrix `(2, 5)` (`z = 12`). -/
@[expose] def matA2M5K2 : Matrix (Fin 5) (Fin 5) Bool :=
  decodeBase64Matrix 5 5 b64A2M5K2

/-- Verified Section 5 specification for `matA2M5K2`: `(2, 2)`-admissibility,
weight `12`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_5_2_spec :
    IsAdmissible 2 2 matA2M5K2 ∧ onesCount matA2M5K2 = 12 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M5K2)) = Multiset.ofList [4, 2, 2, 2, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M5K2)) = Multiset.ofList [4, 2, 2, 2, 2] ∧
      HasSymmetricPresentation matA2M5K2 := by
  have h1 : IsAdmissible 2 2 matA2M5K2 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 5) (n := 5)
      (s := b64A2M5K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 5) (n := 5) (w := 12)
    (rs := [4, 2, 2, 2, 2])
    (cs := [4, 2, 2, 2, 2]) (s := b64A2M5K2) (by decide)
  have hsym : HasSymmetricPresentation matA2M5K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 5) (s := b64A2M5K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(2, 5)` (`2` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_2_5_pairwise_not_iso :
    ([matA2M5K1, matA2M5K2]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA2M5K1, matA2M5K2] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 5) (useTri := false)
      (ss := [b64A2M5K1, b64A2M5K2]) (by decide)

/-- Section 5 Base64 encoding for `(2, 6)` (`z = 16`). -/
@[expose] def b64A2M6 : String := "U6lyiQE="

/-- Section 5 maximal matrix `(2, 6)` (`z = 16`). -/
@[expose] def matA2M6 : Matrix (Fin 6) (Fin 6) Bool :=
  decodeBase64Matrix 6 6 b64A2M6

/-- Verified Section 5 specification for `matA2M6`: `(2, 2)`-admissibility,
weight `16`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_6_spec :
    IsAdmissible 2 2 matA2M6 ∧ onesCount matA2M6 = 16 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M6)) = Multiset.ofList [3, 3, 3, 3, 2, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M6)) = Multiset.ofList [3, 3, 3, 3, 2, 2] ∧
      HasSymmetricPresentation matA2M6 := by
  have h1 : IsAdmissible 2 2 matA2M6 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 6) (n := 6)
      (s := b64A2M6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 6) (n := 6) (w := 16)
    (rs := [3, 3, 3, 3, 2, 2])
    (cs := [3, 3, 3, 3, 2, 2]) (s := b64A2M6) (by decide)
  have hsym : HasSymmetricPresentation matA2M6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 6) (s := b64A2M6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 7)` (`z = 21`). -/
@[expose] def b64A2M7 : String := "CwsLGxMXAQ=="

/-- Section 5 maximal matrix `(2, 7)` (`z = 21`). -/
@[expose] def matA2M7 : Matrix (Fin 7) (Fin 7) Bool :=
  decodeBase64Matrix 7 7 b64A2M7

/-- Verified Section 5 specification for `matA2M7`: `(2, 2)`-admissibility,
weight `21`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_7_spec :
    IsAdmissible 2 2 matA2M7 ∧ onesCount matA2M7 = 21 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M7)) = Multiset.ofList [3, 3, 3, 3, 3, 3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M7)) = Multiset.ofList [3, 3, 3, 3, 3, 3, 3] ∧
      HasSymmetricPresentation matA2M7 := by
  have h1 : IsAdmissible 2 2 matA2M7 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 7) (n := 7)
      (s := b64A2M7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 7) (n := 7) (w := 21)
    (rs := [3, 3, 3, 3, 3, 3, 3])
    (cs := [3, 3, 3, 3, 3, 3, 3]) (s := b64A2M7) (by decide)
  have hsym : HasSymmetricPresentation matA2M7 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 7) (s := b64A2M7)
      (p := [0, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 8)` (`z = 24`). -/
@[expose] def b64A2M8K1 : String := "CxYsWLBhwoU="

/-- Section 5 maximal matrix `(2, 8)` (`z = 24`). -/
@[expose] def matA2M8K1 : Matrix (Fin 8) (Fin 8) Bool :=
  decodeBase64Matrix 8 8 b64A2M8K1

/-- Verified Section 5 specification for `matA2M8K1`: `(2, 2)`-admissibility,
weight `24`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_8_1_spec :
    IsAdmissible 2 2 matA2M8K1 ∧ onesCount matA2M8K1 = 24 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M8K1)) = Multiset.ofList [3, 3, 3, 3, 3, 3, 3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M8K1)) = Multiset.ofList [3, 3, 3, 3, 3, 3, 3, 3] ∧
      HasSymmetricPresentation matA2M8K1 := by
  have h1 : IsAdmissible 2 2 matA2M8K1 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 8) (n := 8)
      (s := b64A2M8K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 8) (n := 8) (w := 24)
    (rs := [3, 3, 3, 3, 3, 3, 3, 3])
    (cs := [3, 3, 3, 3, 3, 3, 3, 3]) (s := b64A2M8K1) (by decide)
  have hsym : HasSymmetricPresentation matA2M8K1 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 8) (s := b64A2M8K1)
      (p := [0, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 8)` (`z = 24`). -/
@[expose] def b64A2M8K2 : String := "jhMlSWJUOIE="

/-- Section 5 maximal matrix `(2, 8)` (`z = 24`). -/
@[expose] def matA2M8K2 : Matrix (Fin 8) (Fin 8) Bool :=
  decodeBase64Matrix 8 8 b64A2M8K2

/-- Verified Section 5 specification for `matA2M8K2`: `(2, 2)`-admissibility,
weight `24`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_8_2_spec :
    IsAdmissible 2 2 matA2M8K2 ∧ onesCount matA2M8K2 = 24 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M8K2)) = Multiset.ofList [4, 3, 3, 3, 3, 3, 3, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M8K2)) = Multiset.ofList [4, 3, 3, 3, 3, 3, 3, 2] ∧
      HasSymmetricPresentation matA2M8K2 := by
  have h1 : IsAdmissible 2 2 matA2M8K2 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 8) (n := 8)
      (s := b64A2M8K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 8) (n := 8) (w := 24)
    (rs := [4, 3, 3, 3, 3, 3, 3, 2])
    (cs := [4, 3, 3, 3, 3, 3, 3, 2]) (s := b64A2M8K2) (by decide)
  have hsym : HasSymmetricPresentation matA2M8K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 8) (s := b64A2M8K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 8)` (`z = 24`). -/
@[expose] def b64A2M8K3 : String := "jhMlwWJUOAk="

/-- Section 5 maximal matrix `(2, 8)` (`z = 24`). -/
@[expose] def matA2M8K3 : Matrix (Fin 8) (Fin 8) Bool :=
  decodeBase64Matrix 8 8 b64A2M8K3

/-- Verified Section 5 specification for `matA2M8K3`: `(2, 2)`-admissibility,
weight `24`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_8_3_spec :
    IsAdmissible 2 2 matA2M8K3 ∧ onesCount matA2M8K3 = 24 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M8K3)) = Multiset.ofList [4, 3, 3, 3, 3, 3, 3, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M8K3)) = Multiset.ofList [4, 3, 3, 3, 3, 3, 3, 2] ∧
      HasSymmetricPresentation matA2M8K3 := by
  have h1 : IsAdmissible 2 2 matA2M8K3 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 8) (n := 8)
      (s := b64A2M8K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 8) (n := 8) (w := 24)
    (rs := [4, 3, 3, 3, 3, 3, 3, 2])
    (cs := [4, 3, 3, 3, 3, 3, 3, 2]) (s := b64A2M8K3) (by decide)
  have hsym : HasSymmetricPresentation matA2M8K3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 8) (s := b64A2M8K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(2, 8)` (`3` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_2_8_pairwise_not_iso :
    ([matA2M8K1, matA2M8K2, matA2M8K3]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA2M8K1, matA2M8K2, matA2M8K3] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 8) (useTri := false)
      (ss := [b64A2M8K1, b64A2M8K2, b64A2M8K3]) (by decide)

/-- Section 5 Base64 encoding for `(2, 9)` (`z = 29`). -/
@[expose] def b64A2M9 : String := "PIgfSBIykiIxEgE="

/-- Section 5 maximal matrix `(2, 9)` (`z = 29`). -/
@[expose] def matA2M9 : Matrix (Fin 9) (Fin 9) Bool :=
  decodeBase64Matrix 9 9 b64A2M9

/-- Verified Section 5 specification for `matA2M9`: `(2, 2)`-admissibility,
weight `29`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_9_spec :
    IsAdmissible 2 2 matA2M9 ∧ onesCount matA2M9 = 29 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M9)) = Multiset.ofList [4, 4, 3, 3, 3, 3, 3, 3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M9)) = Multiset.ofList [4, 4, 3, 3, 3, 3, 3, 3, 3] ∧
      HasSymmetricPresentation matA2M9 := by
  have h1 : IsAdmissible 2 2 matA2M9 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 9) (n := 9)
      (s := b64A2M9) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 9) (n := 9) (w := 29)
    (rs := [4, 4, 3, 3, 3, 3, 3, 3, 3])
    (cs := [4, 4, 3, 3, 3, 3, 3, 3, 3]) (s := b64A2M9) (by decide)
  have hsym : HasSymmetricPresentation matA2M9 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 9) (s := b64A2M9) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 10)` (`z = 34`). -/
@[expose] def b64A2M10 : String := "cUhGKtIDFpSIESpwAA=="

/-- Section 5 maximal matrix `(2, 10)` (`z = 34`). -/
@[expose] def matA2M10 : Matrix (Fin 10) (Fin 10) Bool :=
  decodeBase64Matrix 10 10 b64A2M10

/-- Verified Section 5 specification for `matA2M10`: `(2, 2)`-admissibility,
weight `34`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_10_spec :
    IsAdmissible 2 2 matA2M10 ∧ onesCount matA2M10 = 34 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M10)) = Multiset.ofList [4, 4, 4, 4, 3, 3, 3, 3, 3,
        3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M10)) = Multiset.ofList [4, 4, 4, 4, 3, 3, 3, 3, 3,
        3] ∧
      HasSymmetricPresentation matA2M10 := by
  have h1 : IsAdmissible 2 2 matA2M10 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 10) (n := 10)
      (s := b64A2M10) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 10) (n := 10) (w := 34)
    (rs := [4, 4, 4, 4, 3, 3, 3, 3, 3, 3])
    (cs := [4, 4, 4, 4, 3, 3, 3, 3, 3, 3]) (s := b64A2M10) (by decide)
  have hsym : HasSymmetricPresentation matA2M10 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 10) (s := b64A2M10) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 11)` (`z = 39`). -/
@[expose] def b64A2M11 : String := "wyiYQqmIJthkIIQmkBAjAA=="

/-- Section 5 maximal matrix `(2, 11)` (`z = 39`). -/
@[expose] def matA2M11 : Matrix (Fin 11) (Fin 11) Bool :=
  decodeBase64Matrix 11 11 b64A2M11

/-- Verified Section 5 specification for `matA2M11`: `(2, 2)`-admissibility,
weight `39`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_11_spec :
    IsAdmissible 2 2 matA2M11 ∧ onesCount matA2M11 = 39 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M11)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 3, 3, 3,
        3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M11)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 3, 3, 3,
        3, 3] ∧
      HasSymmetricPresentation matA2M11 := by
  have h1 : IsAdmissible 2 2 matA2M11 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 11) (n := 11)
      (s := b64A2M11) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 11) (n := 11) (w := 39)
    (rs := [4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3])
    (cs := [4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3]) (s := b64A2M11) (by decide)
  have hsym : HasSymmetricPresentation matA2M11 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 11) (s := b64A2M11) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 12)` (`z = 45`). -/
@[expose] def b64A2M12 : String := "B5JBYaiIIkWRxIQ0sBIYUsAC"

/-- Section 5 maximal matrix `(2, 12)` (`z = 45`). -/
@[expose] def matA2M12 : Matrix (Fin 12) (Fin 12) Bool :=
  decodeBase64Matrix 12 12 b64A2M12

/-- Verified Section 5 specification for `matA2M12`: `(2, 2)`-admissibility,
weight `45`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_12_spec :
    IsAdmissible 2 2 matA2M12 ∧ onesCount matA2M12 = 45 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M12)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        3, 3, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M12)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        3, 3, 3] ∧
      HasSymmetricPresentation matA2M12 := by
  have h1 : IsAdmissible 2 2 matA2M12 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 12) (n := 12)
      (s := b64A2M12) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 12) (n := 12) (w := 45)
    (rs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3])
    (cs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]) (s := b64A2M12) (by decide)
  have hsym : HasSymmetricPresentation matA2M12 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 12) (s := b64A2M12) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 13)` (`z = 52`). -/
@[expose] def b64A2M13 : String := "ZUAZUAaUAWVAGVAOlAPFQDHQDCQDAQ=="

/-- Section 5 maximal matrix `(2, 13)` (`z = 52`). -/
@[expose] def matA2M13 : Matrix (Fin 13) (Fin 13) Bool :=
  decodeBase64Matrix 13 13 b64A2M13

/-- Verified Section 5 specification for `matA2M13`: `(2, 2)`-admissibility,
weight `52`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_13_spec :
    IsAdmissible 2 2 matA2M13 ∧ onesCount matA2M13 = 52 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M13)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M13)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M13 := by
  have h1 : IsAdmissible 2 2 matA2M13 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 13) (n := 13)
      (s := b64A2M13) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 13) (n := 13) (w := 52)
    (rs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M13) (by decide)
  have hsym : HasSymmetricPresentation matA2M13 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 13) (s := b64A2M13)
      (p := [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 14)` (`z = 56`). -/
@[expose] def b64A2M14 : String := "U4ApwBRgCjAFmAJMAaYBk4BZwChgFHAKCA=="

/-- Section 5 maximal matrix `(2, 14)` (`z = 56`). -/
@[expose] def matA2M14 : Matrix (Fin 14) (Fin 14) Bool :=
  decodeBase64Matrix 14 14 b64A2M14

/-- Verified Section 5 specification for `matA2M14`: `(2, 2)`-admissibility,
weight `56`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_14_spec :
    IsAdmissible 2 2 matA2M14 ∧ onesCount matA2M14 = 56 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M14)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M14)) = Multiset.ofList [4, 4, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M14 := by
  have h1 : IsAdmissible 2 2 matA2M14 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 14)
      (s := b64A2M14) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 14) (n := 14) (w := 56)
    (rs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M14) (by decide)
  have hsym : HasSymmetricPresentation matA2M14 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 14) (s := b64A2M14)
      (p := [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 15)` (`z = 61`). -/
@[expose] def b64A2M15 : String := "PEDgYREhRBQRSUQYJEQJUiAFCSEMDAPhQCgNAAE="

/-- Section 5 maximal matrix `(2, 15)` (`z = 61`). -/
@[expose] def matA2M15 : Matrix (Fin 15) (Fin 15) Bool :=
  decodeBase64Matrix 15 15 b64A2M15

/-- Verified Section 5 specification for `matA2M15`: `(2, 2)`-admissibility,
weight `61`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_15_spec :
    IsAdmissible 2 2 matA2M15 ∧ onesCount matA2M15 = 61 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M15)) = Multiset.ofList [5, 5, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M15)) = Multiset.ofList [5, 5, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 3] ∧
      HasSymmetricPresentation matA2M15 := by
  have h1 : IsAdmissible 2 2 matA2M15 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 15) (n := 15)
      (s := b64A2M15) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 15) (n := 15) (w := 61)
    (rs := [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3])
    (cs := [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]) (s := b64A2M15) (by decide)
  have hsym : HasSymmetricPresentation matA2M15 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 15) (s := b64A2M15) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 16)` (`z = 67`). -/
@[expose] def b64A2M16K1 : String := "+AAQcQgPDRAjARGCgUhBJBYIJESEIkSBCqCCFEJCIJg="

/-- Section 5 maximal matrix `(2, 16)` (`z = 67`). -/
@[expose] def matA2M16K1 : Matrix (Fin 16) (Fin 16) Bool :=
  decodeBase64Matrix 16 16 b64A2M16K1

/-- Verified Section 5 specification for `matA2M16K1`: `(2, 2)`-admissibility,
weight `67`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_16_1_spec :
    IsAdmissible 2 2 matA2M16K1 ∧ onesCount matA2M16K1 = 67 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M16K1)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M16K1)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M16K1 := by
  have h1 : IsAdmissible 2 2 matA2M16K1 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 16) (n := 16)
      (s := b64A2M16K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 16) (n := 16) (w := 67)
    (rs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M16K1) (by decide)
  have hsym : HasSymmetricPresentation matA2M16K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 16) (s := b64A2M16K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 16)` (`z = 67`). -/
@[expose] def b64A2M16K2 : String := "+AAIDwjwDwARESEiQUSBiBJCIoFCGIIkFIQkSEQhhBI="

/-- Section 5 maximal matrix `(2, 16)` (`z = 67`). -/
@[expose] def matA2M16K2 : Matrix (Fin 16) (Fin 16) Bool :=
  decodeBase64Matrix 16 16 b64A2M16K2

/-- Verified Section 5 specification for `matA2M16K2`: `(2, 2)`-admissibility,
weight `67`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_16_2_spec :
    IsAdmissible 2 2 matA2M16K2 ∧ onesCount matA2M16K2 = 67 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M16K2)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M16K2)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M16K2 := by
  have h1 : IsAdmissible 2 2 matA2M16K2 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 16) (n := 16)
      (s := b64A2M16K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 16) (n := 16) (w := 67)
    (rs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M16K2) (by decide)
  have hsym : HasSymmetricPresentation matA2M16K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 16) (s := b64A2M16K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 16)` (`z = 67`). -/
@[expose] def b64A2M16K3 : String := "+AAIDwjwDwAREUFEISKBiBIoQhIihIJBFIJEISRIhBQ="

/-- Section 5 maximal matrix `(2, 16)` (`z = 67`). -/
@[expose] def matA2M16K3 : Matrix (Fin 16) (Fin 16) Bool :=
  decodeBase64Matrix 16 16 b64A2M16K3

/-- Verified Section 5 specification for `matA2M16K3`: `(2, 2)`-admissibility,
weight `67`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_16_3_spec :
    IsAdmissible 2 2 matA2M16K3 ∧ onesCount matA2M16K3 = 67 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M16K3)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M16K3)) = Multiset.ofList [5, 5, 5, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M16K3 := by
  have h1 : IsAdmissible 2 2 matA2M16K3 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 16) (n := 16)
      (s := b64A2M16K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 16) (n := 16) (w := 67)
    (rs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M16K3) (by decide)
  have hsym : HasSymmetricPresentation matA2M16K3 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 16) (s := b64A2M16K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 16)` (`z = 67`). -/
@[expose] def b64A2M16K4 : String := "cYCCg5AcIGUFCYkgAVImEBpAQigMhBQixEAoCkgRAwQ="

/-- Section 5 maximal matrix `(2, 16)` (`z = 67`). -/
@[expose] def matA2M16K4 : Matrix (Fin 16) (Fin 16) Bool :=
  decodeBase64Matrix 16 16 b64A2M16K4

/-- Verified Section 5 specification for `matA2M16K4`: `(2, 2)`-admissibility,
weight `67`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_16_4_spec :
    IsAdmissible 2 2 matA2M16K4 ∧ onesCount matA2M16K4 = 67 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M16K4)) = Multiset.ofList [5, 5, 5, 5, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M16K4)) = Multiset.ofList [5, 5, 5, 5, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 3] ∧
      HasSymmetricPresentation matA2M16K4 := by
  have h1 : IsAdmissible 2 2 matA2M16K4 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 16) (n := 16)
      (s := b64A2M16K4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 16) (n := 16) (w := 67)
    (rs := [5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3])
    (cs := [5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]) (s := b64A2M16K4) (by decide)
  have hsym : HasSymmetricPresentation matA2M16K4 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 16) (s := b64A2M16K4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(2, 16)` (`4` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_2_16_pairwise_not_iso :
    ([matA2M16K1, matA2M16K2, matA2M16K3, matA2M16K4]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA2M16K1, matA2M16K2, matA2M16K3, matA2M16K4] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 16) (useTri := true)
      (ss := [b64A2M16K1, b64A2M16K2, b64A2M16K3, b64A2M16K4]) (by decide)

/-- Section 5 Base64 encoding for `(2, 17)` (`z = 74`). -/
@[expose] def b64A2M17 : String := "wQOEOBCSQUgFIRMM+AiIAkgJBCOQGARUECIJiAsAiQJUCDAFAA=="

/-- Section 5 maximal matrix `(2, 17)` (`z = 74`). -/
@[expose] def matA2M17 : Matrix (Fin 17) (Fin 17) Bool :=
  decodeBase64Matrix 17 17 b64A2M17

/-- Verified Section 5 specification for `matA2M17`: `(2, 2)`-admissibility,
weight `74`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_17_spec :
    IsAdmissible 2 2 matA2M17 ∧ onesCount matA2M17 = 74 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M17)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M17)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M17 := by
  have h1 : IsAdmissible 2 2 matA2M17 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 17) (n := 17)
      (s := b64A2M17) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 17) (n := 17) (w := 74)
    (rs := [5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M17) (by decide)
  have hsym : HasSymmetricPresentation matA2M17 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 17) (s := b64A2M17) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 18)` (`z = 81`). -/
@[expose] def b64A2M18 : String := "Aw4UwGEAOIYkKCTBIAlMDNCIgBklAhgFUEggCkFIgiAGARMCFAWQCgA="

/-- Section 5 maximal matrix `(2, 18)` (`z = 81`). -/
@[expose] def matA2M18 : Matrix (Fin 18) (Fin 18) Bool :=
  decodeBase64Matrix 18 18 b64A2M18

/-- Verified Section 5 specification for `matA2M18`: `(2, 2)`-admissibility,
weight `81`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_18_spec :
    IsAdmissible 2 2 matA2M18 ∧ onesCount matA2M18 = 81 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M18)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        4, 4, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M18)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        4, 4, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M18 := by
  have h1 : IsAdmissible 2 2 matA2M18 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 18) (n := 18)
      (s := b64A2M18) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 18) (n := 18) (w := 81)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M18) (by decide)
  have hsym : HasSymmetricPresentation matA2M18 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 18) (s := b64A2M18) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 19)` (`z = 88`). -/
@[expose] def b64A2M19 : String :=
  "BzDIAEYYwESBKDAYBoISJAlRQlARhEQJCCeAzBBYgAAFKiFAgkA0AiAGBEoI" ++
  "AA=="

/-- Section 5 maximal matrix `(2, 19)` (`z = 88`). -/
@[expose] def matA2M19 : Matrix (Fin 19) (Fin 19) Bool :=
  decodeBase64Matrix 19 19 b64A2M19

/-- Verified Section 5 specification for `matA2M19`: `(2, 2)`-admissibility,
weight `88`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_19_spec :
    IsAdmissible 2 2 matA2M19 ∧ onesCount matA2M19 = 88 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M19)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 4, 4, 4, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M19)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 4, 4, 4, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M19 := by
  have h1 : IsAdmissible 2 2 matA2M19 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 19) (n := 19)
      (s := b64A2M19) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 19) (n := 19) (w := 88)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4]) (s := b64A2M19) (by decide)
  have hsym : HasSymmetricPresentation matA2M19 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 19) (s := b64A2M19) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 20)` (`z = 96`). -/
@[expose] def b64A2M20 : String :=
  "DwARByCBAxTAgZIgKEJEAolCAUlEQUhgIiiCiIRCiFACoRQgMQFMGAHgICQB" ++
  "pAiAUQA="

/-- Section 5 maximal matrix `(2, 20)` (`z = 96`). -/
@[expose] def matA2M20 : Matrix (Fin 20) (Fin 20) Bool :=
  decodeBase64Matrix 20 20 b64A2M20

/-- Verified Section 5 specification for `matA2M20`: `(2, 2)`-admissibility,
weight `96`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_20_spec :
    IsAdmissible 2 2 matA2M20 ∧ onesCount matA2M20 = 96 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M20)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M20)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4] ∧
      HasSymmetricPresentation matA2M20 := by
  have h1 : IsAdmissible 2 2 matA2M20 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 20) (n := 20)
      (s := b64A2M20) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 20) (n := 20) (w := 96)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4,
      4]) (s := b64A2M20) (by decide)
  have hsym : HasSymmetricPresentation matA2M20 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 20) (s := b64A2M20) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 21)` (`z = 105`). -/
@[expose] def b64A2M21 : String :=
  "GQpAhgKQoQBkKAAZCkCGApChAGQoABkKQIYGkCEBZFgAGRRABgWQQQFkUAA5" ++
  "FEAOBRBDAcRQAAE="

/-- Section 5 maximal matrix `(2, 21)` (`z = 105`). -/
@[expose] def matA2M21 : Matrix (Fin 21) (Fin 21) Bool :=
  decodeBase64Matrix 21 21 b64A2M21

/-- Verified Section 5 specification for `matA2M21`: `(2, 2)`-admissibility,
weight `105`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_21_spec :
    IsAdmissible 2 2 matA2M21 ∧ onesCount matA2M21 = 105 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M21)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      Multiset.ofList (List.ofFn (colSum matA2M21)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      HasSymmetricPresentation matA2M21 := by
  have h1 : IsAdmissible 2 2 matA2M21 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 21) (n := 21)
      (s := b64A2M21) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 21) (n := 21) (w := 105)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5]) (s := b64A2M21) (by decide)
  have hsym : HasSymmetricPresentation matA2M21 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 21) (s := b64A2M21)
      (p := [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
        1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K1 : String :=
  "fgDAAABQOAAkcAAR4EAIwBEEgBOQJASQJAGShAhCIQgqCEEhJIEIIRFBJDCg" ++
  "UAiICghSCAEjBkBGBFCMAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K1 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K1

/-- Verified Section 5 specification for `matA2M22K1`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_1_spec :
    IsAdmissible 2 2 matA2M22K1 ∧ onesCount matA2M22K1 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K1)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K1)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      HasSymmetricPresentation matA2M22K1 := by
  have h1 : IsAdmissible 2 2 matA2M22K1 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K1) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      2]) (s := b64A2M22K1) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K1 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K1) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K2 : String :=
  "fgBAAQAwOAAkcAAR4EAIwBEEgBOQJARIEgEkiQgYIQQxCCIiJIQCkRBCGFCg" ++
  "RCBIDASiiACjEECFApBUAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K2 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K2

/-- Verified Section 5 specification for `matA2M22K2`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_2_spec :
    IsAdmissible 2 2 matA2M22K2 ∧ onesCount matA2M22K2 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K2)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K2)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      HasSymmetricPresentation matA2M22K2 := by
  have h1 : IsAdmissible 2 2 matA2M22K2 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K2) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      2]) (s := b64A2M22K2) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K2 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K2) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K3 : String :=
  "fgBAAQAwOAAkcAAR4EAIwBEEgAuQJAJIEgEkiQioIASFCCIUJEQEkcBAGIig" ++
  "KCBIIQQihQATEUAxApBiAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`) (no symmetric presentation). -/
@[expose] def matA2M22K3 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K3

/-- Verified Section 5 specification for `matA2M22K3`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_3_spec :
    IsAdmissible 2 2 matA2M22K3 ∧ onesCount matA2M22K3 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K3)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K3)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      ¬ HasSymmetricPresentation matA2M22K3 := by
  have h1 : IsAdmissible 2 2 matA2M22K3 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K3) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K3) (by decide)
  have hns : ¬ HasSymmetricPresentation matA2M22K3 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 22) (s := b64A2M22K3) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K4 : String :=
  "fgDAAABQOAAkcAAR4EAIwBEEgAuQJAJIEgEkiQhCIQQqCEIhJIEIERFBKDCg" ++
  "UAhICghiCAEjBkBFBJCMAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`) (no symmetric presentation). -/
@[expose] def matA2M22K4 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K4

/-- Verified Section 5 specification for `matA2M22K4`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_4_spec :
    IsAdmissible 2 2 matA2M22K4 ∧ onesCount matA2M22K4 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K4)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K4)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      ¬ HasSymmetricPresentation matA2M22K4 := by
  have h1 : IsAdmissible 2 2 matA2M22K4 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K4) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K4) (by decide)
  have hns : ¬ HasSymmetricPresentation matA2M22K4 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 22) (s := b64A2M22K4) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K5 : String :=
  "fgDAYABQIAAkcAAR4EAIwBEEgAsgSQIkCQEkiRDEIIKICIIRREIISUBBSCgg" ++
  "MRAoIgJiBAIVCsBQAZAKAQ=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K5 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K5

/-- Verified Section 5 specification for `matA2M22K5`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_5_spec :
    IsAdmissible 2 2 matA2M22K5 ∧ onesCount matA2M22K5 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K5)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K5)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      HasSymmetricPresentation matA2M22K5 := by
  have h1 : IsAdmissible 2 2 matA2M22K5 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K5) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K5) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K5 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K5) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K6 : String :=
  "fgBAYQAwIAAkcAAR4EAIwBEEgAsgSQIkCQEkiRDEIIKICIIRREIISUBBSCgg" ++
  "MRAoIgJiBAIVCsBQAZAKAQ=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K6 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K6

/-- Verified Section 5 specification for `matA2M22K6`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_6_spec :
    IsAdmissible 2 2 matA2M22K6 ∧ onesCount matA2M22K6 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K6)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K6)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      HasSymmetricPresentation matA2M22K6 := by
  have h1 : IsAdmissible 2 2 matA2M22K6 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K6) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K6) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K6 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K6) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K7 : String :=
  "fgBAYgAwIAAUcAAR4EAIwBEEgAuCJAJBEoEgiUAiIiAxCJARJAEFkRBCSCig" ++
  "UCBIIQKiAgEjCkAxBJBRAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`) (no symmetric presentation). -/
@[expose] def matA2M22K7 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K7

/-- Verified Section 5 specification for `matA2M22K7`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_7_spec :
    IsAdmissible 2 2 matA2M22K7 ∧ onesCount matA2M22K7 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K7)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K7)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      ¬ HasSymmetricPresentation matA2M22K7 := by
  have h1 : IsAdmissible 2 2 matA2M22K7 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K7) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K7) (by decide)
  have hns : ¬ HasSymmetricPresentation matA2M22K7 :=
    not_hasSymmetricPresentation_decodeBase64_of_check (m := 22) (s := b64A2M22K7) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hns⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K8 : String :=
  "fgBAYgBQIAAMcAAR4EAQAB4CcAiCJAJCEkEgiYCoIBCFCDAUJIQIkRBBGDDA" ++
  "SARQiQAkGYASQiBRCIgKCA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K8 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K8

/-- Verified Section 5 specification for `matA2M22K8`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_8_spec :
    IsAdmissible 2 2 matA2M22K8 ∧ onesCount matA2M22K8 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K8)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K8)) = Multiset.ofList [6, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3] ∧
      HasSymmetricPresentation matA2M22K8 := by
  have h1 : IsAdmissible 2 2 matA2M22K8 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K8) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3])
    (cs := [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      3]) (s := b64A2M22K8) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K8 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K8) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K9 : String :=
  "DgDAHACQwAEUDgAC5IAAwiEAgSMERohADIKISAGSkABJRIAkhAEFkQRCQgqg" ++
  "BCGIIgISQwAVKMAoEJBUAA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K9 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K9

/-- Verified Section 5 specification for `matA2M22K9`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_9_spec :
    IsAdmissible 2 2 matA2M22K9 ∧ onesCount matA2M22K9 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K9)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K9)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] ∧
      HasSymmetricPresentation matA2M22K9 := by
  have h1 : IsAdmissible 2 2 matA2M22K9 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K9) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      3]) (s := b64A2M22K9) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K9 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K9) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 22)` (`z = 108`). -/
@[expose] def b64A2M22K10 : String :=
  "HQCAGQAwOACEcABB4IACwCEBgBOQJASQJAGShIiIIBiBCDEQJFQAoUJAFAqg" ++
  "ICKIYAQSxAATUEASClBCCA=="

/-- Section 5 maximal matrix `(2, 22)` (`z = 108`). -/
@[expose] def matA2M22K10 : Matrix (Fin 22) (Fin 22) Bool :=
  decodeBase64Matrix 22 22 b64A2M22K10

/-- Verified Section 5 specification for `matA2M22K10`: `(2, 2)`-admissibility,
weight `108`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_22_10_spec :
    IsAdmissible 2 2 matA2M22K10 ∧ onesCount matA2M22K10 = 108 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M22K10)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M22K10)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4] ∧
      HasSymmetricPresentation matA2M22K10 := by
  have h1 : IsAdmissible 2 2 matA2M22K10 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 22) (n := 22)
      (s := b64A2M22K10) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 22) (n := 22) (w := 108)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      4]) (s := b64A2M22K10) (by decide)
  have hsym : HasSymmetricPresentation matA2M22K10 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 22) (s := b64A2M22K10) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 bucket `(2, 22)` (`10` matrices): all pairs are
non-isomorphic (including matrix transpose). -/
theorem bucket_2_22_pairwise_not_iso :
    ([matA2M22K1, matA2M22K2, matA2M22K3, matA2M22K4, matA2M22K5, matA2M22K6, matA2M22K7,
      matA2M22K8, matA2M22K9, matA2M22K10]).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  simpa only [List.map, matA2M22K1, matA2M22K2, matA2M22K3, matA2M22K4, matA2M22K5, matA2M22K6,
      matA2M22K7, matA2M22K8, matA2M22K9, matA2M22K10] using
    pairwise_not_matrixIso_decodeBase64_of_check (m := 22) (useTri := false)
      (ss := [b64A2M22K1, b64A2M22K2, b64A2M22K3, b64A2M22K4, b64A2M22K5, b64A2M22K6, b64A2M22K7,
        b64A2M22K8, b64A2M22K9, b64A2M22K10]) (by decide)

/-- Section 5 Base64 encoding for `(2, 23)` (`z = 115`). -/
@[expose] def b64A2M23 : String :=
  "C0EAC0EAC0EAC0EAC0EAC0EAC0EAC0EAC8EAC4EAC4EAC4EAC4EAC4EAC4MA" ++
  "C4IAC4IAC4IAC4IAG4IAE4IAF4IAAQ=="

/-- Section 5 maximal matrix `(2, 23)` (`z = 115`). -/
@[expose] def matA2M23 : Matrix (Fin 23) (Fin 23) Bool :=
  decodeBase64Matrix 23 23 b64A2M23

/-- Verified Section 5 specification for `matA2M23`: `(2, 2)`-admissibility,
weight `115`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_23_spec :
    IsAdmissible 2 2 matA2M23 ∧ onesCount matA2M23 = 115 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M23)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      Multiset.ofList (List.ofFn (colSum matA2M23)) = Multiset.ofList [5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      HasSymmetricPresentation matA2M23 := by
  have h1 : IsAdmissible 2 2 matA2M23 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 23) (n := 23)
      (s := b64A2M23) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 23) (n := 23) (w := 115)
    (rs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5])
    (cs := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      5]) (s := b64A2M23) (by decide)
  have hsym : HasSymmetricPresentation matA2M23 :=
    hasSymmetricPresentation_decodeBase64_of_rowPerm (m := 23) (s := b64A2M23)
      (p := [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
        1]) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

/-- Section 5 Base64 encoding for `(2, 24)` (`z = 122`). -/
@[expose] def b64A2M24 : String :=
  "8AFAEB6AIOCBACJOA0RARQCCIQgUAQMhgZAIigCEEoAiQggJAjEQDBBBFEAY" ++
  "BIUEhCggKAQoSIIQCEkCQFAkgAQTGSAAJgIA"

/-- Section 5 maximal matrix `(2, 24)` (`z = 122`). -/
@[expose] def matA2M24 : Matrix (Fin 24) (Fin 24) Bool :=
  decodeBase64Matrix 24 24 b64A2M24

/-- Verified Section 5 specification for `matA2M24`: `(2, 2)`-admissibility,
weight `122`, row/column sums, and symmetric-presentation status. -/
theorem mat_2_24_spec :
    IsAdmissible 2 2 matA2M24 ∧ onesCount matA2M24 = 122 ∧
      Multiset.ofList (List.ofFn (rowSum matA2M24)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4] ∧
      Multiset.ofList (List.ofFn (colSum matA2M24)) = Multiset.ofList [6, 6, 6, 6, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4] ∧
      HasSymmetricPresentation matA2M24 := by
  have h1 : IsAdmissible 2 2 matA2M24 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 24) (n := 24)
      (s := b64A2M24) (by decide)
  have h2 := weight_and_sums_decodeBase64_of_check (m := 24) (n := 24) (w := 122)
    (rs := [6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4])
    (cs := [6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
      4]) (s := b64A2M24) (by decide)
  have hsym : HasSymmetricPresentation matA2M24 :=
    hasSymmetricPresentation_decodeBase64_of_symEq (m := 24) (s := b64A2M24) (by decide)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2, hsym⟩

end Papers.arxiv_2203_02283
