module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "Complementarity Problem
   With Nekrasov $Z$ tensor", arXiv:2212.13444, https://arxiv.org/abs/2212.13444. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13444.Preliminaries

/-!
# Nekrasov Z-Tensors, Diagonal Scaling, Decomposition, and TCP Solubility

Formalization of Section 3 of R. Deb and A. K. Das, *Complementarity Problem With Nekrasov $Z$
tensor* (`arXiv:2212.13444`): Nekrasov $Z$-tensors, the order-4 dimension-4 benchmark example,
inclusion of even-order positive-diagonal Nekrasov $Z$-tensors inside $P$-tensors, explicit
diagonal scaling to weak diagonal dominance, the rowwise decomposition $T = B^+ + C$, TCP
solubility, and joint non-vacuity verification across all main theorems.

## Main declarations

* `def3_1_isNekrasovZTensor_iff`
* Benchmark example and erratum: `example3_1Tensor`, `example3_1_offDiagRowNormSum`,
  `example3_1_not_diag_dominant`, `example3_1_nekrasovLambda`, `example3_1_isNekrasovZTensor`,
  `example3_1_isPTensor`, `example3_1_tcpSolutionSet`, `erratum2_example3_1_lambda2_ne`
* Main theorems and decomposition: `thm3_1_isNekrasovZTensor_isPTensor`,
  `thm3_1_general_isNekrasovTensor_isPTensor`, `thm3_2_nekrasovZTensor_scaleTail`,
  `thm3_2_nekrasovZTensor_shaoProd`, `decomposition_bPlus_add_cNonneg`,
  `rowSubtensor_bPlus_apply`, `rowSubtensor_cNonneg_apply`, `rowMaxOffDiag_apply_eq`,
  `prop3_1_isZTensor_bPlus_and_isNonneg_cNonneg`, `remark3_1_bPlus_isNekrasovZTensor`,
  `remark3_2_bPlus_class_contains_nekrasovZTensor`, `remark3_3_nekrasovZTensor_tcpSolutionSet`,
  `example3_1_satisfies_main_theorems`

## Source correspondence

* `main.tex` (`arXiv:2212.13444`), Section 3 (lines 401–511):
  - Definition 3.1 -> `def3_1_isNekrasovZTensor_iff`
  - Example 3.1 -> `example3_1Tensor`,
    `example3_1_offDiagRowNormSum`, `example3_1_not_diag_dominant`, `example3_1_nekrasovLambda`,
    `example3_1_isNekrasovZTensor`, `example3_1_isPTensor`, `example3_1_tcpSolutionSet`
  - Theorem 3.1 -> `thm3_1_isNekrasovZTensor_isPTensor`
  - Theorem 3.2 -> `thm3_2_nekrasovZTensor_scaleTail`, `thm3_2_nekrasovZTensor_shaoProd`
  - Equations `\label{decomposition equation}`–`\label{law for r_i^+}` ->
    `decomposition_bPlus_add_cNonneg`, `rowSubtensor_bPlus_apply`, `rowSubtensor_cNonneg_apply`,
    `rowMaxOffDiag_apply_eq`
  - Proposition 3.1 -> `prop3_1_isZTensor_bPlus_and_isNonneg_cNonneg`
  - Remarks 3.1–3.3 -> `remark3_1_bPlus_isNekrasovZTensor`,
    `remark3_2_bPlus_class_contains_nekrasovZTensor`, `remark3_3_nekrasovZTensor_tcpSolutionSet`
-/

@[expose] public section

namespace Papers.arxiv_2212_13444

/-! ### Section 1: Nekrasov Z-Tensors and Example 3.1 -/

section DefinitionAndExample

/-- Definition 3.1: A real cubic tensor `A` is a Nekrasov $Z$-tensor iff it is both a Nekrasov
tensor and a $Z$-tensor. -/
theorem def3_1_isNekrasovZTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsNekrasovZTensor ↔ A.IsNekrasovTensor ∧ A.IsZTensor :=
  CubicTensor.isNekrasovZTensor_iff A

/-- The order-4, dimension-4 benchmark tensor `ℬ` from Example 3.1 (`0`-indexed `0..3` matching
paper indices `1..4`). -/
def example3_1Tensor : CubicTensor 4 4 ℝ :=
  fun idx ↦
    match idx 0, idx 1, idx 2, idx 3 with
    | 0, 0, 0, 0 => 8
    | 1, 1, 1, 1 => 3.8
    | 2, 2, 2, 2 => 3
    | 3, 3, 3, 3 => 10
    | 0, 0, 0, 1 => -1
    | 1, 0, 0, 0 => -1
    | 0, 1, 0, 0 => -1
    | 0, 0, 1, 0 => -1
    | 2, 1, 1, 1 => -1
    | 1, 2, 1, 1 => -1
    | 1, 1, 2, 1 => -1
    | 1, 1, 1, 2 => -1
    | 3, 3, 3, 0 => -3
    | 3, 3, 0, 3 => -3
    | 3, 0, 3, 3 => -3
    | 0, 3, 3, 3 => -3
    | _, _, _, _ => 0

private lemma example3_1Tensor_diag :
    example3_1Tensor (fun _ ↦ 0) = 8 ∧
      example3_1Tensor (fun _ ↦ 1) = (19 / 5 : ℝ) ∧
      example3_1Tensor (fun _ ↦ 2) = 3 ∧
      example3_1Tensor (fun _ ↦ 3) = 10 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  change (3.8 : ℝ) = 19 / 5
  norm_num

private lemma example3_1Tensor_offDiag_row0 (idx : Fin 4 → Fin 4)
    (h0 : idx 0 = 0) (hne : idx ≠ fun _ ↦ 0)
    (hnot : idx ∉ ({![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 3, 3, 3]} :
      Finset (Fin 4 → Fin 4))) :
    example3_1Tensor idx = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  have hne0 : idx ≠ ![0, 0, 0, 0] := fun h ↦
    hne (funext fun k ↦ by fin_cases k <;> simp [h])
  have h1' : ¬ (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1) := by
    rintro ⟨a, b, c, d⟩; exact h1 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h2' : ¬ (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 0) := by
    rintro ⟨a, b, c, d⟩; exact h2 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h3' : ¬ (idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 0 ∧ idx 3 = 0) := by
    rintro ⟨a, b, c, d⟩; exact h3 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h4' : ¬ (idx 0 = 0 ∧ idx 1 = 3 ∧ idx 2 = 3 ∧ idx 3 = 3) := by
    rintro ⟨a, b, c, d⟩; exact h4 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h0' : ¬ (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0) := by
    rintro ⟨a, b, c, d⟩; exact hne0 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  rcases Fin.eq_zero_or_eq_succ (idx 0) with hx0 | ⟨a, ha⟩
  · dsimp only [example3_1Tensor]
    rw [h0]
    match h1v : idx 1, h2v : idx 2, h3v : idx 3 with
    | 0, 0, 0 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h0'
    | 0, 0, 1 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h1'
    | 0, 1, 0 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h2'
    | 1, 0, 0 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h3'
    | 3, 3, 3 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h4'
    | 0, 0, 2 | 0, 0, 3 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 2, _ | 0, 3, _
    | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 1, _ | 1, 2, _ | 1, 3, _
    | 2, _, _ | 3, 0, _ | 3, 1, _ | 3, 2, _ | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 => rfl
  · exfalso; rw [h0] at ha; exact Fin.succ_ne_zero a ha.symm

private lemma example3_1Tensor_offDiag_row1 (idx : Fin 4 → Fin 4)
    (h0 : idx 0 = 1) (hne : idx ≠ fun _ ↦ 1)
    (hnot : idx ∉ ({![1, 0, 0, 0], ![1, 2, 1, 1], ![1, 1, 2, 1], ![1, 1, 1, 2]} :
      Finset (Fin 4 → Fin 4))) :
    example3_1Tensor idx = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  have hne1 : idx ≠ ![1, 1, 1, 1] := fun h ↦
    hne (funext fun k ↦ by fin_cases k <;> simp [h])
  have h0' : ¬ (idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1) := by
    rintro ⟨a, b, c, d⟩; exact hne1 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h1' : ¬ (idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0) := by
    rintro ⟨a, b, c, d⟩; exact h1 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h2' : ¬ (idx 0 = 1 ∧ idx 1 = 2 ∧ idx 2 = 1 ∧ idx 3 = 1) := by
    rintro ⟨a, b, c, d⟩; exact h2 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h3' : ¬ (idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 2 ∧ idx 3 = 1) := by
    rintro ⟨a, b, c, d⟩; exact h3 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h4' : ¬ (idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 2) := by
    rintro ⟨a, b, c, d⟩; exact h4 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  dsimp only [example3_1Tensor]
  rw [h0]
  match h1v : idx 1, h2v : idx 2, h3v : idx 3 with
  | 0, 0, 0 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h1'
  | 1, 1, 1 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h0'
  | 2, 1, 1 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h2'
  | 1, 2, 1 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h3'
  | 1, 1, 2 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h4'
  | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 1, _ | 0, 2, _ | 0, 3, _
  | 1, 0, _ | 1, 1, 0 | 1, 1, 3 | 1, 2, 0 | 1, 2, 2 | 1, 2, 3 | 1, 3, _
  | 2, 0, _ | 2, 1, 0 | 2, 1, 2 | 2, 1, 3 | 2, 2, _ | 2, 3, _ | 3, _, _ => rfl

private lemma example3_1Tensor_offDiag_row2 (idx : Fin 4 → Fin 4)
    (h0 : idx 0 = 2) (hne : idx ≠ fun _ ↦ 2)
    (hnot : idx ≠ ![2, 1, 1, 1]) :
    example3_1Tensor idx = 0 := by
  have hne2 : idx ≠ ![2, 2, 2, 2] := fun h ↦
    hne (funext fun k ↦ by fin_cases k <;> simp [h])
  have h0' : ¬ (idx 0 = 2 ∧ idx 1 = 2 ∧ idx 2 = 2 ∧ idx 3 = 2) := by
    rintro ⟨a, b, c, d⟩; exact hne2 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h1' : ¬ (idx 0 = 2 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1) := by
    rintro ⟨a, b, c, d⟩; exact hnot (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  dsimp only [example3_1Tensor]
  rw [h0]
  match h1v : idx 1, h2v : idx 2, h3v : idx 3 with
  | 1, 1, 1 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h1'
  | 2, 2, 2 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h0'
  | 0, _, _ | 1, 0, _ | 1, 1, 0 | 1, 1, 2 | 1, 1, 3 | 1, 2, _ | 1, 3, _
  | 2, 0, _ | 2, 1, _ | 2, 2, 0 | 2, 2, 1 | 2, 2, 3 | 2, 3, _ | 3, _, _ => rfl

private lemma example3_1Tensor_offDiag_row3 (idx : Fin 4 → Fin 4)
    (h0 : idx 0 = 3) (hne : idx ≠ fun _ ↦ 3)
    (hnot : idx ∉ ({![3, 3, 3, 0], ![3, 3, 0, 3], ![3, 0, 3, 3]} : Finset (Fin 4 → Fin 4))) :
    example3_1Tensor idx = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h1, h2, h3⟩
  have hne3 : idx ≠ ![3, 3, 3, 3] := fun h ↦
    hne (funext fun k ↦ by fin_cases k <;> simp [h])
  have h0' : ¬ (idx 0 = 3 ∧ idx 1 = 3 ∧ idx 2 = 3 ∧ idx 3 = 3) := by
    rintro ⟨a, b, c, d⟩; exact hne3 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h1' : ¬ (idx 0 = 3 ∧ idx 1 = 3 ∧ idx 2 = 3 ∧ idx 3 = 0) := by
    rintro ⟨a, b, c, d⟩; exact h1 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h2' : ¬ (idx 0 = 3 ∧ idx 1 = 3 ∧ idx 2 = 0 ∧ idx 3 = 3) := by
    rintro ⟨a, b, c, d⟩; exact h2 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  have h3' : ¬ (idx 0 = 3 ∧ idx 1 = 0 ∧ idx 2 = 3 ∧ idx 3 = 3) := by
    rintro ⟨a, b, c, d⟩; exact h3 (funext fun k ↦ by fin_cases k <;> simp [a, b, c, d])
  dsimp only [example3_1Tensor]
  rw [h0]
  match h1v : idx 1, h2v : idx 2, h3v : idx 3 with
  | 3, 3, 3 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h0'
  | 3, 3, 0 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h1'
  | 3, 0, 3 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h2'
  | 0, 3, 3 => exact absurd ⟨h0, h1v, h2v, h3v⟩ h3'
  | 0, 0, _ | 0, 1, _ | 0, 2, _ | 0, 3, 0 | 0, 3, 1 | 0, 3, 2
  | 1, _, _ | 2, _, _ | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 1, _ | 3, 2, _
  | 3, 3, 1 | 3, 3, 2 => rfl

/-- Exact off-diagonal row norm sums of `example3_1Tensor`: `R_0 = 6`, `R_1 = 4`, `R_2 = 1`,
`R_3 = 9`. -/
theorem example3_1_offDiagRowNormSum :
    example3_1Tensor.offDiagRowNormSum 0 = 6 ∧
      example3_1Tensor.offDiagRowNormSum 1 = 4 ∧
      example3_1Tensor.offDiagRowNormSum 2 = 1 ∧
      example3_1Tensor.offDiagRowNormSum 3 = 9 := by
  have hpos : 0 < (4 : ℕ) := by decide
  have hr0 : example3_1Tensor.offDiagRowNormSum 0 = 6 := by
    rw [CubicTensor.offDiagRowNormSum_apply_of_pos hpos]
    let S : Finset (Fin 4 → Fin 4) :=
      {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 3, 3, 3]}
    rw [← Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ by
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row0 idx h.1 h.2 hnot, norm_zero]
      · rfl]
    have h12 : (![0, 0, 0, 1] : Fin 4 → Fin 4) ∉
        ({![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 3, 3, 3]} : Finset _) := by decide
    have h23 : (![0, 0, 1, 0] : Fin 4 → Fin 4) ∉
        ({![0, 1, 0, 0], ![0, 3, 3, 3]} : Finset _) := by decide
    have h34 : (![0, 1, 0, 0] : Fin 4 → Fin 4) ∉ ({![0, 3, 3, 3]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
      Finset.sum_singleton]
    have c1 : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
    have n1 : (![0, 0, 0, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 0 := by decide
    have n2 : (![0, 0, 1, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 0 := by decide
    have n3 : (![0, 1, 0, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 0 := by decide
    have n4 : (![0, 3, 3, 3] : Fin 4 → Fin 4) ≠ fun _ ↦ 0 := by decide
    simp [c1, n1, n2, n3, n4, example3_1Tensor]
    norm_num
  have hr1 : example3_1Tensor.offDiagRowNormSum 1 = 4 := by
    rw [CubicTensor.offDiagRowNormSum_apply_of_pos hpos]
    let S : Finset (Fin 4 → Fin 4) :=
      {![1, 0, 0, 0], ![1, 2, 1, 1], ![1, 1, 2, 1], ![1, 1, 1, 2]}
    rw [← Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ by
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row1 idx h.1 h.2 hnot, norm_zero]
      · rfl]
    have h12 : (![1, 0, 0, 0] : Fin 4 → Fin 4) ∉
        ({![1, 2, 1, 1], ![1, 1, 2, 1], ![1, 1, 1, 2]} : Finset _) := by decide
    have h23 : (![1, 2, 1, 1] : Fin 4 → Fin 4) ∉
        ({![1, 1, 2, 1], ![1, 1, 1, 2]} : Finset _) := by decide
    have h34 : (![1, 1, 2, 1] : Fin 4 → Fin 4) ∉ ({![1, 1, 1, 2]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
      Finset.sum_singleton]
    have c1 : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
    have n1 : (![1, 0, 0, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n2 : (![1, 2, 1, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n3 : (![1, 1, 2, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n4 : (![1, 1, 1, 2] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    simp [c1, n1, n2, n3, n4, example3_1Tensor]
    norm_num
  have hr2 : example3_1Tensor.offDiagRowNormSum 2 = 1 := by
    rw [CubicTensor.offDiagRowNormSum_apply_of_pos hpos]
    rw [Finset.sum_eq_single (![2, 1, 1, 1] : Fin 4 → Fin 4)]
    · have c1 : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
      have n1 : (![2, 1, 1, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 2 := by decide
      simp [c1, n1, example3_1Tensor]
    · intro idx _ hnot
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row2 idx h.1 h.2 hnot, norm_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr3 : example3_1Tensor.offDiagRowNormSum 3 = 9 := by
    rw [CubicTensor.offDiagRowNormSum_apply_of_pos hpos]
    let S : Finset (Fin 4 → Fin 4) := {![3, 3, 3, 0], ![3, 3, 0, 3], ![3, 0, 3, 3]}
    rw [← Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ by
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row3 idx h.1 h.2 hnot, norm_zero]
      · rfl]
    have h12 : (![3, 3, 3, 0] : Fin 4 → Fin 4) ∉
        ({![3, 3, 0, 3], ![3, 0, 3, 3]} : Finset _) := by decide
    have h23 : (![3, 3, 0, 3] : Fin 4 → Fin 4) ∉ ({![3, 0, 3, 3]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
    have c1 : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
    have n1 : (![3, 3, 3, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    have n2 : (![3, 3, 0, 3] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    have n3 : (![3, 0, 3, 3] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    simp [c1, n1, n2, n3, example3_1Tensor]
    norm_num
  exact ⟨hr0, hr1, hr2, hr3⟩

/-- `example3_1Tensor` is not diagonally dominant (since `|b_{1111}| = 3.8 < 4 = R_1(B)`). -/
theorem example3_1_not_diag_dominant :
    ¬ example3_1Tensor.IsNormDiagDominant ∧ ¬ example3_1Tensor.IsDiagDominant := by
  have h1 := example3_1_offDiagRowNormSum.2.1
  have hd1 := example3_1Tensor_diag.2.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h 1
    rw [h1, Real.norm_eq_abs, hd1] at this
    norm_num at this
  · have := h 1
    rw [← CubicTensor.offDiagRowNormSum_eq_offDiagRowAbsSum, h1, hd1] at this
    norm_num at this

/-- Exact Nekrasov row functionals of `example3_1Tensor`: `Λ_0 = 6`, `Λ_1 = 15/4 = 3.75`,
`Λ_2 = 75/76`, `Λ_3 = 9`. -/
theorem example3_1_nekrasovLambda :
    example3_1Tensor.nekrasovLambda 0 = 6 ∧
      example3_1Tensor.nekrasovLambda 1 = (15 / 4 : ℝ) ∧
      example3_1Tensor.nekrasovLambda 2 = (75 / 76 : ℝ) ∧
      example3_1Tensor.nekrasovLambda 3 = 9 := by
  have hpos : 0 < (4 : ℕ) := by decide
  have hd := example3_1Tensor_diag
  have hl0 : example3_1Tensor.nekrasovLambda 0 = 6 := by
    rw [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl,
      CubicTensor.nekrasovLambda_zero (by decide) (by decide)]
    exact example3_1_offDiagRowNormSum.1
  have hl1 : example3_1Tensor.nekrasovLambda 1 = (15 / 4 : ℝ) := by
    rw [CubicTensor.nekrasovLambda_apply hpos]
    let S : Finset (Fin 4 → Fin 4) :=
      {![1, 0, 0, 0], ![1, 2, 1, 1], ![1, 1, 2, 1], ![1, 1, 1, 2]}
    rw [← Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ by
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row1 idx h.1 h.2 hnot, norm_zero, zero_mul]
      · rw [example3_1Tensor_offDiag_row1 idx h.1 h.2 hnot, norm_zero]
      · rfl]
    have h12 : (![1, 0, 0, 0] : Fin 4 → Fin 4) ∉
        ({![1, 2, 1, 1], ![1, 1, 2, 1], ![1, 1, 1, 2]} : Finset _) := by decide
    have h23 : (![1, 2, 1, 1] : Fin 4 → Fin 4) ∉
        ({![1, 1, 2, 1], ![1, 1, 1, 2]} : Finset _) := by decide
    have h34 : (![1, 1, 2, 1] : Fin 4 → Fin 4) ∉ ({![1, 1, 1, 2]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
      Finset.sum_singleton]
    have n1 : (![1, 0, 0, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n2 : (![1, 2, 1, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n3 : (![1, 1, 2, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have n4 : (![1, 1, 1, 2] : Fin 4 → Fin 4) ≠ fun _ ↦ 1 := by decide
    have ha1 : ∀ s : Fin 4, ¬ s = 0 →
        ((![1, 0, 0, 0] : Fin 4 → Fin 4) s).val < (1 : Fin 4).val := by decide
    have ha2 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![1, 2, 1, 1] : Fin 4 → Fin 4) s).val < (1 : Fin 4).val := by decide
    have ha3 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![1, 1, 2, 1] : Fin 4 → Fin 4) s).val < (1 : Fin 4).val := by decide
    have ha4 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![1, 1, 1, 2] : Fin 4 → Fin 4) s).val < (1 : Fin 4).val := by decide
    have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have hterm1 :
        ‖example3_1Tensor ![1, 0, 0, 0]‖ *
          ∏ s ∈ Finset.univ.erase (0 : Fin 4),
            (example3_1Tensor.nekrasovLambda ((![1, 0, 0, 0] : Fin 4 → Fin 4) s) /
              ‖example3_1Tensor (fun _ ↦ (![1, 0, 0, 0] : Fin 4 → Fin 4) s)‖) ^
                ((1 : ℝ) / ((4 : ℝ) - 1)) = (3 / 4 : ℝ) := by
      have h1_not : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
      have h2_not : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
      rw [herase, Finset.prod_insert h1_not, Finset.prod_insert h2_not, Finset.prod_singleton]
      change ‖example3_1Tensor ![1, 0, 0, 0]‖ *
          (((example3_1Tensor.nekrasovLambda 0 / ‖example3_1Tensor (fun _ ↦ 0)‖) ^
              ((1 : ℝ) / ((4 : ℝ) - 1))) *
            (((example3_1Tensor.nekrasovLambda 0 / ‖example3_1Tensor (fun _ ↦ 0)‖) ^
                ((1 : ℝ) / ((4 : ℝ) - 1))) *
              ((example3_1Tensor.nekrasovLambda 0 / ‖example3_1Tensor (fun _ ↦ 0)‖) ^
                ((1 : ℝ) / ((4 : ℝ) - 1))))) = (3 / 4 : ℝ)
      rw [hl0, hd.1]
      have hnorm : ‖example3_1Tensor ![1, 0, 0, 0]‖ = 1 := by
        change ‖(-1 : ℝ)‖ = 1; norm_num
      have h8 : ‖(8 : ℝ)‖ = 8 := by norm_num
      rw [hnorm, h8, one_mul, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    have h0_eq : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
    simp only [h0_eq, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Matrix.cons_val_zero, n1, n2, n3, n4, not_false_eq_true, ha2, ha3, ha4,
      Nat.cast_ofNat, ↓reduceIte]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha1 h), hterm1]
    have hn2 : ‖example3_1Tensor ![1, 2, 1, 1]‖ = 1 := by change ‖(-1 : ℝ)‖ = 1; norm_num
    have hn3 : ‖example3_1Tensor ![1, 1, 2, 1]‖ = 1 := by change ‖(-1 : ℝ)‖ = 1; norm_num
    have hn4 : ‖example3_1Tensor ![1, 1, 1, 2]‖ = 1 := by change ‖(-1 : ℝ)‖ = 1; norm_num
    rw [hn2, hn3, hn4]
    norm_num
  have hl2 : example3_1Tensor.nekrasovLambda 2 = (75 / 76 : ℝ) := by
    rw [CubicTensor.nekrasovLambda_apply hpos]
    rw [Finset.sum_eq_single (![2, 1, 1, 1] : Fin 4 → Fin 4)]
    · have h0_eq : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
      have n1 : (![2, 1, 1, 1] : Fin 4 → Fin 4) ≠ fun _ ↦ 2 := by decide
      have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      have h1_not : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
      have h2_not : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
      simp only [h0_eq, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Matrix.cons_val_zero, n1, not_false_eq_true, Nat.cast_ofNat, ↓reduceIte]
      rw [herase, Finset.prod_insert h1_not, Finset.prod_insert h2_not, Finset.prod_singleton]
      change ‖example3_1Tensor ![2, 1, 1, 1]‖ *
          (((example3_1Tensor.nekrasovLambda 1 / ‖example3_1Tensor (fun _ ↦ 1)‖) ^
              ((1 : ℝ) / ((4 : ℝ) - 1))) *
            (((example3_1Tensor.nekrasovLambda 1 / ‖example3_1Tensor (fun _ ↦ 1)‖) ^
                ((1 : ℝ) / ((4 : ℝ) - 1))) *
              ((example3_1Tensor.nekrasovLambda 1 / ‖example3_1Tensor (fun _ ↦ 1)‖) ^
                ((1 : ℝ) / ((4 : ℝ) - 1))))) = (75 / 76 : ℝ)
      rw [hl1, hd.2.1]
      have hnorm : ‖example3_1Tensor ![2, 1, 1, 1]‖ = 1 := by
        change ‖(-1 : ℝ)‖ = 1; norm_num
      have h19 : ‖(19 / 5 : ℝ)‖ = 19 / 5 := by norm_num
      rw [hnorm, h19, one_mul, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    · intro idx _ hnot
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row2 idx h.1 h.2 hnot, norm_zero, zero_mul]
      · rw [example3_1Tensor_offDiag_row2 idx h.1 h.2 hnot, norm_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hl3 : example3_1Tensor.nekrasovLambda 3 = 9 := by
    rw [CubicTensor.nekrasovLambda_apply hpos]
    let S : Finset (Fin 4 → Fin 4) := {![3, 3, 3, 0], ![3, 3, 0, 3], ![3, 0, 3, 3]}
    rw [← Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ by
      split_ifs with h
      · rw [example3_1Tensor_offDiag_row3 idx h.1 h.2 hnot, norm_zero, zero_mul]
      · rw [example3_1Tensor_offDiag_row3 idx h.1 h.2 hnot, norm_zero]
      · rfl]
    have h12 : (![3, 3, 3, 0] : Fin 4 → Fin 4) ∉
        ({![3, 3, 0, 3], ![3, 0, 3, 3]} : Finset _) := by decide
    have h23 : (![3, 3, 0, 3] : Fin 4 → Fin 4) ∉ ({![3, 0, 3, 3]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
    have h0_eq : (⟨0, hpos⟩ : Fin 4) = 0 := rfl
    have n1 : (![3, 3, 3, 0] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    have n2 : (![3, 3, 0, 3] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    have n3 : (![3, 0, 3, 3] : Fin 4 → Fin 4) ≠ fun _ ↦ 3 := by decide
    have ha1 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![3, 3, 3, 0] : Fin 4 → Fin 4) s).val < (3 : Fin 4).val := by decide
    have ha2 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![3, 3, 0, 3] : Fin 4 → Fin 4) s).val < (3 : Fin 4).val := by decide
    have ha3 : ¬ ∀ s : Fin 4, ¬ s = 0 →
        ((![3, 0, 3, 3] : Fin 4 → Fin 4) s).val < (3 : Fin 4).val := by decide
    simp only [h0_eq, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Matrix.cons_val_zero, n1, n2, n3, not_false_eq_true, ha1, ha2, ha3, ↓reduceIte]
    have hn1 : ‖example3_1Tensor ![3, 3, 3, 0]‖ = 3 := by change ‖(-3 : ℝ)‖ = 3; norm_num
    have hn2 : ‖example3_1Tensor ![3, 3, 0, 3]‖ = 3 := by change ‖(-3 : ℝ)‖ = 3; norm_num
    have hn3 : ‖example3_1Tensor ![3, 0, 3, 3]‖ = 3 := by change ‖(-3 : ℝ)‖ = 3; norm_num
    rw [hn1, hn2, hn3]
    norm_num
  exact ⟨hl0, hl1, hl2, hl3⟩

/-- Erratum 2: In Example 3.1 (`main.tex`, line 412), `example3_1Tensor.nekrasovLambda 2` equals
`75 / 76` rather than `0.98` (while still satisfying `75 / 76 < 3`). -/
theorem erratum2_example3_1_lambda2_ne :
    example3_1Tensor.nekrasovLambda 2 = 75 / 76 ∧
      example3_1Tensor.nekrasovLambda 2 ≠ 0.98 := by
  have hl2 := example3_1_nekrasovLambda.2.2.1
  refine ⟨hl2, ?_⟩
  rw [hl2]
  norm_num

/-- `example3_1Tensor` is a $Z$-tensor, a Nekrasov tensor, and a Nekrasov $Z$-tensor with
strictly positive diagonal entries. -/
theorem example3_1_isNekrasovZTensor :
    example3_1Tensor.IsZTensor ∧
      example3_1Tensor.IsNekrasovTensor ∧
      example3_1Tensor.IsNekrasovZTensor ∧
      (∀ i : Fin 4, 0 < example3_1Tensor (fun _ ↦ i)) := by
  have hZ : example3_1Tensor.IsZTensor := by
    rw [CubicTensor.isZTensor_iff]
    intro idx j k hjk
    dsimp only [example3_1Tensor]
    match h0 : idx 0, h1 : idx 1, h2 : idx 2, h3 : idx 3 with
    | 0, 0, 0, 0 | 1, 1, 1, 1 | 2, 2, 2, 2 | 3, 3, 3, 3 =>
      exfalso; apply hjk
      have heq0 : idx j = idx 0 := by fin_cases j <;> simp [h0, h1, h2, h3]
      have heq1 : idx k = idx 0 := by fin_cases k <;> simp [h0, h1, h2, h3]
      exact heq0.trans heq1.symm
    | 0, 0, 0, 1 | 1, 0, 0, 0 | 0, 1, 0, 0 | 0, 0, 1, 0
    | 2, 1, 1, 1 | 1, 2, 1, 1 | 1, 1, 2, 1 | 1, 1, 1, 2 => norm_num
    | 3, 3, 3, 0 | 3, 3, 0, 3 | 3, 0, 3, 3 | 0, 3, 3, 3 => norm_num
    | 0, 0, 0, 2 | 0, 0, 0, 3 | 0, 0, 1, 1 | 0, 0, 1, 2 | 0, 0, 1, 3 | 0, 0, 2, _ | 0, 0, 3, _
    | 0, 1, 0, 1 | 0, 1, 0, 2 | 0, 1, 0, 3 | 0, 1, 1, _ | 0, 1, 2, _ | 0, 1, 3, _
    | 0, 2, _, _ | 0, 3, 0, _ | 0, 3, 1, _ | 0, 3, 2, _ | 0, 3, 3, 0 | 0, 3, 3, 1 | 0, 3, 3, 2
    | 1, 0, 0, 1 | 1, 0, 0, 2 | 1, 0, 0, 3 | 1, 0, 1, _ | 1, 0, 2, _ | 1, 0, 3, _
    | 1, 1, 0, _ | 1, 1, 1, 0 | 1, 1, 1, 3 | 1, 1, 2, 0 | 1, 1, 2, 2 | 1, 1, 2, 3 | 1, 1, 3, _
    | 1, 2, 0, _ | 1, 2, 1, 0 | 1, 2, 1, 2 | 1, 2, 1, 3 | 1, 2, 2, _ | 1, 2, 3, _ | 1, 3, _, _
    | 2, 0, _, _ | 2, 1, 0, _ | 2, 1, 1, 0 | 2, 1, 1, 2 | 2, 1, 1, 3 | 2, 1, 2, _ | 2, 1, 3, _
    | 2, 2, 0, _ | 2, 2, 1, _ | 2, 2, 2, 0 | 2, 2, 2, 1 | 2, 2, 2, 3 | 2, 2, 3, _ | 2, 3, _, _
    | 3, 0, 0, _ | 3, 0, 1, _ | 3, 0, 2, _ | 3, 0, 3, 0 | 3, 0, 3, 1 | 3, 0, 3, 2
    | 3, 1, _, _ | 3, 2, _, _ | 3, 3, 0, 0 | 3, 3, 0, 1 | 3, 3, 0, 2
    | 3, 3, 1, _ | 3, 3, 2, _ | 3, 3, 3, 1 | 3, 3, 3, 2 => exact le_rfl
  have hl := example3_1_nekrasovLambda
  have hd := example3_1Tensor_diag
  have hNek : example3_1Tensor.IsNekrasovTensor := by
    intro i
    fin_cases i <;> dsimp
    · rw [hl.1, hd.1]; norm_num
    · rw [hl.2.1, hd.2.1]; norm_num
    · rw [hl.2.2.1, hd.2.2.1]; norm_num
    · rw [hl.2.2.2, hd.2.2.2]; norm_num
  have hdiag : ∀ i : Fin 4, 0 < example3_1Tensor (fun _ ↦ i) := by
    intro i
    fin_cases i <;> dsimp
    · rw [hd.1]; norm_num
    · rw [hd.2.1]; norm_num
    · rw [hd.2.2.1]; norm_num
    · rw [hd.2.2.2]; norm_num
  exact ⟨hZ, hNek, ⟨hNek, hZ⟩, hdiag⟩

/-- `example3_1Tensor` is a $P$-tensor. -/
theorem example3_1_isPTensor : example3_1Tensor.IsPTensor :=
  example3_1_isNekrasovZTensor.2.2.1.isPTensor (by decide) (by decide)
    example3_1_isNekrasovZTensor.2.2.2

/-- For every `q : Fin 4 → ℝ`, `TCP(example3_1Tensor, q)` has a nonempty compact solution set. -/
theorem example3_1_tcpSolutionSet (q : Fin 4 → ℝ) :
    (Complementarity.tcpSolutionSet example3_1Tensor q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet example3_1Tensor q) :=
  example3_1_isPTensor.nonempty_and_isCompact_tcpSolutionSet (by decide) q

end DefinitionAndExample

/-! ### Section 2: Theorems 3.1–3.2, Decomposition, Proposition 3.1, and Remarks 3.1–3.3 -/

section MainResults

variable {m n : ℕ}

/-- Theorem 3.1: Every even-order (`2 ≤ m`) Nekrasov $Z$-tensor with strictly positive diagonal
entries is a $P$-tensor. -/
theorem thm3_1_isNekrasovZTensor_isPTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) : A.IsPTensor :=
  hA.isPTensor he hm hdiag

/-- Generalization of Theorem 3.1 to arbitrary even-order (`2 ≤ m`) Nekrasov tensors with
strictly positive diagonal entries. -/
theorem thm3_1_general_isNekrasovTensor_isPTensor (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    A.IsPTensor :=
  hA.isPTensor_of_even_pos_diag he hm hdiag

/-- Theorem 3.2 (via `CubicTensor.scaleTail`): For any Nekrasov $Z$-tensor `A` of order `2 ≤ m`
with positive diagonal entries and `w = A.nekrasovDiagScale`, `w` is nonnegative, the diagonal
entries of `A.scaleTail w` equal `A.nekrasovLambda i`, and `A.scaleTail w` is both weakly
diagonally dominant and a $Z$-tensor. -/
theorem thm3_2_nekrasovZTensor_scaleTail (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    (∀ i, 0 ≤ A.nekrasovDiagScale i) ∧
      (∀ i, (A.scaleTail A.nekrasovDiagScale) (fun _ ↦ i) = A.nekrasovLambda i) ∧
      (A.scaleTail A.nekrasovDiagScale).IsNormDiagDominant ∧
      (A.scaleTail A.nekrasovDiagScale).IsDiagDominant ∧
      (A.scaleTail A.nekrasovDiagScale).IsZTensor := by
  have hdom := hA.1.isDiagDominant_scaleTail_nekrasovDiagScale hm hdiag
  have hZ := hA.2.scaleTail_nekrasovDiagScale
  have hdiag_nn : ∀ i, 0 ≤ (A.scaleTail A.nekrasovDiagScale) (fun _ ↦ i) :=
    fun i ↦ hdom.diag_nonneg i
  have hnorm : (A.scaleTail A.nekrasovDiagScale).IsNormDiagDominant :=
    (CubicTensor.isDiagDominant_iff_isNormDiagDominant_of_diag_nonneg hdiag_nn).mp hdom
  exact ⟨A.nekrasovDiagScale_nonneg,
    fun i ↦ CubicTensor.scaleTail_nekrasovDiagScale_apply_const hm hdiag i,
    hnorm, hdom, hZ⟩

/-- Theorem 3.2 (Shao product formulation matching `𝒯 W` in the paper): for `2 ≤ m` (in
particular for `Even m`), `Complementarity.shaoProd A (tensorOfMatrix (diagonal w))` with
`w = A.nekrasovDiagScale` is a diagonally dominant $Z$-tensor. -/
theorem thm3_2_nekrasovZTensor_shaoProd (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    let TW : CubicTensor m n ℝ := fun idx ↦
      Complementarity.shaoProd A
        (Complementarity.tensorOfMatrix (Matrix.diagonal A.nekrasovDiagScale))
        (idx ∘ Fin.cast (by omega : (m - 1) * (2 - 1) + 1 = m))
    TW.IsNormDiagDominant ∧ TW.IsDiagDominant ∧ TW.IsZTensor := by
  have hEq :
      (fun idx : Fin m → Fin n ↦
        Complementarity.shaoProd A
          (Complementarity.tensorOfMatrix (Matrix.diagonal A.nekrasovDiagScale))
          (idx ∘ Fin.cast (by omega : (m - 1) * (2 - 1) + 1 = m))) =
        A.scaleTail A.nekrasovDiagScale := by
    funext idx
    exact CubicTensor.scaleTail_eq_shaoProd (by omega) A A.nekrasovDiagScale idx
  have hres := thm3_2_nekrasovZTensor_scaleTail hm hA hdiag
  rw [hEq]
  exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Equation `T = B⁺ + C`: additive decomposition of a real cubic tensor. -/
theorem decomposition_bPlus_add_cNonneg (A : CubicTensor m n ℝ) :
    A.bPlus + A.cNonneg = A :=
  A.bPlus_add_cNonneg

/-- Row-subtensor entry law for `A.bPlus` (`1 ≤ m`): `R_i(B⁺)_α = R_i(A)_α - r_i⁺`. -/
theorem rowSubtensor_bPlus_apply (hm : 1 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (α : Fin (m - 1) → Fin n) :
    Complementarity.rowSubtensor A.bPlus i α =
      Complementarity.rowSubtensor A i α - A.rowMaxOffDiag i := by
  rw [Complementarity.rowSubtensor_apply hm, Complementarity.rowSubtensor_apply hm,
    CubicTensor.bPlus_apply hm]
  have h0 : (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) ⟨0, hm⟩ = i := rfl
  rw [h0]

/-- Row-subtensor entry law for `A.cNonneg` (`1 ≤ m`): `R_i(C)_α = r_i⁺`. -/
theorem rowSubtensor_cNonneg_apply (hm : 1 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (α : Fin (m - 1) → Fin n) :
    Complementarity.rowSubtensor A.cNonneg i α = A.rowMaxOffDiag i := by
  rw [Complementarity.rowSubtensor_apply hm, CubicTensor.cNonneg_apply hm]
  rfl

/-- Explicit formula for `r_i⁺ = A.rowMaxOffDiag i` (`0 < m`). -/
theorem rowMaxOffDiag_apply_eq (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    A.rowMaxOffDiag i = Finset.univ.sup' ⟨fun _ ↦ i, Finset.mem_univ _⟩
      fun idx : Fin m → Fin n ↦
        if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0 :=
  A.rowMaxOffDiag_apply_of_pos hm i

/-- Proposition 3.1: In the decomposition `A = A.bPlus + A.cNonneg`, `A.bPlus` is always a
$Z$-tensor and `A.cNonneg` is always entrywise nonnegative. -/
theorem prop3_1_isZTensor_bPlus_and_isNonneg_cNonneg (A : CubicTensor m n ℝ) :
    A.bPlus.IsZTensor ∧ Hypermatrix.IsNonneg A.cNonneg :=
  ⟨CubicTensor.isZTensor_bPlus A, CubicTensor.isNonneg_cNonneg A⟩

/-- Remark 3.1: If `A.bPlus` is a Nekrasov tensor, then `A.bPlus` is a Nekrasov $Z$-tensor. -/
theorem remark3_1_bPlus_isNekrasovZTensor {A : CubicTensor m n ℝ}
    (hB : A.bPlus.IsNekrasovTensor) : A.bPlus.IsNekrasovZTensor :=
  hB.bPlus_isNekrasovZTensor

/-- Remark 3.2: The class `{A | A.bPlus.IsNekrasovTensor}` strictly contains the class of
Nekrasov $Z$-tensors. -/
theorem remark3_2_bPlus_class_contains_nekrasovZTensor :
    (∀ (m n : ℕ) (A : CubicTensor m n ℝ), A.IsNekrasovZTensor → A.bPlus.IsNekrasovTensor) ∧
      ∃ B : CubicTensor 2 2 ℝ, B.bPlus.IsNekrasovTensor ∧ ¬ B.IsZTensor :=
  ⟨fun _ _ _ hA ↦ hA.bPlus_isNekrasovTensor,
    by
      obtain ⟨B, hB, hnotZ⟩ := CubicTensor.exists_bPlus_isNekrasovTensor_not_isZTensor
      exact ⟨B, hB, hnotZ⟩⟩

/-- Remark 3.3: Every even-order (`2 ≤ m`) Nekrasov $Z$-tensor with positive diagonal entries
yields a nonempty compact solution set for `TCP(A, q)` for every `q : Fin n → ℝ`. -/
theorem remark3_3_nekrasovZTensor_tcpSolutionSet (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i))
    (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) :=
  hA.nonempty_and_isCompact_tcpSolutionSet he hm hdiag q

/-- Joint intended-domain non-vacuity verification: the order-4, dimension-4 non-diagonally-dominant
tensor `example3_1Tensor` jointly inhabits the hypotheses and conclusions of all main theorems
(Theorems 2.1–2.4, 3.1–3.2, Proposition 3.1, and Remarks 3.1–3.3). -/
theorem example3_1_satisfies_main_theorems (q : Fin 4 → ℝ) :
    example3_1Tensor.IsNekrasovZTensor ∧
      ¬ example3_1Tensor.IsDiagDominant ∧
      example3_1Tensor.IsNonsingularHTensor ∧
      example3_1Tensor.IsQuasiStrictlyDiagDominant ∧
      example3_1Tensor.IsPTensor ∧
      (example3_1Tensor.scaleTail example3_1Tensor.nekrasovDiagScale).IsDiagDominant ∧
      (example3_1Tensor.scaleTail example3_1Tensor.nekrasovDiagScale).IsZTensor ∧
      example3_1Tensor.bPlus.IsNekrasovZTensor ∧
      Hypermatrix.IsNonneg example3_1Tensor.cNonneg ∧
      (Complementarity.tcpSolutionSet example3_1Tensor q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet example3_1Tensor q) := by
  have hex := example3_1_isNekrasovZTensor
  have hNZ := hex.2.2.1
  have hNek := hex.2.1
  have hdiag := hex.2.2.2
  have hH := thm2_2_isNekrasovTensor_isNonsingularHTensor (by decide) hNek
  have hQ := (thm2_1_isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant
    (by decide) example3_1Tensor).mp hH
  have hP := thm3_1_isNekrasovZTensor_isPTensor (by decide) (by decide) hNZ hdiag
  have hScale := thm3_2_nekrasovZTensor_scaleTail (by decide) hNZ hdiag
  have hProp := prop3_1_isZTensor_bPlus_and_isNonneg_cNonneg example3_1Tensor
  have hRem1 := remark3_1_bPlus_isNekrasovZTensor hNZ.bPlus_isNekrasovTensor
  have hTCP := remark3_3_nekrasovZTensor_tcpSolutionSet (by decide) (by decide) hNZ hdiag q
  exact ⟨hNZ, example3_1_not_diag_dominant.2, hH, hQ, hP, hScale.2.2.2.1, hScale.2.2.2.2,
    hRem1, hProp.2, hTCP.1, hTCP.2⟩

end MainResults

end Papers.arxiv_2212_13444
