module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v3), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02567.TopsisMonotonicity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Illustrative Multi-Attribute Decision-Making Examples (Section 7)

This module formalizes the two practical multi-attribute decision-making examples from Section 7 of
Wu, Zhu, Chen, Chen, and Liu (`arXiv:2206.02567v3`), verifying the exact positive and negative
ideal points, exact rational relative closeness degrees, and strict alternative rankings produced
by all five proposed TOPSIS metric configurations (`metricXY 100`, `metricZX 100`, and
`metricLinear γ₁ γ₂ 100` for `(γ₁, γ₂) ∈ {(0.2, 0.4), (0.5, 0.4), (0.6, 0.4)}`):

1. **Supplier selection (Example 11, `\label{Exm-WuX}`, Tables `\label{Tab-3}` and
   `\label{Tab-Exm-WuX}`)**: 5 suppliers evaluated on 4 benefit attributes with weights
   `(0.25, 0.4, 0.2, 0.15)`; all five proposed metric configurations produce the ranking
   `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁`.
2. **Project manager selection (Example 12, `\label{Exm-WuX-1}`, Tables `\label{Tab-3-Wu}` and
   `\label{Tab-Exm-WuX-1}`)**: 5 candidates evaluated on 4 benefit attributes with weights
   `(0.1, 0.2, 0.3, 0.4)`; `metricXY 100`, `metricZX 100`, and neutral/pessimistic linear
   metrics (`γ₁ = 0.5, 0.6`, `γ₂ = 0.4`) produce `A₁ ≻ A₂ ≻ A₅ ≻ A₃ ≻ A₄`, while the optimistic
   linear metric (`γ₁ = 0.2, γ₂ = 0.4`) produces `A₁ ≻ A₃ ≻ A₅ ≻ A₂ ≻ A₄`.

## Main declarations

- `Papers.arxiv_2206_02567.supplierMatrix`, `Papers.arxiv_2206_02567.supplierWeights`,
  `Papers.arxiv_2206_02567.supplierIdealPos`, `Papers.arxiv_2206_02567.supplierIdealNeg`,
  `Papers.arxiv_2206_02567.idealPos_supplierMatrix`,
  `Papers.arxiv_2206_02567.idealNeg_supplierMatrix`,
  `Papers.arxiv_2206_02567.supplier_closeness_metricXY`,
  `Papers.arxiv_2206_02567.supplier_closeness_metricZX`,
  `Papers.arxiv_2206_02567.supplier_closeness_metricLinear_02_04`,
  `Papers.arxiv_2206_02567.supplier_closeness_metricLinear_05_04`,
  `Papers.arxiv_2206_02567.supplier_closeness_metricLinear_06_04`.
- `Papers.arxiv_2206_02567.managerMatrix`, `Papers.arxiv_2206_02567.managerWeights`,
  `Papers.arxiv_2206_02567.managerIdealPos`, `Papers.arxiv_2206_02567.managerIdealNeg`,
  `Papers.arxiv_2206_02567.idealPos_managerMatrix`,
  `Papers.arxiv_2206_02567.idealNeg_managerMatrix`,
  `Papers.arxiv_2206_02567.manager_closeness_metricXY`,
  `Papers.arxiv_2206_02567.manager_closeness_metricZX`,
  `Papers.arxiv_2206_02567.manager_closeness_metricLinear_02_04`,
  `Papers.arxiv_2206_02567.manager_closeness_metricLinear_05_04`,
  `Papers.arxiv_2206_02567.manager_closeness_metricLinear_06_04`.

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v3`):

- Section 7, Example 11 (`\label{Exm-WuX}`), Table 7 (`\label{Tab-3}`), and proposed-method rows
  of Table 8 (`\label{Tab-Exm-WuX}`, lines 1659–1784): `supplierMatrix`, `supplierWeights`,
  `idealPos_supplierMatrix`, `idealNeg_supplierMatrix`, `supplier_closeness_metricXY`,
  `supplier_closeness_metricZX`, `supplier_closeness_metricLinear_02_04`,
  `supplier_closeness_metricLinear_05_04`, `supplier_closeness_metricLinear_06_04`.
- Section 7, Example 12 (`\label{Exm-WuX-1}`), Table 9 (`\label{Tab-3-Wu}`), and proposed-method
  rows of Table 10 (`\label{Tab-Exm-WuX-1}`, lines 1834–1948): `managerMatrix`, `managerWeights`,
  `idealPos_managerMatrix`, `idealNeg_managerMatrix`, `manager_closeness_metricXY`,
  `manager_closeness_metricZX`, `manager_closeness_metricLinear_02_04`,
  `manager_closeness_metricLinear_05_04`, `manager_closeness_metricLinear_06_04`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

private lemma sup'_fin5_eq {f : Fin 5 → ℝ} {v : ℝ}
    (hle : ∀ i : Fin 5, f i ≤ v) (hex : ∃ i : Fin 5, f i = v) :
    Finset.univ.sup' Finset.univ_nonempty f = v := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ hle i
  · obtain ⟨i, hi⟩ := hex
    exact hi ▸ Finset.le_sup' f (Finset.mem_univ i)

private lemma inf'_fin5_eq {f : Fin 5 → ℝ} {v : ℝ}
    (hle : ∀ i : Fin 5, v ≤ f i) (hex : ∃ i : Fin 5, f i = v) :
    Finset.univ.inf' Finset.univ_nonempty f = v := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hex
    exact hi ▸ Finset.inf'_le f (Finset.mem_univ i)
  · exact Finset.le_inf' _ _ fun i _ ↦ hle i

private lemma eval_topsis_eq {ρ : IFV → IFV → ℝ} {M : Fin 5 → Fin 4 → IFV} {w : Fin 4 → ℝ}
    {idealP idealN : Fin 4 → IFV} (hP : idealPos M = idealP) (hN : idealNeg M = idealN)
    (i : Fin 5) (v : ℝ)
    (hv :
      (1 - ∑ j : Fin 4, w j * ρ (M i j) (idealP j)) /
      ((1 - ∑ j : Fin 4, w j * ρ (M i j) (idealP j)) +
       (1 - ∑ j : Fin 4, w j * ρ (M i j) (idealN j))) = v) :
    topsisCloseness ρ M w i = v := by
  simpa only [topsisCloseness_apply, topsisSimPos_apply, topsisSimNeg_apply, hP, hN] using hv

/-! ### Example 11: Supplier selection (`\label{Exm-WuX}`, Table `\label{Tab-3}`) -/

/-- The `5 × 4` intuitionistic fuzzy decision matrix of Example 11 (`\label{Exm-WuX}`,
Table `\label{Tab-3}`). -/
def supplierMatrix : Fin 5 → Fin 4 → IFV
  | 0, 0 => ⟨6 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 1 => ⟨5 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 2 => ⟨2 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 3 => ⟨1 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 0 => ⟨8 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 1 => ⟨8 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 2 => ⟨6 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 3 => ⟨3 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 0 => ⟨6 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 1 => ⟨4 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 2 => ⟨4 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 3 => ⟨5 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 0 => ⟨9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 1 => ⟨5 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 2 => ⟨2 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 3 => ⟨1 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 0 => ⟨7 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 1 => ⟨3 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 2 => ⟨6 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 3 => ⟨4 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of entry `(i, j)` in `supplierMatrix`. -/
@[simp, grind =] lemma supplierMatrix_mem (i : Fin 5) (j : Fin 4) :
    (supplierMatrix i j).mem =
      match i, j with
      | 0, 0 => 6 / 10 | 0, 1 => 5 / 10 | 0, 2 => 2 / 10 | 0, 3 => 1 / 10
      | 1, 0 => 8 / 10 | 1, 1 => 8 / 10 | 1, 2 => 6 / 10 | 1, 3 => 3 / 10
      | 2, 0 => 6 / 10 | 2, 1 => 4 / 10 | 2, 2 => 4 / 10 | 2, 3 => 5 / 10
      | 3, 0 => 9 / 10 | 3, 1 => 5 / 10 | 3, 2 => 2 / 10 | 3, 3 => 1 / 10
      | 4, 0 => 7 / 10 | 4, 1 => 3 / 10 | 4, 2 => 6 / 10 | 4, 3 => 4 / 10 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-membership degree of entry `(i, j)` in `supplierMatrix`. -/
@[simp, grind =] lemma supplierMatrix_nonMem (i : Fin 5) (j : Fin 4) :
    (supplierMatrix i j).nonMem =
      match i, j with
      | 0, 0 => 3 / 10 | 0, 1 => 2 / 10 | 0, 2 => 5 / 10 | 0, 3 => 6 / 10
      | 1, 0 => 2 / 10 | 1, 1 => 1 / 10 | 1, 2 => 1 / 10 | 1, 3 => 4 / 10
      | 2, 0 => 3 / 10 | 2, 1 => 3 / 10 | 2, 2 => 2 / 10 | 2, 3 => 2 / 10
      | 3, 0 => 1 / 10 | 3, 1 => 2 / 10 | 3, 2 => 3 / 10 | 3, 3 => 5 / 10
      | 4, 0 => 1 / 10 | 4, 1 => 2 / 10 | 4, 2 => 2 / 10 | 4, 3 => 2 / 10 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Attribute weight vector `(0.25, 0.4, 0.2, 0.15)` for Example 11 (`\label{Exm-WuX}`). -/
def supplierWeights : Fin 4 → ℝ
  | 0 => 25 / 100
  | 1 => 4 / 10
  | 2 => 2 / 10
  | 3 => 15 / 100

/-- Evaluation of `supplierWeights`. -/
@[simp, grind =] lemma supplierWeights_apply (j : Fin 4) :
    supplierWeights j =
      match j with
      | 0 => 25 / 100 | 1 => 4 / 10 | 2 => 2 / 10 | 3 => 15 / 100 := by
  fin_cases j <;> rfl

/-- Positive ideal point `(⟨0.9, 0.1⟩, ⟨0.8, 0.1⟩, ⟨0.6, 0.1⟩, ⟨0.5, 0.2⟩)` of
`supplierMatrix`. -/
def supplierIdealPos : Fin 4 → IFV
  | 0 => ⟨9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1 => ⟨8 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2 => ⟨6 / 10, 1 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3 => ⟨5 / 10, 2 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of `supplierIdealPos`. -/
@[simp, grind =] lemma supplierIdealPos_mem (j : Fin 4) :
    (supplierIdealPos j).mem =
      match j with
      | 0 => 9 / 10 | 1 => 8 / 10 | 2 => 6 / 10 | 3 => 5 / 10 := by
  fin_cases j <;> rfl

/-- Non-membership degree of `supplierIdealPos`. -/
@[simp, grind =] lemma supplierIdealPos_nonMem (j : Fin 4) :
    (supplierIdealPos j).nonMem =
      match j with
      | 0 => 1 / 10 | 1 => 1 / 10 | 2 => 1 / 10 | 3 => 2 / 10 := by
  fin_cases j <;> rfl

/-- Negative ideal point `(⟨0.6, 0.3⟩, ⟨0.3, 0.3⟩, ⟨0.2, 0.5⟩, ⟨0.1, 0.6⟩)` of
`supplierMatrix`. -/
def supplierIdealNeg : Fin 4 → IFV
  | 0 => ⟨6 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1 => ⟨3 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2 => ⟨2 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3 => ⟨1 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of `supplierIdealNeg`. -/
@[simp, grind =] lemma supplierIdealNeg_mem (j : Fin 4) :
    (supplierIdealNeg j).mem =
      match j with
      | 0 => 6 / 10 | 1 => 3 / 10 | 2 => 2 / 10 | 3 => 1 / 10 := by
  fin_cases j <;> rfl

/-- Non-membership degree of `supplierIdealNeg`. -/
@[simp, grind =] lemma supplierIdealNeg_nonMem (j : Fin 4) :
    (supplierIdealNeg j).nonMem =
      match j with
      | 0 => 3 / 10 | 1 => 3 / 10 | 2 => 5 / 10 | 3 => 6 / 10 := by
  fin_cases j <;> rfl

/-- The supplier weights are positive and sum to `1`. -/
theorem supplierWeights_pos_and_sum :
    (∀ j : Fin 4, 0 < supplierWeights j) ∧ ∑ j : Fin 4, supplierWeights j = 1 := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [supplierWeights_apply], ?_⟩
  simp only [Fin.sum_univ_four, supplierWeights_apply]
  norm_num

/-- `idealPos supplierMatrix` equals `supplierIdealPos`. -/
theorem idealPos_supplierMatrix : idealPos supplierMatrix = supplierIdealPos := by
  funext j
  fin_cases j <;> ext
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealPos_mem])
      ⟨3, by norm_num [supplierMatrix_mem, supplierIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem])
      ⟨3, by norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealPos_mem])
      ⟨1, by norm_num [supplierMatrix_mem, supplierIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem])
      ⟨1, by norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealPos_mem])
      ⟨1, by norm_num [supplierMatrix_mem, supplierIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem])
      ⟨1, by norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealPos_mem])
      ⟨2, by norm_num [supplierMatrix_mem, supplierIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem])
      ⟨2, by norm_num [supplierMatrix_nonMem, supplierIdealPos_nonMem]⟩

/-- `idealNeg supplierMatrix` equals `supplierIdealNeg`. -/
theorem idealNeg_supplierMatrix : idealNeg supplierMatrix = supplierIdealNeg := by
  funext j
  fin_cases j <;> ext
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealNeg_mem])
      ⟨0, by norm_num [supplierMatrix_mem, supplierIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem])
      ⟨0, by norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealNeg_mem])
      ⟨4, by norm_num [supplierMatrix_mem, supplierIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem])
      ⟨2, by norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealNeg_mem])
      ⟨0, by norm_num [supplierMatrix_mem, supplierIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem])
      ⟨0, by norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_mem, supplierIdealNeg_mem])
      ⟨0, by norm_num [supplierMatrix_mem, supplierIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem])
      ⟨0, by norm_num [supplierMatrix_nonMem, supplierIdealNeg_nonMem]⟩

/-- Exact relative closeness degrees and strict ranking `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁` in
Example 11 (`\label{Exm-WuX}`) using `metricXY 100`. -/
theorem supplier_closeness_metricXY :
    let C := topsisCloseness (metricXY 100) supplierMatrix supplierWeights
    C 0 = 35 / 81 ∧ C 1 = 632 / 1107 ∧ C 2 = 3153 / 6638 ∧
    C 3 = 647 / 1327 ∧ C 4 = 335 / 663 ∧
    C 0 < C 2 ∧ C 2 < C 3 ∧ C 3 < C 4 ∧ C 4 < C 1 := by
  classical
  intro C
  have ev := eval_topsis_eq (ρ := metricXY 100) (w := supplierWeights)
    idealPos_supplierMatrix idealNeg_supplierMatrix
  have h0 : C 0 = 35 / 81 := ev 0 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 632 / 1107 := ev 1 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 3153 / 6638 := ev 2 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 647 / 1327 := ev 3 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 335 / 663 := ev 4 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact relative closeness degrees and strict ranking `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁` in
Example 11 (`\label{Exm-WuX}`) using `metricZX 100`. -/
theorem supplier_closeness_metricZX :
    let C := topsisCloseness (metricZX 100) supplierMatrix supplierWeights
    C 0 = 106575 / 243833 ∧ C 1 = 136983 / 243833 ∧ C 2 = 1600653 / 3409658 ∧
    C 3 = 1006025 / 2043993 ∧ C 4 = 1005211 / 2040990 ∧
    C 0 < C 2 ∧ C 2 < C 3 ∧ C 3 < C 4 ∧ C 4 < C 1 := by
  classical
  intro C
  have ev := eval_topsis_eq (ρ := metricZX 100) (w := supplierWeights)
    idealPos_supplierMatrix idealNeg_supplierMatrix
  have h0 : C 0 = 106575 / 243833 := ev 0 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 136983 / 243833 := ev 1 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 1600653 / 3409658 := ev 2 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 1006025 / 2043993 := ev 3 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 1005211 / 2040990 := ev 4 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and strict ranking `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁` in
Example 11 (`\label{Exm-WuX}`) using `metricLinear (0.2) (0.4) 100`
(Table `\label{Tab-Exm-WuX}`). -/
theorem supplier_closeness_metricLinear_02_04 :
    let γ₁ : unitInterval := ⟨2 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) supplierMatrix supplierWeights
    C 0 = 343 / 810 ∧ C 1 = 317 / 540 ∧ C 2 = 1503 / 3236 ∧
    C 3 = 1539 / 3233 ∧ C 4 = 388 / 807 ∧
    C 0 < C 2 ∧ C 2 < C 3 ∧ C 3 < C 4 ∧ C 4 < C 1 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := supplierWeights)
    idealPos_supplierMatrix idealNeg_supplierMatrix
  have h0 : C 0 = 343 / 810 := ev 0 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 317 / 540 := ev 1 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 1503 / 3236 := ev 2 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 1539 / 3233 := ev 3 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 388 / 807 := ev 4 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and strict ranking `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁` in
Example 11 (`\label{Exm-WuX}`) using `metricLinear (0.5) (0.4) 100`
(Table `\label{Tab-Exm-WuX}`). -/
theorem supplier_closeness_metricLinear_05_04 :
    let γ₁ : unitInterval := ⟨5 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) supplierMatrix supplierWeights
    C 0 = 1435 / 3327 ∧ C 1 = 634 / 1109 ∧ C 2 = 1578 / 3323 ∧
    C 3 = 81 / 166 ∧ C 4 = 335 / 663 ∧
    C 0 < C 2 ∧ C 2 < C 3 ∧ C 3 < C 4 ∧ C 4 < C 1 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := supplierWeights)
    idealPos_supplierMatrix idealNeg_supplierMatrix
  have h0 : C 0 = 1435 / 3327 := ev 0 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 634 / 1109 := ev 1 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 1578 / 3323 := ev 2 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 81 / 166 := ev 3 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 335 / 663 := ev 4 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and strict ranking `A₂ ≻ A₅ ≻ A₄ ≻ A₃ ≻ A₁` in
Example 11 (`\label{Exm-WuX}`) using `metricLinear (0.6) (0.4) 100`
(Table `\label{Tab-Exm-WuX}`). -/
theorem supplier_closeness_metricLinear_06_04 :
    let γ₁ : unitInterval := ⟨6 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) supplierMatrix supplierWeights
    C 0 = 364 / 839 ∧ C 1 = 951 / 1678 ∧ C 2 = 1603 / 3352 ∧
    C 3 = 1647 / 3349 ∧ C 4 = 39 / 76 ∧
    C 0 < C 2 ∧ C 2 < C 3 ∧ C 3 < C 4 ∧ C 4 < C 1 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := supplierWeights)
    idealPos_supplierMatrix idealNeg_supplierMatrix
  have h0 : C 0 = 364 / 839 := ev 0 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 951 / 1678 := ev 1 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 1603 / 3352 := ev 2 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 1647 / 3349 := ev 3 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 39 / 76 := ev 4 _ (by
    simp only [Fin.sum_univ_four, supplierWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, supplierMatrix_mem, supplierMatrix_nonMem, supplierIdealPos_mem,
      supplierIdealPos_nonMem, supplierIdealNeg_mem, supplierIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-! ### Example 12: Project manager selection (`\label{Exm-WuX-1}`, Table `\label{Tab-3-Wu}`) -/

/-- The `5 × 4` intuitionistic fuzzy decision matrix of Example 12 (`\label{Exm-WuX-1}`,
Table `\label{Tab-3-Wu}`). -/
def managerMatrix : Fin 5 → Fin 4 → IFV
  | 0, 0 => ⟨4 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 1 => ⟨3 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 2 => ⟨4 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 0, 3 => ⟨5 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 0 => ⟨4 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 1 => ⟨5 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 2 => ⟨3 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1, 3 => ⟨3 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 0 => ⟨4 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 1 => ⟨5 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 2 => ⟨4 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2, 3 => ⟨4 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 0 => ⟨3 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 1 => ⟨2 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 2 => ⟨1 / 10, 9 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3, 3 => ⟨4 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 0 => ⟨5 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 1 => ⟨3 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 2 => ⟨3 / 10, 5 / 10, by norm_num, by norm_num, by norm_num⟩
  | 4, 3 => ⟨47 / 100, 5 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of entry `(i, j)` in `managerMatrix`. -/
@[simp, grind =] lemma managerMatrix_mem (i : Fin 5) (j : Fin 4) :
    (managerMatrix i j).mem =
      match i, j with
      | 0, 0 => 4 / 10 | 0, 1 => 3 / 10 | 0, 2 => 4 / 10 | 0, 3 => 5 / 10
      | 1, 0 => 4 / 10 | 1, 1 => 5 / 10 | 1, 2 => 3 / 10 | 1, 3 => 3 / 10
      | 2, 0 => 4 / 10 | 2, 1 => 5 / 10 | 2, 2 => 4 / 10 | 2, 3 => 4 / 10
      | 3, 0 => 3 / 10 | 3, 1 => 2 / 10 | 3, 2 => 1 / 10 | 3, 3 => 4 / 10
      | 4, 0 => 5 / 10 | 4, 1 => 3 / 10 | 4, 2 => 3 / 10 | 4, 3 => 47 / 100 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-membership degree of entry `(i, j)` in `managerMatrix`. -/
@[simp, grind =] lemma managerMatrix_nonMem (i : Fin 5) (j : Fin 4) :
    (managerMatrix i j).nonMem =
      match i, j with
      | 0, 0 => 5 / 10 | 0, 1 => 6 / 10 | 0, 2 => 4 / 10 | 0, 3 => 3 / 10
      | 1, 0 => 4 / 10 | 1, 1 => 4 / 10 | 1, 2 => 5 / 10 | 1, 3 => 4 / 10
      | 2, 0 => 6 / 10 | 2, 1 => 5 / 10 | 2, 2 => 6 / 10 | 2, 3 => 6 / 10
      | 3, 0 => 4 / 10 | 3, 1 => 6 / 10 | 3, 2 => 9 / 10 | 3, 3 => 4 / 10
      | 4, 0 => 4 / 10 | 4, 1 => 6 / 10 | 4, 2 => 5 / 10 | 4, 3 => 5 / 10 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Attribute weight vector `(0.1, 0.2, 0.3, 0.4)` for Example 12 (`\label{Exm-WuX-1}`). -/
def managerWeights : Fin 4 → ℝ
  | 0 => 1 / 10
  | 1 => 2 / 10
  | 2 => 3 / 10
  | 3 => 4 / 10

/-- Evaluation of `managerWeights`. -/
@[simp, grind =] lemma managerWeights_apply (j : Fin 4) :
    managerWeights j =
      match j with
      | 0 => 1 / 10 | 1 => 2 / 10 | 2 => 3 / 10 | 3 => 4 / 10 := by
  fin_cases j <;> rfl

/-- Positive ideal point `(⟨0.5, 0.4⟩, ⟨0.5, 0.4⟩, ⟨0.4, 0.4⟩, ⟨0.5, 0.3⟩)` of
`managerMatrix`. -/
def managerIdealPos : Fin 4 → IFV
  | 0 => ⟨5 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1 => ⟨5 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2 => ⟨4 / 10, 4 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3 => ⟨5 / 10, 3 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of `managerIdealPos`. -/
@[simp, grind =] lemma managerIdealPos_mem (j : Fin 4) :
    (managerIdealPos j).mem =
      match j with
      | 0 => 5 / 10 | 1 => 5 / 10 | 2 => 4 / 10 | 3 => 5 / 10 := by
  fin_cases j <;> rfl

/-- Non-membership degree of `managerIdealPos`. -/
@[simp, grind =] lemma managerIdealPos_nonMem (j : Fin 4) :
    (managerIdealPos j).nonMem =
      match j with
      | 0 => 4 / 10 | 1 => 4 / 10 | 2 => 4 / 10 | 3 => 3 / 10 := by
  fin_cases j <;> rfl

/-- Negative ideal point `(⟨0.3, 0.6⟩, ⟨0.2, 0.6⟩, ⟨0.1, 0.9⟩, ⟨0.3, 0.6⟩)` of
`managerMatrix`. -/
def managerIdealNeg : Fin 4 → IFV
  | 0 => ⟨3 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 1 => ⟨2 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩
  | 2 => ⟨1 / 10, 9 / 10, by norm_num, by norm_num, by norm_num⟩
  | 3 => ⟨3 / 10, 6 / 10, by norm_num, by norm_num, by norm_num⟩

/-- Membership degree of `managerIdealNeg`. -/
@[simp, grind =] lemma managerIdealNeg_mem (j : Fin 4) :
    (managerIdealNeg j).mem =
      match j with
      | 0 => 3 / 10 | 1 => 2 / 10 | 2 => 1 / 10 | 3 => 3 / 10 := by
  fin_cases j <;> rfl

/-- Non-membership degree of `managerIdealNeg`. -/
@[simp, grind =] lemma managerIdealNeg_nonMem (j : Fin 4) :
    (managerIdealNeg j).nonMem =
      match j with
      | 0 => 6 / 10 | 1 => 6 / 10 | 2 => 9 / 10 | 3 => 6 / 10 := by
  fin_cases j <;> rfl

/-- The project manager attribute weights are positive and sum to `1`. -/
theorem managerWeights_pos_and_sum :
    (∀ j : Fin 4, 0 < managerWeights j) ∧ ∑ j : Fin 4, managerWeights j = 1 := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [managerWeights_apply], ?_⟩
  simp only [Fin.sum_univ_four, managerWeights_apply]
  norm_num

/-- `idealPos managerMatrix` equals `managerIdealPos`. -/
theorem idealPos_managerMatrix : idealPos managerMatrix = managerIdealPos := by
  funext j
  fin_cases j <;> ext
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealPos_mem])
      ⟨4, by norm_num [managerMatrix_mem, managerIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealPos_nonMem])
      ⟨1, by norm_num [managerMatrix_nonMem, managerIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealPos_mem])
      ⟨1, by norm_num [managerMatrix_mem, managerIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealPos_nonMem])
      ⟨1, by norm_num [managerMatrix_nonMem, managerIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealPos_mem])
      ⟨0, by norm_num [managerMatrix_mem, managerIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealPos_nonMem])
      ⟨0, by norm_num [managerMatrix_nonMem, managerIdealPos_nonMem]⟩
  · rw [mem_idealPos]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealPos_mem])
      ⟨0, by norm_num [managerMatrix_mem, managerIdealPos_mem]⟩
  · rw [nonMem_idealPos]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealPos_nonMem])
      ⟨0, by norm_num [managerMatrix_nonMem, managerIdealPos_nonMem]⟩

/-- `idealNeg managerMatrix` equals `managerIdealNeg`. -/
theorem idealNeg_managerMatrix : idealNeg managerMatrix = managerIdealNeg := by
  funext j
  fin_cases j <;> ext
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealNeg_mem])
      ⟨3, by norm_num [managerMatrix_mem, managerIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem])
      ⟨2, by norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealNeg_mem])
      ⟨3, by norm_num [managerMatrix_mem, managerIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem])
      ⟨0, by norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealNeg_mem])
      ⟨3, by norm_num [managerMatrix_mem, managerIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem])
      ⟨3, by norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem]⟩
  · rw [mem_idealNeg]
    exact inf'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_mem, managerIdealNeg_mem])
      ⟨1, by norm_num [managerMatrix_mem, managerIdealNeg_mem]⟩
  · rw [nonMem_idealNeg]
    exact sup'_fin5_eq
      (fun i ↦ by fin_cases i <;> norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem])
      ⟨2, by norm_num [managerMatrix_nonMem, managerIdealNeg_nonMem]⟩

/-- Exact closeness degrees and strict ranking `A₁ ≻ A₂ ≻ A₅ ≻ A₃ ≻ A₄` in
Example 12 (`\label{Exm-WuX-1}`) using `metricXY 100`. -/
theorem manager_closeness_metricXY :
    let C := topsisCloseness (metricXY 100) managerMatrix managerWeights
    C 0 = 1907 / 3427 ∧ C 1 = 906 / 1711 ∧ C 2 = 173 / 342 ∧
    C 3 = 312 / 685 ∧ C 4 = 1769 / 3421 ∧
    C 3 < C 2 ∧ C 2 < C 4 ∧ C 4 < C 1 ∧ C 1 < C 0 := by
  classical
  intro C
  have ev := eval_topsis_eq (ρ := metricXY 100) (w := managerWeights)
    idealPos_managerMatrix idealNeg_managerMatrix
  have h0 : C 0 = 1907 / 3427 := ev 0 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 906 / 1711 := ev 1 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 173 / 342 := ev 2 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 312 / 685 := ev 3 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 1769 / 3421 := ev 4 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricXY_apply, IFV.score_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and strict ranking `A₁ ≻ A₂ ≻ A₅ ≻ A₃ ≻ A₄` in
Example 12 (`\label{Exm-WuX-1}`) using `metricZX 100`. -/
theorem manager_closeness_metricZX :
    let C := topsisCloseness (metricZX 100) managerMatrix managerWeights
    C 0 = 31731 / 57371 ∧ C 1 = 396283 / 743678 ∧ C 2 = 2881 / 5714 ∧
    C 3 = 68284 / 148993 ∧ C 4 = 3060724 / 5888819 ∧
    C 3 < C 2 ∧ C 2 < C 4 ∧ C 4 < C 1 ∧ C 1 < C 0 := by
  classical
  intro C
  have ev := eval_topsis_eq (ρ := metricZX 100) (w := managerWeights)
    idealPos_managerMatrix idealNeg_managerMatrix
  have h0 : C 0 = 31731 / 57371 := ev 0 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 396283 / 743678 := ev 1 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 2881 / 5714 := ev 2 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 68284 / 148993 := ev 3 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 3060724 / 5888819 := ev 4 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricZX_apply, zhangXuL_apply,
      IFV.accuracy_apply, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and optimistic strict ranking `A₁ ≻ A₃ ≻ A₅ ≻ A₂ ≻ A₄` in
Example 12 (`\label{Exm-WuX-1}`) using `metricLinear (0.2) (0.4) 100`
(Table `\label{Tab-Exm-WuX-1}`). -/
theorem manager_closeness_metricLinear_02_04 :
    let γ₁ : unitInterval := ⟨2 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) managerMatrix managerWeights
    C 0 = 957 / 1741 ∧ C 1 = 223 / 434 ∧ C 2 = 458 / 867 ∧
    C 3 = 786 / 1739 ∧ C 4 = 4527 / 8675 ∧
    C 3 < C 1 ∧ C 1 < C 4 ∧ C 4 < C 2 ∧ C 2 < C 0 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := managerWeights)
    idealPos_managerMatrix idealNeg_managerMatrix
  have h0 : C 0 = 957 / 1741 := ev 0 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 223 / 434 := ev 1 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 458 / 867 := ev 2 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 786 / 1739 := ev 3 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 4527 / 8675 := ev 4 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and neutral strict ranking `A₁ ≻ A₂ ≻ A₅ ≻ A₃ ≻ A₄` in
Example 12 (`\label{Exm-WuX-1}`) using `metricLinear (0.5) (0.4) 100`
(Table `\label{Tab-Exm-WuX-1}`). -/
theorem manager_closeness_metricLinear_05_04 :
    let γ₁ : unitInterval := ⟨5 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) managerMatrix managerWeights
    C 0 = 957 / 1717 ∧ C 1 = 907 / 1712 ∧ C 2 = 173 / 342 ∧
    C 3 = 156 / 343 ∧ C 4 = 15 / 29 ∧
    C 3 < C 2 ∧ C 2 < C 4 ∧ C 4 < C 1 ∧ C 1 < C 0 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := managerWeights)
    idealPos_managerMatrix idealNeg_managerMatrix
  have h0 : C 0 = 957 / 1717 := ev 0 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 907 / 1712 := ev 1 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 173 / 342 := ev 2 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 156 / 343 := ev 3 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 15 / 29 := ev 4 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Exact closeness degrees and pessimistic strict ranking `A₁ ≻ A₂ ≻ A₅ ≻ A₃ ≻ A₄` in
Example 12 (`\label{Exm-WuX-1}`) using `metricLinear (0.6) (0.4) 100`
(Table `\label{Tab-Exm-WuX-1}`). -/
theorem manager_closeness_metricLinear_06_04 :
    let γ₁ : unitInterval := ⟨6 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let γ₂ : unitInterval := ⟨4 / 10, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let C := topsisCloseness (metricLinear γ₁ γ₂ 100) managerMatrix managerWeights
    C 0 = 957 / 1709 ∧ C 1 = 38 / 71 ∧ C 2 = 424 / 851 ∧
    C 3 = 778 / 1707 ∧ C 4 = 4391 / 8515 ∧
    C 3 < C 2 ∧ C 2 < C 4 ∧ C 4 < C 1 ∧ C 1 < C 0 := by
  classical
  intro γ₁ γ₂ C
  have ev := eval_topsis_eq (ρ := metricLinear γ₁ γ₂ 100) (w := managerWeights)
    idealPos_managerMatrix idealNeg_managerMatrix
  have h0 : C 0 = 957 / 1709 := ev 0 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h1 : C 1 = 38 / 71 := ev 1 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h2 : C 2 = 424 / 851 := ev 2 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h3 : C 3 = 778 / 1707 := ev 3 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  have h4 : C 4 = 4391 / 8515 := ev 4 _ (by
    simp only [Fin.sum_univ_four, managerWeights_apply, metricLinear_apply, linearAggDiff_apply,
      γ₁, γ₂, managerMatrix_mem, managerMatrix_nonMem, managerIdealPos_mem,
      managerIdealPos_nonMem, managerIdealNeg_mem, managerIdealNeg_nonMem]; norm_num)
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

end Papers.arxiv_2206_02567
