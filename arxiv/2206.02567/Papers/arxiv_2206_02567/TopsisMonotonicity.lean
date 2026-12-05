module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v1), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2206_02567.AdmissibleMetrics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonous Intuitionistic Fuzzy TOPSIS Method

This module formalizes Section 6 (Part 2) of Wu, Zhu, Chen, Chen, and Liu (`arXiv:2206.02567v1`)
under standard Lean axioms:

1. **Proposed IF TOPSIS method (Steps 1–6)**:
   - Benefit/cost normalization (`normalizeMatrix`),
   - IF positive and negative ideal-points (`idealPos`, `idealNeg`) together with their
     characterizations as finite lattice join and meet (`idealPos_eq_sup'`, `idealNeg_eq_inf'`),
   - Weighted similarities to the positive and negative ideal-points (`topsisSimPos`,
     `topsisSimNeg`) and their bridges to `weightedSimilarity`,
   - Relative closeness degrees (`topsisCloseness`) and `[0, 1]`-bounds.
2. **Nonzero denominator property (Remark 4(1))**: general strict positivity
   `topsisSimPos_add_topsisSimNeg_pos` and specializations to `metricXY`, `metricZX`, `metricAgg`,
   and `metricLinear`.
3. **Monotonicity theorems (`\label{Mono-Thm}` and Theorem 6.4)**: general monotonicity theorem
   `topsisCloseness_mono_of_admissible` following the two-case ratio argument, specialized to
   `leXY` (with Atanassov's order and benefit/cost normalization corollaries), `leZX`, `leAgg`
   for any separating pair, and `leAgg (linearAgg γ₁) (linearAgg γ₂)` for `γ₁ ≠ γ₂`.
4. **Continuation examples (`\label{Exm-1-Cont}`, `\label{Exm-2-Cont}`)**: exact rational relative
   closeness degrees and strict rankings on Tables `Tab-1c` (`exm2Matrix`) and `Tab-2e`
   (`exm3Matrix`) under `metricXY 1` and equal weights `halfWeights`.

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v1`):

- Section 6, Step 2 (lines 1461–1472): `normalizeMatrix`.
- Section 6, Step 3 (lines 1474–1485): `idealPos`, `idealNeg`, `entry_le_idealPos`,
  `idealNeg_le_entry`, `idealPos_eq_sup'`, `idealNeg_eq_inf'`.
- Section 6, Step 4, Eqs. `\label{Eq-1}`–`\label{Eq-2-bb}` (lines 1487–1514): `topsisSimPos`,
  `topsisSimNeg`, `topsisSimPos_eq_weightedSimilarity`, `topsisSimNeg_eq_weightedSimilarity`.
- Section 6, Step 5, Eq. `\label{Eq-3}` (lines 1516–1524): `topsisCloseness`,
  `topsisCloseness_mem_Icc`.
- Section 6, Remark 4(1) (lines 1531–1536): `topsisSimPos_add_topsisSimNeg_pos`,
  `topsisSimPos_add_topsisSimNeg_pos_metricXY`, `topsisSimPos_add_topsisSimNeg_pos_metricZX`,
  `topsisSimPos_add_topsisSimNeg_pos_metricAgg`, `topsisSimPos_add_topsisSimNeg_pos_metricLinear`.
- Section 6, Theorem `\label{Mono-Thm}` (lines 1543–1603): `topsisCloseness_mono_of_admissible`,
  `topsisCloseness_mono_leXY`, `topsisCloseness_mono_atanassov_metricXY`,
  `topsisCloseness_normalizeMatrix_mono_leXY`,
  `topsisCloseness_normalizeMatrix_mono_atanassov_metricXY`.
- Section 6, Theorem 6.4 (lines 1609–1613): `topsisCloseness_mono_leZX`,
  `topsisCloseness_mono_atanassov_metricZX`, `topsisCloseness_mono_leAgg`,
  `topsisCloseness_mono_atanassov_metricAgg`, `topsisCloseness_mono_leLinearAgg`,
  `topsisCloseness_mono_atanassov_metricLinear`.
- Section 6, Example `\label{Exm-1-Cont}` / Table `\label{Tab-1c}` (lines 1093–1109, 1615–1624):
  `exm2Matrix`, `halfWeights`, `exm1Cont_closeness`.
- Section 6, Example `\label{Exm-2-Cont}` / Table `\label{Tab-2e}` (lines 1240–1256, 1626–1635):
  `exm3Matrix`, `exm2Cont_closeness`.
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-! ### Normalization and intuitionistic fuzzy ideal-points -/

/-- Normalized IF decision matrix: keeps entries on benefit attributes and complements entries on
cost attributes. -/
def normalizeMatrix {α ι : Type*} (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) :
    IFV :=
  if isBenefit j then R i j else (R i j).compl

/-- Definitional unfolding of `normalizeMatrix`. -/
lemma normalizeMatrix_def {α ι : Type*} (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) :
    normalizeMatrix R isBenefit i j = if isBenefit j then R i j else (R i j).compl := by rfl

/-- Evaluation of `normalizeMatrix`. -/
@[simp, grind =] lemma normalizeMatrix_apply {α ι : Type*} (R : α → ι → IFV)
    (isBenefit : ι → Bool) (i : α) (j : ι) :
    normalizeMatrix R isBenefit i j = if isBenefit j then R i j else (R i j).compl := by rfl

/-- Positive ideal-point `A⁺` of an IF decision matrix `R`, whose `j`-th entry has maximum
membership degree and minimum non-membership degree across all alternatives. -/
noncomputable def idealPos {α ι : Type*} [Fintype α] [Nonempty α] (R : α → ι → IFV) (j : ι) :
    IFV where
  mem := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (R i j).mem)
  nonMem := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).nonMem)
  mem_nonneg := by
    obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := α)
    exact le_trans (R i₀ j).mem_nonneg (Finset.le_sup' (fun i ↦ (R i j).mem) hi₀)
  nonMem_nonneg := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (R i j).nonMem_nonneg
  mem_add_nonMem_le_one := by
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : α ↦ (R i j).mem)
    have hmin : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).nonMem) ≤ (R i₀ j).nonMem :=
      Finset.inf'_le (fun i ↦ (R i j).nonMem) hi₀
    linarith [(R i₀ j).mem_add_nonMem_le_one]

/-- Membership degree of `idealPos R j`. -/
@[simp, grind =] lemma mem_idealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    (idealPos R j).mem = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (R i j).mem) := by rfl

/-- Non-membership degree of `idealPos R j`. -/
@[simp, grind =] lemma nonMem_idealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    (idealPos R j).nonMem = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).nonMem) := by
  rfl

/-- Every entry `R i j` is bounded above by the positive ideal-point `idealPos R j` in Atanassov's
partial order. -/
theorem entry_le_idealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (i : α) (j : ι) : R i j ≤ idealPos R j := by
  rw [IFV.le_iff, mem_idealPos, nonMem_idealPos]
  exact ⟨Finset.le_sup' (fun k ↦ (R k j).mem) (Finset.mem_univ i),
    Finset.inf'_le (fun k ↦ (R k j).nonMem) (Finset.mem_univ i)⟩

/-- The positive ideal-point `idealPos R j` coincides with the lattice join of column `j` in
`IFV`. -/
theorem idealPos_eq_sup' {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    idealPos R j = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ R i j) := by
  apply le_antisymm
  · rw [IFV.le_iff, mem_idealPos, nonMem_idealPos]
    refine ⟨Finset.sup'_le _ _ fun i hi ↦ ?_, Finset.le_inf' _ _ fun i hi ↦ ?_⟩
    · exact (IFV.le_iff.mp (Finset.le_sup' (fun k ↦ R k j) hi)).1
    · exact (IFV.le_iff.mp (Finset.le_sup' (fun k ↦ R k j) hi)).2
  · exact Finset.sup'_le _ _ fun i _ ↦ entry_le_idealPos R i j

/-- Negative ideal-point `A⁻` of an IF decision matrix `R`, whose `j`-th entry has minimum
membership degree and maximum non-membership degree across all alternatives. -/
noncomputable def idealNeg {α ι : Type*} [Fintype α] [Nonempty α] (R : α → ι → IFV) (j : ι) :
    IFV where
  mem := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).mem)
  nonMem := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (R i j).nonMem)
  mem_nonneg := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (R i j).mem_nonneg
  nonMem_nonneg := by
    obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := α)
    exact le_trans (R i₀ j).nonMem_nonneg (Finset.le_sup' (fun i ↦ (R i j).nonMem) hi₀)
  mem_add_nonMem_le_one := by
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : α ↦ (R i j).nonMem)
    have hmin : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).mem) ≤ (R i₀ j).mem :=
      Finset.inf'_le (fun i ↦ (R i j).mem) hi₀
    linarith [(R i₀ j).mem_add_nonMem_le_one]

/-- Membership degree of `idealNeg R j`. -/
@[simp, grind =] lemma mem_idealNeg {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    (idealNeg R j).mem = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (R i j).mem) := by rfl

/-- Non-membership degree of `idealNeg R j`. -/
@[simp, grind =] lemma nonMem_idealNeg {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    (idealNeg R j).nonMem = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (R i j).nonMem) := by
  rfl

/-- Every entry `R i j` is bounded below by the negative ideal-point `idealNeg R j` in Atanassov's
partial order. -/
theorem idealNeg_le_entry {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (i : α) (j : ι) : idealNeg R j ≤ R i j := by
  rw [IFV.le_iff, mem_idealNeg, nonMem_idealNeg]
  exact ⟨Finset.inf'_le (fun k ↦ (R k j).mem) (Finset.mem_univ i),
    Finset.le_sup' (fun k ↦ (R k j).nonMem) (Finset.mem_univ i)⟩

/-- The negative ideal-point `idealNeg R j` coincides with the lattice meet of column `j` in
`IFV`. -/
theorem idealNeg_eq_inf' {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (j : ι) :
    idealNeg R j = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ R i j) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun i _ ↦ idealNeg_le_entry R i j
  · rw [IFV.le_iff, mem_idealNeg, nonMem_idealNeg]
    refine ⟨Finset.le_inf' _ _ fun i hi ↦ ?_, Finset.sup'_le _ _ fun i hi ↦ ?_⟩
    · exact (IFV.le_iff.mp (Finset.inf'_le (fun k ↦ R k j) hi)).1
    · exact (IFV.le_iff.mp (Finset.inf'_le (fun k ↦ R k j) hi)).2

/-! ### Weighted similarities to ideal-points and relative closeness degrees -/

/-- Weighted similarity `S(A_i, A⁺) = 1 - ∑ j, w j * d (R i j) (idealPos R j)` between
alternative `i` and the positive ideal-point. -/
noncomputable def topsisSimPos {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) : ℝ :=
  1 - ∑ j : ι, w j * d (R i j) (idealPos R j)

/-- Definitional unfolding of `topsisSimPos`. -/
lemma topsisSimPos_def {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimPos d R w i = 1 - ∑ j : ι, w j * d (R i j) (idealPos R j) := by rfl

/-- Evaluation of `topsisSimPos`. -/
@[simp, grind =] lemma topsisSimPos_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimPos d R w i = 1 - ∑ j : ι, w j * d (R i j) (idealPos R j) := by rfl

/-- Bridge expressing `topsisSimPos` via `weightedSimilarity` on `AIFS ι`. -/
theorem topsisSimPos_eq_weightedSimilarity {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimPos d R w i =
      weightedSimilarity d w (IFV.toAIFS (R i)) (IFV.toAIFS (idealPos R)) := by
  simp only [topsisSimPos_apply, weightedSimilarity_apply, IFV.ofAIFS_toAIFS]

/-- Weighted similarity `S(A_i, A⁻) = 1 - ∑ j, w j * d (R i j) (idealNeg R j)` between
alternative `i` and the negative ideal-point. -/
noncomputable def topsisSimNeg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) : ℝ :=
  1 - ∑ j : ι, w j * d (R i j) (idealNeg R j)

/-- Definitional unfolding of `topsisSimNeg`. -/
lemma topsisSimNeg_def {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimNeg d R w i = 1 - ∑ j : ι, w j * d (R i j) (idealNeg R j) := by rfl

/-- Evaluation of `topsisSimNeg`. -/
@[simp, grind =] lemma topsisSimNeg_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimNeg d R w i = 1 - ∑ j : ι, w j * d (R i j) (idealNeg R j) := by rfl

/-- Bridge expressing `topsisSimNeg` via `weightedSimilarity` on `AIFS ι`. -/
theorem topsisSimNeg_eq_weightedSimilarity {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisSimNeg d R w i =
      weightedSimilarity d w (IFV.toAIFS (R i)) (IFV.toAIFS (idealNeg R)) := by
  simp only [topsisSimNeg_apply, weightedSimilarity_apply, IFV.ofAIFS_toAIFS]

/-- Relative closeness degree `C_i = S(A_i, A⁺) / (S(A_i, A⁺) + S(A_i, A⁻))` of alternative `i` to
the positive ideal-point. -/
noncomputable def topsisCloseness {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) : ℝ :=
  topsisSimPos d R w i / (topsisSimPos d R w i + topsisSimNeg d R w i)

/-- Definitional unfolding of `topsisCloseness`. -/
lemma topsisCloseness_def {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisCloseness d R w i =
      topsisSimPos d R w i / (topsisSimPos d R w i + topsisSimNeg d R w i) := by rfl

/-- Evaluation of `topsisCloseness`. -/
@[simp, grind =] lemma topsisCloseness_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (d : IFV → IFV → ℝ) (R : α → ι → IFV) (w : ι → ℝ) (i : α) :
    topsisCloseness d R w i =
      topsisSimPos d R w i / (topsisSimPos d R w i + topsisSimNeg d R w i) := by rfl

private lemma one_sub_weighted_sum_mem_Icc {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ j : ι, w j * f j ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∑ j : ι, w j * f j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nonneg j) (hf j).1
  have h1 : ∑ j : ι, w j * f j ≤ 1 := by
    calc ∑ j : ι, w j * f j
        ≤ ∑ j : ι, w j := Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hw_nonneg j) (hf j).2
      _ = 1 := hw_sum
  exact ⟨by linarith, by linarith⟩

/-- `topsisSimPos` lies in `[0, 1]` for `[0, 1]`-valued `d` and nonnegative normalized weights. -/
theorem topsisSimPos_mem_Icc {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {d : IFV → IFV → ℝ} (hd_Icc : ∀ a b, d a b ∈ Set.Icc (0 : ℝ) 1)
    (R : α → ι → IFV) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    topsisSimPos d R w i ∈ Set.Icc (0 : ℝ) 1 :=
  one_sub_weighted_sum_mem_Icc hw_nonneg hw_sum fun j ↦ hd_Icc (R i j) (idealPos R j)

/-- `topsisSimNeg` lies in `[0, 1]` for `[0, 1]`-valued `d` and nonnegative normalized weights. -/
theorem topsisSimNeg_mem_Icc {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {d : IFV → IFV → ℝ} (hd_Icc : ∀ a b, d a b ∈ Set.Icc (0 : ℝ) 1)
    (R : α → ι → IFV) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    topsisSimNeg d R w i ∈ Set.Icc (0 : ℝ) 1 :=
  one_sub_weighted_sum_mem_Icc hw_nonneg hw_sum fun j ↦ hd_Icc (R i j) (idealNeg R j)

/-- `topsisCloseness` lies in `[0, 1]` for `[0, 1]`-valued `d` and nonnegative normalized
weights. -/
theorem topsisCloseness_mem_Icc {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {d : IFV → IFV → ℝ} (hd_Icc : ∀ a b, d a b ∈ Set.Icc (0 : ℝ) 1)
    (R : α → ι → IFV) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    topsisCloseness d R w i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ topsisSimPos d R w i := (topsisSimPos_mem_Icc hd_Icc R hw_nonneg hw_sum i).1
  have hn : 0 ≤ topsisSimNeg d R w i := (topsisSimNeg_mem_Icc hd_Icc R hw_nonneg hw_sum i).1
  rw [topsisCloseness_apply]
  exact ⟨div_nonneg hp (add_nonneg hp hn),
    div_le_one_of_le₀ (le_add_of_nonneg_right hn) (add_nonneg hp hn)⟩

/-! ### Strict positivity of the TOPSIS denominator -/

private lemma leAgg_of_le (A B : BinaryAggregation) {a b : IFV} (h : a ≤ b) :
    leAgg A B a b := by
  rw [leAgg_iff]
  rcases eq_or_lt_of_le (evalAgg_mono A h) with heq | hlt
  · exact Or.inr ⟨heq, evalAgg_mono B h⟩
  · exact Or.inl hlt

/-- If nonnegative weights sum to `1` and the sum of distances to the positive and negative
ideal-points is strictly less than `2` on every attribute, then the TOPSIS denominator
`S(A_i, A⁺) + S(A_i, A⁻)` is strictly positive. -/
theorem topsisSimPos_add_topsisSimNeg_pos {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {d : IFV → IFV → ℝ} {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) {i : α}
    (hd_sum : ∀ j, d (R i j) (idealPos R j) + d (R i j) (idealNeg R j) < 2) :
    0 < topsisSimPos d R w i + topsisSimNeg d R w i := by
  have hex : ∃ j₀ : ι, 0 < w j₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : ι, w j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hw_nonneg j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hrew : topsisSimPos d R w i + topsisSimNeg d R w i =
      ∑ j : ι, w j * (2 - (d (R i j) (idealPos R j) + d (R i j) (idealNeg R j))) := by
    have h2 : (2 : ℝ) = ∑ j : ι, w j * 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [topsisSimPos_apply, topsisSimNeg_apply]
    have hcomb : ∑ j : ι, w j * (2 - (d (R i j) (idealPos R j) + d (R i j) (idealNeg R j))) =
        (∑ j : ι, w j * 2) -
          ((∑ j : ι, w j * d (R i j) (idealPos R j)) +
            (∑ j : ι, w j * d (R i j) (idealNeg R j))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb, ← h2]
    ring
  rw [hrew]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (hw_nonneg j) (by linarith [hd_sum j]))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (by linarith [hd_sum j₀])⟩

/-- The TOPSIS denominator under `metricXY lam` (`lam ≥ 1`) is strictly positive. -/
theorem topsisSimPos_add_topsisSimNeg_pos_metricXY {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {lam : ℝ} (hlam : 1 ≤ lam) (R : α → ι → IFV) {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    0 < topsisSimPos (metricXY lam) R w i + topsisSimNeg (metricXY lam) R w i :=
  topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
    metricXY_add_lt_two hlam
      (isIFAdmissibleOrder_leXY.of_le (idealNeg_le_entry R i j))
      (isIFAdmissibleOrder_leXY.of_le (entry_le_idealPos R i j))

/-- The TOPSIS denominator under `metricZX lam` (`lam ≥ 1`) is strictly positive. -/
theorem topsisSimPos_add_topsisSimNeg_pos_metricZX {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {lam : ℝ} (hlam : 1 ≤ lam) (R : α → ι → IFV) {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    0 < topsisSimPos (metricZX lam) R w i + topsisSimNeg (metricZX lam) R w i :=
  topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
    metricZX_add_lt_two hlam
      (isIFAdmissibleOrder_leZX.of_le (idealNeg_le_entry R i j))
      (isIFAdmissibleOrder_leZX.of_le (entry_le_idealPos R i j))

/-- The TOPSIS denominator under `metricAgg A B lam` (`lam ≥ 1`) is strictly positive. -/
theorem topsisSimPos_add_topsisSimNeg_pos_metricAgg {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] (A B : BinaryAggregation) {lam : ℝ} (hlam : 1 ≤ lam)
    (R : α → ι → IFV) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    0 < topsisSimPos (metricAgg A B lam) R w i + topsisSimNeg (metricAgg A B lam) R w i :=
  topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
    metricAgg_add_lt_two hlam
      (leAgg_of_le A B (idealNeg_le_entry R i j))
      (leAgg_of_le A B (entry_le_idealPos R i j))

/-- The TOPSIS denominator under `metricLinear γ₁ γ₂ lam` (`lam ≥ 1`) is strictly positive. -/
theorem topsisSimPos_add_topsisSimNeg_pos_metricLinear {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] (γ₁ γ₂ : unitInterval) {lam : ℝ} (hlam : 1 ≤ lam)
    (R : α → ι → IFV) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (i : α) :
    0 < topsisSimPos (metricLinear γ₁ γ₂ lam) R w i +
      topsisSimNeg (metricLinear γ₁ γ₂ lam) R w i :=
  topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
    metricLinear_add_lt_two hlam
      (leAgg_of_le (linearAgg γ₁) (linearAgg γ₂) (idealNeg_le_entry R i j))
      (leAgg_of_le (linearAgg γ₁) (linearAgg γ₂) (entry_le_idealPos R i j))

/-! ### Monotonicity of the proposed IF TOPSIS method -/

/-- General monotonicity theorem for the proposed IF TOPSIS method: for any IF-admissible linear
order `r` and `[0, 1]`-valued symmetric `r`-admissible distance `d` satisfying `d b c + d b a < 2`
along `r`-chains, dominance `∀ j, r (R i₁ j) (R i₂ j)` implies
`topsisCloseness d R w i₁ ≤ topsisCloseness d R w i₂`. -/
theorem topsisCloseness_mono_of_admissible {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {r : IFV → IFV → Prop} (hr : IsIFAdmissibleOrder r)
    {d : IFV → IFV → ℝ}
    (hd_Icc : ∀ a b, d a b ∈ Set.Icc (0 : ℝ) 1)
    (hd_symm : ∀ a b, d a b = d b a)
    (hd_adm : ∀ ⦃a b c⦄, r a b → r b c → d a b ≤ d a c ∧ d b c ≤ d a c)
    (hd_sum : ∀ ⦃a b c⦄, r a b → r b c → d b c + d b a < 2)
    {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, r (R i₁ j) (R i₂ j)) :
    topsisCloseness d R w i₁ ≤ topsisCloseness d R w i₂ := by
  have hd_neg (j : ι) : d (R i₁ j) (idealNeg R j) ≤ d (R i₂ j) (idealNeg R j) := by
    rw [hd_symm (R i₁ j), hd_symm (R i₂ j)]
    exact (hd_adm (hr.of_le (idealNeg_le_entry R i₁ j)) (h j)).1
  have hd_pos (j : ι) : d (R i₂ j) (idealPos R j) ≤ d (R i₁ j) (idealPos R j) :=
    (hd_adm (h j) (hr.of_le (entry_le_idealPos R i₂ j))).2
  have hsn_le : topsisSimNeg d R w i₂ ≤ topsisSimNeg d R w i₁ := by
    simp only [topsisSimNeg_apply]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hd_neg j) (hw_nonneg j)]
  have hsp_le : topsisSimPos d R w i₁ ≤ topsisSimPos d R w i₂ := by
    simp only [topsisSimPos_apply]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hd_pos j) (hw_nonneg j)]
  have h1p_nonneg : 0 ≤ topsisSimPos d R w i₁ :=
    (topsisSimPos_mem_Icc hd_Icc R hw_nonneg hw_sum i₁).1
  have h2p_nonneg : 0 ≤ topsisSimPos d R w i₂ :=
    (topsisSimPos_mem_Icc hd_Icc R hw_nonneg hw_sum i₂).1
  have h2n_nonneg : 0 ≤ topsisSimNeg d R w i₂ :=
    (topsisSimNeg_mem_Icc hd_Icc R hw_nonneg hw_sum i₂).1
  have hden1 : 0 < topsisSimPos d R w i₁ + topsisSimNeg d R w i₁ :=
    topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
      hd_sum (hr.of_le (idealNeg_le_entry R i₁ j)) (hr.of_le (entry_le_idealPos R i₁ j))
  have hden2 : 0 < topsisSimPos d R w i₂ + topsisSimNeg d R w i₂ :=
    topsisSimPos_add_topsisSimNeg_pos hw_nonneg hw_sum fun j ↦
      hd_sum (hr.of_le (idealNeg_le_entry R i₂ j)) (hr.of_le (entry_le_idealPos R i₂ j))
  rcases eq_or_lt_of_le h1p_nonneg with h0 | h1p_pos
  · rw [topsisCloseness_apply, topsisCloseness_apply, ← h0, zero_div]
    exact div_nonneg h2p_nonneg hden2.le
  · have h2p_pos : 0 < topsisSimPos d R w i₂ := lt_of_lt_of_le h1p_pos hsp_le
    have hrew1 : topsisCloseness d R w i₁ =
        1 / (1 + topsisSimNeg d R w i₁ / topsisSimPos d R w i₁) := by
      rw [topsisCloseness_apply]
      field_simp [h1p_pos.ne', hden1.ne']
    have hrew2 : topsisCloseness d R w i₂ =
        1 / (1 + topsisSimNeg d R w i₂ / topsisSimPos d R w i₂) := by
      rw [topsisCloseness_apply]
      field_simp [h2p_pos.ne', hden2.ne']
    have hratio : topsisSimNeg d R w i₂ / topsisSimPos d R w i₂ ≤
        topsisSimNeg d R w i₁ / topsisSimPos d R w i₁ := by
      rw [div_le_div_iff₀ h2p_pos h1p_pos]
      nlinarith
    have hdenom_pos : 0 < 1 + topsisSimNeg d R w i₂ / topsisSimPos d R w i₂ :=
      by positivity
    rw [hrew1, hrew2]
    exact one_div_le_one_div_of_le hdenom_pos (by linarith)

/-- Monotonicity of the proposed IF TOPSIS method with `metricXY lam` (`lam ≥ 1`) with respect to
Xu–Yager's linear order `leXY`. -/
theorem topsisCloseness_mono_leXY {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, leXY (R i₁ j) (R i₂ j)) :
    topsisCloseness (metricXY lam) R w i₁ ≤ topsisCloseness (metricXY lam) R w i₂ :=
  topsisCloseness_mono_of_admissible isIFAdmissibleOrder_leXY (metricXY_mem_Icc hlam)
    (metricXY_symm lam) (fun _ _ _ ↦ metricXY_admissible hlam)
    (fun _ _ _ ↦ metricXY_add_lt_two hlam) hw_nonneg hw_sum h

/-- Monotonicity of the proposed IF TOPSIS method with `metricXY lam` (`lam ≥ 1`) with respect to
Atanassov's partial order `≤`. -/
theorem topsisCloseness_mono_atanassov_metricXY {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, R i₁ j ≤ R i₂ j) :
    topsisCloseness (metricXY lam) R w i₁ ≤ topsisCloseness (metricXY lam) R w i₂ :=
  topsisCloseness_mono_leXY hlam hw_nonneg hw_sum fun j ↦ isIFAdmissibleOrder_leXY.of_le (h j)

/-- Monotonicity of the proposed IF TOPSIS method with `metricZX lam` (`lam ≥ 1`) with respect to
Zhang–Xu's linear order `leZX`. -/
theorem topsisCloseness_mono_leZX {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, leZX (R i₁ j) (R i₂ j)) :
    topsisCloseness (metricZX lam) R w i₁ ≤ topsisCloseness (metricZX lam) R w i₂ :=
  topsisCloseness_mono_of_admissible isIFAdmissibleOrder_leZX (metricZX_mem_Icc hlam)
    (metricZX_symm lam) (fun _ _ _ ↦ metricZX_admissible hlam)
    (fun _ _ _ ↦ metricZX_add_lt_two hlam) hw_nonneg hw_sum h

/-- Monotonicity of the proposed IF TOPSIS method with `metricZX lam` (`lam ≥ 1`) with respect to
Atanassov's partial order `≤`. -/
theorem topsisCloseness_mono_atanassov_metricZX {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, R i₁ j ≤ R i₂ j) :
    topsisCloseness (metricZX lam) R w i₁ ≤ topsisCloseness (metricZX lam) R w i₂ :=
  topsisCloseness_mono_leZX hlam hw_nonneg hw_sum fun j ↦ isIFAdmissibleOrder_leZX.of_le (h j)

/-- Monotonicity of the proposed IF TOPSIS method with `metricAgg A B lam` (`lam ≥ 1`) with respect
to `leAgg A B` for any separating pair `(A, B)`. -/
theorem topsisCloseness_mono_leAgg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {A B : BinaryAggregation} (hAB : IsSeparatingPair A B)
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, leAgg A B (R i₁ j) (R i₂ j)) :
    topsisCloseness (metricAgg A B lam) R w i₁ ≤ topsisCloseness (metricAgg A B lam) R w i₂ :=
  topsisCloseness_mono_of_admissible (isIFAdmissibleOrder_leAgg hAB)
    (metricAgg_mem_Icc A B hlam) (metricAgg_symm A B lam)
    (fun _ _ _ ↦ metricAgg_admissible hlam) (fun _ _ _ ↦ metricAgg_add_lt_two hlam)
    hw_nonneg hw_sum h

/-- Monotonicity of the proposed IF TOPSIS method with `metricAgg A B lam` (`lam ≥ 1`) with respect
to Atanassov's partial order `≤` for any separating pair `(A, B)`. -/
theorem topsisCloseness_mono_atanassov_metricAgg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {A B : BinaryAggregation} (hAB : IsSeparatingPair A B)
    {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, R i₁ j ≤ R i₂ j) :
    topsisCloseness (metricAgg A B lam) R w i₁ ≤ topsisCloseness (metricAgg A B lam) R w i₂ :=
  topsisCloseness_mono_leAgg hAB hlam hw_nonneg hw_sum fun j ↦
    (isIFAdmissibleOrder_leAgg hAB).of_le (h j)

/-- Monotonicity of the proposed IF TOPSIS method with `metricLinear γ₁ γ₂ lam` (`lam ≥ 1`) with
respect to `leAgg (linearAgg γ₁) (linearAgg γ₂)` for any `γ₁ ≠ γ₂`. -/
theorem topsisCloseness_mono_leLinearAgg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) {lam : ℝ} (hlam : 1 ≤ lam)
    {R : α → ι → IFV} {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, leAgg (linearAgg γ₁) (linearAgg γ₂) (R i₁ j) (R i₂ j)) :
    topsisCloseness (metricLinear γ₁ γ₂ lam) R w i₁ ≤
      topsisCloseness (metricLinear γ₁ γ₂ lam) R w i₂ :=
  topsisCloseness_mono_of_admissible (isIFAdmissibleOrder_leLinearAgg hne)
    (metricLinear_mem_Icc γ₁ γ₂ hlam) (metricLinear_symm γ₁ γ₂ lam)
    (fun _ _ _ ↦ metricLinear_admissible hlam) (fun _ _ _ ↦ metricLinear_add_lt_two hlam)
    hw_nonneg hw_sum h

/-- Monotonicity of the proposed IF TOPSIS method with `metricLinear γ₁ γ₂ lam` (`lam ≥ 1`) with
respect to Atanassov's partial order `≤` for any `γ₁ ≠ γ₂`. -/
theorem topsisCloseness_mono_atanassov_metricLinear {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) {lam : ℝ} (hlam : 1 ≤ lam)
    {R : α → ι → IFV} {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α} (h : ∀ j, R i₁ j ≤ R i₂ j) :
    topsisCloseness (metricLinear γ₁ γ₂ lam) R w i₁ ≤
      topsisCloseness (metricLinear γ₁ γ₂ lam) R w i₂ :=
  topsisCloseness_mono_leLinearAgg hne hlam hw_nonneg hw_sum fun j ↦
    (isIFAdmissibleOrder_leLinearAgg hne).of_le (h j)

/-- Monotonicity of the proposed IF TOPSIS method with `metricXY lam` applied to a normalized
decision matrix with benefit and cost attributes under `leXY`. -/
theorem topsisCloseness_normalizeMatrix_mono_leXY {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV} (isBenefit : ι → Bool)
    {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) {i₁ i₂ : α}
    (h : ∀ j, if isBenefit j then leXY (R i₁ j) (R i₂ j)
      else leXY (R i₁ j).compl (R i₂ j).compl) :
    topsisCloseness (metricXY lam) (normalizeMatrix R isBenefit) w i₁ ≤
      topsisCloseness (metricXY lam) (normalizeMatrix R isBenefit) w i₂ := by
  apply topsisCloseness_mono_leXY hlam hw_nonneg hw_sum
  intro j
  simp only [normalizeMatrix_apply]
  cases hb : isBenefit j <;> simpa [hb] using h j

/-- Monotonicity of the proposed IF TOPSIS method with `metricXY lam` applied to a normalized
decision matrix with benefit and cost attributes under Atanassov's order (`R i₁ j ≤ R i₂ j` on
benefit attributes and `R i₂ j ≤ R i₁ j` on cost attributes). -/
theorem topsisCloseness_normalizeMatrix_mono_atanassov_metricXY {α ι : Type*} [Fintype α]
    [Nonempty α] [Fintype ι] {lam : ℝ} (hlam : 1 ≤ lam) {R : α → ι → IFV}
    (isBenefit : ι → Bool) {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {i₁ i₂ : α}
    (h : ∀ j, if isBenefit j then R i₁ j ≤ R i₂ j else R i₂ j ≤ R i₁ j) :
    topsisCloseness (metricXY lam) (normalizeMatrix R isBenefit) w i₁ ≤
      topsisCloseness (metricXY lam) (normalizeMatrix R isBenefit) w i₂ := by
  apply topsisCloseness_mono_atanassov_metricXY hlam hw_nonneg hw_sum
  intro j
  simp only [normalizeMatrix_apply]
  cases hb : isBenefit j
  · simp only [Bool.false_eq_true, ↓reduceIte, IFV.compl_le_compl_iff]
    simpa only [hb, Bool.false_eq_true, ↓reduceIte] using h j
  · simpa only [hb, ↓reduceIte] using h j

/-! ### Continuation examples -/

/-- Equal two-attribute weight vector `(1/2, 1/2)`. -/
noncomputable def halfWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `halfWeights`. -/
lemma halfWeights_def (j : Fin 2) : halfWeights j = 1 / 2 := by rfl

/-- Evaluation of `halfWeights`. -/
@[simp, grind =] lemma halfWeights_apply (j : Fin 2) : halfWeights j = 1 / 2 := by rfl

/-- Sum of `halfWeights` equals `1`. -/
theorem sum_halfWeights : ∑ j : Fin 2, halfWeights j = 1 := by
  rw [Fin.sum_univ_two, halfWeights_apply, halfWeights_apply]
  norm_num

/-- Decision matrix of the first four-alternative, two-attribute continuation example: rows
`⟨0, 1⟩`, `⟨0.99, 0.0001⟩`, `⟨0.990199, 0.000049⟩`, `⟨1, 0⟩`. -/
noncomputable def exm2Matrix : Fin 4 → Fin 2 → IFV
  | 0, _ => ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
  | 1, _ => ⟨99 / 100, 1 / 10000, by norm_num, by norm_num, by norm_num⟩
  | 2, _ => ⟨990199 / 1000000, 49 / 1000000, by norm_num, by norm_num, by norm_num⟩
  | 3, _ => ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- Row `0` of `exm2Matrix` equals `⊥`. -/
@[simp, grind =] lemma exm2Matrix_zero (j : Fin 2) : exm2Matrix 0 j = ⊥ := by
  ext <;> simp [exm2Matrix]

/-- Membership degree of row `1` of `exm2Matrix`. -/
@[simp, grind =] lemma exm2Matrix_one_mem (j : Fin 2) : (exm2Matrix 1 j).mem = 99 / 100 := by rfl

/-- Non-membership degree of row `1` of `exm2Matrix`. -/
@[simp, grind =] lemma exm2Matrix_one_nonMem (j : Fin 2) :
    (exm2Matrix 1 j).nonMem = 1 / 10000 := by rfl

/-- Membership degree of row `2` of `exm2Matrix`. -/
@[simp, grind =] lemma exm2Matrix_two_mem (j : Fin 2) :
    (exm2Matrix 2 j).mem = 990199 / 1000000 := by rfl

/-- Non-membership degree of row `2` of `exm2Matrix`. -/
@[simp, grind =] lemma exm2Matrix_two_nonMem (j : Fin 2) :
    (exm2Matrix 2 j).nonMem = 49 / 1000000 := by rfl

/-- Row `3` of `exm2Matrix` equals `⊤`. -/
@[simp, grind =] lemma exm2Matrix_three (j : Fin 2) : exm2Matrix 3 j = ⊤ := by
  ext <;> simp [exm2Matrix]

/-- Decision matrix of the second four-alternative, two-attribute continuation example: rows
`⟨0, 1⟩`, `⟨0.3, 0⟩`, `⟨0.64, 0.36⟩`, `⟨1, 0⟩`. -/
noncomputable def exm3Matrix : Fin 4 → Fin 2 → IFV
  | 0, _ => ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
  | 1, _ => ⟨3 / 10, 0, by norm_num, by norm_num, by norm_num⟩
  | 2, _ => ⟨64 / 100, 36 / 100, by norm_num, by norm_num, by norm_num⟩
  | 3, _ => ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- Row `0` of `exm3Matrix` equals `⊥`. -/
@[simp, grind =] lemma exm3Matrix_zero (j : Fin 2) : exm3Matrix 0 j = ⊥ := by
  ext <;> simp [exm3Matrix]

/-- Membership degree of row `1` of `exm3Matrix`. -/
@[simp, grind =] lemma exm3Matrix_one_mem (j : Fin 2) : (exm3Matrix 1 j).mem = 3 / 10 := by rfl

/-- Non-membership degree of row `1` of `exm3Matrix`. -/
@[simp, grind =] lemma exm3Matrix_one_nonMem (j : Fin 2) : (exm3Matrix 1 j).nonMem = 0 := by rfl

/-- Membership degree of row `2` of `exm3Matrix`. -/
@[simp, grind =] lemma exm3Matrix_two_mem (j : Fin 2) : (exm3Matrix 2 j).mem = 64 / 100 := by rfl

/-- Non-membership degree of row `2` of `exm3Matrix`. -/
@[simp, grind =] lemma exm3Matrix_two_nonMem (j : Fin 2) :
    (exm3Matrix 2 j).nonMem = 36 / 100 := by rfl

/-- Row `3` of `exm3Matrix` equals `⊤`. -/
@[simp, grind =] lemma exm3Matrix_three (j : Fin 2) : exm3Matrix 3 j = ⊤ := by
  ext <;> simp [exm3Matrix]

private theorem idealPos_eq_top_of_exists {α ι : Type*} [Fintype α] [Nonempty α]
    {R : α → ι → IFV} {j : ι} (h : ∃ i, R i j = ⊤) : idealPos R j = ⊤ := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm le_top (hi ▸ entry_le_idealPos R i j)

private theorem idealNeg_eq_bot_of_exists {α ι : Type*} [Fintype α] [Nonempty α]
    {R : α → ι → IFV} {j : ι} (h : ∃ i, R i j = ⊥) : idealNeg R j = ⊥ := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (hi ▸ idealNeg_le_entry R i j) bot_le

private theorem topsisCloseness_const_row_eq {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {d : IFV → IFV → ℝ} {R : α → ι → IFV} {w : ι → ℝ} (hw_sum : ∑ j, w j = 1)
    {i : α} {x : IFV} (hrow : ∀ j, R i j = x)
    (hpos : ∀ j, idealPos R j = ⊤) (hneg : ∀ j, idealNeg R j = ⊥) :
    topsisCloseness d R w i =
      (1 - d x ⊤) / ((1 - d x ⊤) + (1 - d x ⊥)) := by
  have hp : topsisSimPos d R w i = 1 - d x ⊤ := by
    rw [topsisSimPos_apply]
    have hsum : ∑ j : ι, w j * d (R i j) (idealPos R j) = d x ⊤ := by
      calc ∑ j : ι, w j * d (R i j) (idealPos R j)
          = ∑ j : ι, w j * d x ⊤ := Finset.sum_congr rfl fun j _ ↦ by rw [hrow j, hpos j]
        _ = (∑ j : ι, w j) * d x ⊤ := by rw [← Finset.sum_mul]
        _ = d x ⊤ := by rw [hw_sum, one_mul]
    rw [hsum]
  have hn : topsisSimNeg d R w i = 1 - d x ⊥ := by
    rw [topsisSimNeg_apply]
    have hsum : ∑ j : ι, w j * d (R i j) (idealNeg R j) = d x ⊥ := by
      calc ∑ j : ι, w j * d (R i j) (idealNeg R j)
          = ∑ j : ι, w j * d x ⊥ := Finset.sum_congr rfl fun j _ ↦ by rw [hrow j, hneg j]
        _ = (∑ j : ι, w j) * d x ⊥ := by rw [← Finset.sum_mul]
        _ = d x ⊥ := by rw [hw_sum, one_mul]
    rw [hsum]
  rw [topsisCloseness_apply, hp, hn]

private theorem topsisCloseness_metricXY_one_interior {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {R : α → ι → IFV} {w : ι → ℝ} (hw_sum : ∑ j, w j = 1)
    {i : α} {x : IFV} (hrow : ∀ j, R i j = x)
    (hpos : ∀ j, idealPos R j = ⊤) (hneg : ∀ j, idealNeg R j = ⊥)
    (hgt : -1 < x.score) (hlt : x.score < 1) :
    topsisCloseness (metricXY 1) R w i = (1 + x.score) / 2 := by
  classical
  rw [topsisCloseness_const_row_eq hw_sum hrow hpos hneg]
  have htop : (⊤ : IFV).score = 1 := by simp [IFV.score_apply]
  have hbot : (⊥ : IFV).score = -1 := by simp [IFV.score_apply]
  have hd_top : metricXY 1 x ⊤ = (2 - x.score) / 3 := by
    rw [metricXY_apply, htop, ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim,
      abs_of_neg (sub_neg.mpr hlt)]
    ring
  have hd_bot : metricXY 1 x ⊥ = (2 + x.score) / 3 := by
    rw [metricXY_apply, hbot, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim,
      abs_of_pos (by linarith)]
    ring
  rw [hd_top, hd_bot]
  ring

private theorem topsisCloseness_metricXY_one_bot {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {R : α → ι → IFV} {w : ι → ℝ} (hw_sum : ∑ j, w j = 1) {i : α}
    (hrow : ∀ j, R i j = ⊥) (hpos : ∀ j, idealPos R j = ⊤) (hneg : ∀ j, idealNeg R j = ⊥) :
    topsisCloseness (metricXY 1) R w i = 0 := by
  rw [topsisCloseness_const_row_eq hw_sum hrow hpos hneg,
    (metricXY_eq_one_iff le_rfl ⊥ ⊤).mpr (Or.inl ⟨rfl, rfl⟩),
    (metricXY_eq_zero_iff le_rfl ⊥ ⊥).mpr rfl]
  norm_num

private theorem topsisCloseness_metricXY_one_top {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] {R : α → ι → IFV} {w : ι → ℝ} (hw_sum : ∑ j, w j = 1) {i : α}
    (hrow : ∀ j, R i j = ⊤) (hpos : ∀ j, idealPos R j = ⊤) (hneg : ∀ j, idealNeg R j = ⊥) :
    topsisCloseness (metricXY 1) R w i = 1 := by
  rw [topsisCloseness_const_row_eq hw_sum hrow hpos hneg,
    (metricXY_eq_zero_iff le_rfl ⊤ ⊤).mpr rfl,
    (metricXY_eq_one_iff le_rfl ⊤ ⊥).mpr (Or.inr ⟨rfl, rfl⟩)]
  norm_num

/-- The positive ideal-point of `exm2Matrix` is `⊤` on every attribute. -/
theorem idealPos_exm2Matrix (j : Fin 2) : idealPos exm2Matrix j = ⊤ :=
  idealPos_eq_top_of_exists ⟨3, exm2Matrix_three j⟩

/-- The negative ideal-point of `exm2Matrix` is `⊥` on every attribute. -/
theorem idealNeg_exm2Matrix (j : Fin 2) : idealNeg exm2Matrix j = ⊥ :=
  idealNeg_eq_bot_of_exists ⟨0, exm2Matrix_zero j⟩

/-- Exact relative closeness degrees and strict ranking (`A₄ ≻ A₃ ≻ A₂ ≻ A₁`) on `exm2Matrix`
with `metricXY 1` and equal weights `halfWeights`. -/
theorem exm1Cont_closeness :
    let C := topsisCloseness (metricXY 1) exm2Matrix halfWeights
    C 0 = 0 ∧ C 1 = 99495 / 100000 ∧ C 2 = 995075 / 1000000 ∧ C 3 = 1 ∧
      C 0 < C 1 ∧ C 1 < C 2 ∧ C 2 < C 3 := by
  intro C
  have h0 : C 0 = 0 := topsisCloseness_metricXY_one_bot sum_halfWeights
    exm2Matrix_zero idealPos_exm2Matrix idealNeg_exm2Matrix
  have h1 : C 1 = 99495 / 100000 := by
    have hscore : (exm2Matrix 1 0).score = 9899 / 10000 := by
      rw [IFV.score_apply, exm2Matrix_one_mem, exm2Matrix_one_nonMem]; norm_num
    rw [show C 1 = topsisCloseness (metricXY 1) exm2Matrix halfWeights 1 from rfl,
      topsisCloseness_metricXY_one_interior (x := exm2Matrix 1 0) sum_halfWeights
        (fun j ↦ by fin_cases j <;> rfl) idealPos_exm2Matrix idealNeg_exm2Matrix
        (by linarith) (by linarith), hscore]
    norm_num
  have h2 : C 2 = 995075 / 1000000 := by
    have hscore : (exm2Matrix 2 0).score = 99015 / 100000 := by
      rw [IFV.score_apply, exm2Matrix_two_mem, exm2Matrix_two_nonMem]; norm_num
    rw [show C 2 = topsisCloseness (metricXY 1) exm2Matrix halfWeights 2 from rfl,
      topsisCloseness_metricXY_one_interior (x := exm2Matrix 2 0) sum_halfWeights
        (fun j ↦ by fin_cases j <;> rfl) idealPos_exm2Matrix idealNeg_exm2Matrix
        (by linarith) (by linarith), hscore]
    norm_num
  have h3 : C 3 = 1 := topsisCloseness_metricXY_one_top sum_halfWeights
    exm2Matrix_three idealPos_exm2Matrix idealNeg_exm2Matrix
  exact ⟨h0, h1, h2, h3, by linarith, by linarith, by linarith⟩

/-- The positive ideal-point of `exm3Matrix` is `⊤` on every attribute. -/
theorem idealPos_exm3Matrix (j : Fin 2) : idealPos exm3Matrix j = ⊤ :=
  idealPos_eq_top_of_exists ⟨3, exm3Matrix_three j⟩

/-- The negative ideal-point of `exm3Matrix` is `⊥` on every attribute. -/
theorem idealNeg_exm3Matrix (j : Fin 2) : idealNeg exm3Matrix j = ⊥ :=
  idealNeg_eq_bot_of_exists ⟨0, exm3Matrix_zero j⟩

/-- Exact relative closeness degrees and strict ranking (`A₄ ≻ A₂ ≻ A₃ ≻ A₁`) on `exm3Matrix`
with `metricXY 1` and equal weights `halfWeights`. -/
theorem exm2Cont_closeness :
    let C := topsisCloseness (metricXY 1) exm3Matrix halfWeights
    C 0 = 0 ∧ C 1 = 65 / 100 ∧ C 2 = 64 / 100 ∧ C 3 = 1 ∧
      C 0 < C 2 ∧ C 2 < C 1 ∧ C 1 < C 3 := by
  intro C
  have h0 : C 0 = 0 := topsisCloseness_metricXY_one_bot sum_halfWeights
    exm3Matrix_zero idealPos_exm3Matrix idealNeg_exm3Matrix
  have h1 : C 1 = 65 / 100 := by
    have hscore : (exm3Matrix 1 0).score = 3 / 10 := by
      rw [IFV.score_apply, exm3Matrix_one_mem, exm3Matrix_one_nonMem]; norm_num
    rw [show C 1 = topsisCloseness (metricXY 1) exm3Matrix halfWeights 1 from rfl,
      topsisCloseness_metricXY_one_interior (x := exm3Matrix 1 0) sum_halfWeights
        (fun j ↦ by fin_cases j <;> rfl) idealPos_exm3Matrix idealNeg_exm3Matrix
        (by linarith) (by linarith), hscore]
    norm_num
  have h2 : C 2 = 64 / 100 := by
    have hscore : (exm3Matrix 2 0).score = 28 / 100 := by
      rw [IFV.score_apply, exm3Matrix_two_mem, exm3Matrix_two_nonMem]; norm_num
    rw [show C 2 = topsisCloseness (metricXY 1) exm3Matrix halfWeights 2 from rfl,
      topsisCloseness_metricXY_one_interior (x := exm3Matrix 2 0) sum_halfWeights
        (fun j ↦ by fin_cases j <;> rfl) idealPos_exm3Matrix idealNeg_exm3Matrix
        (by linarith) (by linarith), hscore]
    norm_num
  have h3 : C 3 = 1 := topsisCloseness_metricXY_one_top sum_halfWeights
    exm3Matrix_three idealPos_exm3Matrix idealNeg_exm3Matrix
  exact ⟨h0, h1, h2, h3, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2206_02567

