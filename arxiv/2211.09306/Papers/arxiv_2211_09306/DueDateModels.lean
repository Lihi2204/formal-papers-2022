module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar, Michael Gomez, Tony Shi, and Tony
Schmitz, "Integration of discrete-event dynamics and machining dynamics for machine tool: modeling,
analysis and algorithms", arXiv:2211.09306 (v1), https://arxiv.org/abs/2211.09306v1. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_09306.CostAndMakespan

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated Optimization of Cost and Due Date (IDM-CD): Models (M3-1) and (M3-2)

This module formalizes Sections 5.1 and 5.2 of Section 5 (`sec:IDM_CD`) of Ma et al., *Integration
of discrete-event dynamics and machining dynamics for machine tool: modeling, analysis and
algorithms* (`arXiv:2211.09306v1`):

- **Completion-time disjunctive MIO formulation (M3-1)** (`IsFeasibleM31`, `IsOptimalM31`,
  `bigMCompletion`, `isFeasibleM2_iff_exists_isFeasibleM31_constDueDate`,
  `isOptimalM2_iff_exists_isOptimalM31_constDueDate`): formalizes Model (M3-1), the natural
  big-$M$ bound $M = \sum_j \max_i h_{ij}$, and Remark 1 (feasibility and optimality equivalence
  between IDM-CD with uniform due dates $d_j = c$ and IDM-CM / Model (M2)).
- **Linear-ordering quadratic IO formulation (M3-2) and linearized MIO formulation (M3-2-L)**
  (`IsFeasibleM32`, `IsOptimalM32`, `IsGloverLinearized`, `IsFeasibleM32L`,
  `IsOptimalM32L`, `bigMMaxTime`): formalizes Model (M3-2), the full Glover linearization
  (Eq. `eq:linearization-1`), the reduced linearization (Eq. `eq:linearization-2`) giving Model
  (M3-2-L), and **Lemma 5.1** (`isOptimalM32_of_isOptimalM32L` and
  `isOptimalM32L_of_isOptimalM32`).

Section 5.3 (positional formulations (M3-3) and (M3-3-L), Lemma 5.2), cross-formulation
equivalence between (M3-1), (M3-2), and (M3-3), and intended-domain non-vacuity witnesses are
formalized in `Papers.arxiv_2211_09306.PositionalAndEquivalence`.

## Main declarations

- `Papers.arxiv_2211_09306.selectedTime`, `Papers.arxiv_2211_09306.maxOrderTime`,
  `Papers.arxiv_2211_09306.bigMCompletion`, `Papers.arxiv_2211_09306.bigMMaxTime`: order
  processing time under speed choice `x` and the candidate-time / big-$M$ constants from Section 5.
- `Papers.arxiv_2211_09306.IsFeasibleM31`, `Papers.arxiv_2211_09306.IsOptimalM31`,
  `Papers.arxiv_2211_09306.isFeasibleM2_iff_exists_isFeasibleM31_constDueDate`,
  `Papers.arxiv_2211_09306.isOptimalM2_iff_exists_isOptimalM31_constDueDate`: Model (M3-1) and
  Remark 1.
- `Papers.arxiv_2211_09306.IsFeasibleM32`, `Papers.arxiv_2211_09306.IsOptimalM32`,
  `Papers.arxiv_2211_09306.IsGloverLinearized`, `Papers.arxiv_2211_09306.IsFeasibleM32L`,
  `Papers.arxiv_2211_09306.IsOptimalM32L`,
  `Papers.arxiv_2211_09306.isGloverLinearized_iff_eq_mul`,
  `Papers.arxiv_2211_09306.isOptimalM32_of_isOptimalM32L`,
  `Papers.arxiv_2211_09306.isOptimalM32L_of_isOptimalM32`: Models (M3-2), (M3-2-L), Glover
  equivalence, and Lemma 5.1.

## Source correspondence

Corresponds to `IDM.tex` Sections 5.1–5.2:
- Section 5.1: `IsFeasibleM31`, `IsOptimalM31` (`\label{M3-1}`,
  `\label{cons:M3-1-1}`–`\label{cons:M3-1-6}`), `bigMCompletion`, Remark 1
  (`isFeasibleM2_iff_exists_isFeasibleM31_constDueDate`,
  `isOptimalM2_iff_exists_isOptimalM31_constDueDate`).
- Section 5.2: `IsFeasibleM32`, `IsOptimalM32`
  (`\label{M3-2}`, `\label{cons:M3-2-1}`–`\label{cons:M3-2-5}`), `IsGloverLinearized`,
  `isGloverLinearized_iff_eq_mul`, `IsFeasibleM32L`,
  `IsOptimalM32L` (`\label{M3-2L}`, `\label{cons:M3-2L-1}`–`\label{cons:M3-2L-7}`),
  `bigMMaxTime`, Lemma `\label{lemma:linearization_equivalence}`
  (`isOptimalM32_of_isOptimalM32L`).

## Formalization Notes

See `README.md#formalization-notes` for details on diagonal precedence variables in (M3-2)
and (M3-2-L).
-/

@[expose] public section

namespace Papers.arxiv_2211_09306

open scoped Matrix

/-! ### Shared order-processing-time helpers and big-$M$ constants -/

section Helpers

variable {m n : ℕ}

/-- Selected total processing time $\sum_{i \in \mathcal{I}} h_{ij} x_{ij}$ of order `j` under
speed assignment matrix `x`. -/
noncomputable def selectedTime (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : ℝ :=
  ∑ i : Fin m, inst.totalTimeMatrix i j * x i j

/-- Definitional unfolding of `selectedTime`. -/
lemma selectedTime_def (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    selectedTime inst x j = ∑ i : Fin m, inst.totalTimeMatrix i j * x i j :=
  rfl

/-- The sum of selected order processing times equals `makespan inst x`. -/
theorem sum_selectedTime_eq_makespan (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j : Fin n, selectedTime inst x j = makespan inst x :=
  rfl

/-- Under a speed indicator `speedIndicator s`, `selectedTime` of order `j` is `h_{s(j), j}`. -/
theorem selectedTime_speedIndicator (inst : OrderInstance m n) (s : Fin n → Fin m) (j : Fin n) :
    selectedTime inst (OrderInstance.speedIndicator s) j = inst.totalTimeMatrix (s j) j := by
  rw [selectedTime_def]
  rw [Finset.sum_eq_single (s j)]
  · simp [OrderInstance.speedIndicator_apply]
  · intro i _ hi
    simp [OrderInstance.speedIndicator_apply, hi.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- If all entries of `inst.totalTimeMatrix` are nonnegative and `x` is (M1)-feasible, then
`selectedTime inst x j` is nonnegative. -/
theorem selectedTime_nonneg {inst : OrderInstance m n}
    (hh : ∀ i j, 0 ≤ inst.totalTimeMatrix i j) {x : Matrix (Fin m) (Fin n) ℝ}
    (hx : IsFeasibleM1 x) (j : Fin n) :
    0 ≤ selectedTime inst x j := by
  rw [selectedTime_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i j) (hx.2 i j).nonneg

/-- Maximum candidate processing time $\max_{i \in \mathcal{I}} h_{ij}$ for order `j` (defined
for `hm : 0 < m`). -/
noncomputable def maxOrderTime (inst : OrderInstance m n) (hm : 0 < m) (j : Fin n) : ℝ :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ inst.totalTimeMatrix i j

/-- Each candidate processing time `h_{ij}` is bounded above by `maxOrderTime inst hm j`. -/
theorem totalTimeMatrix_le_maxOrderTime (inst : OrderInstance m n) (hm : 0 < m)
    (i : Fin m) (j : Fin n) :
    inst.totalTimeMatrix i j ≤ maxOrderTime inst hm j := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.le_sup' (f := fun k : Fin m ↦ inst.totalTimeMatrix k j) (Finset.mem_univ i)

/-- Under any (M1)-feasible speed selection `x`, `selectedTime inst x j ≤ maxOrderTime inst hm j`.
-/
theorem selectedTime_le_maxOrderTime (inst : OrderInstance m n) (hm : 0 < m)
    {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM1 x) (j : Fin n) :
    selectedTime inst x j ≤ maxOrderTime inst hm j := by
  obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hx
  rw [selectedTime_speedIndicator]
  exact totalTimeMatrix_le_maxOrderTime inst hm (s j) j

/-- Natural big-$M$ constant $M = \sum_{j \in \mathcal{J}} \max_{i \in \mathcal{I}} h_{ij}$ for
Model (M3-1) (`IDM.tex` line 624). -/
noncomputable def bigMCompletion (inst : OrderInstance m n) (hm : 0 < m) : ℝ :=
  ∑ j : Fin n, maxOrderTime inst hm j

/-- Definitional unfolding of `bigMCompletion`. -/
lemma bigMCompletion_def (inst : OrderInstance m n) (hm : 0 < m) :
    bigMCompletion inst hm = ∑ j : Fin n, maxOrderTime inst hm j :=
  rfl

/-- The makespan of any (M1)-feasible speed selection `x` is bounded above by `bigMCompletion`. -/
theorem makespan_le_bigMCompletion (inst : OrderInstance m n) (hm : 0 < m)
    {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM1 x) :
    makespan inst x ≤ bigMCompletion inst hm := by
  rw [← sum_selectedTime_eq_makespan, bigMCompletion_def]
  exact Finset.sum_le_sum fun j _ ↦ selectedTime_le_maxOrderTime inst hm hx j

/-- Natural big-$M$ constant $M = \max_{i, j} h_{ij}$ for Models (M3-2-L) and (M3-3-L) (`IDM.tex`
lines 703 and 812), defined for `hm : 0 < m` and `hn : 0 < n`. -/
noncomputable def bigMMaxTime (inst : OrderInstance m n) (hm : 0 < m) (hn : 0 < n) : ℝ :=
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin m × Fin n ↦ inst.totalTimeMatrix p.1 p.2

/-- Every entry `h_{ij}` is bounded above by `bigMMaxTime`. -/
theorem totalTimeMatrix_le_bigMMaxTime (inst : OrderInstance m n) (hm : 0 < m) (hn : 0 < n)
    (i : Fin m) (j : Fin n) :
    inst.totalTimeMatrix i j ≤ bigMMaxTime inst hm hn := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  exact Finset.le_sup' (f := fun p : Fin m × Fin n ↦ inst.totalTimeMatrix p.1 p.2)
    (Finset.mem_univ (i, j))

/-- Under any (M1)-feasible speed selection `x`, `selectedTime inst x j ≤ bigMMaxTime`. -/
theorem selectedTime_le_bigMMaxTime (inst : OrderInstance m n) (hm : 0 < m) (hn : 0 < n)
    {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM1 x) (j : Fin n) :
    selectedTime inst x j ≤ bigMMaxTime inst hm hn := by
  obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hx
  rw [selectedTime_speedIndicator]
  exact totalTimeMatrix_le_bigMMaxTime inst hm hn (s j) j

end Helpers

/-! ### Model (M3-1): Completion-time disjunctive MIO formulation and Remark 1 -/

section ModelM3_1

variable {m n : ℕ}

/-- Feasibility predicate for Model (M3-1) (`IDM.tex` lines 614–623) with due dates `d : Fin n → ℝ`
and big-$M$ constant `M : ℝ`. -/
def IsFeasibleM31 (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM1 x ∧
    (∀ j : Fin n, selectedTime inst x j ≤ C j) ∧
    (∀ j k : Fin n, j < k → C j + selectedTime inst x k ≤ C k + M * (1 - y j k)) ∧
    (∀ j k : Fin n, j < k → C k + selectedTime inst x j ≤ C j + M * y j k) ∧
    (∀ j : Fin n, C j ∈ Set.Icc (0 : ℝ) (d j)) ∧
    (∀ j k : Fin n, Optimization.IsBinary (y j k))

/-- Definitional unfolding of `IsFeasibleM31`. -/
lemma isFeasibleM31_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsFeasibleM31 inst d M x y C =
      (IsFeasibleM1 x ∧
        (∀ j : Fin n, selectedTime inst x j ≤ C j) ∧
        (∀ j k : Fin n, j < k → C j + selectedTime inst x k ≤ C k + M * (1 - y j k)) ∧
        (∀ j k : Fin n, j < k → C k + selectedTime inst x j ≤ C j + M * y j k) ∧
        (∀ j : Fin n, C j ∈ Set.Icc (0 : ℝ) (d j)) ∧
        (∀ j k : Fin n, Optimization.IsBinary (y j k))) :=
  rfl

/-- Optimality predicate for Model (M3-1). -/
def IsOptimalM31 (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM31 inst d M x y C ∧
    ∀ x' y' C', IsFeasibleM31 inst d M x' y' C' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM31`. -/
lemma isOptimalM31_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsOptimalM31 inst d M x y C =
      (IsFeasibleM31 inst d M x y C ∧
        ∀ x' y' C', IsFeasibleM31 inst d M x' y' C' →
          inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- Key scheduling lower bound for Model (M3-1): for any subset `S : Finset (Fin n)` of orders, if
`h_j = selectedTime inst x j ≥ 0` and `(x, y, C)` satisfies the disjunctive constraints of (M3-1),
then for every `j ∈ S` whose completion time is maximal among `S` (in particular, the last order
overall), `∑ k ∈ S, selectedTime inst x k ≤ C j`. -/
private lemma sum_selectedTime_le_max_completion_M3_1 {inst : OrderInstance m n}
    {d : Fin n → ℝ} {M : ℝ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM31 inst d M x y C)
    (hpos : ∀ j : Fin n, 0 < selectedTime inst x j) :
    ∀ S : Finset (Fin n), ∀ j ∈ S, (∀ k ∈ S, C k ≤ C j) →
      ∑ k ∈ S, selectedTime inst x k ≤ C j := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro j hj hmax
    let S' := S.erase j
    by_cases hS' : S'.Nonempty
    · obtain ⟨j', hj', hmax'⟩ := Finset.exists_max_image S' C hS'
      have hj'_mem : j' ∈ S := Finset.mem_of_mem_erase hj'
      have hj'_ne : j' ≠ j := Finset.ne_of_mem_erase hj'
      have hss : S' ⊂ S := Finset.erase_ssubset hj
      have hih : ∑ k ∈ S', selectedTime inst x k ≤ C j' := ih S' hss j' hj' hmax'
      have hgap : C j' + selectedTime inst x j ≤ C j := by
        rcases lt_or_gt_of_ne hj'_ne with hlt | hgt
        · rcases hfeas.2.2.2.2.2 j' j with hy0 | hy1
          · have h1 := hfeas.2.2.2.1 j' j hlt
            rw [hy0, mul_zero, add_zero] at h1
            have hle : C j' ≤ C j := hmax j' hj'_mem
            linarith [hpos j']
          · have h1 := hfeas.2.2.1 j' j hlt
            rw [hy1, sub_self, mul_zero, add_zero] at h1
            exact h1
        · rcases hfeas.2.2.2.2.2 j j' with hy0 | hy1
          · have h1 := hfeas.2.2.2.1 j j' hgt
            rw [hy0, mul_zero, add_zero] at h1
            exact h1
          · have h1 := hfeas.2.2.1 j j' hgt
            rw [hy1, sub_self, mul_zero, add_zero] at h1
            have hle : C j' ≤ C j := hmax j' hj'_mem
            linarith [hpos j']
      have hsplit : ∑ k ∈ S, selectedTime inst x k =
          (∑ k ∈ S', selectedTime inst x k) + selectedTime inst x j := by
        rw [← Finset.add_sum_erase S _ hj, add_comm]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hSeq : S = {j} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hmem : k ∈ S' := Finset.mem_erase.mpr ⟨hne, hk⟩
          rw [hS'] at hmem
          exact Finset.notMem_empty k hmem
        · rintro rfl
          exact hj
      rw [hSeq, Finset.sum_singleton]
      exact hfeas.2.1 j

/-- For strictly positive order processing times, any (M3-1)-feasible schedule has makespan at most
`max_j C_j` (and hence at most `c` whenever `∀ j, d j ≤ c`). -/
theorem makespan_le_of_isFeasibleM31 {inst : OrderInstance m n} {d : Fin n → ℝ} {M c : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM31 inst d M x y C)
    (hpos : ∀ j : Fin n, 0 < selectedTime inst x j)
    (hc : 0 ≤ c) (hd : ∀ j : Fin n, d j ≤ c) :
    makespan inst x ≤ c := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
    have hsum : ∑ k : Fin n, selectedTime inst x k ≤ C j :=
      sum_selectedTime_le_max_completion_M3_1 hfeas hpos Finset.univ j (Finset.mem_univ j) hmax
    rw [sum_selectedTime_eq_makespan] at hsum
    exact hsum.trans ((hfeas.2.2.2.2.1 j).2.trans (hd j))
  · have hzero : makespan inst x = 0 := by
      rw [← sum_selectedTime_eq_makespan]
      exact Finset.sum_eq_zero fun j _ ↦ (hn ⟨j⟩).elim
    linarith

/-- **Remark 1 (Forward direction).** If all due dates equal `c ≥ 0` and order processing times are
strictly positive, every (M3-1)-feasible solution yields an (M2)-feasible speed assignment `x`. -/
theorem isFeasibleM2_of_isFeasibleM31_constDueDate {inst : OrderInstance m n} {M c : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM31 inst (fun _ ↦ c) M x y C)
    (hpos : ∀ j : Fin n, 0 < selectedTime inst x j) (hc : 0 ≤ c) :
    IsFeasibleM2 inst c x :=
  ⟨hfeas.1, makespan_le_of_isFeasibleM31 hfeas hpos hc fun _ ↦ le_rfl⟩

/-- **Remark 1 (Reverse direction).** Given any (M2)-feasible speed assignment `x` with nonnegative
processing times and any `M ≥ makespan inst x` (in particular `M = bigMCompletion inst hm`),
scheduling the orders in natural index order $0, 1, \dots, n - 1$ yields a feasible solution to
Model (M3-1) with uniform due dates $d_j = c$. -/
theorem exists_isFeasibleM31_of_isFeasibleM2 {inst : OrderInstance m n} {M c : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} (hfeas : IsFeasibleM2 inst c x)
    (hnonneg : ∀ j : Fin n, 0 ≤ selectedTime inst x j)
    (hM : makespan inst x ≤ M) :
    ∃ y C, IsFeasibleM31 inst (fun _ ↦ c) M x y C := by
  let y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ if j < k then 1 else 0
  let C : Fin n → ℝ := fun j ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ j), selectedTime inst x r
  refine ⟨y, C, hfeas.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmem : j ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
    exact Finset.single_le_sum (fun r _ ↦ hnonneg r) hmem
  · intro j k hjk
    have hy1 : y j k = 1 := by simp [y, hjk]
    rw [hy1, sub_self, mul_zero, add_zero]
    have hsub : insert k (Finset.univ.filter (fun r : Fin n ↦ r ≤ j)) ⊆
        Finset.univ.filter (fun r : Fin n ↦ r ≤ k) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with rfl | hr
      · exact le_rfl
      · exact hr.trans hjk.le
    have hnotmem : k ∉ Finset.univ.filter (fun r : Fin n ↦ r ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hjk
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hnonneg r
    rw [Finset.sum_insert hnotmem, add_comm] at hsum
    exact hsum
  · intro j k hjk
    have hy1 : y j k = 1 := by simp [y, hjk]
    rw [hy1, mul_one]
    have hCj_nonneg : 0 ≤ C j := Finset.sum_nonneg fun r _ ↦ hnonneg r
    have hCk_le : C k ≤ makespan inst x := by
      rw [← sum_selectedTime_eq_makespan]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ hnonneg r
    have hj_le : selectedTime inst x j ≤ C j := by
      have hmem : j ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
      exact Finset.single_le_sum (fun r _ ↦ hnonneg r) hmem
    linarith
  · intro j
    refine ⟨Finset.sum_nonneg fun r _ ↦ hnonneg r, ?_⟩
    have hCj_le : C j ≤ makespan inst x := by
      rw [← sum_selectedTime_eq_makespan]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ hnonneg r
    exact hCj_le.trans hfeas.2
  · intro j k
    simp only [y, Matrix.of_apply]
    exact Optimization.isBinary_ite _

/-- **Remark 1 (Exact equivalence).** For a well-posed instance with `hm : 0 < m`, `c ≥ 0`, and
`M = bigMCompletion inst hm`, a speed selection `x` is feasible for Model (M2) (IDM-CM) if and
only if there exist `(y, C)` making `(x, y, C)` feasible for Model (M3-1) with uniform due dates
$d_j = c$. -/
theorem isFeasibleM2_iff_exists_isFeasibleM31_constDueDate {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM2 inst c x ↔
      ∃ y C, IsFeasibleM31 inst (fun _ ↦ c) (bigMCompletion inst hm) x y C := by
  constructor
  · intro hfeas
    have hnn : ∀ j, 0 ≤ selectedTime inst x j := fun j ↦
      selectedTime_nonneg (fun i k ↦ (inst.totalTimeMatrix_pos hwp i k).le) hfeas.1 j
    exact exists_isFeasibleM31_of_isFeasibleM2 hfeas hnn
      (makespan_le_bigMCompletion inst hm hfeas.1)
  · rintro ⟨y, C, hfeas⟩
    obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hfeas.1
    have hpos : ∀ j, 0 < selectedTime inst (OrderInstance.speedIndicator s) j := fun j ↦ by
      rw [selectedTime_speedIndicator]
      exact inst.totalTimeMatrix_pos hwp (s j) j
    exact isFeasibleM2_of_isFeasibleM31_constDueDate hfeas hpos hc

/-- **Remark 1 (Optimality equivalence).** For a well-posed instance with `hm : 0 < m`, `c ≥ 0`,
and `M = bigMCompletion inst hm`, a speed selection `x` is optimal for Model (M2) (IDM-CM) if and
only if there exist `(y, C)` making `(x, y, C)` optimal for Model (M3-1) with uniform due dates
$d_j = c$. -/
theorem isOptimalM2_iff_exists_isOptimalM31_constDueDate {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsOptimalM2 inst c x ↔
      ∃ y C, IsOptimalM31 inst (fun _ ↦ c) (bigMCompletion inst hm) x y C := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨y, C, hfeas31⟩ :=
      (isFeasibleM2_iff_exists_isFeasibleM31_constDueDate hwp hm hc x).mp hfeas
    refine ⟨y, C, hfeas31, fun x' y' C' hfeas' ↦ ?_⟩
    exact hmin x' ((isFeasibleM2_iff_exists_isFeasibleM31_constDueDate hwp hm hc x').mpr
      ⟨y', C', hfeas'⟩)
  · rintro ⟨y, C, hfeas31, hmin31⟩
    refine ⟨(isFeasibleM2_iff_exists_isFeasibleM31_constDueDate hwp hm hc x).mpr
      ⟨y, C, hfeas31⟩, fun x' hfeas' ↦ ?_⟩
    obtain ⟨y', C', hfeas31'⟩ :=
      (isFeasibleM2_iff_exists_isFeasibleM31_constDueDate hwp hm hc x').mp hfeas'
    exact hmin31 x' y' C' hfeas31'

end ModelM3_1

/-! ### Models (M3-2) and (M3-2-L): Linear ordering variables and Lemma 5.1 -/

section ModelM3_2

variable {m n : ℕ}

/-- Feasibility predicate for the quadratic linear-ordering Model (M3-2) (`IDM.tex` lines
647–654). Note: constraints (cons:M3-2-1)–(cons:M3-2-5) are encoded verbatim as written in the
paper (without adding an extra constraint on the diagonal $y_{kk}$). -/
def IsFeasibleM32 (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleM1 x ∧
    (∀ j k : Fin n, j < k → y j k + y k j = 1) ∧
    (∀ j k l : Fin n, j ≠ k → k ≠ l → l ≠ j → y j k + y k l + y l j ≤ 2) ∧
    (∀ k : Fin n, (∑ j : Fin n, selectedTime inst x j * y j k) + selectedTime inst x k ≤ d k) ∧
    (∀ j k : Fin n, Optimization.IsBinary (y j k))

/-- Definitional unfolding of `IsFeasibleM32`. -/
lemma isFeasibleM32_def (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleM32 inst d x y =
      (IsFeasibleM1 x ∧
        (∀ j k : Fin n, j < k → y j k + y k j = 1) ∧
        (∀ j k l : Fin n, j ≠ k → k ≠ l → l ≠ j → y j k + y k l + y l j ≤ 2) ∧
        (∀ k : Fin n,
          (∑ j : Fin n, selectedTime inst x j * y j k) + selectedTime inst x k ≤ d k) ∧
        (∀ j k : Fin n, Optimization.IsBinary (y j k))) :=
  rfl

/-- Optimality predicate for Model (M3-2). -/
def IsOptimalM32 (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleM32 inst d x y ∧
    ∀ x' y', IsFeasibleM32 inst d x' y' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM32`. -/
lemma isOptimalM32_def (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalM32 inst d x y =
      (IsFeasibleM32 inst d x y ∧
        ∀ x' y', IsFeasibleM32 inst d x' y' → inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- The full four-inequality Glover linearization constraints (Eq. `eq:linearization-1`, `IDM.tex`
lines 669–676) for a product $\alpha = h \cdot y$ with binary $y \in \{0, 1\}$. -/
def IsGloverLinearized (M h y α : ℝ) : Prop :=
  h - M * (1 - y) ≤ α ∧ α ≤ h + M * (1 - y) ∧ -M * y ≤ α ∧ α ≤ M * y

/-- Exact equivalence of the full Glover linearization (Eqs. `eq:linearization-1` and
`eq:linearization-3`): for binary $y \in \{0, 1\}$ and $|h| \le M$ (in particular $0 \le h \le M$),
`IsGloverLinearized M h y α` holds if and only if $\alpha = h \cdot y$. -/
theorem isGloverLinearized_iff_eq_mul {M h y α : ℝ} (hy : Optimization.IsBinary y)
    (hlo : -M ≤ h) (hhi : h ≤ M) :
    IsGloverLinearized M h y α ↔ α = h * y := by
  rcases hy with rfl | rfl
  · simp only [IsGloverLinearized, sub_zero, mul_one, mul_zero, le_antisymm_iff]
    constructor
    · rintro ⟨-, -, h3, h4⟩
      exact ⟨h4, h3⟩
    · rintro ⟨h4, h3⟩
      have hα : α = 0 := le_antisymm h4 h3
      rw [hα]
      exact ⟨by linarith, by linarith, le_rfl, le_rfl⟩
  · simp only [IsGloverLinearized, sub_self, mul_zero, sub_zero, add_zero, mul_one]
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact le_antisymm h2 h1
    · rintro rfl
      exact ⟨le_rfl, le_rfl, hlo, hhi⟩

/-- Feasibility predicate for the reduced linearized MIO Model (M3-2-L) (`IDM.tex` lines
694–702). -/
def IsFeasibleM32L (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y α : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleM1 x ∧
    (∀ j k : Fin n, j < k → y j k + y k j = 1) ∧
    (∀ j k l : Fin n, j ≠ k → k ≠ l → l ≠ j → y j k + y k l + y l j ≤ 2) ∧
    (∀ k : Fin n, (∑ j : Fin n, α j k) + selectedTime inst x k ≤ d k) ∧
    (∀ j k : Fin n, selectedTime inst x j - M * (1 - y j k) ≤ α j k ∧ α j k ≤ M * y j k) ∧
    (∀ j k : Fin n, 0 ≤ α j k) ∧
    (∀ j k : Fin n, Optimization.IsBinary (y j k))

/-- Definitional unfolding of `IsFeasibleM32L`. -/
lemma isFeasibleM32L_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y α : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleM32L inst d M x y α =
      (IsFeasibleM1 x ∧
        (∀ j k : Fin n, j < k → y j k + y k j = 1) ∧
        (∀ j k l : Fin n, j ≠ k → k ≠ l → l ≠ j → y j k + y k l + y l j ≤ 2) ∧
        (∀ k : Fin n, (∑ j : Fin n, α j k) + selectedTime inst x k ≤ d k) ∧
        (∀ j k : Fin n, selectedTime inst x j - M * (1 - y j k) ≤ α j k ∧ α j k ≤ M * y j k) ∧
        (∀ j k : Fin n, 0 ≤ α j k) ∧
        (∀ j k : Fin n, Optimization.IsBinary (y j k))) :=
  rfl

/-- Optimality predicate for Model (M3-2-L). -/
def IsOptimalM32L (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y α : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasibleM32L inst d M x y α ∧
    ∀ x' y' α', IsFeasibleM32L inst d M x' y' α' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM32L`. -/
lemma isOptimalM32L_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (y α : Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalM32L inst d M x y α =
      (IsFeasibleM32L inst d M x y α ∧
        ∀ x' y' α', IsFeasibleM32L inst d M x' y' α' →
          inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- Pointwise dominance of the reduced linearization variable $\alpha_{jk}$ over the quadratic
cross-product $(\sum_i h_{ij} x_{ij}) y_{jk}$. -/
theorem selectedTime_mul_le_of_isFeasibleM32L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y α : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFeasibleM32L inst d M x y α) (j k : Fin n) :
    selectedTime inst x j * y j k ≤ α j k := by
  rcases hfeas.2.2.2.2.2.2 j k with hy0 | hy1
  · rw [hy0, mul_zero]
    exact hfeas.2.2.2.2.2.1 j k
  · have h1 := (hfeas.2.2.2.2.1 j k).1
    rw [hy1, sub_self, mul_zero, sub_zero] at h1
    simpa [hy1] using h1

/-- Every feasible solution `(x, y, α)` of (M3-2-L) projects to a feasible solution `(x, y)` of
(M3-2). -/
theorem isFeasibleM32_of_isFeasibleM32L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y α : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFeasibleM32L inst d M x y α) :
    IsFeasibleM32 inst d x y := by
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun k ↦ ?_, hfeas.2.2.2.2.2.2⟩
  have hsum : ∑ j : Fin n, selectedTime inst x j * y j k ≤ ∑ j : Fin n, α j k :=
    Finset.sum_le_sum fun j _ ↦ selectedTime_mul_le_of_isFeasibleM32L hfeas j k
  linarith [hfeas.2.2.2.1 k]

/-- Every feasible solution `(x, y)` of (M3-2) lifts to a feasible solution `(x, y, α)` of (M3-2-L)
via $\alpha_{jk} = (\sum_i h_{ij} x_{ij}) y_{jk}$, provided $0 \le h_{ij} \le M$ for all $i, j$. -/
theorem isFeasibleM32L_of_isFeasibleM32 {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFeasibleM32 inst d x y)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsFeasibleM32L inst d M x y (Matrix.of fun j k ↦ selectedTime inst x j * y j k) := by
  have hbound : ∀ j : Fin n, 0 ≤ selectedTime inst x j ∧ selectedTime inst x j ≤ M := by
    intro j
    obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hfeas.1
    rw [selectedTime_speedIndicator]
    exact ⟨hnn (s j) j, hM (s j) j⟩
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, ?_, ?_, hfeas.2.2.2.2⟩
  · intro j k
    simp only [Matrix.of_apply]
    rcases hfeas.2.2.2.2 j k with hy0 | hy1
    · rw [hy0]
      constructor <;> linarith [(hbound j).2]
    · rw [hy1]
      constructor <;> linarith [(hbound j).2]
  · intro j k
    simp only [Matrix.of_apply]
    exact mul_nonneg (hbound j).1 (hfeas.2.2.2.2 j k).nonneg

/-- **Lemma 5.1 (`lemma:linearization_equivalence`, `IDM.tex` lines 708–737).** For any optimal
solution `(x*, y*, α*)` to Model (M3-2-L) with `0 ≤ h_{ij} ≤ M`, the projection `(x*, y*)` is an
optimal solution to Model (M3-2) with the same objective value `inst.costFunction x*`. -/
theorem isOptimalM32_of_isOptimalM32L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y α : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsOptimalM32L inst d M x y α)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsOptimalM32 inst d x y := by
  refine ⟨isFeasibleM32_of_isFeasibleM32L hopt.1, fun x' y' hfeas' ↦ ?_⟩
  exact hopt.2 x' y' _ (isFeasibleM32L_of_isFeasibleM32 hfeas' hnn hM)

/-- Converse of Lemma 5.1: every optimal solution `(x*, y*)` to Model (M3-2) lifts to an optimal
solution `(x*, y*, α*)` to Model (M3-2-L) with the same objective value `inst.costFunction x*`. -/
theorem isOptimalM32L_of_isOptimalM32 {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsOptimalM32 inst d x y)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsOptimalM32L inst d M x y (Matrix.of fun j k ↦ selectedTime inst x j * y j k) := by
  refine ⟨isFeasibleM32L_of_isFeasibleM32 hopt.1 hnn hM, fun x' y' α' hfeas' ↦ ?_⟩
  exact hopt.2 x' y' (isFeasibleM32_of_isFeasibleM32L hfeas')

/-- Specialization of Lemma 5.1 to the paper's exact choice `M = bigMMaxTime inst hm hn` on a
well-posed instance. -/
theorem isOptimalM32_of_isOptimalM32L_bigMMaxTime {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) (hn : 0 < n) {d : Fin n → ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y α : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsOptimalM32L inst d (bigMMaxTime inst hm hn) x y α) :
    IsOptimalM32 inst d x y :=
  isOptimalM32_of_isOptimalM32L hopt
    (fun i j ↦ (inst.totalTimeMatrix_pos hwp i j).le)
    (totalTimeMatrix_le_bigMMaxTime inst hm hn)

end ModelM3_2

end Papers.arxiv_2211_09306
