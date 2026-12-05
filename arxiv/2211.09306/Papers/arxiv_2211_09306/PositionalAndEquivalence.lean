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

public import Papers.arxiv_2211_09306.DueDateModels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positional IDM-CD Formulations, Lemma 5.2, Cross-Formulation Equivalence, and Witnesses

Formalization of Section 5.3 and cross-formulation equivalences of
Ma et al., *Integration of discrete-event dynamics and machining dynamics for machine tool:
modeling, analysis and algorithms* (`arXiv:2211.09306v1`):

- **Models (M3-3) and (M3-3-L), and Lemma 5.2**:
  positional quadratic formulation `IsFeasibleM33` / `IsOptimalM33`, reduced linearization
  `IsFeasibleM33L` / `IsOptimalM33L`, and optimality equivalence `isOptimalM33_of_isOptimalM33L`,
  `isOptimalM33L_of_isOptimalM33`, `isOptimalM33_of_isOptimalM33L_bigMMaxTime`.
- **Cross-formulation feasibility & optimality equivalences across (M3-1), (M3-2), and (M3-3)**:
  permutation schedule bridge `IsPermScheduleFeasible` and exact speed-selection equivalences
  `exists_isFeasibleM31_iff_exists_isFeasibleM33`, `exists_isFeasibleM32_iff_exists_isFeasibleM33`,
  `exists_isOptimalM31_iff_exists_isOptimalM33`, `exists_isOptimalM32_iff_exists_isOptimalM33`.
- **Intended-domain witnesses on `paperMachiningParams`**: `paperTwoOrderInstance`,
  `paperTwoOrderInstance_isWellPosed`, `paperTwoOrderInstance_joint_witness`, and asymmetric
  due-date sequencing witness `paperTwoOrderInstance_strict_sequencing_witness`.

## Main declarations

- `Papers.arxiv_2211_09306.IsFeasibleM33`, `Papers.arxiv_2211_09306.IsOptimalM33`,
  `Papers.arxiv_2211_09306.IsFeasibleM33L`, `Papers.arxiv_2211_09306.IsOptimalM33L`,
  `Papers.arxiv_2211_09306.isOptimalM33_of_isOptimalM33L`,
  `Papers.arxiv_2211_09306.isOptimalM33L_of_isOptimalM33`,
  `Papers.arxiv_2211_09306.isOptimalM33_of_isOptimalM33L_bigMMaxTime`.
- `Papers.arxiv_2211_09306.IsPermScheduleFeasible`,
  `Papers.arxiv_2211_09306.exists_isFeasibleM31_iff_exists_isFeasibleM33`,
  `Papers.arxiv_2211_09306.exists_isFeasibleM32_iff_exists_isFeasibleM33`,
  `Papers.arxiv_2211_09306.exists_isOptimalM31_iff_exists_isOptimalM33`,
  `Papers.arxiv_2211_09306.exists_isOptimalM32_iff_exists_isOptimalM33`.
- `Papers.arxiv_2211_09306.paperTwoOrderInstance`,
  `Papers.arxiv_2211_09306.paperTwoOrderInstance_isWellPosed`,
  `Papers.arxiv_2211_09306.paperTwoOrderInstance_joint_witness`,
  `Papers.arxiv_2211_09306.paperTwoOrderInstance_strict_sequencing_witness`.

## Formalization Notes

None for Section 5.3; see `README.md#formalization-notes` for Section 5.2 diagonal variables.
-/

@[expose] public section

namespace Papers.arxiv_2211_09306

open scoped Matrix

/-! ### Models (M3-3) and (M3-3-L): Positional variables and Lemma 5.2 -/

section ModelM3_3

variable {m n : ℕ}

/-- Feasibility predicate for the quadratic positional Model (M3-3) (`IDM.tex` lines 759–768),
where `k : Fin n` indexes positions `0, 1, ..., n - 1` (corresponding to `1, 2, ..., n` in the
paper). -/
def IsFeasibleM33 (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM1 x ∧
    (∀ j : Fin n, ∑ k : Fin n, z j k = 1) ∧
    (∀ k : Fin n, ∑ j : Fin n, z j k = 1) ∧
    (∀ k : Fin n, 0 ≤ C k ∧ C k ≤ ∑ j : Fin n, d j * z j k) ∧
    (∀ h0 : 0 < n, ∑ j : Fin n, selectedTime inst x j * z j ⟨0, h0⟩ ≤ C ⟨0, h0⟩) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      C ⟨k, Nat.lt_of_succ_lt hk⟩ +
        ∑ j : Fin n, selectedTime inst x j * z j ⟨k + 1, hk⟩ ≤ C ⟨k + 1, hk⟩) ∧
    (∀ j k : Fin n, Optimization.IsBinary (z j k))

/-- Definitional unfolding of `IsFeasibleM33`. -/
lemma isFeasibleM33_def (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsFeasibleM33 inst d x z C =
      (IsFeasibleM1 x ∧ (∀ j : Fin n, ∑ k : Fin n, z j k = 1) ∧
        (∀ k : Fin n, ∑ j : Fin n, z j k = 1) ∧
        (∀ k : Fin n, 0 ≤ C k ∧ C k ≤ ∑ j : Fin n, d j * z j k) ∧
        (∀ h0 : 0 < n, ∑ j : Fin n, selectedTime inst x j * z j ⟨0, h0⟩ ≤ C ⟨0, h0⟩) ∧
        (∀ (k : ℕ) (hk : k + 1 < n),
          C ⟨k, Nat.lt_of_succ_lt hk⟩ +
            ∑ j : Fin n, selectedTime inst x j * z j ⟨k + 1, hk⟩ ≤ C ⟨k + 1, hk⟩) ∧
        (∀ j k : Fin n, Optimization.IsBinary (z j k))) := rfl

/-- Optimality predicate for Model (M3-3). -/
def IsOptimalM33 (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM33 inst d x z C ∧
    ∀ x' z' C', IsFeasibleM33 inst d x' z' C' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM33`. -/
lemma isOptimalM33_def (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsOptimalM33 inst d x z C =
      (IsFeasibleM33 inst d x z C ∧
        ∀ x' z' C', IsFeasibleM33 inst d x' z' C' → inst.costFunction x ≤ inst.costFunction x') :=
          rfl

/-- Feasibility predicate for the reduced linearized positional MIO Model (M3-3-L) (`IDM.tex`
lines 802–811). -/
def IsFeasibleM33L (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z β : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM1 x ∧
    (∀ j : Fin n, ∑ k : Fin n, z j k = 1) ∧
    (∀ k : Fin n, ∑ j : Fin n, z j k = 1) ∧
    (∀ k : Fin n, 0 ≤ C k ∧ C k ≤ ∑ j : Fin n, d j * z j k) ∧
    (∀ h0 : 0 < n, ∑ j : Fin n, β j ⟨0, h0⟩ ≤ C ⟨0, h0⟩) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      C ⟨k, Nat.lt_of_succ_lt hk⟩ + ∑ j : Fin n, β j ⟨k + 1, hk⟩ ≤ C ⟨k + 1, hk⟩) ∧
    (∀ j k : Fin n, selectedTime inst x j - M * (1 - z j k) ≤ β j k ∧ β j k ≤ M * z j k) ∧
    (∀ j k : Fin n, 0 ≤ β j k) ∧
    (∀ j k : Fin n, Optimization.IsBinary (z j k))

/-- Definitional unfolding of `IsFeasibleM33L`. -/
lemma isFeasibleM33L_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z β : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsFeasibleM33L inst d M x z β C =
      (IsFeasibleM1 x ∧ (∀ j : Fin n, ∑ k : Fin n, z j k = 1) ∧
        (∀ k : Fin n, ∑ j : Fin n, z j k = 1) ∧
        (∀ k : Fin n, 0 ≤ C k ∧ C k ≤ ∑ j : Fin n, d j * z j k) ∧
        (∀ h0 : 0 < n, ∑ j : Fin n, β j ⟨0, h0⟩ ≤ C ⟨0, h0⟩) ∧
        (∀ (k : ℕ) (hk : k + 1 < n),
          C ⟨k, Nat.lt_of_succ_lt hk⟩ + ∑ j : Fin n, β j ⟨k + 1, hk⟩ ≤ C ⟨k + 1, hk⟩) ∧
        (∀ j k : Fin n, selectedTime inst x j - M * (1 - z j k) ≤ β j k ∧ β j k ≤ M * z j k) ∧
        (∀ j k : Fin n, 0 ≤ β j k) ∧ (∀ j k : Fin n, Optimization.IsBinary (z j k))) := rfl

/-- Optimality predicate for Model (M3-3-L). -/
def IsOptimalM33L (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z β : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Prop :=
  IsFeasibleM33L inst d M x z β C ∧
    ∀ x' z' β' C', IsFeasibleM33L inst d M x' z' β' C' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM33L`. -/
lemma isOptimalM33L_def (inst : OrderInstance m n) (d : Fin n → ℝ) (M : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (z β : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    IsOptimalM33L inst d M x z β C =
      (IsFeasibleM33L inst d M x z β C ∧
        ∀ x' z' β' C', IsFeasibleM33L inst d M x' z' β' C' →
          inst.costFunction x ≤ inst.costFunction x') := rfl

/-- Pointwise dominance of the reduced linearization variable $\beta_{jk}$ over the quadratic
cross-product $(\sum_i h_{ij} x_{ij}) z_{jk}$. -/
theorem selectedTime_mul_le_of_isFeasibleM33L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z β : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM33L inst d M x z β C) (j k : Fin n) :
    selectedTime inst x j * z j k ≤ β j k := by
  rcases hfeas.2.2.2.2.2.2.2.2 j k with hz0 | hz1
  · rw [hz0, mul_zero]; exact hfeas.2.2.2.2.2.2.2.1 j k
  · have h1 := (hfeas.2.2.2.2.2.2.1 j k).1
    rw [hz1, sub_self, mul_zero, sub_zero] at h1
    simpa [hz1] using h1

/-- Every feasible solution `(x, z, β, C)` of (M3-3-L) projects to a feasible solution `(x, z, C)`
of (M3-3). -/
theorem isFeasibleM33_of_isFeasibleM33L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z β : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM33L inst d M x z β C) :
    IsFeasibleM33 inst d x z C := by
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, ?_, ?_, hfeas.2.2.2.2.2.2.2.2⟩
  · intro h0
    exact (Finset.sum_le_sum fun j _ ↦ selectedTime_mul_le_of_isFeasibleM33L hfeas j ⟨0, h0⟩).trans
      (hfeas.2.2.2.2.1 h0)
  · intro k hk
    have hsum : ∑ j : Fin n, selectedTime inst x j * z j ⟨k + 1, hk⟩ ≤
        ∑ j : Fin n, β j ⟨k + 1, hk⟩ :=
      Finset.sum_le_sum fun j _ ↦ selectedTime_mul_le_of_isFeasibleM33L hfeas j ⟨k + 1, hk⟩
    linarith [hfeas.2.2.2.2.2.1 k hk]

/-- Every feasible solution `(x, z, C)` of (M3-3) lifts to a feasible solution `(x, z, β, C)` of
(M3-3-L) via $\beta_{jk} = (\sum_i h_{ij} x_{ij}) z_{jk}$, provided $0 \le h_{ij} \le M$. -/
theorem isFeasibleM33L_of_isFeasibleM33 {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM33 inst d x z C)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsFeasibleM33L inst d M x z (Matrix.of fun j k ↦ selectedTime inst x j * z j k) C := by
  have hbound : ∀ j : Fin n, 0 ≤ selectedTime inst x j ∧ selectedTime inst x j ≤ M := by
    intro j
    obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hfeas.1
    rw [selectedTime_speedIndicator]
    exact ⟨hnn (s j) j, hM (s j) j⟩
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2.1,
    ?_, ?_, hfeas.2.2.2.2.2.2⟩
  · intro j k
    simp only [Matrix.of_apply]
    rcases hfeas.2.2.2.2.2.2 j k with hz0 | hz1
    · rw [hz0]; constructor <;> linarith [(hbound j).2]
    · rw [hz1]; constructor <;> linarith [(hbound j).2]
  · intro j k
    simp only [Matrix.of_apply]
    exact mul_nonneg (hbound j).1 (hfeas.2.2.2.2.2.2 j k).nonneg

/-- **Lemma 5.2 (`lemma:linearization_equivalence2`, `IDM.tex` lines 818–841).** For any optimal
solution `(x*, z*, β*, C*)` to Model (M3-3-L) with `0 ≤ h_{ij} ≤ M`, the projection
`(x*, z*, C*)` is an optimal solution to Model (M3-3) with the same objective value
`inst.costFunction x*`. -/
theorem isOptimalM33_of_isOptimalM33L {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z β : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hopt : IsOptimalM33L inst d M x z β C)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsOptimalM33 inst d x z C :=
  ⟨isFeasibleM33_of_isFeasibleM33L hopt.1, fun x' z' C' hfeas' ↦
    hopt.2 x' z' _ C' (isFeasibleM33L_of_isFeasibleM33 hfeas' hnn hM)⟩

/-- Converse of Lemma 5.2: every optimal solution `(x*, z*, C*)` to Model (M3-3) lifts to an
optimal solution `(x*, z*, β*, C*)` to Model (M3-3-L) with the same objective value
`inst.costFunction x*`. -/
theorem isOptimalM33L_of_isOptimalM33 {inst : OrderInstance m n} {d : Fin n → ℝ} {M : ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hopt : IsOptimalM33 inst d x z C)
    (hnn : ∀ i j, 0 ≤ inst.totalTimeMatrix i j)
    (hM : ∀ i j, inst.totalTimeMatrix i j ≤ M) :
    IsOptimalM33L inst d M x z (Matrix.of fun j k ↦ selectedTime inst x j * z j k) C :=
  ⟨isFeasibleM33L_of_isFeasibleM33 hopt.1 hnn hM, fun x' z' _ C' hfeas' ↦
    hopt.2 x' z' C' (isFeasibleM33_of_isFeasibleM33L hfeas')⟩

/-- Specialization of Lemma 5.2 to the paper's exact choice `M = bigMMaxTime inst hm hn` on a
well-posed instance. -/
theorem isOptimalM33_of_isOptimalM33L_bigMMaxTime {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) (hn : 0 < n) {d : Fin n → ℝ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z β : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hopt : IsOptimalM33L inst d (bigMMaxTime inst hm hn) x z β C) :
    IsOptimalM33 inst d x z C :=
  isOptimalM33_of_isOptimalM33L hopt
    (fun i j ↦ (inst.totalTimeMatrix_pos hwp i j).le)
    (totalTimeMatrix_le_bigMMaxTime inst hm hn)

end ModelM3_3

/-! ### Permutation schedules and cross-formulation equivalence of (M3-1), (M3-2), (M3-3) -/

section CrossFormulationEquivalence

variable {m n : ℕ}

private lemma filter_le_zero_eq {n : ℕ} (h0 : 0 < n) :
    Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨0, h0⟩) = {⟨0, h0⟩} := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.le_def, Fin.ext_iff]; omega

private lemma filter_le_succ_eq {n k : ℕ} (hk : k + 1 < n) :
    Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨k + 1, hk⟩) =
      insert ⟨k + 1, hk⟩
        (Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.le_def, Fin.ext_iff]; omega

private lemma filter_le_eq_insert_lt {n : ℕ} (k : Fin n) :
    Finset.univ.filter (fun r : Fin n ↦ r ≤ k) =
      insert k (Finset.univ.filter (fun r : Fin n ↦ r < k)) := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt

/-- Key scheduling lower bound for Model (M3-1): for any subset `S : Finset (Fin n)` of orders, if
`h_j = selectedTime inst x j > 0` and `(x, y, C)` satisfies the disjunctive constraints of (M3-1),
then for every `j ∈ S` whose completion time is maximal among `S`,
`∑ k ∈ S, selectedTime inst x k ≤ C j`. -/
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
      have hih : ∑ k ∈ S', selectedTime inst x k ≤ C j' :=
        ih S' (Finset.erase_ssubset hj) j' hj' hmax'
      have hgap : C j' + selectedTime inst x j ≤ C j := by
        rcases lt_or_gt_of_ne hj'_ne with hlt | hgt
        · rcases hfeas.2.2.2.2.2 j' j with hy0 | hy1
          · have h1 := hfeas.2.2.2.1 j' j hlt; rw [hy0, mul_zero, add_zero] at h1
            have := hmax j' hj'_mem; linarith [hpos j']
          · have h1 := hfeas.2.2.1 j' j hlt; rw [hy1, sub_self, mul_zero, add_zero] at h1; exact h1
        · rcases hfeas.2.2.2.2.2 j j' with hy0 | hy1
          · have h1 := hfeas.2.2.2.1 j j' hgt; rw [hy0, mul_zero, add_zero] at h1; exact h1
          · have h1 := hfeas.2.2.1 j j' hgt; rw [hy1, sub_self, mul_zero, add_zero] at h1
            have := hmax j' hj'_mem; linarith [hpos j']
      have hsplit : ∑ k ∈ S, selectedTime inst x k =
          (∑ k ∈ S', selectedTime inst x k) + selectedTime inst x j := by
        rw [← Finset.add_sum_erase S _ hj, add_comm]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hSeq : S = {j} := by
        ext k; simp only [Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hj⟩
        by_contra hne
        have hmem : k ∈ S' := Finset.mem_erase.mpr ⟨hne, hk⟩
        rw [hS'] at hmem; exact Finset.notMem_empty k hmem
      rw [hSeq, Finset.sum_singleton]; exact hfeas.2.1 j

/-- A permutation `σ : Equiv.Perm (Fin n)` (mapping position `k` to order `σ k`) is due-date
feasible for speed assignment `x` and due dates `d` if every order completes on or before its due
date when processed consecutively in the order `σ 0, σ 1, ..., σ (n - 1)`. -/
def IsPermScheduleFeasible (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  IsFeasibleM1 x ∧
    ∀ k : Fin n,
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), selectedTime inst x (σ r)) ≤ d (σ k)

/-- Definitional unfolding of `IsPermScheduleFeasible`. -/
lemma isPermScheduleFeasible_def (inst : OrderInstance m n) (d : Fin n → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsPermScheduleFeasible inst d x σ =
      (IsFeasibleM1 x ∧
        ∀ k : Fin n,
          (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), selectedTime inst x (σ r)) ≤
            d (σ k)) :=
  rfl

/-- Every feasible permutation schedule yields a feasible solution to Model (M3-3) via the
permutation matrix `z j k = 1` iff `σ k = j`. -/
theorem exists_isFeasibleM33_of_isPermScheduleFeasible {inst : OrderInstance m n}
    {d : Fin n → ℝ} {x : Matrix (Fin m) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (hperm : IsPermScheduleFeasible inst d x σ)
    (hnn : ∀ j : Fin n, 0 ≤ selectedTime inst x j) :
    ∃ z C, IsFeasibleM33 inst d x z C := by
  let z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ if σ k = j then 1 else 0
  let C : Fin n → ℝ := fun k ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), selectedTime inst x (σ r)
  have hz_col (k : Fin n) (f : Fin n → ℝ) : ∑ j : Fin n, f j * z j k = f (σ k) := by
    rw [Finset.sum_eq_single (σ k)]
    · simp [z]
    · intro j _ hj; simp [z, Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨z, C, hperm.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [Finset.sum_eq_single (σ.symm j)]
    · simp [z]
    · intro k _ hk; simp [z, show σ k ≠ j from fun h ↦ hk (by simp [← h])]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k; simpa using hz_col k (fun _ ↦ 1)
  · intro k; rw [hz_col k d]; exact ⟨Finset.sum_nonneg fun r _ ↦ hnn (σ r), hperm.2 k⟩
  · intro h0; rw [hz_col ⟨0, h0⟩ (selectedTime inst x)]; simp [C, filter_le_zero_eq h0]
  · intro k hk
    rw [hz_col ⟨k + 1, hk⟩ (selectedTime inst x)]
    have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉
        Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]; omega
    simp only [C, filter_le_succ_eq hk, Finset.sum_insert hnotmem]; linarith
  · intro j k; simp only [z, Matrix.of_apply]; exact Optimization.isBinary_ite _

/-- Every feasible solution of Model (M3-3) induces a feasible permutation schedule `σ`. -/
theorem exists_isPermScheduleFeasible_of_isFeasibleM33 {inst : OrderInstance m n}
    {d : Fin n → ℝ} {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin n) (Fin n) ℝ}
    {C : Fin n → ℝ} (hfeas : IsFeasibleM33 inst d x z C) :
    ∃ σ : Equiv.Perm (Fin n), IsPermScheduleFeasible inst d x σ := by
  have hz_col : ∀ k : Fin n, ∃! j : Fin n, z j k = 1 := by
    intro k
    have hex : ∃ j : Fin n, z j k = 1 := by
      by_contra hno; push Not at hno
      have h0 : ∀ j : Fin n, z j k = 0 :=
        fun j ↦ (hfeas.2.2.2.2.2.2 j k).eq_zero_of_ne_one (hno j)
      have hs := hfeas.2.2.1 k; simp [h0] at hs
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    by_contra hne
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j,
      j'} : Finset (Fin n)))
      fun r _ _ ↦ (hfeas.2.2.2.2.2.2 r k).nonneg
    rw [Finset.sum_pair (Ne.symm hne), hj, hj'] at hsum; linarith [hfeas.2.2.1 k]
  choose f hf huniq using hz_col
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq; by_contra hne
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({k₁, k₂} : Finset (Fin n)))
      fun k _ _ ↦ (hfeas.2.2.2.2.2.2 (f k₁) k).nonneg
    rw [Finset.sum_pair hne] at hsum
    have h1 : z (f k₁) k₁ = 1 := hf k₁
    have h2 : z (f k₁) k₂ = 1 := hEq ▸ hf k₂
    linarith [hfeas.2.1 (f k₁)]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hz_eq (j k : Fin n) : z j k = if σ k = j then 1 else 0 := by
    split_ifs with h
    · rw [← h]; exact hf k
    · exact (hfeas.2.2.2.2.2.2 j k).eq_zero_of_ne_one fun h1 ↦ h (huniq k j h1).symm
  have hsum_z (k : Fin n) (g : Fin n → ℝ) : ∑ j : Fin n, g j * z j k = g (σ k) := by
    rw [Finset.sum_eq_single (σ k)]
    · simp [hz_eq]
    · intro j _ hj; simp [hz_eq, Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprefix : ∀ (t : ℕ) (ht : t < n),
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨t, ht⟩), selectedTime inst x (σ r)) ≤
        C ⟨t, ht⟩ := by
    intro t; induction t with
    | zero =>
      intro h0
      rw [filter_le_zero_eq h0, Finset.sum_singleton, ← hsum_z ⟨0, h0⟩ (selectedTime inst x)]
      exact hfeas.2.2.2.2.1 h0
    | succ t ih =>
      intro ht; have ht' : t < n := Nat.lt_of_succ_lt ht
      have hnotmem : (⟨t + 1, ht⟩ : Fin n) ∉
          Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨t, ht'⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]; omega
      rw [filter_le_succ_eq ht, Finset.sum_insert hnotmem]
      have hstep := hfeas.2.2.2.2.2.1 t ht
      rw [hsum_z ⟨t + 1, ht⟩ (selectedTime inst x)] at hstep; linarith [ih ht']
  refine ⟨σ, hfeas.1, fun k ↦ ?_⟩
  have hC_le : C k ≤ d (σ k) := by have h := (hfeas.2.2.2.1 k).2; rwa [hsum_z k d] at h
  exact (hprefix k.1 k.2).trans hC_le

/-- Every feasible permutation schedule yields a feasible solution to Model (M3-1) for any
`M ≥ makespan inst x`. -/
theorem exists_isFeasibleM31_of_isPermScheduleFeasible {inst : OrderInstance m n}
    {d : Fin n → ℝ} {M : ℝ} {x : Matrix (Fin m) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (hperm : IsPermScheduleFeasible inst d x σ)
    (hnn : ∀ j : Fin n, 0 ≤ selectedTime inst x j)
    (hM : makespan inst x ≤ M) :
    ∃ y C, IsFeasibleM31 inst d M x y C := by
  let y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ if σ.symm j < σ.symm k then 1 else 0
  let C : Fin n → ℝ := fun j ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm j), selectedTime inst x (σ r)
  have hC_le_makespan (j : Fin n) : C j ≤ makespan inst x := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun r : Fin n ↦ r ≤ σ.symm j) Finset.univ) fun r _ _ ↦ hnn (σ r)
    have h2 : ∑ r : Fin n, selectedTime inst x (σ r) = makespan inst x := by
      rw [← sum_selectedTime_eq_makespan]; exact Equiv.sum_comp σ (selectedTime inst x)
    linarith
  have hself (j : Fin n) : selectedTime inst x j ≤ C j := by
    have hmem : σ.symm j ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (σ.symm j), le_rfl⟩
    have hle := Finset.single_le_sum (f := fun r ↦ selectedTime inst x (σ r))
      (fun r _ ↦ hnn (σ r)) hmem
    simpa using hle
  have horder (j k : Fin n) (hjk : σ.symm j < σ.symm k) : C j + selectedTime inst x k ≤ C k := by
    have hsub : insert (σ.symm k) (Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm j)) ⊆
        Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm k) := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr ⊢
      rcases hr with rfl | hr
      · exact le_rfl
      · exact hr.trans hjk.le
    have hnotmem : σ.symm k ∉ Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hjk
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hnn (σ r)
    rw [Finset.sum_insert hnotmem, Equiv.apply_symm_apply, add_comm] at hsum; exact hsum
  refine ⟨y, C, hperm.1, hself, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hlt : σ.symm j < σ.symm k
    · have hy1 : y j k = 1 := by simp [y, hlt]
      rw [hy1, sub_self, mul_zero, add_zero]; exact horder j k hlt
    · have hy0 : y j k = 0 := by simp [y, hlt]
      rw [hy0, sub_zero, mul_one]; have := hC_le_makespan j; have := hself k; linarith
  · intro j k hjk
    by_cases hlt : σ.symm j < σ.symm k
    · have hy1 : y j k = 1 := by simp [y, hlt]
      rw [hy1, mul_one]; have := hC_le_makespan k; have := hself j; linarith
    · have hy0 : y j k = 0 := by simp [y, hlt]
      rw [hy0, mul_zero, add_zero]
      have hne : σ.symm j ≠ σ.symm k := fun h ↦ hjk.ne (σ.symm.injective h)
      exact horder k j (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  · intro j; refine ⟨Finset.sum_nonneg fun r _ ↦ hnn (σ r), ?_⟩; simpa [C] using hperm.2 (σ.symm j)
  · intro j k; simp only [y, Matrix.of_apply]; exact Optimization.isBinary_ite _

/-- Every feasible solution `(x, y, C)` of Model (M3-1) with strictly positive processing times
induces a feasible permutation schedule `σ` by sorting orders in nondecreasing order of `C`. -/
theorem exists_isPermScheduleFeasible_of_isFeasibleM31 {inst : OrderInstance m n}
    {d : Fin n → ℝ} {M : ℝ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin n) (Fin n) ℝ} {C : Fin n → ℝ}
    (hfeas : IsFeasibleM31 inst d M x y C)
    (hpos : ∀ j : Fin n, 0 < selectedTime inst x j) :
    ∃ σ : Equiv.Perm (Fin n), IsPermScheduleFeasible inst d x σ := by
  classical
  let L0 : List (Fin n) := List.finRange n
  let L : List (Fin n) := L0.mergeSort (fun j k : Fin n ↦ decide (C j ≤ C k))
  have hperm : L.Perm L0 := List.mergeSort_perm L0 _
  have hL_len : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hL_sorted : L.Pairwise (fun j k : Fin n ↦ C j ≤ C k) :=
    (List.pairwise_mergeSort
      (fun _ _ _ hab hbc ↦ decide_eq_true ((decide_eq_true_eq.mp hab).trans
        (decide_eq_true_eq.mp hbc)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (C a) (C b))
      L0).imp fun h ↦ decide_eq_true_eq.mp h
  let f : Fin n → Fin n := fun k ↦ L.get ⟨k.1, hL_len.symm ▸ k.2⟩
  have hf_inj : Function.Injective f := fun _ _ hEq ↦
    Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) hEq))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_mono : ∀ r k : Fin n, r ≤ k → C (σ r) ≤ C (σ k) := by
    intro r k hrk; rcases eq_or_lt_of_le hrk with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hL_sorted ⟨r.1, hL_len.symm ▸ r.2⟩
        ⟨k.1, hL_len.symm ▸ k.2⟩ hlt
  refine ⟨σ, hfeas.1, fun k ↦ ?_⟩
  let S : Finset (Fin n) := (Finset.univ.filter (fun r : Fin n ↦ r ≤ k)).image σ
  rw [← Finset.sum_image (g := σ) (fun a _ b _ hab ↦ σ.injective hab)]
  have hmem : σ k ∈ S :=
    Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
  have hmax : ∀ j ∈ S, C j ≤ C (σ k) := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    exact hσ_mono r k (Finset.mem_filter.mp hr).2
  exact (sum_selectedTime_le_max_completion_M3_1 hfeas hpos S (σ k) hmem hmax).trans
    (hfeas.2.2.2.2.1 (σ k)).2

/-- Every feasible permutation schedule yields a feasible solution `(x, y)` to Model (M3-2) with
zero diagonal $y_{kk} = 0$. -/
theorem exists_isFeasibleM32_of_isPermScheduleFeasible {inst : OrderInstance m n}
    {d : Fin n → ℝ} {x : Matrix (Fin m) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (hperm : IsPermScheduleFeasible inst d x σ) :
    ∃ y, (∀ k, y k k = 0) ∧ IsFeasibleM32 inst d x y := by
  let y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ if σ.symm j < σ.symm k then 1 else 0
  refine ⟨y, fun k ↦ by simp [y], hperm.1, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    have hne : σ.symm j ≠ σ.symm k := fun h ↦ hjk.ne (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [y, hlt, not_lt.mpr hlt.le]
    · simp [y, hgt, not_lt.mpr hgt.le]
  · intro j k l hjk hkl hlj
    simp only [y, Matrix.of_apply]; split_ifs with h1 h2 h3
    · exact (lt_irrefl _ ((h1.trans h2).trans h3)).elim
    all_goals norm_num
  · intro k
    have h1 : ∑ j : Fin n, selectedTime inst x j * y j k =
        ∑ r : Fin n, selectedTime inst x (σ r) * y (σ r) k :=
      (Equiv.sum_comp σ (fun j ↦ selectedTime inst x j * y j k)).symm
    have h2 : ∑ r : Fin n, selectedTime inst x (σ r) * y (σ r) k =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r < σ.symm k), selectedTime inst x (σ r) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ ↦ by simp [y]
    have hnotmem : σ.symm k ∉ Finset.univ.filter (fun r : Fin n ↦ r < σ.symm k) := by simp
    have hsum : (∑ j : Fin n, selectedTime inst x j * y j k) + selectedTime inst x k =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ σ.symm k), selectedTime inst x (σ r) := by
      rw [h1, h2, filter_le_eq_insert_lt (σ.symm k), Finset.sum_insert hnotmem,
        Equiv.apply_symm_apply, add_comm]
    rw [hsum]; simpa using hperm.2 (σ.symm k)
  · intro j k; simp only [y, Matrix.of_apply]; exact Optimization.isBinary_ite _

/-- Every feasible solution `(x, y)` of Model (M3-2) with nonnegative processing times induces a
feasible permutation schedule `σ` (by ordering orders according to their in-degree
$\sum_{j \neq k} y_{jk}$ in the tournament defined by `y`). -/
theorem exists_isPermScheduleFeasible_of_isFeasibleM32 {inst : OrderInstance m n}
    {d : Fin n → ℝ} {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsFeasibleM32 inst d x y)
    (hnn : ∀ j : Fin n, 0 ≤ selectedTime inst x j) :
    ∃ σ : Equiv.Perm (Fin n), IsPermScheduleFeasible inst d x σ := by
  have hcomp : ∀ j k : Fin n, j ≠ k → y j k + y k j = 1 := by
    intro j k hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfeas.2.1 j k hlt
    · rw [add_comm]; exact hfeas.2.1 k j hgt
  let lt : Fin n → Fin n → Prop := fun j k ↦ j ≠ k ∧ y j k = 1
  have hlt_trans : ∀ {a b c : Fin n}, lt a b → lt b c → lt a c := by
    intro a b c hab hbc
    have hac : a ≠ c := by
      rintro rfl; have hs := hcomp a b hab.1; rw [hab.2, hbc.2] at hs; linarith
    refine ⟨hac, ?_⟩
    rcases hfeas.2.2.2.2 a c with h0 | h1
    · have hca : y c a = 1 := by linarith [hcomp a c hac]
      have htri := hfeas.2.2.1 a b c hab.1 hbc.1 hac.symm; rw [hab.2, hbc.2, hca] at htri; linarith
    · exact h1
  have hlt_trich : ∀ a b : Fin n, a ≠ b → lt a b ∨ lt b a := by
    intro a b hab; rcases hfeas.2.2.2.2 a b with h0 | h1
    · exact Or.inr ⟨hab.symm, by linarith [hcomp a b hab]⟩
    · exact Or.inl ⟨hab, h1⟩
  classical
  let pred : Fin n → Finset (Fin n) := fun k ↦ Finset.univ.filter (fun j ↦ lt j k)
  let rank : Fin n → ℕ := fun k ↦ (pred k).card
  have hrank_lt : ∀ {a b : Fin n}, lt a b → rank a < rank b := by
    intro a b hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt_trans (Finset.mem_filter.mp hx).2 hab⟩, ?_⟩)
    intro hEq; have ha_mem : a ∈ pred b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    rw [← hEq] at ha_mem; exact (Finset.mem_filter.mp ha_mem).2.1 rfl
  have hrank_bound (k : Fin n) : rank k < n := by
    have hss : pred k ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦
        (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_univ k)).2.1 rfl⟩
    simpa [Finset.card_fin] using Finset.card_lt_card hss
  let g : Fin n → Fin n := fun k ↦ ⟨rank k, hrank_bound k⟩
  have hg_inj : Function.Injective g := by
    intro a b hab; by_contra hne; have hval : rank a = rank b := congrArg Fin.val hab
    rcases hlt_trich a b hne with h1 | h2
    · exact (ne_of_lt (hrank_lt h1)) hval
    · exact (ne_of_gt (hrank_lt h2)) hval
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm
  have hlt_iff_symm (a b : Fin n) : lt a b ↔ σ.symm a < σ.symm b := by
    refine ⟨hrank_lt, fun hlt ↦ ?_⟩
    have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rcases hlt_trich a b hne with h1 | h2
    · exact h1
    · have : rank b < rank a := hrank_lt h2; have : rank a < rank b := hlt; omega
  refine ⟨σ, hfeas.1, fun k ↦ ?_⟩
  have hnotmem : k ∉ Finset.univ.filter (fun r : Fin n ↦ r < k) := by simp
  have hsum_le :
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k), selectedTime inst x (σ r)) ≤
        (∑ j : Fin n, selectedTime inst x j * y j (σ k)) + selectedTime inst x (σ k) := by
    rw [filter_le_eq_insert_lt k, Finset.sum_insert hnotmem, add_comm]
    refine add_le_add_left ?_ (selectedTime inst x (σ k))
    rw [(Equiv.sum_comp σ (fun j ↦ selectedTime inst x j * y j (σ k))).symm]
    have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r < k), selectedTime inst x (σ r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r < k),
          selectedTime inst x (σ r) * y (σ r) (σ k) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hlt_r : lt (σ r) (σ k) :=
        (hlt_iff_symm (σ r) (σ k)).mpr (by simpa using (Finset.mem_filter.mp hr).2)
      rw [hlt_r.2, mul_one]
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦
      mul_nonneg (hnn (σ r)) (hfeas.2.2.2.2 (σ r) (σ k)).nonneg
  exact hsum_le.trans (hfeas.2.2.2.1 (σ k))

/-- **Cross-formulation feasibility equivalence (M3-1) ↔ (M3-3).** On a well-posed instance with
`hm : 0 < m`, Models (M3-1) (with `M = bigMCompletion inst hm`) and (M3-3) admit the exact same set
of feasible speed-selection matrices `x`. -/
theorem exists_isFeasibleM31_iff_exists_isFeasibleM33 {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) (d : Fin n → ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    (∃ y C, IsFeasibleM31 inst d (bigMCompletion inst hm) x y C) ↔
      (∃ z C, IsFeasibleM33 inst d x z C) := by
  constructor
  · rintro ⟨y, C, hfeas⟩
    obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hfeas.1
    have hpos : ∀ j, 0 < selectedTime inst (OrderInstance.speedIndicator s) j := fun j ↦ by
      rw [selectedTime_speedIndicator]; exact inst.totalTimeMatrix_pos hwp (s j) j
    obtain ⟨σ, hperm⟩ := exists_isPermScheduleFeasible_of_isFeasibleM31 hfeas hpos
    exact exists_isFeasibleM33_of_isPermScheduleFeasible hperm fun j ↦ (hpos j).le
  · rintro ⟨z, C, hfeas⟩
    obtain ⟨σ, hperm⟩ := exists_isPermScheduleFeasible_of_isFeasibleM33 hfeas
    have hnn : ∀ j, 0 ≤ selectedTime inst x j := fun j ↦
      selectedTime_nonneg (fun i k ↦ (inst.totalTimeMatrix_pos hwp i k).le) hfeas.1 j
    exact exists_isFeasibleM31_of_isPermScheduleFeasible hperm hnn
      (makespan_le_bigMCompletion inst hm hfeas.1)

/-- **Cross-formulation feasibility equivalence (M3-2) ↔ (M3-3).** On a well-posed instance,
Models (M3-2) and (M3-3) admit the exact same set of feasible speed-selection matrices `x`. -/
theorem exists_isFeasibleM32_iff_exists_isFeasibleM33 {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (d : Fin n → ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    (∃ y, IsFeasibleM32 inst d x y) ↔ (∃ z C, IsFeasibleM33 inst d x z C) := by
  constructor
  · rintro ⟨y, hfeas⟩
    have hnn : ∀ j, 0 ≤ selectedTime inst x j := fun j ↦
      selectedTime_nonneg (fun i k ↦ (inst.totalTimeMatrix_pos hwp i k).le) hfeas.1 j
    obtain ⟨σ, hperm⟩ := exists_isPermScheduleFeasible_of_isFeasibleM32 hfeas hnn
    exact exists_isFeasibleM33_of_isPermScheduleFeasible hperm hnn
  · rintro ⟨z, C, hfeas⟩
    obtain ⟨σ, hperm⟩ := exists_isPermScheduleFeasible_of_isFeasibleM33 hfeas
    obtain ⟨y, -, hM32⟩ := exists_isFeasibleM32_of_isPermScheduleFeasible hperm
    exact ⟨y, hM32⟩

/-- **Cross-formulation optimality equivalence (M3-1) ↔ (M3-3).** On a well-posed instance with
`hm : 0 < m`, a speed-selection matrix `x` extends to an optimal solution of Model (M3-1) (with
`M = bigMCompletion inst hm`) if and only if it extends to an optimal solution of Model (M3-3). -/
theorem exists_isOptimalM31_iff_exists_isOptimalM33 {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (hm : 0 < m) (d : Fin n → ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    (∃ y C, IsOptimalM31 inst d (bigMCompletion inst hm) x y C) ↔
      (∃ z C, IsOptimalM33 inst d x z C) := by
  have hiff := fun z ↦ exists_isFeasibleM31_iff_exists_isFeasibleM33 hwp hm d z
  refine ⟨fun ⟨y, C, hf, ho⟩ ↦ ?_, fun ⟨z, C, hf, ho⟩ ↦ ?_⟩
  · obtain ⟨z, C₃, hf₃⟩ := (hiff x).mp ⟨y, C, hf⟩
    refine ⟨z, C₃, hf₃, fun x' z' C' hf' ↦ ?_⟩
    obtain ⟨y', C₁', h⟩ := (hiff x').mpr ⟨z', C', hf'⟩
    exact ho x' y' C₁' h
  · obtain ⟨y, C₁, hf₁⟩ := (hiff x).mpr ⟨z, C, hf⟩
    refine ⟨y, C₁, hf₁, fun x' y' C' hf' ↦ ?_⟩
    obtain ⟨z', C₃', h⟩ := (hiff x').mp ⟨y', C', hf'⟩
    exact ho x' z' C₃' h

/-- **Cross-formulation optimality equivalence (M3-2) ↔ (M3-3).** On a well-posed instance, a
speed-selection matrix `x` extends to an optimal solution of Model (M3-2) if and only if it
extends to an optimal solution of Model (M3-3). -/
theorem exists_isOptimalM32_iff_exists_isOptimalM33 {inst : OrderInstance m n}
    (hwp : inst.IsWellPosed) (d : Fin n → ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    (∃ y, IsOptimalM32 inst d x y) ↔ (∃ z C, IsOptimalM33 inst d x z C) := by
  have hiff := fun z ↦ exists_isFeasibleM32_iff_exists_isFeasibleM33 hwp d z
  refine ⟨fun ⟨y, hf, ho⟩ ↦ ?_, fun ⟨z, C, hf, ho⟩ ↦ ?_⟩
  · obtain ⟨z, C, hf₃⟩ := (hiff x).mp ⟨y, hf⟩
    refine ⟨z, C, hf₃, fun x' z' C' hf' ↦ ?_⟩
    obtain ⟨y', h⟩ := (hiff x').mpr ⟨z', C', hf'⟩
    exact ho x' y' h
  · obtain ⟨y, hf₂⟩ := (hiff x).mpr ⟨z, C, hf⟩
    refine ⟨y, hf₂, fun x' y' hf' ↦ ?_⟩
    obtain ⟨z', C', h⟩ := (hiff x').mp ⟨y', hf'⟩
    exact ho x' z' C' h

end CrossFormulationEquivalence

/-! ### Non-degenerate intended-domain witnesses on `m = 2, n = 2` -/

section Witness

/-- A concrete non-degenerate 2-speed, 2-order IDM instance built directly on
`paperMachiningParams` using Section 6.1 data ranges: part quantities `l = (50, 100)`, part removal
volumes `v = (5000, 12000)` ($\mathrm{mm}^3$), and candidate stable spindle speeds
$\Omega \in \{3676, 6984\}\,\mathrm{rpm}$ (matching $V \approx 220$ and $418\,\mathrm{m/min}$). -/
noncomputable def paperTwoOrderInstance : OrderInstance 2 2 where
  params := paperMachiningParams
  partQty := ![50, 100]
  partVol := ![5000, 12000]
  spindleSpeed := Matrix.of ![![3676, 3676], ![6984, 6984]]

private lemma paperTwoOrderInstance_toolLife_ge (i j : Fin 2) :
    (407 / 100 : ℝ) ≤
      taylorToolLife paperMachiningParams (paperTwoOrderInstance.spindleSpeed i j) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hω_lo : 3676 ≤ paperTwoOrderInstance.spindleSpeed i j := by
    fin_cases i <;> fin_cases j <;> simp [paperTwoOrderInstance] <;> norm_num
  have hω_hi : paperTwoOrderInstance.spindleSpeed i j ≤ 6984 := by
    fin_cases i <;> fin_cases j <;> simp [paperTwoOrderInstance]; all_goals norm_num
  have hV_le :
      cuttingSpeed paperMachiningParams (paperTwoOrderInstance.spindleSpeed i j) ≤ 4191 / 10 := by
    rw [cuttingSpeed_def]; simp only [paperMachiningParams_D]
    nlinarith [hpi_lt, hpi_pos, hω_lo, hω_hi]
  have hV_pos : 0 < cuttingSpeed paperMachiningParams (paperTwoOrderInstance.spindleSpeed i j) :=
    cuttingSpeed_pos paperMachiningParams_isPositive (by linarith [hω_lo])
  have hratio_ge : (1754 / 1000 : ℝ) ≤
      paperMachiningParams.C /
        cuttingSpeed paperMachiningParams (paperTwoOrderInstance.spindleSpeed i j) := by
    rw [le_div_iff₀ hV_pos, paperMachiningParams_C]; linarith [hV_le]
  rw [taylorToolLife_def]
  have hsq : (407 / 100 : ℝ) ≤ (1754 / 1000 : ℝ) ^ ((5 : ℝ) / 2) := by
    have hpow5 : ((407 / 100 : ℝ) ^ (2 : ℕ)) ≤ ((1754 / 1000 : ℝ) ^ (5 : ℕ)) := by norm_num
    have hrhs : ((1754 / 1000 : ℝ) ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) = (1754 / 1000 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hrhs] at hpow5; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1754 / 1000) (5 / 2)]
  exact hsq.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by rw [paperMachiningParams_N]; norm_num)).trans
    (Real.rpow_le_rpow (by norm_num) hratio_ge (by rw [paperMachiningParams_N]; norm_num)))

private lemma paperTwoOrderInstance_singlePart_le_toolLife (i j : Fin 2) :
    partMachiningTime paperMachiningParams (paperTwoOrderInstance.partVol j)
      (paperTwoOrderInstance.spindleSpeed i j) ≤
      taylorToolLife paperMachiningParams (paperTwoOrderInstance.spindleSpeed i j) := by
  have hω_lo : 3676 ≤ paperTwoOrderInstance.spindleSpeed i j := by
    fin_cases i <;> fin_cases j <;> simp [paperTwoOrderInstance] <;> norm_num
  have hv_le : paperTwoOrderInstance.partVol j ≤ 12000 := by
    fin_cases j <;> simp [paperTwoOrderInstance]; norm_num
  have ht_le : partMachiningTime paperMachiningParams (paperTwoOrderInstance.partVol j)
      (paperTwoOrderInstance.spindleSpeed i j) ≤ 4 := by
    rw [partMachiningTime_def, mrr_def]
    have hmrr_ge : (3100 : ℝ) ≤ paperMachiningParams.a * paperMachiningParams.b *
        paperMachiningParams.feedPerTooth * (paperMachiningParams.teethCount : ℝ) *
        paperTwoOrderInstance.spindleSpeed i j := by
      simp only [paperMachiningParams_a, paperMachiningParams_b, paperMachiningParams_feedPerTooth,
        paperMachiningParams_teethCount, Nat.cast_one]; nlinarith [hω_lo]
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith [paperTwoOrderInstance_toolLife_ge i j]

/-- `paperTwoOrderInstance` is well-posed (all physical, volume, quantity, spindle-speed, and
tool-life hypotheses hold simultaneously). -/
theorem paperTwoOrderInstance_isWellPosed : paperTwoOrderInstance.IsWellPosed := by
  refine ⟨paperMachiningParams_isPositive, ?_, ?_, ?_,
    paperTwoOrderInstance_singlePart_le_toolLife⟩
  · intro j; fin_cases j <;> simp [paperTwoOrderInstance]
  · intro j; fin_cases j <;> simp [paperTwoOrderInstance]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [paperTwoOrderInstance]

private lemma paperTwoOrderInstance_fastSpeed_timeBounds :
    paperTwoOrderInstance.totalTimeMatrix 1 0 ≤ 69 ∧
      200 < paperTwoOrderInstance.totalTimeMatrix 1 1 ∧
      paperTwoOrderInstance.totalTimeMatrix 1 1 ≤ 304 := by
  have hwp := paperTwoOrderInstance_isWellPosed
  have hp0 : paperTwoOrderInstance.machiningTimeMatrix 1 0 ≤ 43 := by
    simp only [OrderInstance.machiningTimeMatrix_apply, mrr_def, paperTwoOrderInstance,
      paperMachiningParams, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Nat.cast_one]; norm_num
  have hp1_lo : 200 < paperTwoOrderInstance.machiningTimeMatrix 1 1 := by
    simp only [OrderInstance.machiningTimeMatrix_apply, mrr_def, paperTwoOrderInstance,
      paperMachiningParams, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Nat.cast_ofNat, Nat.cast_one]; norm_num
  have hp1_hi : paperTwoOrderInstance.machiningTimeMatrix 1 1 ≤ 204 := by
    simp only [OrderInstance.machiningTimeMatrix_apply, mrr_def, paperTwoOrderInstance,
      paperMachiningParams, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Nat.cast_ofNat, Nat.cast_one]; norm_num
  have ht0_pos : 0 < paperTwoOrderInstance.singlePartTimeMatrix 1 0 :=
    partMachiningTime_pos hwp.1 (hwp.2.2.1 0) (hwp.2.2.2.1 1 0)
  have ht0_le : paperTwoOrderInstance.singlePartTimeMatrix 1 0 ≤ 1 := by
    simp only [OrderInstance.singlePartTimeMatrix_apply, partMachiningTime_def, mrr_def,
      paperTwoOrderInstance, paperMachiningParams, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Nat.cast_one]; norm_num
  have hk0 : (4 : ℝ) ≤ (paperTwoOrderInstance.partsPerEdge 1 0 : ℝ) := by
    exact_mod_cast (show 4 ≤ paperTwoOrderInstance.partsPerEdge 1 0 by
      rw [OrderInstance.partsPerEdge_def]; refine Nat.le_floor ?_
      rw [Nat.cast_ofNat, le_div_iff₀ ht0_pos]
      have : (4 : ℝ) ≤ paperTwoOrderInstance.toolLifeMatrix 1 0 := by
        change (4 : ℝ) ≤
          taylorToolLife paperMachiningParams (paperTwoOrderInstance.spindleSpeed 1 0)
        linarith [paperTwoOrderInstance_toolLife_ge 1 0]
      linarith)
  have hq0 : (paperTwoOrderInstance.toolEdgeMatrix 1 0 : ℝ) ≤ 13 := by
    exact_mod_cast (show paperTwoOrderInstance.toolEdgeMatrix 1 0 ≤ 13 by
      rw [OrderInstance.toolEdgeMatrix_apply]; refine Nat.ceil_le.mpr ?_
      have hqty0 : (paperTwoOrderInstance.partQty 0 : ℝ) = 50 := by simp [paperTwoOrderInstance]
      rw [hqty0, Nat.cast_ofNat, div_le_iff₀ (by linarith)]; linarith)
  have ht1_pos : 0 < paperTwoOrderInstance.singlePartTimeMatrix 1 1 :=
    partMachiningTime_pos hwp.1 (hwp.2.2.1 1) (hwp.2.2.2.1 1 1)
  have ht1_le : paperTwoOrderInstance.singlePartTimeMatrix 1 1 ≤ 2031 / 1000 := by
    simp only [OrderInstance.singlePartTimeMatrix_apply, partMachiningTime_def, mrr_def,
      paperTwoOrderInstance, paperMachiningParams, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Nat.cast_one]; norm_num
  have hk1 : (2 : ℝ) ≤ (paperTwoOrderInstance.partsPerEdge 1 1 : ℝ) := by
    exact_mod_cast (show 2 ≤ paperTwoOrderInstance.partsPerEdge 1 1 by
      rw [OrderInstance.partsPerEdge_def]; refine Nat.le_floor ?_
      rw [Nat.cast_ofNat, le_div_iff₀ ht1_pos]
      have : (407 / 100 : ℝ) ≤ paperTwoOrderInstance.toolLifeMatrix 1 1 :=
        paperTwoOrderInstance_toolLife_ge 1 1
      linarith)
  have hq1 : (paperTwoOrderInstance.toolEdgeMatrix 1 1 : ℝ) ≤ 50 := by
    exact_mod_cast (show paperTwoOrderInstance.toolEdgeMatrix 1 1 ≤ 50 by
      rw [OrderInstance.toolEdgeMatrix_apply]; refine Nat.ceil_le.mpr ?_
      have hqty1 : (paperTwoOrderInstance.partQty 1 : ℝ) = 100 := by simp [paperTwoOrderInstance]
      rw [hqty1, Nat.cast_ofNat, div_le_iff₀ (by linarith)]; linarith)
  have htc : paperTwoOrderInstance.params.edgeChangeTime = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [OrderInstance.totalTimeMatrix_apply, htc]
  · linarith
  · have : (0 : ℝ) ≤ (paperTwoOrderInstance.toolEdgeMatrix 1 1 : ℝ) := Nat.cast_nonneg _
    linarith
  · linarith

/-- **Intended-domain joint non-vacuity witness.** On the concrete 2-speed, 2-order milling
instance `paperTwoOrderInstance`, `IsWellPosed` holds and all models `(M1)`, `(M1-LP)`, `(M2)`,
`(M3-1)`, `(M3-2)`, `(M3-2-L)`, `(M3-3)`, and `(M3-3-L)` simultaneously admit optimal solutions
with equal objective value for uniform due date $c = \mathrm{bigMCompletion}$. -/
theorem paperTwoOrderInstance_joint_witness :
    paperTwoOrderInstance.IsWellPosed ∧
      ∃ (x : Matrix (Fin 2) (Fin 2) ℝ) (y₁ y₂ α z β : Matrix (Fin 2) (Fin 2) ℝ)
        (C₁ C₃ : Fin 2 → ℝ),
        let c := bigMCompletion paperTwoOrderInstance (by omega)
        let Mmax := bigMMaxTime paperTwoOrderInstance (by omega) (by omega)
        IsOptimalM1 paperTwoOrderInstance x ∧
        IsOptimalM1LP paperTwoOrderInstance x ∧
        IsOptimalM2 paperTwoOrderInstance c x ∧
        IsOptimalM31 paperTwoOrderInstance (fun _ ↦ c) c x y₁ C₁ ∧
        IsOptimalM32 paperTwoOrderInstance (fun _ ↦ c) x y₂ ∧
        IsOptimalM32L paperTwoOrderInstance (fun _ ↦ c) Mmax x y₂ α ∧
        IsOptimalM33 paperTwoOrderInstance (fun _ ↦ c) x z C₃ ∧
        IsOptimalM33L paperTwoOrderInstance (fun _ ↦ c) Mmax x z β C₃ := by
  have hwp := paperTwoOrderInstance_isWellPosed
  let x := dgSolution paperTwoOrderInstance (by omega)
  let c := bigMCompletion paperTwoOrderInstance (by omega)
  let Mmax := bigMMaxTime paperTwoOrderInstance (by omega) (by omega)
  have hx_opt1 : IsOptimalM1 paperTwoOrderInstance x :=
    dgSolution_isOptimalM1 paperTwoOrderInstance (by omega)
  have hx_m2 : IsFeasibleM2 paperTwoOrderInstance c x :=
    ⟨hx_opt1.1, makespan_le_bigMCompletion paperTwoOrderInstance (by omega) hx_opt1.1⟩
  have hnn_h : ∀ i j, 0 ≤ paperTwoOrderInstance.totalTimeMatrix i j :=
    fun i j ↦ (paperTwoOrderInstance.totalTimeMatrix_pos hwp i j).le
  have hnn_sel : ∀ j, 0 ≤ selectedTime paperTwoOrderInstance x j :=
    fun j ↦ selectedTime_nonneg hnn_h hx_opt1.1 j
  have hperm : IsPermScheduleFeasible paperTwoOrderInstance (fun _ ↦ c) x (Equiv.refl (Fin 2)) := by
    refine ⟨hx_opt1.1, fun k ↦ ?_⟩
    have hle : ∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ r ≤ k),
        selectedTime paperTwoOrderInstance x r ≤ makespan paperTwoOrderInstance x := by
      rw [← sum_selectedTime_eq_makespan]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ hnn_sel r
    exact hle.trans hx_m2.2
  obtain ⟨y₁, C₁, hM31⟩ := exists_isFeasibleM31_of_isPermScheduleFeasible hperm hnn_sel hx_m2.2
  obtain ⟨y₂, -, hM32⟩ := exists_isFeasibleM32_of_isPermScheduleFeasible hperm
  obtain ⟨z₃, C₃, hM33⟩ := exists_isFeasibleM33_of_isPermScheduleFeasible hperm hnn_sel
  have hM32_opt : IsOptimalM32 paperTwoOrderInstance (fun _ ↦ c) x y₂ :=
    ⟨hM32, fun x' _ h' ↦ hx_opt1.2 x' h'.1⟩
  have hM33_opt : IsOptimalM33 paperTwoOrderInstance (fun _ ↦ c) x z₃ C₃ :=
    ⟨hM33, fun x' _ _ h' ↦ hx_opt1.2 x' h'.1⟩
  have hM := totalTimeMatrix_le_bigMMaxTime paperTwoOrderInstance (by omega) (by omega)
  exact ⟨hwp, x, y₁, y₂, _, z₃, _, C₁, C₃, hx_opt1,
    dgSolution_isOptimalM1LP paperTwoOrderInstance (by omega),
    ⟨hx_m2, fun x' hx' ↦ hx_opt1.2 x' hx'.1⟩,
    ⟨hM31, fun x' _ _ h' ↦ hx_opt1.2 x' h'.1⟩, hM32_opt,
    isOptimalM32L_of_isOptimalM32 hM32_opt hnn_h hM, hM33_opt,
    isOptimalM33L_of_isOptimalM33 hM33_opt hnn_h hM⟩

/-- **Strict asymmetric due-date sequencing witness.** On `paperTwoOrderInstance` with asymmetric
due dates `d = ![100, 380]`, the fast spindle-speed assignment `s = fun _ ↦ 1` (`6984 rpm`) is
feasible for `(M3-1)`, `(M3-2)`, `(M3-2-L)`, `(M3-3)`, and `(M3-3-L)` under the natural order
sequence `Equiv.refl (Fin 2)` (order `0` then order `1`), whereas the swapped sequence
`Equiv.swap 0 1` (order `1` then order `0`) is infeasible because `200 < selectedTime ... 1`
violates `d 0 = 100`. -/
theorem paperTwoOrderInstance_strict_sequencing_witness :
    let d : Fin 2 → ℝ := ![100, 380]
    let s : Fin 2 → Fin 2 := fun _ ↦ 1
    let x := OrderInstance.speedIndicator s
    let Mcomp := bigMCompletion paperTwoOrderInstance (by omega)
    let Mmax := bigMMaxTime paperTwoOrderInstance (by omega) (by omega)
    IsPermScheduleFeasible paperTwoOrderInstance d x (Equiv.refl (Fin 2)) ∧
      ¬ IsPermScheduleFeasible paperTwoOrderInstance d x (Equiv.swap 0 1) ∧
      (∃ y₁ C₁, IsFeasibleM31 paperTwoOrderInstance d Mcomp x y₁ C₁) ∧
      (∃ y₂, IsFeasibleM32 paperTwoOrderInstance d x y₂) ∧
      (∃ y₂ α, IsFeasibleM32L paperTwoOrderInstance d Mmax x y₂ α) ∧
      (∃ z₃ C₃, IsFeasibleM33 paperTwoOrderInstance d x z₃ C₃) ∧
      (∃ z₃ β C₃, IsFeasibleM33L paperTwoOrderInstance d Mmax x z₃ β C₃) := by
  intro d s x Mcomp Mmax
  have hwp := paperTwoOrderInstance_isWellPosed
  have hx_m1 : IsFeasibleM1 x := (isFeasibleM1_iff_exists_speedIndicator x).mpr ⟨s, rfl⟩
  have hnn_h : ∀ i j, 0 ≤ paperTwoOrderInstance.totalTimeMatrix i j :=
    fun i j ↦ (paperTwoOrderInstance.totalTimeMatrix_pos hwp i j).le
  have hnn_sel : ∀ j, 0 ≤ selectedTime paperTwoOrderInstance x j :=
    fun j ↦ selectedTime_nonneg hnn_h hx_m1 j
  obtain ⟨ht0_le, ht1_gt, ht1_le⟩ := paperTwoOrderInstance_fastSpeed_timeBounds
  have hsel0 : selectedTime paperTwoOrderInstance x 0 ≤ 69 := by
    rw [selectedTime_speedIndicator]; exact ht0_le
  have hsel1_gt : 200 < selectedTime paperTwoOrderInstance x 1 := by
    rw [selectedTime_speedIndicator]; exact ht1_gt
  have hsel1_le : selectedTime paperTwoOrderInstance x 1 ≤ 304 := by
    rw [selectedTime_speedIndicator]; exact ht1_le
  have hperm_refl : IsPermScheduleFeasible paperTwoOrderInstance d x (Equiv.refl (Fin 2)) := by
    refine ⟨hx_m1, fun k ↦ ?_⟩
    rcases k with ⟨_ | _ | k, hk⟩
    · have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ r ≤ 0) = {0} := by decide
      change (∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ r ≤ 0),
        selectedTime paperTwoOrderInstance x r) ≤ d 0
      rw [hfilt, Finset.sum_singleton]; have : d 0 = 100 := rfl; linarith
    · have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ r ≤ 1) = {0, 1} := by decide
      change (∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ r ≤ 1),
        selectedTime paperTwoOrderInstance x r) ≤ d 1
      rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      have : d 1 = 380 := rfl; linarith
    · omega
  have hnot_swap : ¬ IsPermScheduleFeasible paperTwoOrderInstance d x (Equiv.swap 0 1) := by
    intro hswap
    have hk1 := hswap.2 1
    have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ r ≤ 1) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hk1
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hk1
    have : d 0 = 100 := rfl; linarith [hnn_sel 0]
  obtain ⟨y₁, C₁, hM31⟩ := exists_isFeasibleM31_of_isPermScheduleFeasible hperm_refl hnn_sel
    (makespan_le_bigMCompletion paperTwoOrderInstance (by omega) hx_m1)
  obtain ⟨y₂, -, hM32⟩ := exists_isFeasibleM32_of_isPermScheduleFeasible hperm_refl
  obtain ⟨z₃, C₃, hM33⟩ := exists_isFeasibleM33_of_isPermScheduleFeasible hperm_refl hnn_sel
  have hM := totalTimeMatrix_le_bigMMaxTime paperTwoOrderInstance (by omega) (by omega)
  exact ⟨hperm_refl, hnot_swap, ⟨y₁, C₁, hM31⟩, ⟨y₂, hM32⟩,
    ⟨y₂, _, isFeasibleM32L_of_isFeasibleM32 hM32 hnn_h hM⟩, ⟨z₃, C₃, hM33⟩,
    ⟨z₃, _, C₃, isFeasibleM33L_of_isFeasibleM33 hM33 hnn_h hM⟩⟩

end Witness

end Papers.arxiv_2211_09306
