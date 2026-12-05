module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_02351.ReductionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties of the Section 3 Reduction Instance

This module establishes the foundational properties of the unrelated-machine scheduling instance
constructed in the proof of Theorem 1 (`main.tex:348-396`) of Nodari Vakhania,
*On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`):

* Helper equivalences for `Cslib.Complexity.Partition` and `filterPos`.
* Exact release times and finite processing times for the positive-sum instance `posSchedInst`.
* **Fact A** (`posInst_makespan_ge`, `posInst_forced_timeSpent`): every feasible schedule has
  makespan at least `6 M`, and any feasible schedule of makespan at most `6 M` has uniquely forced
  processing times `t_ij` matching `posTimeMatrix`.
* **Optimal distribution** (`posOptDist`, `posOptDist_timeMatrix`, `posOptDist_optimal`):
  explicit LP2-, LP3-, and MILP-optimal distribution of objective value `6 M`.
* **Fact D** (`posInst_exists_unrestricted_opt`): an unconditional feasible schedule of makespan
  `6 M` (splitting `J²` on machine 3).
* **Zero-sum trivial case** (`trivial_yes`): membership of the trivial `M = 0` reduction target
  in all four decision languages.

## Main definitions

* `posJ0`, `posJ1`, `posJ2`, `posJ3`, `posJPart`: canonical job indices in `posJobList pos`.
* `posOptDist`: optimal LP2/LP3/MILP distribution for the positive-sum reduction instance.

## Main results

* `mem_Partition_filterPos_iff`, `mem_Partition_iff_finset`: combinatorics of `Partition`.
* `posInst_makespan_ge`, `posInst_forced_timeSpent`: makespan lower bound and forced time matrix.
* `posOptDist_optimal`: joint LP2/LP3/MILP optimality of `posOptDist` at `6 M`.
* `posInst_exists_unrestricted_opt`: unconditional optimal schedule of makespan `6 M`.
* `trivial_yes`: simultaneous YES membership of the zero-sum fallback instance.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset Cslib.Complexity

/-! ### Helper lemmas for `Partition` and `filterPos` -/

theorem filterPos_sum (l : List ℕ) : (filterPos l).sum = l.sum := by
  rw [filterPos_eq]
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.sum_cons]
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := by omega
      simp [ha0, ih]

theorem filterPos_mem_pos {l : List ℕ} {a : ℕ} (ha : a ∈ filterPos l) : 0 < a := by
  rw [filterPos_eq] at ha
  exact of_decide_eq_true (List.mem_filter.mp ha).2

theorem mem_Partition_filterPos_iff (l : List ℕ) :
    filterPos l ∈ Partition ↔ l ∈ Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, filterPos_sum]
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans (by rw [filterPos_eq]; exact List.filter_sublist), hsum⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨filterPos s, ?_, ?_⟩
    · rw [filterPos_eq, filterPos_eq]
      exact hs.filter _
    · rw [filterPos_sum]; exact hsum

private lemma exists_finset_of_sublist {s l : List ℕ} (hs : s.Sublist l) :
    ∃ P : Finset (Fin l.length), ∑ q ∈ P, l[q] = s.sum := by
  induction hs with
  | slnil => exact ⟨∅, by simp⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨P, hP⟩ := ih
    let e : Fin l₂.length ↪ Fin (l₂.length + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
    refine ⟨P.map e, ?_⟩
    simpa [e, Finset.sum_map] using hP
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨P, hP⟩ := ih
    let e : Fin l₂.length ↪ Fin (a :: l₂).length := ⟨Fin.succ, Fin.succ_injective _⟩
    refine ⟨insert (0 : Fin (a :: l₂).length) (P.map e), ?_⟩
    have h0not : (0 : Fin (a :: l₂).length) ∉ P.map e := by simp [e]
    rw [Finset.sum_insert h0not, Finset.sum_map]
    simpa [e, List.sum_cons] using congrArg (a + ·) hP

theorem mem_Partition_iff_finset (pos : List ℕ) :
    pos ∈ Partition ↔ ∃ P : Finset (Fin pos.length),
      2 * (∑ q ∈ P, pos[q]) = pos.sum := by
  rw [mem_Partition_iff_sublist]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨P, hP⟩ := exists_finset_of_sublist hs
    exact ⟨P, by rw [hP]; exact hsum⟩
  · rintro ⟨P, hP⟩
    let mask : List (Fin pos.length) := List.finRange pos.length
    let filt : List (Fin pos.length) := mask.filter fun q => decide (q ∈ P)
    refine ⟨filt.map fun q => pos[q], ?_, ?_⟩
    · have hsub1 : filt.Sublist mask := List.filter_sublist
      have hsub2 := hsub1.map (fun q : Fin pos.length => pos[q])
      have hmap : mask.map (fun q : Fin pos.length => pos[q]) = pos := by
        apply List.ext_getElem (by simp [mask])
        intro i hi _
        simp [mask]
      rwa [hmap] at hsub2
    · have hnodup : filt.Nodup := (List.nodup_finRange _).filter _
      have htoFinset : filt.toFinset = P := by ext q; simp [filt, mask]
      have hsum_eq : (filt.map fun q => pos[q]).sum = ∑ q ∈ P, pos[q] := by
        rw [← htoFinset, List.sum_toFinset _ hnodup]
      rw [hsum_eq]
      exact hP

theorem sum_fin_list (L : List ℕ) : (∑ q : Fin L.length, (L[q] : ℝ)) = (L.sum : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  exact Fin.sum_univ_getElem L

private lemma elem_le_sum (L : List ℕ) (q : Fin L.length) : L[q] ≤ L.sum :=
  List.le_sum_of_mem (List.getElem_mem q.isLt)

/-! ### Explicit structure of the positive-sum Theorem 1 instance -/

theorem posJobList_length_eq (pos : List ℕ) :
    (posJobList pos).length = 4 + pos.length := by
  rw [posJobList_eq]
  simp
  omega

/-- Index of job `J¹` in `posJobList pos`. -/
def posJ0 (pos : List ℕ) : Fin (posJobList pos).length :=
  ⟨0, by rw [posJobList_length_eq]; omega⟩

/-- Index of job `J²` in `posJobList pos`. -/
def posJ1 (pos : List ℕ) : Fin (posJobList pos).length :=
  ⟨1, by rw [posJobList_length_eq]; omega⟩

/-- Index of job `J³` in `posJobList pos`. -/
def posJ2 (pos : List ℕ) : Fin (posJobList pos).length :=
  ⟨2, by rw [posJobList_length_eq]; omega⟩

/-- Index of job `J⁴` in `posJobList pos`. -/
def posJ3 (pos : List ℕ) : Fin (posJobList pos).length :=
  ⟨3, by rw [posJobList_length_eq]; omega⟩

/-- Index of the `q`-th partition job `Z_q` in `posJobList pos`. -/
def posJPart (pos : List ℕ) (q : Fin pos.length) : Fin (posJobList pos).length :=
  ⟨4 + q.1, by rw [posJobList_length_eq]; omega⟩

theorem posJ0_val (pos : List ℕ) : (posJ0 pos).1 = 0 := by rfl
theorem posJ1_val (pos : List ℕ) : (posJ1 pos).1 = 1 := by rfl
theorem posJ2_val (pos : List ℕ) : (posJ2 pos).1 = 2 := by rfl
theorem posJ3_val (pos : List ℕ) : (posJ3 pos).1 = 3 := by rfl
theorem posJPart_val (pos : List ℕ) (q : Fin pos.length) : (posJPart pos q).1 = 4 + q.1 := by rfl

theorem posJob_cases {pos : List ℕ} (j : Fin (posJobList pos).length) :
    j = posJ0 pos ∨ j = posJ1 pos ∨ j = posJ2 pos ∨ j = posJ3 pos ∨
      ∃ q, j = posJPart pos q := by
  rcases Nat.lt_or_ge j.1 4 with hlt | hge
  · interval_cases hval : j.1
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Or.inl (Fin.ext hval))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hval)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hval))))
  · have hlt : j.1 < 4 + pos.length := lt_of_lt_of_eq j.isLt (posJobList_length_eq pos)
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨j.1 - 4, by omega⟩, Fin.ext (by rw [posJPart_val]; dsimp; omega)⟩)))

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem sum_over_posJobs {α : Type*} [AddCommMonoid α] (pos : List ℕ)
    (f : Fin (posJobList pos).length → α) :
    ∑ j : Fin (posJobList pos).length, f j =
      f (posJ0 pos) + f (posJ1 pos) + f (posJ2 pos) + f (posJ3 pos) +
      ∑ q : Fin pos.length, f (posJPart pos q) := by
  let e : Fin (4 + pos.length) ≃ Fin (posJobList pos).length :=
    finCongr (posJobList_length_eq pos).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h4 : ∑ k : Fin 4, f (e (Fin.castAdd pos.length k)) =
      f (posJ0 pos) + f (posJ1 pos) + f (posJ2 pos) + f (posJ3 pos) := by
    rw [Fin.sum_univ_four]
    rfl
  rw [h4]
  congr 1

private lemma posJobList_get_0 (pos : List ℕ) :
    (posJobList pos)[posJ0 pos] = ⟨0, [6 * pos.sum, 6 * pos.sum, 6 * pos.sum]⟩ := by
  simp only [posJ0, Fin.getElem_fin, posJobList_eq, List.cons_append, List.nil_append,
    List.getElem_cons_zero]

private lemma posJobList_get_1 (pos : List ℕ) :
    (posJobList pos)[posJ1 pos] = ⟨0, [7 * pos.sum, 7 * pos.sum, 5 * pos.sum]⟩ := by
  simp only [posJ1, Fin.getElem_fin, posJobList_eq, List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_cons_zero]

private lemma posJobList_get_2 (pos : List ℕ) :
    (posJobList pos)[posJ2 pos] = ⟨4 * pos.sum, [2 * pos.sum, 7 * pos.sum, 7 * pos.sum]⟩ := by
  simp only [posJ2, Fin.getElem_fin, posJobList_eq, List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_cons_zero]

private lemma posJobList_get_3 (pos : List ℕ) :
    (posJobList pos)[posJ3 pos] = ⟨0, [7 * pos.sum, 3 * pos.sum, 7 * pos.sum]⟩ := by
  simp only [posJ3, Fin.getElem_fin, posJobList_eq, List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_cons_zero]

private lemma posJobList_get_part (pos : List ℕ) (q : Fin pos.length) :
    (posJobList pos)[posJPart pos q] =
      ⟨3 * pos.sum, [7 * pos.sum, 2 * pos[q], 7 * pos.sum]⟩ := by
  simp only [posJPart, Fin.getElem_fin, posJobList_eq, List.cons_append, List.nil_append]
  have hstep : ∀ (a b c d : JobInput) (L : List JobInput) (k : ℕ) (hk : 4 + k < 4 + L.length),
      (a :: b :: c :: d :: L)[4 + k]'(by simp; omega) = L[k]'(by omega) := by
    intro a b c d L k hk
    have h4 : 4 + k = k + 4 := Nat.add_comm 4 k
    simp only [h4, List.getElem_cons_succ]
  rw [hstep _ _ _ _ _ q.1 (by simp [q.isLt]), List.getElem_map]

theorem posInst_release_j0 (pos : List ℕ) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
      (posJ0 pos) = 0 := by
  rw [SchedDecisionInstance.toUnrelatedInstance_release, posJobList_get_0]; simp

theorem posInst_release_j1 (pos : List ℕ) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
      (posJ1 pos) = 0 := by
  rw [SchedDecisionInstance.toUnrelatedInstance_release, posJobList_get_1]; simp

theorem posInst_release_j2 (pos : List ℕ) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
      (posJ2 pos) = 4 * (pos.sum : ℝ) := by
  rw [SchedDecisionInstance.toUnrelatedInstance_release, posJobList_get_2]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

theorem posInst_release_j3 (pos : List ℕ) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
      (posJ3 pos) = 0 := by
  rw [SchedDecisionInstance.toUnrelatedInstance_release, posJobList_get_3]; simp

theorem posInst_release_jPart (pos : List ℕ) (q : Fin pos.length) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
      (posJPart pos q) = 3 * (pos.sum : ℝ) := by
  rw [SchedDecisionInstance.toUnrelatedInstance_release, posJobList_get_part]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

theorem posInst_proc_j0 (pos : List ℕ) (hM : 0 < pos.sum) (i : Fin 3) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc i
      (posJ0 pos) = ((6 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) := by
  have h6 : 6 * pos.sum ≠ 0 := by omega
  rw [SchedDecisionInstance.toUnrelatedInstance_proc, posJobList_get_0]
  fin_cases i <;>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, h6, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]

theorem posInst_proc_j1 (pos : List ℕ) (hM : 0 < pos.sum) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 0
      (posJ1 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 1
      (posJ1 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 2
      (posJ1 pos) = ((5 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) := by
  have h7 : 7 * pos.sum ≠ 0 := by omega
  have h5 : 5 * pos.sum ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [SchedDecisionInstance.toUnrelatedInstance_proc, posJobList_get_1]
     simp only [List.getD_eq_getElem?_getD, Fin.val_zero, Fin.val_one, Fin.val_two,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h7, h5, ↓reduceIte,
       Nat.cast_mul, Nat.cast_ofNat])

theorem posInst_proc_j2 (pos : List ℕ) (hM : 0 < pos.sum) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 0
      (posJ2 pos) = ((2 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 1
      (posJ2 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 2
      (posJ2 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) := by
  have h7 : 7 * pos.sum ≠ 0 := by omega
  have h2 : 2 * pos.sum ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [SchedDecisionInstance.toUnrelatedInstance_proc, posJobList_get_2]
     simp only [List.getD_eq_getElem?_getD, Fin.val_zero, Fin.val_one, Fin.val_two,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h7, h2, ↓reduceIte,
       Nat.cast_mul, Nat.cast_ofNat])

theorem posInst_proc_j3 (pos : List ℕ) (hM : 0 < pos.sum) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 0
      (posJ3 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 1
      (posJ3 pos) = ((3 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 2
      (posJ3 pos) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) := by
  have h7 : 7 * pos.sum ≠ 0 := by omega
  have h3 : 3 * pos.sum ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [SchedDecisionInstance.toUnrelatedInstance_proc, posJobList_get_3]
     simp only [List.getD_eq_getElem?_getD, Fin.val_zero, Fin.val_one, Fin.val_two,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h7, h3, ↓reduceIte,
       Nat.cast_mul, Nat.cast_ofNat])

theorem posInst_proc_jPart (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) (q : Fin pos.length) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 0
      (posJPart pos q) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 1
      (posJPart pos q) = ((2 * (pos[q] : ℝ) : ℝ) : WithTop ℝ) ∧
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc 2
      (posJPart pos q) = ((7 * (pos.sum : ℝ) : ℝ) : WithTop ℝ) := by
  have hzq : 0 < pos[q] := hpos pos[q] (List.getElem_mem q.isLt)
  have h7 : 7 * pos.sum ≠ 0 := by omega
  have h2z : 2 * pos[q] ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [SchedDecisionInstance.toUnrelatedInstance_proc, posJobList_get_part]
     simp only [List.getD_eq_getElem?_getD, Fin.val_zero, Fin.val_one, Fin.val_two,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h7, h2z, ↓reduceIte,
       Nat.cast_mul, Nat.cast_ofNat])

theorem posInst_proc_ne_top (pos : List ℕ) (hM : 0 < pos.sum) (hpos : ∀ a ∈ pos, 0 < a)
    (i : Fin 3) (j : Fin (posJobList pos).length) :
    (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.proc i j ≠
      ⊤ := by
  rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
  · rw [posInst_proc_j0 pos hM i]; exact WithTop.coe_ne_top
  · obtain ⟨p0, p1, p2⟩ := posInst_proc_j1 pos hM
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      simp only [p0, p1, p2, ne_eq, WithTop.coe_ne_top, not_false_eq_true]
  · obtain ⟨p0, p1, p2⟩ := posInst_proc_j2 pos hM
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      simp only [p0, p1, p2, ne_eq, WithTop.coe_ne_top, not_false_eq_true]
  · obtain ⟨p0, p1, p2⟩ := posInst_proc_j3 pos hM
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      simp only [p0, p1, p2, ne_eq, WithTop.coe_ne_top, not_false_eq_true]
  · obtain ⟨p0, p1, p2⟩ := posInst_proc_jPart pos hM hpos q
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      simp only [p0, p1, p2, ne_eq, WithTop.coe_ne_top, not_false_eq_true]

theorem posTimeMatrix_get_part (pos : List ℕ) (q : Fin pos.length) :
    (posTimeMatrix pos).getD (4 + q.1) [] = [0, 2 * pos[q], 0] := by
  rw [posTimeMatrix_eq, List.getD_eq_getElem?_getD]
  have hstep : ∀ (a b c d : List ℕ) (L : List (List ℕ)) (k : ℕ),
      (a :: b :: c :: d :: L)[4 + k]? = L[k]? := by
    intro a b c d L k
    have h4 : 4 + k = k + 4 := Nat.add_comm 4 k
    simp only [h4, List.getElem?_cons_succ]
  simp only [List.cons_append, List.nil_append]
  rw [hstep, List.getElem?_map, List.getElem?_eq_getElem q.isLt]
  rfl

/-! ### Fact A: Lower bound `6 M` and uniquely forced time matrix -/

theorem posInst_makespan_ge (pos : List ℕ) (hM : 0 < pos.sum)
    {S : Schedule (Fin 3) (Fin (posJobList pos).length)}
    (hS : S.IsFeasible
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance) :
    6 * (pos.sum : ℝ) ≤ S.makespan := by
  have hcomp := hS.complete (posJ0 pos)
  have hproc := posInst_proc_j0 pos hM
  have hrate : ∀ i : Fin 3,
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.rate i
        (posJ0 pos) = (6 * (pos.sum : ℝ))⁻¹ :=
    fun i => UnrelatedInstance.rate_coe _ (hproc i)
  simp_rw [hrate, ← Finset.sum_mul] at hcomp
  have hMpos : (0 : ℝ) < 6 * (pos.sum : ℝ) := by positivity
  have hsum : ∑ i : Fin 3, S.timeSpent i (posJ0 pos) = 6 * (pos.sum : ℝ) := by
    have hmul := congrArg (· * (6 * (pos.sum : ℝ))) hcomp
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), mul_one, one_mul] at hmul
    exact hmul
  have hbound := hS.toIsValid.release_add_sum_timeSpent_job_le (posJ0 pos)
    (by rw [posInst_release_j0]; exact S.makespan_nonneg)
  rw [posInst_release_j0, zero_add, hsum] at hbound
  exact hbound

theorem posInst_forced_timeSpent (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a)
    {S : Schedule (Fin 3) (Fin (posJobList pos).length)}
    (hS : S.IsFeasible
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance)
    (hm : S.makespan ≤ 6 * (pos.sum : ℝ)) :
    S.timeSpent 0 (posJ0 pos) = 4 * (pos.sum : ℝ) ∧
    S.timeSpent 1 (posJ0 pos) = (pos.sum : ℝ) ∧
    S.timeSpent 2 (posJ0 pos) = (pos.sum : ℝ) ∧
    S.timeSpent 0 (posJ1 pos) = 0 ∧ S.timeSpent 1 (posJ1 pos) = 0 ∧
      S.timeSpent 2 (posJ1 pos) = 5 * (pos.sum : ℝ) ∧
    S.timeSpent 0 (posJ2 pos) = 2 * (pos.sum : ℝ) ∧ S.timeSpent 1 (posJ2 pos) = 0 ∧
      S.timeSpent 2 (posJ2 pos) = 0 ∧
    S.timeSpent 0 (posJ3 pos) = 0 ∧ S.timeSpent 1 (posJ3 pos) = 3 * (pos.sum : ℝ) ∧
      S.timeSpent 2 (posJ3 pos) = 0 ∧
    ∀ q : Fin pos.length,
      S.timeSpent 0 (posJPart pos q) = 0 ∧
      S.timeSpent 1 (posJPart pos q) = 2 * (pos[q] : ℝ) ∧
      S.timeSpent 2 (posJPart pos q) = 0 := by
  have hMpos : (0 : ℝ) < (pos.sum : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (pos.sum : ℝ) ≠ 0 := ne_of_gt hMpos
  have hnn : ∀ i j, 0 ≤ S.timeSpent i j := S.timeSpent_nonneg
  have hc0 : S.timeSpent 0 (posJ0 pos) + S.timeSpent 1 (posJ0 pos) +
      S.timeSpent 2 (posJ0 pos) = 6 * (pos.sum : ℝ) := by
    have h := hS.complete (posJ0 pos)
    rw [Fin.sum_univ_three] at h
    have hp := posInst_proc_j0 pos hM
    simp only [UnrelatedInstance.rate_coe _ (hp 0), UnrelatedInstance.rate_coe _ (hp 1),
      UnrelatedInstance.rate_coe _ (hp 2)] at h
    field_simp at h; linarith
  have hc1 : 5 * S.timeSpent 0 (posJ1 pos) + 5 * S.timeSpent 1 (posJ1 pos) +
      7 * S.timeSpent 2 (posJ1 pos) = 35 * (pos.sum : ℝ) := by
    have h := hS.complete (posJ1 pos)
    rw [Fin.sum_univ_three] at h
    obtain ⟨hp0, hp1, hp2⟩ := posInst_proc_j1 pos hM
    simp only [UnrelatedInstance.rate_coe _ hp0, UnrelatedInstance.rate_coe _ hp1,
      UnrelatedInstance.rate_coe _ hp2] at h
    field_simp at h; linarith
  have hc2 : 7 * S.timeSpent 0 (posJ2 pos) + 2 * S.timeSpent 1 (posJ2 pos) +
      2 * S.timeSpent 2 (posJ2 pos) = 14 * (pos.sum : ℝ) := by
    have h := hS.complete (posJ2 pos)
    rw [Fin.sum_univ_three] at h
    obtain ⟨hp0, hp1, hp2⟩ := posInst_proc_j2 pos hM
    simp only [UnrelatedInstance.rate_coe _ hp0, UnrelatedInstance.rate_coe _ hp1,
      UnrelatedInstance.rate_coe _ hp2] at h
    field_simp at h; linarith
  have hc3 : 3 * S.timeSpent 0 (posJ3 pos) + 7 * S.timeSpent 1 (posJ3 pos) +
      3 * S.timeSpent 2 (posJ3 pos) = 21 * (pos.sum : ℝ) := by
    have h := hS.complete (posJ3 pos)
    rw [Fin.sum_univ_three] at h
    obtain ⟨hp0, hp1, hp2⟩ := posInst_proc_j3 pos hM
    simp only [UnrelatedInstance.rate_coe _ hp0, UnrelatedInstance.rate_coe _ hp1,
      UnrelatedInstance.rate_coe _ hp2] at h
    field_simp at h; linarith
  have hcp : ∀ q : Fin pos.length,
      2 * (pos[q] : ℝ) + (5 / 7 : ℝ) *
        (S.timeSpent 0 (posJPart pos q) + S.timeSpent 2 (posJPart pos q)) ≤
      S.timeSpent 0 (posJPart pos q) + S.timeSpent 1 (posJPart pos q) +
        S.timeSpent 2 (posJPart pos q) := by
    intro q
    have h := hS.complete (posJPart pos q)
    rw [Fin.sum_univ_three] at h
    obtain ⟨hp0, hp1, hp2⟩ := posInst_proc_jPart pos hM hpos q
    simp only [UnrelatedInstance.rate_coe _ hp0, UnrelatedInstance.rate_coe _ hp1,
      UnrelatedInstance.rate_coe _ hp2] at h
    have hzq : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    have hzq_le : (pos[q] : ℝ) ≤ (pos.sum : ℝ) := Nat.cast_le.mpr (elem_le_sum pos q)
    have hmul : (2 * (pos[q] : ℝ)) * (S.timeSpent 0 (posJPart pos q) * (7 * (pos.sum : ℝ))⁻¹ +
        S.timeSpent 1 (posJPart pos q) * (2 * (pos[q] : ℝ))⁻¹ +
        S.timeSpent 2 (posJPart pos q) * (7 * (pos.sum : ℝ))⁻¹) = 2 * (pos[q] : ℝ) := by
      rw [h, mul_one]
    have h1 : S.timeSpent 1 (posJPart pos q) +
        (2 * (pos[q] : ℝ) / (7 * (pos.sum : ℝ))) *
          (S.timeSpent 0 (posJPart pos q) + S.timeSpent 2 (posJPart pos q)) =
        2 * (pos[q] : ℝ) := by
      have hzqne : (pos[q] : ℝ) ≠ 0 := ne_of_gt hzq
      field_simp at hmul ⊢; linarith
    have hfrac : 2 * (pos[q] : ℝ) / (7 * (pos.sum : ℝ)) ≤ 2 / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmul_le := mul_le_mul_of_nonneg_right hfrac
      (add_nonneg (hnn 0 (posJPart pos q)) (hnn 2 (posJPart pos q)))
    linarith
  have hm0 : ∑ j, S.timeSpent 0 j ≤ 6 * (pos.sum : ℝ) :=
    (hS.toIsValid.sum_timeSpent_machine_le 0).trans hm
  have hm1 : ∑ j, S.timeSpent 1 j ≤ 6 * (pos.sum : ℝ) :=
    (hS.toIsValid.sum_timeSpent_machine_le 1).trans hm
  have hm2 : ∑ j, S.timeSpent 2 j ≤ 6 * (pos.sum : ℝ) :=
    (hS.toIsValid.sum_timeSpent_machine_le 2).trans hm
  rw [sum_over_posJobs] at hm0 hm1 hm2
  have hsum_part : 2 * (pos.sum : ℝ) + (5 / 7 : ℝ) *
      ((∑ q : Fin pos.length, S.timeSpent 0 (posJPart pos q)) +
        ∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q)) ≤
      (∑ q : Fin pos.length, S.timeSpent 0 (posJPart pos q)) +
      (∑ q : Fin pos.length, S.timeSpent 1 (posJPart pos q)) +
      (∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q)) := by
    have hle := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hcp q
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_list] at hle
    exact hle
  have hsum_part_nn :
      0 ≤ (∑ q : Fin pos.length, S.timeSpent 0 (posJPart pos q)) +
        ∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q) :=
    add_nonneg (Finset.sum_nonneg fun q _ => hnn 0 (posJPart pos q))
      (Finset.sum_nonneg fun q _ => hnn 2 (posJPart pos q))
  have h01 : S.timeSpent 0 (posJ1 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have h11 : S.timeSpent 1 (posJ1 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have h12 : S.timeSpent 1 (posJ2 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have h22 : S.timeSpent 2 (posJ2 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have h03 : S.timeSpent 0 (posJ3 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have h23 : S.timeSpent 2 (posJ3 pos) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have hpart_zero_sum :
      (∑ q : Fin pos.length, S.timeSpent 0 (posJPart pos q)) +
        ∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q) = 0 := by
    linarith [hnn 0 (posJ1 pos), hnn 1 (posJ1 pos), hnn 1 (posJ2 pos), hnn 2 (posJ2 pos),
      hnn 0 (posJ3 pos), hnn 2 (posJ3 pos)]
  have hpart_zero : ∀ q : Fin pos.length,
      S.timeSpent 0 (posJPart pos q) = 0 ∧ S.timeSpent 2 (posJPart pos q) = 0 := by
    intro q
    rw [← Finset.sum_add_distrib] at hpart_zero_sum
    have hq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => add_nonneg (hnn 0 (posJPart pos r)) (hnn 2 (posJPart pos r)))).mp
      hpart_zero_sum q (Finset.mem_univ q)
    exact ⟨by linarith [hnn 0 (posJPart pos q), hnn 2 (posJPart pos q)],
      by linarith [hnn 0 (posJPart pos q), hnn 2 (posJPart pos q)]⟩
  have hpart_mid : ∀ q : Fin pos.length, S.timeSpent 1 (posJPart pos q) = 2 * (pos[q] : ℝ) := by
    intro q
    have h := hS.complete (posJPart pos q)
    rw [Fin.sum_univ_three] at h
    obtain ⟨_, hp1, _⟩ := posInst_proc_jPart pos hM hpos q
    rw [(hpart_zero q).1, (hpart_zero q).2] at h
    simp only [zero_mul, zero_add, add_zero, UnrelatedInstance.rate_coe _ hp1] at h
    have hzq : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    have hmul := congrArg (· * (2 * (pos[q] : ℝ))) h
    rw [mul_assoc, inv_mul_cancel₀ (by positivity : (2 * (pos[q] : ℝ)) ≠ 0), mul_one, one_mul]
      at hmul
    exact hmul
  have hs0 : ∑ q : Fin pos.length, S.timeSpent 0 (posJPart pos q) = 0 :=
    Finset.sum_eq_zero fun q _ => (hpart_zero q).1
  have hs2 : ∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q) = 0 :=
    Finset.sum_eq_zero fun q _ => (hpart_zero q).2
  have hs1 : ∑ q : Fin pos.length, S.timeSpent 1 (posJPart pos q) = 2 * (pos.sum : ℝ) := by
    simp_rw [hpart_mid, ← Finset.mul_sum, sum_fin_list]
  have ht21 : S.timeSpent 2 (posJ1 pos) = 5 * (pos.sum : ℝ) := by linarith
  have ht02 : S.timeSpent 0 (posJ2 pos) = 2 * (pos.sum : ℝ) := by linarith
  have ht13 : S.timeSpent 1 (posJ3 pos) = 3 * (pos.sum : ℝ) := by linarith
  refine ⟨by linarith, by linarith, by linarith,
    h01, h11, ht21, ht02, h12, h22, h03, ht13, h23,
    fun q => ⟨(hpart_zero q).1, hpart_mid q, (hpart_zero q).2⟩⟩

/-! ### Optimal distribution for the positive-sum instance -/

/-- The canonical LP2-, LP3-, and MILP-optimal distribution of objective value `6 M` for the
positive-sum Section 3 reduction instance. -/
noncomputable def posOptDist (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) :
    Distribution
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance where
  x i j :=
    if j = posJ0 pos then
      if i = 0 then (2 / 3 : ℝ) else (1 / 6 : ℝ)
    else if j = posJ1 pos then
      if i = 2 then 1 else 0
    else if j = posJ2 pos then
      if i = 0 then 1 else 0
    else if j = posJ3 pos then
      if i = 1 then 1 else 0
    else
      if i = 1 then 1 else 0
  nonneg i j := by split_ifs <;> norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    by_cases h0 : j = posJ0 pos
    · simp only [h0, ↓reduceIte, h10, h20]; norm_num
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j = posJ1 pos
      · simp only [h1, ↓reduceIte, h02, h12]; norm_num
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j = posJ2 pos
        · simp only [h2, ↓reduceIte, h10, h20]; norm_num
        · simp only [h2, ↓reduceIte]
          by_cases h3 : j = posJ3 pos
          · simp only [h3, ↓reduceIte, h01, h21]; norm_num
          · simp only [h3, ↓reduceIte, h01, h21]; norm_num
  zero_of_top i j htop := absurd htop (posInst_proc_ne_top pos hM hpos i j)

theorem posOptDist_timeMatrix (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) (i : Fin 3) (j : Fin (posJobList pos).length) :
    (posOptDist pos hM hpos).timeMatrix i j =
      (((posTimeMatrix pos).getD j.1 []).getD i.1 0 : ℝ) := by
  rw [Distribution.timeMatrix_eq]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
  · have hp := posInst_proc_j0 pos hM i
    rw [UnrelatedInstance.procReal_coe _ hp]
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · simp only [posOptDist, posTimeMatrix_eq, posJ0_val, ↓reduceIte, Fin.val_zero,
        List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]; ring
    · simp only [posOptDist, posTimeMatrix_eq, posJ0_val, ↓reduceIte, h10,
        Fin.val_one, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; ring
    · simp only [posOptDist, posTimeMatrix_eq, posJ0_val, ↓reduceIte, h20,
        Fin.val_two, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; ring
  · obtain ⟨h0, h1, h2⟩ := posInst_proc_j1 pos hM
    have hne : posJ1 pos ≠ posJ0 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ0_val] at this; omega
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [UnrelatedInstance.procReal_coe _ h0]
      simp only [posOptDist, posTimeMatrix_eq, posJ1_val, hne, h02, ↓reduceIte, zero_mul,
        Fin.val_zero, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · rw [UnrelatedInstance.procReal_coe _ h1]
      simp only [posOptDist, posTimeMatrix_eq, posJ1_val, hne, h12, ↓reduceIte, zero_mul,
        Fin.val_one, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · rw [UnrelatedInstance.procReal_coe _ h2]
      simp only [posOptDist, posTimeMatrix_eq, posJ1_val, hne, ↓reduceIte, one_mul, Fin.val_two,
        List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
  · obtain ⟨h0, h1, h2⟩ := posInst_proc_j2 pos hM
    have hne0 : posJ2 pos ≠ posJ0 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ2_val, posJ0_val] at this; omega
    have hne1 : posJ2 pos ≠ posJ1 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ2_val, posJ1_val] at this; omega
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [UnrelatedInstance.procReal_coe _ h0]
      simp only [posOptDist, posTimeMatrix_eq, posJ2_val, hne0, hne1, ↓reduceIte, one_mul,
        Fin.val_zero, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Nat.cast_mul, Nat.cast_ofNat]
    · rw [UnrelatedInstance.procReal_coe _ h1]
      simp only [posOptDist, posTimeMatrix_eq, posJ2_val, hne0, hne1, h10, ↓reduceIte, zero_mul,
        Fin.val_one, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · rw [UnrelatedInstance.procReal_coe _ h2]
      simp only [posOptDist, posTimeMatrix_eq, posJ2_val, hne0, hne1, h20, ↓reduceIte, zero_mul,
        Fin.val_two, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
  · obtain ⟨h0, h1, h2⟩ := posInst_proc_j3 pos hM
    have hne0 : posJ3 pos ≠ posJ0 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ3_val, posJ0_val] at this; omega
    have hne1 : posJ3 pos ≠ posJ1 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ3_val, posJ1_val] at this; omega
    have hne2 : posJ3 pos ≠ posJ2 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ3_val, posJ2_val] at this; omega
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [UnrelatedInstance.procReal_coe _ h0]
      simp only [posOptDist, posTimeMatrix_eq, posJ3_val, hne0, hne1, hne2, h01, ↓reduceIte,
        zero_mul, Fin.val_zero, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · rw [UnrelatedInstance.procReal_coe _ h1]
      simp only [posOptDist, posTimeMatrix_eq, posJ3_val, hne0, hne1, hne2, ↓reduceIte, one_mul,
        Fin.val_one, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Nat.cast_mul, Nat.cast_ofNat]
    · rw [UnrelatedInstance.procReal_coe _ h2]
      simp only [posOptDist, posTimeMatrix_eq, posJ3_val, hne0, hne1, hne2, h21, ↓reduceIte,
        zero_mul, Fin.val_two, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
  · obtain ⟨h0, h1, h2⟩ := posInst_proc_jPart pos hM hpos q
    have hne0 : posJPart pos q ≠ posJ0 pos := by
      intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ0_val] at this; omega
    have hne1 : posJPart pos q ≠ posJ1 pos := by
      intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ1_val] at this; omega
    have hne2 : posJPart pos q ≠ posJ2 pos := by
      intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ2_val] at this; omega
    have hne3 : posJPart pos q ≠ posJ3 pos := by
      intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ3_val] at this; omega
    have hget := posTimeMatrix_get_part pos q
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [UnrelatedInstance.procReal_coe _ h0]
      simp only [posOptDist, hne0, hne1, hne2, hne3, ↓reduceIte, h01,
        zero_mul, posJPart_val, hget, Fin.val_zero,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · rw [UnrelatedInstance.procReal_coe _ h1]
      simp only [posOptDist, hne0, hne1, hne2, hne3, ↓reduceIte, one_mul, posJPart_val,
        hget, List.getD_eq_getElem?_getD, Fin.val_one, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
    · rw [UnrelatedInstance.procReal_coe _ h2]
      simp only [posOptDist, hne0, hne1, hne2, hne3, ↓reduceIte, h21,
        zero_mul, posJPart_val, hget, Fin.val_two,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Nat.cast_zero]

theorem posOptDist_optimal (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) :
    (posOptDist pos hM hpos).LP2Optimal (6 * (pos.sum : ℝ)) ∧
    (posOptDist pos hM hpos).LP3Optimal (6 * (pos.sum : ℝ)) ∧
    (posOptDist pos hM hpos).MILPOptimal (6 * (pos.sum : ℝ)) := by
  have hMpos : (0 : ℝ) < (pos.sum : ℝ) := Nat.cast_pos.mpr hM
  have hlb : ∀ (d' : Distribution
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance) (C' : ℝ),
      d'.LP2Feasible C' → 6 * (pos.sum : ℝ) ≤ C' := by
    intro d' C' hfeas
    have hjl := ((Distribution.lp2Feasible_iff d' C').mp hfeas).2.2 (posJ0 pos)
    have hproc := posInst_proc_j0 pos hM
    have hjob : d'.jobLoad (posJ0 pos) = 6 * (pos.sum : ℝ) := by
      rw [Distribution.jobLoad_eq_sum]
      have hpr : ∀ i : Fin 3, d'.timeMatrix i (posJ0 pos) =
          d'.x i (posJ0 pos) * (6 * (pos.sum : ℝ)) := fun i => by
        rw [Distribution.timeMatrix_eq, UnrelatedInstance.procReal_coe _ (hproc i)]
      simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
    linarith
  have htm := posOptDist_timeMatrix pos hM hpos
  have htm_j0 : (posOptDist pos hM hpos).timeMatrix 0 (posJ0 pos) = 4 * (pos.sum : ℝ) ∧
      (posOptDist pos hM hpos).timeMatrix 1 (posJ0 pos) = (pos.sum : ℝ) ∧
      (posOptDist pos hM hpos).timeMatrix 2 (posJ0 pos) = (pos.sum : ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [htm, posTimeMatrix_eq, posJ0, Fin.val_zero, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        Nat.cast_mul, Nat.cast_ofNat]
    · simp only [htm, posTimeMatrix_eq, posJ0, Fin.val_one, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
    · simp only [htm, posTimeMatrix_eq, posJ0, Fin.val_two, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
  have htm_j1 : (posOptDist pos hM hpos).timeMatrix 0 (posJ1 pos) = 0 ∧
      (posOptDist pos hM hpos).timeMatrix 1 (posJ1 pos) = 0 ∧
      (posOptDist pos hM hpos).timeMatrix 2 (posJ1 pos) = 5 * (pos.sum : ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [htm, posTimeMatrix_eq, posJ1, Fin.val_zero, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
    · simp only [htm, posTimeMatrix_eq, posJ1, Fin.val_one, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
    · simp only [htm, posTimeMatrix_eq, posJ1, Fin.val_two, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
  have htm_j2 : (posOptDist pos hM hpos).timeMatrix 0 (posJ2 pos) = 2 * (pos.sum : ℝ) ∧
      (posOptDist pos hM hpos).timeMatrix 1 (posJ2 pos) = 0 ∧
      (posOptDist pos hM hpos).timeMatrix 2 (posJ2 pos) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [htm, posTimeMatrix_eq, posJ2, Fin.val_zero, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
    · simp only [htm, posTimeMatrix_eq, posJ2, Fin.val_one, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
    · simp only [htm, posTimeMatrix_eq, posJ2, Fin.val_two, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
  have htm_j3 : (posOptDist pos hM hpos).timeMatrix 0 (posJ3 pos) = 0 ∧
      (posOptDist pos hM hpos).timeMatrix 1 (posJ3 pos) = 3 * (pos.sum : ℝ) ∧
      (posOptDist pos hM hpos).timeMatrix 2 (posJ3 pos) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [htm, posTimeMatrix_eq, posJ3, Fin.val_zero, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
    · simp only [htm, posTimeMatrix_eq, posJ3, Fin.val_one, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
    · simp only [htm, posTimeMatrix_eq, posJ3, Fin.val_two, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.cast_zero]
  have htm_jp : ∀ q : Fin pos.length,
      (posOptDist pos hM hpos).timeMatrix 0 (posJPart pos q) = 0 ∧
      (posOptDist pos hM hpos).timeMatrix 1 (posJPart pos q) = 2 * (pos[q] : ℝ) ∧
      (posOptDist pos hM hpos).timeMatrix 2 (posJPart pos q) = 0 := by
    intro q
    have hget := posTimeMatrix_get_part pos q
    refine ⟨?_, ?_, ?_⟩
    · simp only [htm, posJPart, hget, Fin.val_zero, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
    · simp only [htm, posJPart, hget, Fin.val_one, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Nat.cast_mul, Nat.cast_ofNat]
    · simp only [htm, posJPart, hget, Fin.val_two, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero]
  have hml : ∀ i : Fin 3, (posOptDist pos hM hpos).machineLoad i = 6 * (pos.sum : ℝ) := by
    intro i
    rw [Distribution.machineLoad_eq_sum, sum_over_posJobs]
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · have hs : ∑ q : Fin pos.length, (posOptDist pos hM hpos).timeMatrix 0 (posJPart pos q) = 0 :=
        Finset.sum_eq_zero fun q _ => (htm_jp q).1
      linarith [htm_j0.1, htm_j1.1, htm_j2.1, htm_j3.1]
    · have hs : ∑ q : Fin pos.length, (posOptDist pos hM hpos).timeMatrix 1 (posJPart pos q) =
          2 * (pos.sum : ℝ) := by
        simp_rw [fun q => (htm_jp q).2.1, ← Finset.mul_sum, sum_fin_list]
      linarith [htm_j0.2.1, htm_j1.2.1, htm_j2.2.1, htm_j3.2.1]
    · have hs : ∑ q : Fin pos.length, (posOptDist pos hM hpos).timeMatrix 2 (posJPart pos q) = 0 :=
        Finset.sum_eq_zero fun q _ => (htm_jp q).2.2
      linarith [htm_j0.2.2, htm_j1.2.2, htm_j2.2.2, htm_j3.2.2]
  have hmilp : (posOptDist pos hM hpos).MILPFeasible (6 * (pos.sum : ℝ)) := by
    rw [Distribution.milpFeasible_iff]
    refine ⟨by linarith, fun i => (hml i).le, fun j => ?_, fun i j hx => ?_⟩
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_three]
      rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
      · rw [posInst_release_j0]; linarith [htm_j0.1, htm_j0.2.1, htm_j0.2.2]
      · rw [posInst_release_j1]; linarith [htm_j1.1, htm_j1.2.1, htm_j1.2.2]
      · rw [posInst_release_j2]; linarith [htm_j2.1, htm_j2.2.1, htm_j2.2.2]
      · rw [posInst_release_j3]; linarith [htm_j3.1, htm_j3.2.1, htm_j3.2.2]
      · rw [posInst_release_jPart]
        have hzq : (pos[q] : ℝ) ≤ (pos.sum : ℝ) := Nat.cast_le.mpr (elem_le_sum pos q)
        linarith [(htm_jp q).1, (htm_jp q).2.1, (htm_jp q).2.2]
    · rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
      · rw [posInst_release_j0, zero_add]
        exact (Finset.sum_le_univ_sum_of_nonneg fun l =>
          (posOptDist pos hM hpos).timeMatrix_nonneg i l).trans
          (by rw [← Distribution.machineLoad_eq_sum]; exact (hml i).le)
      · rw [posInst_release_j1, zero_add]
        exact (Finset.sum_le_univ_sum_of_nonneg fun l =>
          (posOptDist pos hM hpos).timeMatrix_nonneg i l).trans
          (by rw [← Distribution.machineLoad_eq_sum]; exact (hml i).le)
      · have hi0 : i = 0 := by
          have hne0 : posJ2 pos ≠ posJ0 pos := by simp [posJ0, posJ2, Fin.ext_iff]
          have hne1 : posJ2 pos ≠ posJ1 pos := by simp [posJ1, posJ2, Fin.ext_iff]
          dsimp [posOptDist] at hx
          simp only [hne0, hne1, ↓reduceIte] at hx
          by_contra h; simp [h] at hx
        subst hi0
        rw [posInst_release_j2, Finset.sum_filter, sum_over_posJobs]
        have hnot0 : ¬ (4 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ0 pos)) := by rw [posInst_release_j0]; linarith
        have hnot1 : ¬ (4 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ1 pos)) := by rw [posInst_release_j1]; linarith
        have hnot3 : ¬ (4 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ3 pos)) := by rw [posInst_release_j3]; linarith
        have hnotp : ∀ r : Fin pos.length, ¬ (4 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJPart pos r)) := fun r => by rw [posInst_release_jPart]; linarith
        simp only [hnot0, hnot1, hnot3, hnotp, ↓reduceIte, posInst_release_j2, le_rfl,
          Finset.sum_const_zero, zero_add, add_zero]
        linarith [htm_j2.1]
      · rw [posInst_release_j3, zero_add]
        exact (Finset.sum_le_univ_sum_of_nonneg fun l =>
          (posOptDist pos hM hpos).timeMatrix_nonneg i l).trans
          (by rw [← Distribution.machineLoad_eq_sum]; exact (hml i).le)
      · have hi1 : i = 1 := by
          have hne0 : posJPart pos q ≠ posJ0 pos := by
            intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ0_val] at this; omega
          have hne1 : posJPart pos q ≠ posJ1 pos := by
            intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ1_val] at this; omega
          have hne2 : posJPart pos q ≠ posJ2 pos := by
            intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ2_val] at this; omega
          have hne3 : posJPart pos q ≠ posJ3 pos := by
            intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ3_val] at this; omega
          dsimp [posOptDist] at hx
          simp only [hne0, hne1, hne2, hne3, ↓reduceIte] at hx
          by_contra h; simp [h] at hx
        subst hi1
        rw [posInst_release_jPart, Finset.sum_filter, sum_over_posJobs]
        have hnot0 : ¬ (3 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ0 pos)) := by rw [posInst_release_j0]; linarith
        have hnot1 : ¬ (3 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ1 pos)) := by rw [posInst_release_j1]; linarith
        have hnot3 : ¬ (3 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ3 pos)) := by rw [posInst_release_j3]; linarith
        have hyes2 : 3 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJ2 pos) := by rw [posInst_release_j2]; linarith
        have hyesp : ∀ r : Fin pos.length, 3 * (pos.sum : ℝ) ≤
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance.release
              (posJPart pos r) := fun r => by rw [posInst_release_jPart]
        simp only [hnot0, hnot1, hnot3, hyes2, hyesp, ↓reduceIte, zero_add, add_zero]
        have hs1 : ∑ r : Fin pos.length,
            (posOptDist pos hM hpos).timeMatrix 1 (posJPart pos r) = 2 * (pos.sum : ℝ) := by
          simp_rw [fun r => (htm_jp r).2.1, ← Finset.mul_sum, sum_fin_list]
        linarith [htm_j2.2.1]
  have hlp3 := Distribution.lp3Feasible_of_milpFeasible hmilp
  have hlp2 := Distribution.lp2Feasible_of_lp3Feasible hlp3
  refine ⟨(Distribution.lp2Optimal_iff _ _).mpr ⟨hlp2, hlb⟩,
    (Distribution.lp3Optimal_iff _ _).mpr
      ⟨hlp3, fun d' C' h => hlb d' C' (Distribution.lp2Feasible_of_lp3Feasible h)⟩,
    (Distribution.milpOptimal_iff _ _).mpr
      ⟨hmilp, fun d' C' h => hlb d' C'
        (Distribution.lp2Feasible_of_lp3Feasible (Distribution.lp3Feasible_of_milpFeasible h))⟩⟩

/-! ### Fact D: Unconditional optimal schedule of makespan `6 M` -/

theorem posInst_exists_unrestricted_opt (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) :
    ∃ S : Schedule (Fin 3) (Fin (posJobList pos).length),
      S.IsFeasible
        (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance ∧
      S.makespan ≤ 6 * (pos.sum : ℝ) := by
  set M : ℝ := (pos.sum : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  let L : List (Fin (posJobList pos).length × ℝ) :=
    (List.finRange pos.length).map fun q => (posJPart pos q, 2 * (pos[q] : ℝ))
  have hL_mem : ∀ q : Fin pos.length, (posJPart pos q, 2 * (pos[q] : ℝ)) ∈ L := fun q =>
    List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
  have hL_pos : ∀ p ∈ L, 0 < p.2 := by
    intro p hp
    simp only [L, List.mem_map] at hp
    obtain ⟨q, _, hpeq⟩ := hp
    rw [← hpeq]
    have hqpos : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    simp only [Fin.getElem_fin] at hqpos ⊢
    linarith
  have hL_sum : (L.map Prod.snd).sum = 2 * M := by
    have hmap : L.map Prod.snd =
        (List.finRange pos.length).map fun (q : Fin pos.length) => 2 * (pos[q] : ℝ) := by
      simp [L, List.map_map]
    rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange _)]
    have hfin : (List.finRange pos.length).toFinset = Finset.univ := by ext q; simp
    rw [hfin, ← Finset.mul_sum, sum_fin_list]
  have hL_nodup : (L.map Prod.fst).Nodup := by
    simp only [L, List.map_map]
    exact (List.nodup_finRange _).map fun q₁ q₂ h =>
      Fin.ext (by
        have := congrArg Fin.val h
        dsimp only [Function.comp_apply] at this
        rw [posJPart_val, posJPart_val] at this; omega)
  let b00 : Block (Fin 3) (Fin (posJobList pos).length) := ⟨0, posJ0 pos, 0, 4 * M, by linarith⟩
  let b02 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨0, posJ2 pos, 4 * M, 6 * M, by linarith⟩
  let b13 : Block (Fin 3) (Fin (posJobList pos).length) := ⟨1, posJ3 pos, 0, 3 * M, by linarith⟩
  let b10 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨1, posJ0 pos, 5 * M, 6 * M, by linarith⟩
  let b21a : Block (Fin 3) (Fin (posJobList pos).length) := ⟨2, posJ1 pos, 0, 4 * M, by linarith⟩
  let b20 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨2, posJ0 pos, 4 * M, 5 * M, by linarith⟩
  let b21b : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨2, posJ1 pos, 5 * M, 6 * M, by linarith⟩
  let F : List (Block (Fin 3) (Fin (posJobList pos).length)) :=
    [b00, b02, b13, b10, b21a, b20, b21b]
  let B := Schedule.packBlocks (1 : Fin 3) (3 * M) L
  let S : Schedule (Fin 3) (Fin (posJobList pos).length) := ⟨F ++ B⟩
  have hB_range : ∀ b ∈ B, b.machine = 1 ∧ 3 * M ≤ b.start ∧ b.stop ≤ 5 * M ∧
      ∃ q : Fin pos.length, b.job = posJPart pos q := by
    intro b hb
    obtain ⟨hm, hs, he, d, hd, _⟩ := Schedule.packBlocks_mem_props hL_pos b hb
    simp only [L, List.mem_map] at hd
    obtain ⟨q, _, hqeq⟩ := hd
    exact ⟨hm, hs, by linarith [hL_sum], q, (congrArg Prod.fst hqeq).symm⟩
  have hdisj_F : ∀ a b : Fin F.length, a ≠ b →
      (F[a]).machine = (F[b]).machine ∨ (F[a]).job = (F[b]).job →
      Disjoint (F[a]).interval (F[b]).interval := by
    apply Schedule.pairwise_of_listPairwise
      (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
    simp only [F, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro hmj
       simp only [b00, b02, b13, b10, b21a, b20, b21b, Fin.ext_iff, Fin.val_zero, Fin.val_one,
         Fin.val_two, posJ0_val, posJ1_val, posJ2_val, posJ3_val] at hmj
       first
       | (rcases hmj with h | h <;> omega)
       | (rw [Block.interval_eq, Block.interval_eq,
            disjoint_Ico_iff (by dsimp [b00, b02, b13, b10, b21a, b20, b21b]; linarith)
              (by dsimp [b00, b02, b13, b10, b21a, b20, b21b]; linarith)]
          first
          | exact Or.inl (by dsimp [b00, b02, b13, b10, b21a, b20, b21b]; linarith)
          | exact Or.inr (by dsimp [b00, b02, b13, b10, b21a, b20, b21b]; linarith)))
  have hdisj_FB : ∀ f ∈ F, ∀ g ∈ B,
      (f.machine = g.machine ∨ f.job = g.job) → Disjoint f.interval g.interval := by
    intro f hf g hg hmj
    obtain ⟨hgm, hgs, hge, q, hgj⟩ := hB_range g hg
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [b00, b02, b13, b10, b21a, b20, b21b, hgm, hgj, posJ0_val, posJ1_val, posJ2_val,
        posJ3_val, posJPart_val, Fin.ext_iff] at hmj
       rcases hmj with hm' | hj'
       · rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff (by linarith) g.start_lt_stop]
         first | exact Or.inl (by linarith) | exact Or.inr (by linarith) | omega
       · omega)
  have hdisj_all := Schedule.pairwise_blocks_append (L₁ := F) (L₂ := B)
    (fun _ _ h => h.imp Eq.symm Eq.symm) hdisj_F
    (fun a b hab _ => Schedule.packBlocks_disjoint hL_pos a b hab) hdisj_FB
  have hvalid : S.IsValid
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance := by
    refine ⟨fun a b hab hm => hdisj_all a b hab (Or.inl hm),
      fun a b hab hj => hdisj_all a b hab (Or.inr hj), ?_,
      fun b _ => posInst_proc_ne_top pos hM hpos b.machine b.job⟩
    intro b hb
    simp only [S, F, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb1
    · rw [posInst_release_j0]
    · rw [posInst_release_j2]
    · rw [posInst_release_j3]
    · rw [posInst_release_j0]; linarith
    · rw [posInst_release_j1]
    · rw [posInst_release_j0]; linarith
    · rw [posInst_release_j1]; linarith
    · obtain ⟨_, hs, _, q, hbj⟩ := hB_range b hb1
      rw [hbj, posInst_release_jPart]; exact hs
  have htime : ∀ i j, S.timeSpent i j = (posOptDist pos hM hpos).timeMatrix i j := by
    intro i j
    have htm := posOptDist_timeMatrix pos hM hpos i j
    have hB_none : ∀ j', (∀ q, j' ≠ posJPart pos q) →
        B.filter (fun b => decide (b.machine = i ∧ b.job = j')) = [] := by
      intro j' hne
      rw [List.filter_eq_nil_iff]
      intro b hb hdec
      obtain ⟨_, _, _, q, hbj⟩ := hB_range b hb
      exact hne q ((of_decide_eq_true hdec).2.symm.trans hbj)
    have hfilt_cons : ∀ (p : Block (Fin 3) (Fin (posJobList pos).length) → Prop) [DecidablePred p]
        (a : Block (Fin 3) (Fin (posJobList pos).length))
        (tl : List (Block (Fin 3) (Fin (posJobList pos).length))),
        ((a :: tl).filter fun b => decide (p b)) =
          (if p a then [a] else []) ++ (tl.filter fun b => decide (p b)) := by
      intro p _ a tl
      by_cases h : p a <;> simp [h]
    have hfilter_F : ∀ (i' : Fin 3) (j' : Fin (posJobList pos).length),
        (F.filter fun b => decide (b.machine = i' ∧ b.job = j')) =
          (if (0 : Fin 3) = i' ∧ posJ0 pos = j' then [b00] else []) ++
          (if (0 : Fin 3) = i' ∧ posJ2 pos = j' then [b02] else []) ++
          (if (1 : Fin 3) = i' ∧ posJ3 pos = j' then [b13] else []) ++
          (if (1 : Fin 3) = i' ∧ posJ0 pos = j' then [b10] else []) ++
          (if (2 : Fin 3) = i' ∧ posJ1 pos = j' then [b21a] else []) ++
          (if (2 : Fin 3) = i' ∧ posJ0 pos = j' then [b20] else []) ++
          (if (2 : Fin 3) = i' ∧ posJ1 pos = j' then [b21b] else []) := by
      intro i' j'
      dsimp only [F]
      simp only [hfilt_cons, List.filter_nil, List.append_nil, List.append_assoc,
        b00, b02, b13, b10, b21a, b20, b21b]
    have hne01 : posJ0 pos ≠ posJ1 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ1_val] at this; omega
    have hne02 : posJ0 pos ≠ posJ2 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ2_val] at this; omega
    have hne03 : posJ0 pos ≠ posJ3 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ3_val] at this; omega
    have hne12 : posJ1 pos ≠ posJ2 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ2_val] at this; omega
    have hne13 : posJ1 pos ≠ posJ3 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ3_val] at this; omega
    have hne23 : posJ2 pos ≠ posJ3 pos := by
      intro h; have := congrArg Fin.val h; rw [posJ2_val, posJ3_val] at this; omega
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map, htm]
    rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
    · have hnp : ∀ q, posJ0 pos ≠ posJPart pos q := by
        intro q h; have := congrArg Fin.val h; rw [posJ0_val, posJPart_val] at this; omega
      simp only [S, List.filter_append, hB_none _ hnp, List.append_nil, hfilter_F,
        hne01.symm, hne02.symm, hne03.symm, and_false, and_true, ↓reduceIte]
      (rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte, List.append_nil, List.nil_append,
          List.map_cons, List.map_nil, intervalListDuration_cons, intervalListDuration_nil,
          b00, b10, b20, posJ0_val, Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
          List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat, M]) <;> ring
    · have hnp : ∀ q, posJ1 pos ≠ posJPart pos q := by
        intro q h; have := congrArg Fin.val h; rw [posJ1_val, posJPart_val] at this; omega
      simp only [S, List.filter_append, hB_none _ hnp, List.append_nil, hfilter_F,
        hne01, hne12.symm, hne13.symm, and_false, and_true, ↓reduceIte]
      (rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        simp only [h20, h21, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, intervalListDuration_cons, intervalListDuration_nil,
          b21a, b21b, posJ1_val, Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]); ring
    · have hnp : ∀ q, posJ2 pos ≠ posJPart pos q := by
        intro q h; have := congrArg Fin.val h; rw [posJ2_val, posJPart_val] at this; omega
      simp only [S, List.filter_append, hB_none _ hnp, List.append_nil, hfilter_F,
        hne02, hne12, hne23.symm, and_false, and_true, ↓reduceIte]
      (rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        simp only [h01, h02, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, intervalListDuration_cons, intervalListDuration_nil,
          b02, posJ2_val, Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]); ring
    · have hnp : ∀ q, posJ3 pos ≠ posJPart pos q := by
        intro q h; have := congrArg Fin.val h; rw [posJ3_val, posJPart_val] at this; omega
      simp only [S, List.filter_append, hB_none _ hnp, List.append_nil, hfilter_F,
        hne03, hne13, hne23, and_false, and_true, ↓reduceIte]
      (rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        simp only [h10, h12, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, intervalListDuration_cons, intervalListDuration_nil,
          b13, posJ3_val, Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]); ring
    · have hfix_nil : (F.filter fun b => decide (b.machine = i ∧ b.job = posJPart pos q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hdec
        have hbj := (of_decide_eq_true hdec).2
        simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have := congrArg Fin.val hbj
           simp only [b00, b02, b13, b10, b21a, b20, b21b, posJ0_val, posJ1_val, posJ2_val,
             posJ3_val, posJPart_val] at this; omega)
      have hget := posTimeMatrix_get_part pos q
      rw [posJPart_val, hget]
      simp only [S, List.filter_append, hfix_nil, List.nil_append]
      by_cases hi1 : i = 1
      · subst hi1
        have hBm : B.filter (fun b => decide (b.machine = 1 ∧ b.job = posJPart pos q)) =
            B.filter (fun b => decide (b.job = posJPart pos q)) :=
          List.filter_congr fun b hb => by simp [(hB_range b hb).1]
        rw [hBm]
        have hfb := Schedule.packBlocks_filter_job (m := (1 : Fin 3)) (t := 3 * M)
          hL_pos hL_nodup (posJPart pos q)
        obtain ⟨s, hs⟩ := hfb.1 _ (hL_mem q)
        rw [hs]
        simp only [List.map_singleton, intervalListDuration_cons, intervalListDuration_nil,
          add_zero, add_sub_cancel_left, Fin.val_one, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          Nat.cast_mul, Nat.cast_ofNat]
      · have hB0 : B.filter (fun b => decide (b.machine = i ∧ b.job = posJPart pos q)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hdec
          exact hi1 ((of_decide_eq_true hdec).1.symm.trans (hB_range b hb).1)
        rw [hB0]
        rcases fin3_eq_cases i with rfl | rfl | rfl
        · simp
        · exact absurd rfl hi1
        · simp
  refine ⟨S, ⟨hvalid, fun j => ?_⟩, ?_⟩
  · have hsum := (posOptDist pos hM hpos).sum_eq_one j
    convert hsum using 2 with i
    rw [htime i j, ← Distribution.x_eq_timeMatrix_mul_rate]
  · rw [Schedule.makespan_le_iff]
    refine ⟨by linarith, fun b hb => ?_⟩
    simp only [S, F, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb1
    · dsimp [b00]; linarith
    · dsimp [b02]; linarith
    · dsimp [b13]; linarith
    · dsimp [b10]; linarith
    · dsimp [b21a]; linarith
    · dsimp [b20]; linarith
    · dsimp [b21b]; linarith
    · linarith [(hB_range b hb1).2.2.1]

/-! ### Trivial zero-sum case (`M = 0`) -/

private lemma trivial_proc (i : Fin 3) :
    (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance.proc i 0 =
      ((6 : ℝ) : WithTop ℝ) := by
  rw [SchedDecisionInstance.toUnrelatedInstance_proc]
  fin_cases i <;> simp

theorem trivial_yes :
    (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance) ∈ NoSplitMakespan ∧
    (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance) ∈ BoundedPreemptionOpt ∧
    (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance) ∈ BoundedPreemptionMakespan ∧
    (⟨⟨3, [⟨0, [6, 6, 6]⟩], 6⟩, [[6, 0, 0]]⟩ : DistDecisionInstance) ∈
      NoSplitRespectingOptDist := by
  let S : Schedule (Fin 3) (Fin 1) := ⟨[⟨0, 0, 0, 6, by norm_num⟩]⟩
  have hvalid : S.IsValid
      (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance := by
    have huniq : ∀ a b : Fin S.blocks.length, a ≠ b → False := fun a b hab => by
      have ha := a.isLt; have hb := b.isLt; dsimp [S] at ha hb
      exact hab (Fin.ext (by omega))
    refine ⟨fun a b hab _ => (huniq a b hab).elim, fun a b hab _ => (huniq a b hab).elim, ?_, ?_⟩
    · intro b hb
      simp only [S, List.mem_singleton] at hb; subst hb
      rw [SchedDecisionInstance.toUnrelatedInstance_release]; simp
    · intro b hb
      simp only [S, List.mem_singleton] at hb; subst hb
      rw [trivial_proc]; exact WithTop.coe_ne_top
  have htime : ∀ i : Fin 3, S.timeSpent i 0 = if i = 0 then 6 else 0 := by
    intro i
    rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
    fin_cases i <;> simp [S]
  have hfeas : S.IsFeasible
      (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance := by
    refine ⟨hvalid, fun j => ?_⟩
    fin_cases j
    rw [Fin.sum_univ_three]
    simp [htime, UnrelatedInstance.rate_coe _ (trivial_proc _)]
  have hm : S.makespan ≤ 6 := by
    rw [Schedule.makespan_le_iff]
    refine ⟨by norm_num, fun b hb => by simp only [S, List.mem_singleton] at hb; subst hb; norm_num⟩
  have hlb : ∀ S' : Schedule (Fin 3) (Fin 1),
      S'.IsFeasible (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance →
      6 ≤ S'.makespan := by
    intro S' hS'
    have hcomp := hS'.complete 0
    simp_rw [UnrelatedInstance.rate_coe _ (trivial_proc _), ← Finset.sum_mul] at hcomp
    have hsum : ∑ i : Fin 3, S'.timeSpent i 0 = 6 := by
      have := congrArg (· * 6) hcomp; linarith
    have hb := hS'.toIsValid.release_add_sum_timeSpent_job_le 0
      (by rw [SchedDecisionInstance.toUnrelatedInstance_release]; simpa using S'.makespan_nonneg)
    rw [SchedDecisionInstance.toUnrelatedInstance_release] at hb
    rw [hsum] at hb
    have hrel0 :
        (([{ release := 0, procTimes := [6, 6, 6] }] : List JobInput)[(0 : Fin 1)].release : ℝ) =
          0 := by
      simp
    rw [hrel0, zero_add] at hb
    exact hb
  have hopt : S.IsOptimal
      (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance :=
    (Schedule.isOptimal_iff _ _).mpr ⟨hfeas, fun S' hS' => hm.trans (hlb S' hS')⟩
  have hns : S.IsNoSplit := by
    rw [hvalid.isNoSplit_iff_partsOn_le_one]
    intro i j
    fin_cases j
    refine (S.partsOn_le_length_intervalsOn i 0).trans ?_
    rw [Schedule.intervalsOn_eq_filter_map]
    fin_cases i <;> simp [S]
  have hpre : S.preemptions ≤ 2 := by
    rw [Schedule.preemptions_eq_sum, Fin.sum_univ_one, Schedule.jobParts_eq_sum, Fin.sum_univ_three]
    have hle := (hvalid.isNoSplit_iff_partsOn_le_one).mp hns
    have h1 := hle 0 0; have h2 := hle 1 0; have h3 := hle 2 0
    omega
  let d := Schedule.toDistribution hfeas
  have hdm : ∀ (i : Fin 3) (j : Fin 1),
      d.timeMatrix i j = (((([[6, 0, 0]] : List (List ℕ)).getD j.1 []).getD i.1 0 : ℕ) : ℝ) := by
    intro i j
    fin_cases j
    rw [Schedule.toDistribution_timeMatrix hfeas]
    rcases fin3_eq_cases i with rfl | rfl | rfl <;> simp [htime]
  have hdlb : ∀ (d' : Distribution
      (⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ : SchedDecisionInstance).toUnrelatedInstance) (C' : ℝ),
      d'.LP2Feasible C' → 6 ≤ C' := by
    intro d' C' h'
    have hjl := ((Distribution.lp2Feasible_iff d' C').mp h').2.2 0
    have hjob : d'.jobLoad 0 = 6 := by
      rw [Distribution.jobLoad_eq_sum]
      have hpr : ∀ i : Fin 3, d'.timeMatrix i 0 = d'.x i 0 * 6 := fun i => by
        rw [Distribution.timeMatrix_eq, UnrelatedInstance.procReal_coe _ (trivial_proc i)]
      simp_rw [hpr, ← Finset.sum_mul, d'.sum_eq_one, one_mul]
    linarith
  have hSm_eq : S.makespan = 6 := le_antisymm hm (hlb S hfeas)
  have hdmilp : d.MILPFeasible 6 := hSm_eq ▸ Schedule.milpFeasible_toDistribution hfeas
  have hdlp3 := Distribution.lp3Feasible_of_milpFeasible hdmilp
  have hdlp2 := Distribution.lp2Feasible_of_lp3Feasible hdlp3
  refine ⟨mem_noSplitMakespan_iff.mpr ⟨S, hfeas, hns, by simpa using hm⟩,
    mem_boundedPreemptionOpt_iff.mpr ⟨S, hopt, hpre⟩,
    mem_boundedPreemptionMakespan_iff.mpr ⟨S, hfeas, hpre, by simpa using hm⟩,
    mem_noSplitRespectingOptDist_iff.mpr
      ⟨d, fun i j => hdm i j, ⟨6, (Distribution.lp2Optimal_iff _ _).mpr ⟨hdlp2, hdlb⟩,
        (Distribution.lp3Optimal_iff _ _).mpr
          ⟨hdlp3, fun d' C' h => hdlb d' C' (Distribution.lp2Feasible_of_lp3Feasible h)⟩,
        (Distribution.milpOptimal_iff _ _).mpr
          ⟨hdmilp, fun d' C' h =>
            hdlb d' C'
              (Distribution.lp2Feasible_of_lp3Feasible
                (Distribution.lp3Feasible_of_milpFeasible h))⟩⟩,
       S, hfeas, Schedule.respects_toDistribution hfeas, hns, by simpa using hm⟩⟩

end Papers.arxiv_2205_02351
