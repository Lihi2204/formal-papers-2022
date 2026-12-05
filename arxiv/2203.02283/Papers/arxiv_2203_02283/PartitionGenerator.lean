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

public import Papers.arxiv_2203_02283.Bounds

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic

/-!
# Admissible Partition Generator (`arXiv:2203.02283`, Section 3.1)

This module formalizes Section 3.1 (Algorithm 1 and Theorem 3.1) of Jeremy Tan, *An attack on
Zarankiewicz's problem through SAT solving* (`arXiv:2203.02283`, `main.tex:179-214`), under
standard Lean axioms.

## Main Results

- `IsNonIncPartition`, `SatisfiesArgA`, `SatisfiesArgIPrefix`, `IsAdmPartition`: partition
  admissibility predicates for non-increasing column/row-sum partitions of weight `w` into `n`
  parts in `[0, m]`.
- `sum_subset_le_take_of_pairwise_ge` and `sum_choose_subset_le_take_of_pairwise_ge`: the
  pessimal-prefix inequalities showing that for a non-increasing partition, the prefix of length
  `k` maximizes both the sum and the `a`-choose sum over all `k`-subsets of parts.
- `sortedColSums_isAdmPartition` and `sortedRowSums_isAdmPartition`: the non-increasingly sorted
  column and row sums of any `(a, b)`-admissible matrix form admissible partitions.
- `algAdmPartLiteralAux`, `algAdmPartLiteral`, and `algAdmPartLiteral_counterexample`: the literal
  `d`-push formalization of Algorithm 1 (`alg:admpart`, `main.tex:179-203`) together with a
  verified counterexample (`[8, 3, 3, 3, 3]` for `(a, b, m, n, w) = (2, 2, 10, 5, 20)`) showing
  that skipping intermediate Argument I prefix checks during the `d`-push emits partitions
  violating `SatisfiesArgIPrefix` at intermediate lengths `k = 3, 4` (and
  `algAdmPartLiteral_filter_iff`).
- `algAdmPartAux` and `algAdmPart`: sharp repaired Algorithm 1 guarding all intermediate
  Argument I prefix inequalities during the `d`-push and remaining zero-padded lengths in the
  `w = 0` base case.
- `algorithm1_spec` (Theorem 3.1, `main.tex:204-206`), together with
  `mem_algAdmPart_isNonIncPartition`, `mem_algAdmPart_argA`, `mem_algAdmPart_argIPrefix`,
  `mem_algAdmPart_isAdmPartition`, `mem_algAdmPart_sum_le_zarankiewicz`, `algAdmPart_complete`,
  `mem_algAdmPart_iff`, `sortedColSums_mem_algAdmPart`, `sortedRowSums_mem_algAdmPart`,
  `algAdmPart_pairwise_lt`, `algAdmPart_pairwise_lt_list`, `algAdmPart_nodup`, and
  `algAdmPart_filter_iff`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Admissible Partition Predicates -/

/-- A list `p` is a non-increasing partition of `w` into `n` parts in `[0, m]` if it has length
`n`, sum `w`, non-increasing entries, and every entry is at most `m`. -/
def IsNonIncPartition (m n w : ℕ) (p : List ℕ) : Prop :=
  p.length = n ∧ p.sum = w ∧ p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, x ≤ m

lemma isNonIncPartition_def (m n w : ℕ) (p : List ℕ) :
    IsNonIncPartition m n w p =
      (p.length = n ∧ p.sum = w ∧ p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, x ≤ m) := by
  unfold IsNonIncPartition; rfl

@[simp]
lemma isNonIncPartition_iff (m n w : ℕ) (p : List ℕ) :
    IsNonIncPartition m n w p ↔
      p.length = n ∧ p.sum = w ∧ p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, x ≤ m := by
  rw [isNonIncPartition_def]

/-- A partition `p` satisfies Argument A for `(a, b, m)` if `∑ C(p_i, a) ≤ (b - 1) * C(m, a)`. -/
def SatisfiesArgA (a b m : ℕ) (p : List ℕ) : Prop :=
  (p.map (·.choose a)).sum ≤ (b - 1) * m.choose a

lemma satisfiesArgA_def (a b m : ℕ) (p : List ℕ) :
    SatisfiesArgA a b m p = ((p.map (·.choose a)).sum ≤ (b - 1) * m.choose a) := by
  unfold SatisfiesArgA; rfl

@[simp]
lemma satisfiesArgA_iff (a b m : ℕ) (p : List ℕ) :
    SatisfiesArgA a b m p ↔ (p.map (·.choose a)).sum ≤ (b - 1) * m.choose a := by
  rw [satisfiesArgA_def]

/-- A partition `p` satisfies the prefix Argument I inequalities if every `k`-prefix sums to at
most `z_{a,b}(m, k)`. -/
def SatisfiesArgIPrefix (a b m : ℕ) (p : List ℕ) : Prop :=
  ∀ k ≤ p.length, (p.take k).sum ≤ zarankiewiczMatrix a b m k

lemma satisfiesArgIPrefix_def (a b m : ℕ) (p : List ℕ) :
    SatisfiesArgIPrefix a b m p =
      (∀ k ≤ p.length, (p.take k).sum ≤ zarankiewiczMatrix a b m k) := by
  unfold SatisfiesArgIPrefix; rfl

@[simp]
lemma satisfiesArgIPrefix_iff (a b m : ℕ) (p : List ℕ) :
    SatisfiesArgIPrefix a b m p ↔
      ∀ k ≤ p.length, (p.take k).sum ≤ zarankiewiczMatrix a b m k := by
  rw [satisfiesArgIPrefix_def]

/-- A partition `p` is `(a, b, m, n, w)`-admissible if it is a non-increasing partition of `w` into
`n` parts in `[0, m]` satisfying Argument A and all prefix Argument I inequalities. -/
def IsAdmPartition (a b m n w : ℕ) (p : List ℕ) : Prop :=
  IsNonIncPartition m n w p ∧ SatisfiesArgA a b m p ∧ SatisfiesArgIPrefix a b m p

lemma isAdmPartition_def (a b m n w : ℕ) (p : List ℕ) :
    IsAdmPartition a b m n w p =
      (IsNonIncPartition m n w p ∧ SatisfiesArgA a b m p ∧ SatisfiesArgIPrefix a b m p) := by
  unfold IsAdmPartition; rfl

@[simp]
lemma isAdmPartition_iff (a b m n w : ℕ) (p : List ℕ) :
    IsAdmPartition a b m n w p ↔
      IsNonIncPartition m n w p ∧ SatisfiesArgA a b m p ∧ SatisfiesArgIPrefix a b m p := by
  rw [isAdmPartition_def]

/-! ### 2. Pessimal-Prefix Lemma and Matrix Column/Row-Sum Partitions -/

private lemma strictMono_val_ge {k n : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) (j : Fin k) :
    j.1 ≤ (f j).1 := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hlt : f ⟨j, Nat.lt_of_succ_lt hj⟩ < f ⟨j + 1, hj⟩ :=
      hf (show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin k) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hj)) hlt)

private lemma getElem_ge_of_pairwise_ge {p : List ℕ} (hp : p.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i ≤ j) :
    p[j] ≤ p[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

private lemma sum_map_take_eq {α : Type*} (p : List α) (f : α → ℕ) {k : ℕ} (hk : k ≤ p.length) :
    ((p.take k).map f).sum = ∑ j : Fin k, f p[j.1] := by
  have hof : (p.take k).map f = List.ofFn (fun j : Fin k ↦ f p[j.1]) := by
    apply List.ext_getElem
    · simp [hk]
    · intro i hi₁ hi₂
      simp [List.getElem_take]
  rw [hof, List.sum_ofFn]

private lemma sum_map_subset_le_take_of_pairwise_ge {p : List ℕ} (hp : p.Pairwise (· ≥ ·))
    {f : ℕ → ℕ} (hf : Monotone f) {S : Finset (Fin p.length)} {k : ℕ} (hS : S.card = k) :
    ∑ i ∈ S, f p[i.1] ≤ ((p.take k).map f).sum := by
  have hk : k ≤ p.length := by
    rw [← hS]
    exact (Finset.card_le_univ S).trans (by simp)
  let e : Fin k ≃o S := S.orderIsoOfFin hS
  have he_mono : StrictMono (fun j : Fin k ↦ (e j).1) := fun _ _ hij ↦ e.strictMono hij
  have hsum_eq : ∑ i ∈ S, f p[i.1] = ∑ j : Fin k, f p[(e j).1.1] := by
    rw [← Finset.sum_coe_sort S (fun i ↦ f p[i.1])]
    exact (Equiv.sum_comp e.toEquiv (fun i : S ↦ f p[i.1.1])).symm
  rw [hsum_eq, sum_map_take_eq p f hk]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hjle : j.1 ≤ (e j).1.1 := strictMono_val_ge (fun t ↦ (e t).1) he_mono j
  exact hf (getElem_ge_of_pairwise_ge hp (lt_of_lt_of_le j.2 hk) (e j).1.2 hjle)

/-- Pessimal-prefix lemma (sum form): for any non-increasing list `p` and any `k`-element subset
of indices `S`, the sum over `S` is at most the sum of the first `k` entries of `p`. -/
theorem sum_subset_le_take_of_pairwise_ge {p : List ℕ} (hp : p.Pairwise (· ≥ ·))
    {S : Finset (Fin p.length)} {k : ℕ} (hS : S.card = k) :
    ∑ i ∈ S, p[i.1] ≤ (p.take k).sum := by
  simpa only [List.map_id, id_eq] using
    sum_map_subset_le_take_of_pairwise_ge hp (f := id) monotone_id hS

/-- Pessimal-prefix lemma (Argument A form): for any non-increasing list `p` and any `k`-element
subset of indices `S`, the sum of `C(p_i, a)` over `S` is at most that over the `k`-prefix. -/
theorem sum_choose_subset_le_take_of_pairwise_ge (a : ℕ) {p : List ℕ} (hp : p.Pairwise (· ≥ ·))
    {S : Finset (Fin p.length)} {k : ℕ} (hS : S.card = k) :
    ∑ i ∈ S, (p[i.1]).choose a ≤ ((p.take k).map (·.choose a)).sum :=
  sum_map_subset_le_take_of_pairwise_ge hp (fun _ _ h ↦ Nat.choose_le_choose a h) hS

/-- The column sums of a binary matrix `A` sorted in non-increasing order. -/
def sortedColSums {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : List ℕ :=
  (List.ofFn (colSum A)).mergeSort (fun x y ↦ decide (x ≥ y))

lemma sortedColSums_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    sortedColSums A = (List.ofFn (colSum A)).mergeSort (fun x y ↦ decide (x ≥ y)) := by
  unfold sortedColSums
  rfl

lemma sortedColSums_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (sortedColSums A).Perm (List.ofFn (colSum A)) := by
  rw [sortedColSums_def]
  exact List.mergeSort_perm _ _

@[simp]
lemma sortedColSums_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (sortedColSums A).length = n := by
  rw [(sortedColSums_perm A).length_eq, List.length_ofFn]

@[simp]
lemma sortedColSums_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (sortedColSums A).sum = onesCount A := by
  rw [(sortedColSums_perm A).sum_eq, List.sum_ofFn, onesCount_eq_sum_colSum]

lemma sortedColSums_pairwise_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (sortedColSums A).Pairwise (· ≥ ·) := by
  rw [sortedColSums_def]
  have hpw := List.pairwise_mergeSort (l := List.ofFn (colSum A))
    (le := fun x y : ℕ ↦ decide (x ≥ y))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  exact hpw.imp fun h ↦ by simpa only [decide_eq_true_eq] using h

lemma sortedColSums_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    ∀ x ∈ sortedColSums A, x ≤ m := by
  intro x hx
  rw [(sortedColSums_perm A).mem_iff, List.mem_ofFn] at hx
  rcases hx with ⟨j, rfl⟩
  exact colSum_le A j

private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    let τ : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := fun i ↦
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else ⟨(σ ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by simp⟩
        invFun := fun i ↦
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else ⟨(σ.symm ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by simp⟩
        left_inv := fun i ↦ by
          rcases i with ⟨i, hi⟩
          cases i with
          | zero => rfl
          | succ k => simp
        right_inv := fun i ↦ by
          rcases i with ⟨i, hi⟩
          cases i with
          | zero => rfl
          | succ k => simp }
    refine ⟨τ, fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < l₁.length := by simp at hi; omega
      simpa [τ] using hσ ⟨k, hk⟩
  | @swap x y l =>
    let τ : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := fun i ↦
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by have := i.2; simp at this ⊢; omega⟩
        invFun := fun i ↦
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by have := i.2; simp at this ⊢; omega⟩
        left_inv := fun i ↦ by
          ext; dsimp
          split_ifs with h0 h1 <;> simp_all
        right_inv := fun i ↦ by
          ext; dsimp
          split_ifs with h0 h1 <;> simp_all }
    refine ⟨τ, fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [τ]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, h₁⟩
    rcases ih₂ with ⟨σ₂, h₂⟩
    exact ⟨σ₁.trans σ₂, fun i ↦ (h₁ i).trans (h₂ (σ₁ i))⟩

/-- The non-increasingly sorted column sums of any `(a, b)`-admissible `m × n` binary matrix form
an admissible partition of `onesCount A` into `n` parts in `[0, m]`. -/
theorem sortedColSums_isAdmPartition {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) :
    IsAdmPartition a b m n (onesCount A) (sortedColSums A) := by
  rw [isAdmPartition_iff]
  refine ⟨⟨sortedColSums_length A, sortedColSums_sum A,
    sortedColSums_pairwise_ge A, sortedColSums_le A⟩, ?_, ?_⟩
  · rw [satisfiesArgA_iff]
    have hperm : ((sortedColSums A).map (·.choose a)).Perm
        ((List.ofFn (colSum A)).map (·.choose a)) :=
      (sortedColSums_perm A).map _
    rw [hperm.sum_eq, List.map_ofFn, List.sum_ofFn]
    exact argumentA_col hA
  · rw [satisfiesArgIPrefix_iff]
    intro k hk
    rcases exists_equiv_of_perm (sortedColSums_perm A) with ⟨σ, hσ⟩
    have hlen2 : (List.ofFn (colSum A)).length = n := List.length_ofFn
    let g : Fin k ↪ Fin n :=
      ⟨fun j ↦ ⟨(σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1,
          lt_of_lt_of_eq (σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).2 hlen2⟩, by
        intro j₁ j₂ h
        have h' : σ ⟨j₁.1, lt_of_lt_of_le j₁.2 hk⟩ = σ ⟨j₂.1, lt_of_lt_of_le j₂.2 hk⟩ :=
          Fin.ext (by simpa using congrArg Fin.val h)
        have h'' := σ.injective h'
        exact Fin.ext (by simpa using congrArg Fin.val h'')⟩
    have htake : ((sortedColSums A).take k).sum = onesCount (A.submatrix id g) := by
      rw [← List.map_id ((sortedColSums A).take k), sum_map_take_eq _ id hk,
        onesCount_eq_sum_colSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget := hσ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have hcol : colSum (A.submatrix id g) j = colSum A (g j) := by
        simp only [colSum_def, Matrix.submatrix_apply, id_eq]; rfl
      rw [hcol]
      change (sortedColSums A)[j.1] = colSum A ⟨(σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1, _⟩
      simpa only [List.getElem_ofFn] using hget
    rw [htake]
    exact argumentI_minor (Function.Embedding.refl (Fin m)) g hA

/-- The row sums of a binary matrix `A` sorted in non-increasing order. -/
def sortedRowSums {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : List ℕ :=
  sortedColSums Aᵀ

lemma sortedRowSums_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    sortedRowSums A = sortedColSums Aᵀ := by
  unfold sortedRowSums; rfl

/-- The non-increasingly sorted row sums of any `(a, b)`-admissible `m × n` binary matrix form an
admissible `(b, a, n, m)`-partition of `onesCount A`. -/
theorem sortedRowSums_isAdmPartition {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) :
    IsAdmPartition b a n m (onesCount A) (sortedRowSums A) := by
  rw [sortedRowSums_def, ← onesCount_transpose A]
  exact sortedColSums_isAdmPartition ((isAdmissible_transpose_iff A a b).mpr hA)

/-! ### 3. Shared Generator Helpers -/

private lemma list_sum_le_length_mul {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) :
    l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx : x ≤ c := h x List.mem_cons_self
    have hxs : xs.sum ≤ xs.length * c := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

private lemma eq_replicate_zero_of_sum_eq_zero {r : List ℕ} (hsum : r.sum = 0) :
    r = List.replicate r.length 0 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum
    rw [hsum.1, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (ih hsum.2)

private lemma pigeonhole_step_bounds {cap n w : ℕ} (hgt : w > (cap - 1) * n)
    (hle : w ≤ cap * n) (hw0 : w ≠ 0) :
    0 < n ∧ 1 ≤ cap ∧ w - (cap - 1) * n ≤ n ∧ (w - (cap - 1) * n) * cap ≤ w := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
  have hcap : 1 ≤ cap := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
  have hcapn : cap * n = (cap - 1) * n + n := by
    calc cap * n = (cap - 1 + 1) * n := by rw [Nat.sub_add_cancel hcap]
      _ = (cap - 1) * n + n := by rw [Nat.add_mul, one_mul]
  set d := w - (cap - 1) * n
  have hdn : d ≤ n := by omega
  have hdcap : d * cap ≤ w := by
    have h1 : d * cap = d * (cap - 1) + d := by
      calc d * cap = d * (cap - 1 + 1) := by rw [Nat.sub_add_cancel hcap]
        _ = d * (cap - 1) + d := by rw [Nat.mul_add, mul_one]
    have h2 : d * (cap - 1) ≤ n * (cap - 1) := Nat.mul_le_mul_right (cap - 1) hdn
    rw [mul_comm n (cap - 1)] at h2
    omega
  exact ⟨hn, hcap, hdn, hdcap⟩

private lemma zero_pad_isNonIncPartition {m₀ n : ℕ} {p : List ℕ}
    (hp_pair : p.Pairwise (· ≥ ·)) (hp_le : ∀ x ∈ p, x ≤ m₀) :
    IsNonIncPartition m₀ (p.length + n) (p.sum + 0) (p ++ List.replicate n 0) := by
  rw [isNonIncPartition_iff]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp_pair, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x _ y hy ↦ ?_⟩
    rw [List.mem_replicate] at hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp_le x hx
    · rw [List.mem_replicate] at hx
      omega

private lemma append_replicate_invariants {m₀ cap d : ℕ} {p : List ℕ}
    (hp_pair : p.Pairwise (· ≥ ·)) (hp_le : ∀ x ∈ p, x ≤ m₀)
    (hp_cap : ∀ x ∈ p, cap ≤ x) (hcap_le : cap ≤ m₀) :
    (p ++ List.replicate d cap).Pairwise (· ≥ ·) ∧
    (∀ x ∈ p ++ List.replicate d cap, x ≤ m₀) ∧
    (∀ x ∈ p ++ List.replicate d cap, cap ≤ x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp_pair, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    rw [List.mem_replicate] at hy
    rw [hy.2]
    exact hp_cap x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp_le x hx
    · rw [List.mem_replicate] at hx
      rw [hx.2]
      exact hcap_le
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp_cap x hx
    · rw [List.mem_replicate] at hx
      rw [hx.2]

private lemma append_singleton_invariants {m₀ cap t : ℕ} {p : List ℕ}
    (hp_pair : p.Pairwise (· ≥ ·)) (hp_le : ∀ x ∈ p, x ≤ m₀)
    (hp_cap : ∀ x ∈ p, cap ≤ x) (htcap : t ≤ cap) (hcap_le : cap ≤ m₀) :
    (p ++ [t]).Pairwise (· ≥ ·) ∧
    (∀ x ∈ p ++ [t], x ≤ m₀) ∧
    (∀ x ∈ p ++ [t], t ≤ x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp_pair, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    rw [hy]
    exact htcap.trans (hp_cap x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp_le x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact htcap.trans hcap_le
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact htcap.trans (hp_cap x hx)
    · rw [List.mem_singleton] at hx
      rw [hx]

private lemma take_eq_replicate_of_pigeonhole {r : List ℕ} {cap n w : ℕ}
    (hlen : r.length = n) (hsum : r.sum = w) (hpair : r.Pairwise (· ≥ ·))
    (hle : ∀ x ∈ r, x ≤ cap) (hgt : w > (cap - 1) * n) (hw0 : w ≠ 0) :
    let d := w - (cap - 1) * n
    d ≤ n ∧ d * cap ≤ w ∧ r.take d = List.replicate d cap := by
  have hwn : w ≤ cap * n := by
    rw [← hsum, ← hlen, mul_comm]
    exact list_sum_le_length_mul hle
  rcases pigeonhole_step_bounds hgt hwn hw0 with ⟨_, hcap, hdn, hdcap⟩
  set d := w - (cap - 1) * n
  refine ⟨hdn, hdcap, ?_⟩
  apply List.ext_getElem
  · simp [hlen, hdn]
  · intro i hi₁ hi₂
    have hi_d : i < d := by simpa using hi₂
    have hi_len : i < r.length := by omega
    rw [List.getElem_take, List.getElem_replicate]
    have hri_le : r[i] ≤ cap := hle _ (List.getElem_mem hi_len)
    by_contra hne
    have hri_lt : r[i] ≤ cap - 1 := by omega
    have htake_sum : (r.take i).sum ≤ i * cap := by
      have h := list_sum_le_length_mul (l := r.take i) (c := cap) fun x hx ↦
        hle x (List.mem_of_mem_take hx)
      have htl : (r.take i).length = i := by simp [Nat.le_of_lt hi_len]
      simpa [htl] using h
    have hdrop_le : ∀ x ∈ r.drop i, x ≤ cap - 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      have hij : i ≤ i + j := Nat.le_add_right i j
      have hij_len : i + j < r.length := by simp at hj; omega
      exact (getElem_ge_of_pairwise_ge hpair hi_len hij_len hij).trans hri_lt
    have hdrop_sum : (r.drop i).sum ≤ (n - i) * (cap - 1) := by
      have h := list_sum_le_length_mul hdrop_le
      have hdl : (r.drop i).length = n - i := by simp [hlen]
      simpa [hdl] using h
    have hrsum : r.sum = (r.take i).sum + (r.drop i).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hicap : i * cap + (n - i) * (cap - 1) = (cap - 1) * n + i := by
      calc i * cap + (n - i) * (cap - 1)
          = i * (cap - 1 + 1) + (n - i) * (cap - 1) := by rw [Nat.sub_add_cancel hcap]
        _ = (i + (n - i)) * (cap - 1) + i := by
            rw [Nat.mul_add, mul_one, Nat.add_mul]; omega
        _ = n * (cap - 1) + i := by rw [Nat.add_sub_of_le (by omega)]
        _ = (cap - 1) * n + i := by rw [mul_comm]
    omega

private lemma mem_range'_iff_le {lo hi t : ℕ} :
    t ∈ List.range' lo (hi + 1 - lo) ↔ lo ≤ t ∧ t ≤ hi := by
  rw [List.mem_range']
  simp only [one_mul]
  exact ⟨fun ⟨i, hi', h⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨t - lo, by omega, by omega⟩⟩

private lemma div_ceil_le_of_le_mul {w n t : ℕ} (hn : 0 < n) (h : w ≤ n * t) :
    (w + n - 1) / n ≤ t := by
  have hlt : w + n - 1 < (t + 1) * n := by
    rw [Nat.add_mul, one_mul, mul_comm t n]
    omega
  have hdiv : (w + n - 1) / n < t + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hlt
  omega

private lemma lex_append_cons_of_lt {p s₁ s₂ : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    List.Lex (· < ·) (p ++ t₁ :: s₁) (p ++ t₂ :: s₂) := by
  induction p with
  | nil => exact List.Lex.rel ht
  | cons x xs ih => exact List.Lex.cons ih

private lemma lex_irrefl (l : List ℕ) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact Nat.lt_irrefl x hlt
    | cons htail => exact ih htail

/-! ### 4. Literal Algorithm 1 and Its Counterexample (Case 1) -/

/-- Literal formalization of Algorithm 1 (`alg:admpart`, `main.tex:179-203`), reading `k` as `w`,
padding `n` zeros when `w = 0` (with Argument A checked on the padded list for boundary `a = 0`),
and guarding `w ≤ cap * n` before the literal `d`-push without intermediate Argument I prefix
checks. -/
def algAdmPartLiteralAux (a b m₀ : ℕ) (p : List ℕ) (cap n w : ℕ) : List (List ℕ) :=
  if (p.map (·.choose a)).sum > (b - 1) * m₀.choose a ∨
     p.sum > zarankiewiczMatrix a b m₀ p.length then
    []
  else if w = 0 then
    if ((p ++ List.replicate n 0).map (fun x : ℕ ↦ x.choose a)).sum ≤ (b - 1) * m₀.choose a then
      [p ++ List.replicate n 0]
    else
      []
  else if w > (cap - 1) * n then
    if w ≤ cap * n then
      let d := w - (cap - 1) * n
      algAdmPartLiteralAux a b m₀ (p ++ List.replicate d cap) cap (n - d) (w - d * cap)
    else
      []
  else
    let lo := (w + n - 1) / n
    let hi := min w cap
    ((List.range' lo (hi + 1 - lo)).map fun t ↦
      algAdmPartLiteralAux a b m₀ (p ++ [t]) t (n - 1) (w - t)).flatten
termination_by n
decreasing_by
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_all
    · omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_all
    · omega

/-- Top-level entry point of the literal `d`-push Algorithm 1. -/
def algAdmPartLiteral (a b m n w : ℕ) : List (List ℕ) :=
  algAdmPartLiteralAux a b m [] m n w

lemma algAdmPartLiteral_def (a b m n w : ℕ) :
    algAdmPartLiteral a b m n w = algAdmPartLiteralAux a b m [] m n w := by
  unfold algAdmPartLiteral
  rfl

private lemma algAdmPartLiteralAux_sound (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ),
      p.Pairwise (· ≥ ·) →
      (∀ x ∈ p, x ≤ m₀) →
      (∀ x ∈ p, cap ≤ x) →
      cap ≤ m₀ →
      ∀ q ∈ algAdmPartLiteralAux a b m₀ p cap n w,
        IsNonIncPartition m₀ (p.length + n) (p.sum + w) q ∧
        SatisfiesArgA a b m₀ q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w hp_pair hp_le hp_cap hcap_le q hq
    unfold algAdmPartLiteralAux at hq
    split_ifs at hq with hprune hw0 hqA hgt hle
    · simp at hq
    · simp only [List.mem_singleton] at hq; subst hq; rw [hw0, add_zero]
      exact ⟨zero_pad_isNonIncPartition hp_pair hp_le, hqA⟩
    · simp at hq
    · set d := w - (cap - 1) * n
      rcases pigeonhole_step_bounds hgt hle hw0 with ⟨hn, hcap, hdn, hdcap⟩
      change d ≤ n at hdn
      change d * cap ≤ w at hdcap
      rcases append_replicate_invariants hp_pair hp_le hp_cap hcap_le (d := d) with
        ⟨hp'_pair, hp'_le, hp'_cap⟩
      have hrec := ih (n - d) (by omega) (p ++ List.replicate d cap) cap (w - d * cap)
        hp'_pair hp'_le hp'_cap hcap_le q hq
      have hlen_eq : (p ++ List.replicate d cap).length + (n - d) = p.length + n := by
        simp only [List.length_append, List.length_replicate]; omega
      have hsum_eq : (p ++ List.replicate d cap).sum + (w - d * cap) = p.sum + w := by
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; omega
      exact ⟨by simpa only [hlen_eq, hsum_eq] using hrec.1, hrec.2⟩
    · simp at hq
    · rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
      rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      rw [mem_range'_iff_le] at ht
      have htw : t ≤ w := ht.2.trans (min_le_left w cap)
      have htcap : t ≤ cap := ht.2.trans (min_le_right w cap)
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      rcases append_singleton_invariants hp_pair hp_le hp_cap htcap hcap_le with
        ⟨hp'_pair, hp'_le, hp'_cap⟩
      have hrec := ih (n - 1) (by omega) (p ++ [t]) t (w - t)
        hp'_pair hp'_le hp'_cap (htcap.trans hcap_le) q hql
      have hlen_eq : (p ++ [t]).length + (n - 1) = p.length + n := by
        simp only [List.length_append, List.length_singleton]; omega
      have hsum_eq : (p ++ [t]).sum + (w - t) = p.sum + w := by
        simp only [List.sum_append, List.sum_singleton]; omega
      exact ⟨by simpa only [hlen_eq, hsum_eq] using hrec.1, hrec.2⟩

private lemma algAdmPartLiteralAux_complete (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ) (r : List ℕ),
      r.length = n →
      r.sum = w →
      r.Pairwise (· ≥ ·) →
      (∀ x ∈ r, x ≤ cap) →
      SatisfiesArgA a b m₀ (p ++ r) →
      SatisfiesArgIPrefix a b m₀ (p ++ r) →
      p ++ r ∈ algAdmPartLiteralAux a b m₀ p cap n w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w r hr_len hr_sum hr_pair hr_le hargA hargI
    unfold algAdmPartLiteralAux
    split_ifs with hprune hw0 hqA hgt hle
    · exfalso
      rcases hprune with hA' | hI'
      · have hA : ((p ++ r).map (·.choose a)).sum ≤ (b - 1) * m₀.choose a :=
          (satisfiesArgA_iff _ _ _ _).mp hargA
        rw [List.map_append, List.sum_append] at hA; omega
      · have hI := (satisfiesArgIPrefix_iff _ _ _ _).mp hargI p.length (by simp)
        rw [List.take_left] at hI; omega
    · have hr0 : r = List.replicate n 0 := by
        rw [← hr_len]; exact eq_replicate_zero_of_sum_eq_zero (hr_sum.trans hw0)
      subst hr0; exact List.mem_singleton_self _
    · have hr0 : r = List.replicate n 0 := by
        rw [← hr_len]; exact eq_replicate_zero_of_sum_eq_zero (hr_sum.trans hw0)
      subst hr0; exact absurd ((satisfiesArgA_iff _ _ _ _).mp hargA) hqA
    · have hpig := take_eq_replicate_of_pigeonhole hr_len hr_sum hr_pair hr_le hgt hw0
      dsimp only at hpig
      rcases hpig with ⟨hdn, hdcap, htake⟩
      set d := w - (cap - 1) * n
      have hsplit : p ++ r = (p ++ List.replicate d cap) ++ r.drop d := by
        rw [List.append_assoc, ← htake, List.take_append_drop]
      rw [hsplit]
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      have hdrop_sum : (r.drop d).sum = w - d * cap := by
        have h1 : r.sum = (r.take d).sum + (r.drop d).sum := by
          rw [← List.sum_append, List.take_append_drop]
        rw [htake, List.sum_replicate, smul_eq_mul] at h1; omega
      rw [hsplit] at hargA hargI
      exact ih (n - d) (by omega) (p ++ List.replicate d cap) cap (w - d * cap) (r.drop d)
        (by simp [hr_len]) hdrop_sum hr_pair.drop
        (fun x hx ↦ hr_le x (List.mem_of_mem_drop hx)) hargA hargI
    · have hwn : w ≤ cap * n := by
        rw [← hr_sum, ← hr_len, mul_comm]; exact list_sum_le_length_mul hr_le
      exact absurd hwn hle
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      cases r with
      | nil => simp at hr_len; omega
      | cons t r' =>
        simp only [List.length_cons] at hr_len
        simp only [List.sum_cons] at hr_sum
        rw [List.pairwise_cons] at hr_pair
        have htcap : t ≤ cap := hr_le t List.mem_cons_self
        have htw : t ≤ w := by omega
        have hle_t : ∀ x ∈ t :: r', x ≤ t := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hr_pair.1 x hx
        have hw_le_nt : w ≤ n * t := by
          have h := list_sum_le_length_mul hle_t
          simp only [List.sum_cons, List.length_cons] at h
          rw [hr_sum, hr_len] at h; exact h
        have ht_mem : t ∈ List.range' ((w + n - 1) / n)
            (min w cap + 1 - (w + n - 1) / n) :=
          mem_range'_iff_le.mpr ⟨div_ceil_le_of_le_mul hn hw_le_nt, le_min htw htcap⟩
        have hsplit : p ++ (t :: r') = (p ++ [t]) ++ r' := by simp
        rw [List.mem_flatten]
        refine ⟨algAdmPartLiteralAux a b m₀ (p ++ [t]) t (n - 1) (w - t),
          List.mem_map.mpr ⟨t, ht_mem, rfl⟩, ?_⟩
        rw [hsplit] at hargA hargI ⊢
        exact ih (n - 1) (by omega) (p ++ [t]) t (w - t) r' (by omega) (by omega)
          hr_pair.2 (fun x hx ↦ hr_pair.1 x hx) hargA hargI

/-- Filtering the literal `d`-push generator by `SatisfiesArgIPrefix` recovers exact
admissibility. -/
theorem algAdmPartLiteral_filter_iff {a b m n w : ℕ} {q : List ℕ} :
    q ∈ algAdmPartLiteral a b m n w ∧ SatisfiesArgIPrefix a b m q ↔ IsAdmPartition a b m n w q := by
  constructor
  · rintro ⟨hq, hI⟩
    rw [algAdmPartLiteral_def] at hq
    have h := algAdmPartLiteralAux_sound a b m n [] m w
      List.Pairwise.nil (by simp) (by simp) le_rfl q hq
    simp only [List.length_nil, zero_add, List.sum_nil] at h
    exact (isAdmPartition_iff _ _ _ _ _ _).mpr ⟨h.1, h.2, hI⟩
  · intro hq
    rw [isAdmPartition_iff, isNonIncPartition_iff] at hq
    rcases hq with ⟨⟨hlen, hsum, hpair, hle⟩, hargA, hargI⟩
    refine ⟨?_, hargI⟩
    rw [algAdmPartLiteral_def]
    simpa only [List.nil_append] using
      algAdmPartLiteralAux_complete a b m n [] m w q hlen hsum hpair hle
        (by simpa only [List.nil_append] using hargA)
        (by simpa only [List.nil_append] using hargI)

private lemma z_2_2_10_0 : zarankiewiczMatrix 2 2 10 0 = 0 :=
  Nat.eq_zero_of_le_zero (zarankiewiczMatrix_le_mul 2 2 10 0)

private lemma z_2_2_10_1 : zarankiewiczMatrix 2 2 10 1 = 10 := by
  apply le_antisymm
  · simpa using zarankiewiczMatrix_le_mul 2 2 10 1
  · let A : Matrix (Fin 10) (Fin 1) Bool := Matrix.of fun _ _ ↦ true
    have hA : IsAdmissible 2 2 A := by
      rw [isAdmissible_def, hasAllOneMinor_iff]
      rintro ⟨_, C, _, hC, _⟩
      have hle : C.card ≤ 1 := (Finset.card_le_univ C).trans (by simp)
      omega
    have hones : onesCount A = 10 := by simp [onesCount_def, rowSum_eq_sum, A]
    simpa [hones] using onesCount_le_zarankiewiczMatrix hA

private lemma z_2_2_10_2 : zarankiewiczMatrix 2 2 10 2 = 11 := by
  rw [zarankiewiczMatrix_symm, culik_corollary (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma z_2_2_10_3 : zarankiewiczMatrix 2 2 10 3 = 13 := by
  rw [zarankiewiczMatrix_symm, culik_corollary (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma z_2_2_10_4 : zarankiewiczMatrix 2 2 10 4 = 16 := by
  rw [zarankiewiczMatrix_symm, culik_corollary (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma z_2_2_10_5 : zarankiewiczMatrix 2 2 10 5 = 20 := by
  rw [zarankiewiczMatrix_symm, culik_corollary (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Counterexample showing that the literal `d`-push Algorithm 1 (`algAdmPartLiteral`) is unsound
with respect to Argument I: on `(a, b, m, n, w) = (2, 2, 10, 5, 20)`, it emits `[8, 3, 3, 3, 3]`,
which is non-increasing and satisfies Argument A (`40 ≤ 45`) and total weight (`20 ≤ 20`), yet
violates `SatisfiesArgIPrefix` at `k = 3` (`14 > 13`) and `k = 4` (`17 > 16`). -/
theorem algAdmPartLiteral_counterexample :
    [8, 3, 3, 3, 3] ∈ algAdmPartLiteral 2 2 10 5 20 ∧
    IsNonIncPartition 10 5 20 [8, 3, 3, 3, 3] ∧
    SatisfiesArgA 2 2 10 [8, 3, 3, 3, 3] ∧
    ([8, 3, 3, 3, 3] : List ℕ).sum ≤ zarankiewiczMatrix 2 2 10 5 ∧
    (([8, 3, 3, 3, 3] : List ℕ).take 3).sum = 14 ∧ zarankiewiczMatrix 2 2 10 3 = 13 ∧
    (([8, 3, 3, 3, 3] : List ℕ).take 4).sum = 17 ∧ zarankiewiczMatrix 2 2 10 4 = 16 ∧
    ¬ SatisfiesArgIPrefix 2 2 10 [8, 3, 3, 3, 3] ∧
    ¬ IsAdmPartition 2 2 10 5 20 [8, 3, 3, 3, 3] := by
  have h5 : [8, 3, 3, 3, 3] ∈ algAdmPartLiteralAux 2 2 10 [8, 3, 3, 3, 3] 3 0 0 := by
    rw [algAdmPartLiteralAux.eq_1]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      rw [z_2_2_10_5] at h; exact absurd h (by decide))]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]
    exact List.mem_singleton_self _
  have h2 : [8, 3, 3, 3, 3] ∈ algAdmPartLiteralAux 2 2 10 [8, 3] 3 3 9 := by
    rw [algAdmPartLiteralAux.eq_1]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      rw [z_2_2_10_2] at h; exact absurd h (by decide))]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
    dsimp only
    exact h5
  have h1 : [8, 3, 3, 3, 3] ∈ algAdmPartLiteralAux 2 2 10 [8] 8 4 12 := by
    rw [algAdmPartLiteralAux.eq_1]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      rw [z_2_2_10_1] at h; exact absurd h (by decide))]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [List.mem_flatten]
    refine ⟨algAdmPartLiteralAux 2 2 10 ([8] ++ [3]) 3 (4 - 1) (12 - 3),
      List.mem_map.mpr ⟨3, by decide, rfl⟩, ?_⟩
    exact h2
  have h0 : [8, 3, 3, 3, 3] ∈ algAdmPartLiteral 2 2 10 5 20 := by
    rw [algAdmPartLiteral_def, algAdmPartLiteralAux.eq_1]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      simp only [List.length_nil] at h
      rw [z_2_2_10_0] at h; exact absurd h (by decide))]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [List.mem_flatten]
    refine ⟨algAdmPartLiteralAux 2 2 10 ([] ++ [8]) 8 (5 - 1) (20 - 8),
      List.mem_map.mpr ⟨8, by decide, rfl⟩, ?_⟩
    exact h1
  have hnotI : ¬ SatisfiesArgIPrefix 2 2 10 [8, 3, 3, 3, 3] := by
    intro hI
    have h3 := (satisfiesArgIPrefix_iff 2 2 10 [8, 3, 3, 3, 3]).mp hI 3 (by decide)
    rw [z_2_2_10_3] at h3
    exact absurd h3 (by decide)
  have hnotAdm : ¬ IsAdmPartition 2 2 10 5 20 [8, 3, 3, 3, 3] :=
    fun h ↦ hnotI ((isAdmPartition_iff _ _ _ _ _ _).mp h).2.2
  refine ⟨h0, (isNonIncPartition_iff _ _ _ _).mpr (by decide),
    (satisfiesArgA_iff _ _ _ _).mpr (by decide), ?_, by decide, z_2_2_10_3,
    by decide, z_2_2_10_4, hnotI, hnotAdm⟩
  rw [z_2_2_10_5]
  decide

/-- Existential soundness refutation for `algAdmPartLiteral`. -/
theorem algAdmPartLiteral_unsound :
    ∃ a b m n w q, q ∈ algAdmPartLiteral a b m n w ∧ ¬ IsAdmPartition a b m n w q :=
  ⟨2, 2, 10, 5, 20, [8, 3, 3, 3, 3],
    algAdmPartLiteral_counterexample.1, algAdmPartLiteral_counterexample.2.2.2.2.2.2.2.2.2⟩

/-! ### 5. Sharp Repaired Algorithm 1 (`algAdmPart`) -/
/-- Recursive core of the sharp repaired admissible partition generator. Given fixed `(a, b, m₀)`,
current non-increasing prefix `p`, upper bound `cap` for subsequent parts, remaining length `n`, and
remaining sum `w`, returns all admissible partitions extending `p` in lexicographic order.

In addition to the literal `main.tex:179-203` checks, the `w = 0` base case guards Argument A on
the zero-padded completion `p ++ replicate n 0` and all remaining Argument I prefix bounds
`p.sum ≤ z_{a,b}(m₀, p.length + k)` for `k ≤ n` (ensuring unconditional soundness even at the
boundary `a = 0 ∨ b = 0`), while the `w > (cap - 1) * n` `d`-push branch guards all intermediate
Argument I prefix bounds `p.sum + (k + 1) * cap ≤ z_{a,b}(m₀, p.length + k + 1)` for `k < d`. -/
def algAdmPartAux (a b m₀ : ℕ) (p : List ℕ) (cap n w : ℕ) : List (List ℕ) :=
  if (p.map (·.choose a)).sum > (b - 1) * m₀.choose a ∨
     p.sum > zarankiewiczMatrix a b m₀ p.length then
    []
  else if w = 0 then
    if ((p ++ List.replicate n 0).map (fun x : ℕ ↦ x.choose a)).sum ≤ (b - 1) * m₀.choose a ∧
       ∀ k ≤ n, p.sum ≤ zarankiewiczMatrix a b m₀ (p.length + k) then
      [p ++ List.replicate n 0]
    else
      []
  else if w > (cap - 1) * n then
    if w ≤ cap * n ∧
       ∀ k < w - (cap - 1) * n,
         p.sum + (k + 1) * cap ≤ zarankiewiczMatrix a b m₀ (p.length + k + 1) then
      let d := w - (cap - 1) * n
      algAdmPartAux a b m₀ (p ++ List.replicate d cap) cap (n - d) (w - d * cap)
    else
      []
  else
    let lo := (w + n - 1) / n
    let hi := min w cap
    ((List.range' lo (hi + 1 - lo)).map fun t ↦
      algAdmPartAux a b m₀ (p ++ [t]) t (n - 1) (w - t)).flatten
termination_by n
decreasing_by
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_all
    · omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_all
    · omega

/-- Top-level entry point of the sharp repaired admissible partition generator: generates all
`(a, b, m, n, w)`-admissible partitions of `w` into `n` non-increasing parts in `[0, m]`. -/
def algAdmPart (a b m n w : ℕ) : List (List ℕ) :=
  algAdmPartAux a b m [] m n w

lemma algAdmPart_def (a b m n w : ℕ) :
    algAdmPart a b m n w = algAdmPartAux a b m [] m n w := by
  unfold algAdmPart
  rfl

/-! ### 6. Theorem 3.1: Soundness, Completeness, and Lexicographic Ordering -/

private lemma algAdmPartAux_prefix (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ) (q : List ℕ),
      q ∈ algAdmPartAux a b m₀ p cap n w → p <+: q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w q hq
    unfold algAdmPartAux at hq
    split_ifs at hq with hprune hw0 hqA hgt hle
    · simp at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact List.prefix_append p _
    · simp at hq
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      exact (List.prefix_append p _).trans (ih (n - (w - (cap - 1) * n)) (by omega) _ _ _ q hq)
    · simp at hq
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
      rcases List.mem_map.mp hl with ⟨t, _, rfl⟩
      exact (List.prefix_append p _).trans (ih (n - 1) (by omega) _ _ _ q hql)

private lemma algAdmPartAux_sound (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ),
      p.Pairwise (· ≥ ·) →
      (∀ x ∈ p, x ≤ m₀) →
      (∀ x ∈ p, cap ≤ x) →
      cap ≤ m₀ →
      (∀ k < p.length, (p.take k).sum ≤ zarankiewiczMatrix a b m₀ k) →
      ∀ q ∈ algAdmPartAux a b m₀ p cap n w,
        IsNonIncPartition m₀ (p.length + n) (p.sum + w) q ∧
        SatisfiesArgA a b m₀ q ∧
        SatisfiesArgIPrefix a b m₀ q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w hp_pair hp_le hp_cap hcap_le hp_pref q hq
    unfold algAdmPartAux at hq
    split_ifs at hq with hprune hw0 hqA hgt hle
    · simp at hq
    · simp only [List.mem_singleton] at hq; subst hq; rw [hw0, add_zero]
      push Not at hprune
      refine ⟨zero_pad_isNonIncPartition hp_pair hp_le, hqA.1, ?_⟩
      rw [satisfiesArgIPrefix_iff]
      intro k hk
      simp only [List.length_append, List.length_replicate] at hk
      by_cases hkp : k < p.length
      · rw [List.take_append_of_le_length (le_of_lt hkp)]
        exact hp_pref k hkp
      · have hkp_ge : p.length ≤ k := by omega
        have htake_sum : ((p ++ List.replicate n 0).take k).sum = p.sum := by
          rw [List.take_append, List.take_of_length_le hkp_ge, List.sum_append,
            List.take_replicate, List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
        rw [htake_sum]
        have hj : k - p.length ≤ n := by omega
        simpa [Nat.add_sub_of_le hkp_ge] using hqA.2 (k - p.length) hj
    · simp at hq
    · rcases hle with ⟨hw_le, hpref_d⟩
      set d := w - (cap - 1) * n
      rcases pigeonhole_step_bounds hgt hw_le hw0 with ⟨hn, hcap, hdn, hdcap⟩
      change d ≤ n at hdn
      change d * cap ≤ w at hdcap
      rcases append_replicate_invariants hp_pair hp_le hp_cap hcap_le (d := d) with
        ⟨hp'_pair, hp'_le, hp'_cap⟩
      push Not at hprune
      have hp'_pref : ∀ k < (p ++ List.replicate d cap).length,
          ((p ++ List.replicate d cap).take k).sum ≤ zarankiewiczMatrix a b m₀ k := by
        intro k hk
        simp only [List.length_append, List.length_replicate] at hk
        by_cases hkp : k < p.length
        · rw [List.take_append_of_le_length (le_of_lt hkp)]
          exact hp_pref k hkp
        · by_cases hkeq : k = p.length
          · subst hkeq
            rw [List.take_append_of_le_length le_rfl, List.take_length]
            exact hprune.2
          · have hkgt : p.length < k := by omega
            set j := k - p.length - 1
            have hj : j < d := by omega
            have hkj : k = p.length + j + 1 := by omega
            have htake_sum : ((p ++ List.replicate d cap).take k).sum =
                p.sum + (j + 1) * cap := by
              rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
                List.take_replicate, min_eq_left (by omega : k - p.length ≤ d),
                List.sum_replicate, smul_eq_mul]
              have hksub : k - p.length = j + 1 := by omega
              rw [hksub]
            rw [htake_sum, hkj]
            exact hpref_d j hj
      have hrec := ih (n - d) (by omega) (p ++ List.replicate d cap) cap (w - d * cap)
        hp'_pair hp'_le hp'_cap hcap_le hp'_pref q hq
      have hlen_eq : (p ++ List.replicate d cap).length + (n - d) = p.length + n := by
        simp only [List.length_append, List.length_replicate]; omega
      have hsum_eq : (p ++ List.replicate d cap).sum + (w - d * cap) = p.sum + w := by
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; omega
      exact ⟨by simpa only [hlen_eq, hsum_eq] using hrec.1, hrec.2.1, hrec.2.2⟩
    · simp at hq
    · rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
      rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      rw [mem_range'_iff_le] at ht
      have htw : t ≤ w := ht.2.trans (min_le_left w cap)
      have htcap : t ≤ cap := ht.2.trans (min_le_right w cap)
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      rcases append_singleton_invariants hp_pair hp_le hp_cap htcap hcap_le with
        ⟨hp'_pair, hp'_le, hp'_cap⟩
      push Not at hprune
      have hp'_pref : ∀ k < (p ++ [t]).length,
          ((p ++ [t]).take k).sum ≤ zarankiewiczMatrix a b m₀ k := by
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        rw [List.take_append_of_le_length (by omega)]
        by_cases hkp : k < p.length
        · exact hp_pref k hkp
        · have hkeq : k = p.length := by omega
          subst hkeq; rw [List.take_length]; exact hprune.2
      have hrec := ih (n - 1) (by omega) (p ++ [t]) t (w - t)
        hp'_pair hp'_le hp'_cap (htcap.trans hcap_le) hp'_pref q hql
      have hlen_eq : (p ++ [t]).length + (n - 1) = p.length + n := by
        simp only [List.length_append, List.length_singleton]; omega
      have hsum_eq : (p ++ [t]).sum + (w - t) = p.sum + w := by
        simp only [List.sum_append, List.sum_singleton]; omega
      exact ⟨by simpa only [hlen_eq, hsum_eq] using hrec.1, hrec.2.1, hrec.2.2⟩

private lemma algAdmPartAux_complete (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ) (r : List ℕ),
      r.length = n →
      r.sum = w →
      r.Pairwise (· ≥ ·) →
      (∀ x ∈ r, x ≤ cap) →
      SatisfiesArgA a b m₀ (p ++ r) →
      SatisfiesArgIPrefix a b m₀ (p ++ r) →
      p ++ r ∈ algAdmPartAux a b m₀ p cap n w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w r hr_len hr_sum hr_pair hr_le hargA hargI
    unfold algAdmPartAux
    split_ifs with hprune hw0 hqA hgt hle
    · exfalso
      rcases hprune with hA' | hI'
      · have hA : ((p ++ r).map (·.choose a)).sum ≤ (b - 1) * m₀.choose a :=
          (satisfiesArgA_iff _ _ _ _).mp hargA
        rw [List.map_append, List.sum_append] at hA; omega
      · have hI := (satisfiesArgIPrefix_iff _ _ _ _).mp hargI p.length (by simp)
        rw [List.take_left] at hI; omega
    · have hr0 : r = List.replicate n 0 := by
        rw [← hr_len]; exact eq_replicate_zero_of_sum_eq_zero (hr_sum.trans hw0)
      subst hr0; exact List.mem_singleton_self _
    · have hr0 : r = List.replicate n 0 := by
        rw [← hr_len]; exact eq_replicate_zero_of_sum_eq_zero (hr_sum.trans hw0)
      subst hr0
      exfalso
      apply hqA
      refine ⟨(satisfiesArgA_iff _ _ _ _).mp hargA, fun k hk ↦ ?_⟩
      have hI := (satisfiesArgIPrefix_iff _ _ _ _).mp hargI (p.length + k) (by simp [hk])
      have htake_sum : ((p ++ List.replicate n 0).take (p.length + k)).sum = p.sum := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), List.sum_append,
          Nat.add_sub_cancel_left, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_zero,
          add_zero]
      rwa [htake_sum] at hI
    · have hpig := take_eq_replicate_of_pigeonhole hr_len hr_sum hr_pair hr_le hgt hw0
      dsimp only at hpig
      rcases hpig with ⟨hdn, hdcap, htake⟩
      set d := w - (cap - 1) * n
      have hsplit : p ++ r = (p ++ List.replicate d cap) ++ r.drop d := by
        rw [List.append_assoc, ← htake, List.take_append_drop]
      rw [hsplit]
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      have hdrop_sum : (r.drop d).sum = w - d * cap := by
        have h1 : r.sum = (r.take d).sum + (r.drop d).sum := by
          rw [← List.sum_append, List.take_append_drop]
        rw [htake, List.sum_replicate, smul_eq_mul] at h1; omega
      rw [hsplit] at hargA hargI
      exact ih (n - d) (by omega) (p ++ List.replicate d cap) cap (w - d * cap) (r.drop d)
        (by simp [hr_len]) hdrop_sum hr_pair.drop
        (fun x hx ↦ hr_le x (List.mem_of_mem_drop hx)) hargA hargI
    · have hpig := take_eq_replicate_of_pigeonhole hr_len hr_sum hr_pair hr_le hgt hw0
      dsimp only at hpig
      rcases hpig with ⟨hdn, _, htake⟩
      have hwn : w ≤ cap * n := by
        rw [← hr_sum, ← hr_len, mul_comm]; exact list_sum_le_length_mul hr_le
      exfalso
      apply hle
      refine ⟨hwn, fun k hk ↦ ?_⟩
      have hlen_le : p.length + k + 1 ≤ (p ++ r).length := by
        simp only [List.length_append, hr_len]; omega
      have hI := (satisfiesArgIPrefix_iff _ _ _ _).mp hargI (p.length + k + 1) hlen_le
      have htake_r : r.take (k + 1) = List.replicate (k + 1) cap := by
        have h1 : r.take (k + 1) = (r.take (w - (cap - 1) * n)).take (k + 1) := by
          rw [List.take_take, min_eq_left (by omega)]
        rw [h1, htake, List.take_replicate, min_eq_left (by omega)]
      have htake_sum : ((p ++ r).take (p.length + k + 1)).sum = p.sum + (k + 1) * cap := by
        rw [List.take_append, List.take_of_length_le (by omega), List.sum_append]
        have hsub : p.length + k + 1 - p.length = k + 1 := by omega
        rw [hsub, htake_r, List.sum_replicate, smul_eq_mul]
      rwa [htake_sum] at hI
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      cases r with
      | nil => simp at hr_len; omega
      | cons t r' =>
        simp only [List.length_cons] at hr_len
        simp only [List.sum_cons] at hr_sum
        rw [List.pairwise_cons] at hr_pair
        have htcap : t ≤ cap := hr_le t List.mem_cons_self
        have htw : t ≤ w := by omega
        have hle_t : ∀ x ∈ t :: r', x ≤ t := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hr_pair.1 x hx
        have hw_le_nt : w ≤ n * t := by
          have h := list_sum_le_length_mul hle_t
          simp only [List.sum_cons, List.length_cons] at h
          rw [hr_sum, hr_len] at h; exact h
        have ht_mem : t ∈ List.range' ((w + n - 1) / n)
            (min w cap + 1 - (w + n - 1) / n) :=
          mem_range'_iff_le.mpr ⟨div_ceil_le_of_le_mul hn hw_le_nt, le_min htw htcap⟩
        have hsplit : p ++ (t :: r') = (p ++ [t]) ++ r' := by simp
        rw [List.mem_flatten]
        refine ⟨algAdmPartAux a b m₀ (p ++ [t]) t (n - 1) (w - t),
          List.mem_map.mpr ⟨t, ht_mem, rfl⟩, ?_⟩
        rw [hsplit] at hargA hargI ⊢
        exact ih (n - 1) (by omega) (p ++ [t]) t (w - t) r' (by omega) (by omega)
          hr_pair.2 (fun x hx ↦ hr_pair.1 x hx) hargA hargI

private lemma algAdmPartAux_pairwise_lex (a b m₀ : ℕ) :
    ∀ (n : ℕ) (p : List ℕ) (cap w : ℕ),
      (algAdmPartAux a b m₀ p cap n w).Pairwise (List.Lex (· < ·)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p cap w
    unfold algAdmPartAux
    split_ifs with hprune hw0 hqA hgt hle
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      exact ih (n - (w - (cap - 1) * n)) (by omega) _ cap _
    · exact List.Pairwise.nil
    · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
      rw [List.pairwise_flatten]
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hl with ⟨t, _, rfl⟩
        exact ih (n - 1) (by omega) (p ++ [t]) t (w - t)
      · rw [List.pairwise_map]
        have hlt_range : (List.range' ((w + n - 1) / n)
            (min w cap + 1 - (w + n - 1) / n)).Pairwise (· < ·) :=
          List.pairwise_lt_range' (step := 1) Nat.zero_lt_one
        refine hlt_range.imp fun {t₁ t₂} hlt q₁ hq₁ q₂ hq₂ ↦ ?_
        rcases algAdmPartAux_prefix a b m₀ (n - 1) (p ++ [t₁]) t₁ (w - t₁) q₁ hq₁ with ⟨s₁, rfl⟩
        rcases algAdmPartAux_prefix a b m₀ (n - 1) (p ++ [t₂]) t₂ (w - t₂) q₂ hq₂ with ⟨s₂, rfl⟩
        simpa only [List.append_assoc, List.singleton_append] using lex_append_cons_of_lt hlt

/-- Every partition emitted by `algAdmPart` is a non-increasing partition of `w` into `n` parts
in `[0, m]`. -/
theorem mem_algAdmPart_isNonIncPartition {a b m n w : ℕ} {q : List ℕ}
    (hq : q ∈ algAdmPart a b m n w) : IsNonIncPartition m n w q := by
  rw [algAdmPart_def] at hq
  have h := (algAdmPartAux_sound a b m n [] m w
    List.Pairwise.nil (by simp) (by simp) le_rfl (by simp) q hq).1
  simpa only [List.length_nil, zero_add, List.sum_nil] using h

/-- Every partition emitted by `algAdmPart` satisfies Argument A. -/
theorem mem_algAdmPart_argA {a b m n w : ℕ} {q : List ℕ}
    (hq : q ∈ algAdmPart a b m n w) : SatisfiesArgA a b m q := by
  rw [algAdmPart_def] at hq
  exact (algAdmPartAux_sound a b m n [] m w
    List.Pairwise.nil (by simp) (by simp) le_rfl (by simp) q hq).2.1

/-- Every partition emitted by `algAdmPart` satisfies all prefix Argument I inequalities. -/
theorem mem_algAdmPart_argIPrefix {a b m n w : ℕ} {q : List ℕ}
    (hq : q ∈ algAdmPart a b m n w) : SatisfiesArgIPrefix a b m q := by
  rw [algAdmPart_def] at hq
  exact (algAdmPartAux_sound a b m n [] m w
    List.Pairwise.nil (by simp) (by simp) le_rfl (by simp) q hq).2.2

/-- Every partition emitted by `algAdmPart` is `(a, b, m, n, w)`-admissible. -/
theorem mem_algAdmPart_isAdmPartition {a b m n w : ℕ} {q : List ℕ}
    (hq : q ∈ algAdmPart a b m n w) : IsAdmPartition a b m n w q :=
  (isAdmPartition_iff _ _ _ _ _ _).mpr
    ⟨mem_algAdmPart_isNonIncPartition hq, mem_algAdmPart_argA hq, mem_algAdmPart_argIPrefix hq⟩

/-- Every partition emitted by `algAdmPart` has total sum at most `z_{a,b}(m, n)`. -/
theorem mem_algAdmPart_sum_le_zarankiewicz {a b m n w : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : List ℕ} (hq : q ∈ algAdmPart a b m n w) : q.sum ≤ zarankiewiczMatrix a b m n := by
  have hlen : q.length = n := ((isNonIncPartition_iff _ _ _ _).mp
    (mem_algAdmPart_isNonIncPartition hq)).1
  have hI := (satisfiesArgIPrefix_iff _ _ _ _).mp (mem_algAdmPart_argIPrefix hq) q.length le_rfl
  rw [List.take_length] at hI
  exact hI.trans (zarankiewiczMatrix_mono ha hb le_rfl hlen.le)

/-- Completeness of `algAdmPart`: every admissible `(a, b, m, n, w)`-partition is generated. -/
theorem algAdmPart_complete {a b m n w : ℕ} {q : List ℕ}
    (hq : IsAdmPartition a b m n w q) : q ∈ algAdmPart a b m n w := by
  rw [algAdmPart_def]
  rw [isAdmPartition_iff, isNonIncPartition_iff] at hq
  rcases hq with ⟨⟨hlen, hsum, hpair, hle⟩, hargA, hargI⟩
  simpa only [List.nil_append] using
    algAdmPartAux_complete a b m n [] m w q hlen hsum hpair hle
      (by simpa only [List.nil_append] using hargA)
      (by simpa only [List.nil_append] using hargI)

/-- Exact membership characterization for `algAdmPart`. -/
theorem mem_algAdmPart_iff {a b m n w : ℕ} {q : List ℕ} :
    q ∈ algAdmPart a b m n w ↔ IsAdmPartition a b m n w q :=
  ⟨mem_algAdmPart_isAdmPartition, algAdmPart_complete⟩

/-- The sorted column sums of any `(a, b)`-admissible `m × n` binary matrix are emitted by
`algAdmPart`. -/
theorem sortedColSums_mem_algAdmPart {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) : sortedColSums A ∈ algAdmPart a b m n (onesCount A) :=
  algAdmPart_complete (sortedColSums_isAdmPartition hA)

/-- The sorted row sums of any `(a, b)`-admissible `m × n` binary matrix are emitted by
`algAdmPart` with transposed parameters `(b, a, n, m)`. -/
theorem sortedRowSums_mem_algAdmPart {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) : sortedRowSums A ∈ algAdmPart b a n m (onesCount A) :=
  algAdmPart_complete (sortedRowSums_isAdmPartition hA)

/-- `algAdmPart` outputs partitions in strictly increasing lexicographic order. -/
theorem algAdmPart_pairwise_lt (a b m n w : ℕ) :
    (algAdmPart a b m n w).Pairwise (List.Lex (· < ·)) := by
  rw [algAdmPart_def]; exact algAdmPartAux_pairwise_lex a b m n [] m w

/-- `algAdmPart` outputs partitions in strictly increasing order under the standard `<` on
`List ℕ`. -/
theorem algAdmPart_pairwise_lt_list (a b m n w : ℕ) :
    (algAdmPart a b m n w).Pairwise (· < ·) :=
  algAdmPart_pairwise_lt a b m n w

/-- `algAdmPart` produces no duplicate partitions. -/
theorem algAdmPart_nodup (a b m n w : ℕ) : (algAdmPart a b m n w).Nodup :=
  (algAdmPart_pairwise_lt a b m n w).imp fun h heq ↦ by subst heq; exact lex_irrefl _ h

/-- Exact characterization: the admissible `(a, b, m, n, w)`-partitions are precisely those
outputs of `algAdmPart` that satisfy all prefix Argument I inequalities. -/
theorem algAdmPart_filter_iff {a b m n w : ℕ} {q : List ℕ} :
    q ∈ algAdmPart a b m n w ∧ SatisfiesArgIPrefix a b m q ↔ IsAdmPartition a b m n w q :=
  ⟨fun ⟨hq, _⟩ ↦ mem_algAdmPart_isAdmPartition hq,
   fun hq ↦ ⟨algAdmPart_complete hq, ((isAdmPartition_iff _ _ _ _ _ _).mp hq).2.2⟩⟩

/-- Combined specification of the repaired admissible partition generator (Theorem 3.1,
`main.tex:204-206`): every output is fully `(a, b, m, n, w)`-admissible, every admissible partition
is generated, and the output list is strictly lexicographically ordered and duplicate-free. -/
theorem algorithm1_spec (a b m n w : ℕ) :
    (∀ q ∈ algAdmPart a b m n w, IsAdmPartition a b m n w q) ∧
    (∀ q, IsAdmPartition a b m n w q → q ∈ algAdmPart a b m n w) ∧
    (algAdmPart a b m n w).Pairwise (List.Lex (· < ·)) ∧
    (algAdmPart a b m n w).Nodup :=
  ⟨fun _ hq ↦ mem_algAdmPart_isAdmPartition hq,
   fun _ hq ↦ algAdmPart_complete hq,
   algAdmPart_pairwise_lt a b m n w,
   algAdmPart_nodup a b m n w⟩

end Papers.arxiv_2203_02283
