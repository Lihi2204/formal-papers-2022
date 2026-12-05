module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.ThreeDM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem 3-PARTITION and Strong NP-Hardness

This module formalizes **Definition 11 (Problem `3-PARTITION`)** (`def:3-part`,
`main.tex:931-937`) of Sushovan Majhi and Carola Wenk, *Distance Measures for Geometric Graphs*
(`arXiv:2209.12869`, `main.tex`), and proves unconditionally under
standard Lean axioms that `3-PARTITION` is **strongly `NP`-hard** (Garey & Johnson 1979), i.e.,
`NP`-hard under unary encoding `encThreePartitionUnary`, via a carry-free mixed-radix reduction
from unary `ThreeDM` (`Papers.arxiv_2209_12869.ThreeDM`).

## Main definitions

- `ThreePartitionInstance`: an instance `(N, B, items)` of `3-PARTITION`.
- `ThreePartitionInstance.IsValid`: validity constraints `N > 1`, `|items| = 3N`,
  `B / 4 < a_i < B / 2`, and `∑ a_i = N B` (`def:3-part`).
- `ThreePartitionInstance.HasPartition`: existence of `N` multisets `S_1, ..., S_N` partitioning
  `items` with `|S_j| = 3` and `∑_{a ∈ S_j} a = B`.
- `ThreePartition`: the decision language `{ I | I.IsValid ∧ I.HasPartition }`.
- `encThreePartitionUnary`: unary Turing-machine encoding of `ThreePartitionInstance`.
- `threeDMToThreePartition`: polynomial-time reduction from unary `ThreeDM` to unary
  `ThreePartition`.

## Main results

- `threeDMToThreePartition_mem_iff`: correctness of the reduction.
- `computableInPolyTime_threeDMToThreePartition`: polynomial-time computability of the reduction.
- `threePartition_unary_npHard`: `NPHard encThreePartitionUnary ThreePartition`.
-/

public section

namespace Papers.arxiv_2209_12869

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- **Definition 11 (Instance of Problem `3-PARTITION`)** (`def:3-part`, `main.tex:931-937`):
a number of target triples `N`, a target sum `B`, and a multiset of integers `items`. -/
@[ext]
structure ThreePartitionInstance where
  /-- Number of target multisets `N`. -/
  N : ℕ
  /-- Target sum `B` of each triple. -/
  B : ℕ
  /-- Input multiset of `3N` positive integers, stored as a list. -/
  items : List ℕ
  deriving DecidableEq, Repr

/-- Validity conditions of **Definition 11** (`def:3-part`, `main.tex:931-934`):
`N > 1`, `|items| = 3N`, `B / 4 < a < B / 2` (equivalently `B < 4 a ∧ 2 a < B`, forcing
`a > 0` and `B > 0`), and `∑ a_i = N B`. -/
@[expose] def ThreePartitionInstance.IsValid (I : ThreePartitionInstance) : Prop :=
  1 < I.N ∧
  I.items.length = 3 * I.N ∧
  (∀ a ∈ I.items, I.B < 4 * a ∧ 2 * a < I.B) ∧
  I.items.sum = I.N * I.B

/-- Solvability predicate of **Definition 11** (`def:3-part`, `main.tex:934-936`):
there exist `N` multisets `S_1, ..., S_N` partitioning `(I.items : Multiset ℕ)` such that
`|S_j| = 3` and `∑_{a ∈ S_j} a = B` for every `j`. -/
@[expose] def ThreePartitionInstance.HasPartition (I : ThreePartitionInstance) : Prop :=
  ∃ S : Fin I.N → Multiset ℕ,
    (∑ j : Fin I.N, S j) = (I.items : Multiset ℕ) ∧
    ∀ j : Fin I.N, (S j).card = 3 ∧ (S j).sum = I.B

/-- **Definition 11 (Problem `3-PARTITION`)** (`def:3-part`, `main.tex:931-937`):
the set of valid instances admitting a 3-partition. -/
def ThreePartition : Set ThreePartitionInstance :=
  { I | I.IsValid ∧ I.HasPartition }

/-- Characterization of membership in `ThreePartition`. -/
theorem mem_ThreePartition_iff {I : ThreePartitionInstance} :
    I ∈ ThreePartition ↔ I.IsValid ∧ I.HasPartition := by rfl

/-- Characterization of `ThreePartitionInstance.IsValid`. -/
theorem threePartition_isValid_iff {I : ThreePartitionInstance} :
    I.IsValid ↔
      1 < I.N ∧ I.items.length = 3 * I.N ∧
      (∀ a ∈ I.items, I.B < 4 * a ∧ 2 * a < I.B) ∧ I.items.sum = I.N * I.B := by rfl

/-- Characterization of `ThreePartitionInstance.HasPartition`. -/
theorem threePartition_hasPartition_iff {I : ThreePartitionInstance} :
    I.HasPartition ↔
      ∃ S : Fin I.N → Multiset ℕ,
        (∑ j : Fin I.N, S j) = (I.items : Multiset ℕ) ∧
        ∀ j : Fin I.N, (S j).card = 3 ∧ (S j).sum = I.B := by rfl

/-- Unary Turing-machine encoding of `ThreePartitionInstance` (`N`, `B`, and every element of
`items` encoded in unary). -/
def encThreePartitionUnary : ThreePartitionInstance ↪ List Bool :=
  ⟨fun I ↦ encPair encUnary (encPair encUnary (encList encUnary)) (I.N, (I.B, I.items)),
    fun I J h ↦ by
      have h' := (encPair encUnary (encPair encUnary (encList encUnary))).injective h
      exact ThreePartitionInstance.ext (congrArg Prod.fst h')
        (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')⟩

private theorem threePart_toProd_polyTime :
    ComputableInPolyTime (fun I : ThreePartitionInstance ↦ (I.N, (I.B, I.items)))
      encThreePartitionUnary (encPair encUnary (encPair encUnary (encList encUnary))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Projection `N` of a unary-encoded `ThreePartitionInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threePart_N :
    ComputableInPolyTime ThreePartitionInstance.N encThreePartitionUnary encUnary :=
  (ComputableInPolyTime.fst encUnary (encPair encUnary (encList encUnary))).comp
    threePart_toProd_polyTime

/-- Projection `B` of a unary-encoded `ThreePartitionInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threePart_B :
    ComputableInPolyTime ThreePartitionInstance.B encThreePartitionUnary encUnary :=
  ((ComputableInPolyTime.fst encUnary (encList encUnary)).comp
    (ComputableInPolyTime.snd encUnary (encPair encUnary (encList encUnary)))).comp
    threePart_toProd_polyTime

/-- Projection `items` of a unary-encoded `ThreePartitionInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threePart_items :
    ComputableInPolyTime ThreePartitionInstance.items encThreePartitionUnary (encList encUnary) :=
  ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp
    (ComputableInPolyTime.snd encUnary (encPair encUnary (encList encUnary)))).comp
    threePart_toProd_polyTime

/-- Constructor `ThreePartitionInstance.mk` in unary encoding is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threePart_mk {α : Type} {encIn : α ↪ List Bool}
    {N B : α → ℕ} {items : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hB : ComputableInPolyTime B encIn encUnary)
    (hi : ComputableInPolyTime items encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ ThreePartitionInstance.mk (N a) (B a) (items a))
      encIn encThreePartitionUnary :=
  (ComputableInPolyTime.of_eq
    (f := fun p : ℕ × (ℕ × List ℕ) ↦ ThreePartitionInstance.mk p.1 p.2.1 p.2.2) fun _ ↦ rfl).comp
    (hN.prod (hB.prod hi))

/-- Every element of a valid `3-PARTITION` instance is positive (`a > 0`), and `B > 0`. -/
theorem ThreePartitionInstance.IsValid.pos_of_mem {I : ThreePartitionInstance} (h : I.IsValid)
    {a : ℕ} (ha : a ∈ I.items) : 0 < a := by
  have hb := h.2.2.1 a ha
  omega

/-- Every valid `3-PARTITION` instance has positive target `B > 0`. -/
theorem ThreePartitionInstance.IsValid.B_pos {I : ThreePartitionInstance} (h : I.IsValid) :
    0 < I.B := by
  have hlen : 0 < I.items.length := by have := h.1; have := h.2.1; omega
  have hne : I.items ≠ [] := List.ne_nil_of_length_pos hlen
  rcases List.exists_mem_of_ne_nil _ hne with ⟨a, ha⟩
  have hb := h.2.2.1 a ha
  omega

private theorem exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let toF : Fin (x :: l₁).length → Fin (x :: l₂).length := fun i ↦
      if hi : i.1 = 0 then ⟨0, by simp⟩
      else ⟨(e ⟨i.1 - 1, by have h2 : i.1 < l₁.length + 1 := i.2; omega⟩).1 + 1, by
        have h2 := (e ⟨i.1 - 1, by have h3 : i.1 < l₁.length + 1 := i.2; omega⟩).2
        change _ < l₂.length + 1; omega⟩
    let invF : Fin (x :: l₂).length → Fin (x :: l₁).length := fun j ↦
      if hj : j.1 = 0 then ⟨0, by simp⟩
      else ⟨(e.symm ⟨j.1 - 1, by have h2 : j.1 < l₂.length + 1 := j.2; omega⟩).1 + 1, by
        have h2 := (e.symm ⟨j.1 - 1, by have h3 : j.1 < l₂.length + 1 := j.2; omega⟩).2
        change _ < l₁.length + 1; omega⟩
    refine ⟨⟨toF, invF, fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩
    · ext; dsimp only [toF, invF]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
        omega
    · ext; dsimp only [toF, invF]
      by_cases h0 : j.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
        omega
    · rcases i with ⟨k, hk⟩
      cases k with
      | zero => simp [toF]
      | succ k =>
        simp only [toF]
        exact he ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  | @swap x y l =>
    have h0 : 0 < (y :: x :: l).length := by simp
    have h1 : 1 < (y :: x :: l).length := by simp
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      (Equiv.swap (⟨0, h0⟩ : Fin _) ⟨1, h1⟩).trans (finCongr (by simp))
    refine ⟨e, fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      have hev : (e ⟨0, hk⟩).1 = 1 := by
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.swap_apply_left]; rfl
      change (x :: y :: l)[(e ⟨0, hk⟩).1]'(e ⟨0, hk⟩).2 = y
      simp only [hev]; rfl
    | 1 =>
      have hev : (e ⟨1, hk⟩).1 = 0 := by
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.swap_apply_right]; rfl
      change (x :: y :: l)[(e ⟨1, hk⟩).1]'(e ⟨1, hk⟩).2 = x
      simp only [hev]; rfl
    | k + 2 =>
      have hne0 : (⟨k + 2, hk⟩ : Fin _) ≠ ⟨0, h0⟩ := by simp [Fin.ext_iff]
      have hne1 : (⟨k + 2, hk⟩ : Fin _) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
      have hev : (e ⟨k + 2, hk⟩).1 = k + 2 := by
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp only [finCongr_apply, Fin.val_cast]
      change (x :: y :: l)[(e ⟨k + 2, hk⟩).1]'(e ⟨k + 2, hk⟩).2 = (y :: x :: l)[k + 2]'hk
      simp [hev]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    exact ⟨e1.trans e2, fun i ↦ (he2 (e1 i)).trans (he1 i)⟩

/-- Equivalence between multiset 3-partition (`HasPartition`) and an index assignment
`Fin I.items.length → Fin I.N` whose fibers each have size 3 and sum `I.B`. -/
theorem ThreePartitionInstance.hasPartition_iff_assign (I : ThreePartitionInstance) :
    I.HasPartition ↔
      ∃ f : Fin I.items.length → Fin I.N,
        ∀ j : Fin I.N,
          (Finset.univ.filter (fun idx ↦ f idx = j)).card = 3 ∧
          (∑ idx ∈ Finset.univ.filter (fun idx ↦ f idx = j), I.items[idx]) = I.B := by
  classical
  constructor
  · rintro ⟨S, hS_sum, hS_spec⟩
    -- Decompose each `S j` into a 3-element list `L j`, concatenate into `L_all : List ℕ`
    -- which is a permutation of `I.items`, and pull back the block index through the permutation.
    have hL : ∀ j : Fin I.N, ∃ L : List ℕ, (L : Multiset ℕ) = S j ∧ L.length = 3 ∧ L.sum = I.B := by
      intro j
      obtain ⟨L, hL⟩ := Quotient.exists_rep (S j)
      refine ⟨L, hL, ?_, ?_⟩
      · have := (hS_spec j).1; rw [← hL] at this; simpa using this
      · have := (hS_spec j).2; rw [← hL] at this; simpa using this
    let L : Fin I.N → List ℕ := fun j ↦ (hL j).choose
    have hL_spec : ∀ j, ((L j : List ℕ) : Multiset ℕ) = S j ∧ (L j).length = 3 ∧ (L j).sum = I.B :=
      fun j ↦ (hL j).choose_spec
    let flatPairs : List (Fin I.N × ℕ) :=
      (List.finRange I.N).flatMap fun j ↦ (L j).map fun a ↦ (j, a)
    have hperm : (flatPairs.map Prod.snd).Perm I.items := by
      rw [← Multiset.coe_eq_coe]
      have h1 : ((flatPairs.map Prod.snd : List ℕ) : Multiset ℕ) = ∑ j : Fin I.N, S j := by
        simp only [flatPairs, List.map_flatMap, List.map_map, Function.comp_def,
          List.map_id_fun', id_eq]
        have hfl : ∀ js : List (Fin I.N),
            ((js.flatMap L : List ℕ) : Multiset ℕ) = (js.map (fun j ↦ (L j : Multiset ℕ))).sum := by
          intro js
          induction js with
          | nil => simp
          | cons j rest ih =>
            rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
        rw [hfl]
        have hsum_fin : ((List.finRange I.N).map (fun j ↦ (L j : Multiset ℕ))).sum =
            ∑ j : Fin I.N, (L j : Multiset ℕ) := by
          rw [← Fin.sum_univ_def]
        rw [hsum_fin]
        exact Finset.sum_congr rfl fun j _ ↦ (hL_spec j).1
      exact h1.trans hS_sum
    -- Extract a bijection `e : Fin I.items.length ≃ Fin flatPairs.length` preserving values.
    have hlen_eq : flatPairs.length = I.items.length := by
      have := hperm.length_eq; simpa using this
    obtain ⟨e, he⟩ := exists_equiv_of_perm hperm.symm
    let e' : Fin I.items.length ≃ Fin flatPairs.length :=
      e.trans (Fin.castOrderIso (List.length_map ..)).toEquiv
    have he' : ∀ idx : Fin I.items.length, (flatPairs[e' idx]).2 = I.items[idx] := fun idx ↦ by
      have := he idx
      simpa [e'] using this
    refine ⟨fun idx ↦ (flatPairs[e' idx]).1, fun j ↦ ?_⟩
    -- Reindex the fiber over `flatPairs` indices via `e'`.
    have hfib : (Finset.univ.filter (fun idx : Fin I.items.length ↦ (flatPairs[e' idx]).1 =
      j)).image
        e' = Finset.univ.filter (fun p : Fin flatPairs.length ↦ (flatPairs[p]).1 = j) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨idx, hidx, rfl⟩; exact hidx
      · intro hp; exact ⟨e'.symm p, by simpa using hp, e'.apply_symm_apply p⟩
    have hcard_eq :
        (Finset.univ.filter (fun idx : Fin I.items.length ↦ (flatPairs[e' idx]).1 = j)).card =
        (flatPairs.filter (fun p ↦ p.1 == j)).length := by
      rw [← Finset.card_image_of_injective _ e'.injective, hfib]
      have hcnt : ∀ l : List (Fin I.N × ℕ),
          (Finset.univ.filter (fun p : Fin l.length ↦ (l[p]).1 = j)).card =
          (l.filter (fun p ↦ p.1 == j)).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [Finset.card_filter]
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          have h0 : (hd :: tl)[(0 : Fin (tl.length + 1))] = hd := rfl
          have hs : ∀ i : Fin tl.length, (hd :: tl)[i.succ] = tl[i] := fun _ ↦ rfl
          simp only [h0, hs, List.filter_cons]
          by_cases hhd : hd.1 = j
          · simp only [hhd, beq_self_eq_true, ↓reduceIte, List.length_cons]
            rw [← Finset.card_filter, ih]; omega
          · have hb : (hd.1 == j) = false := beq_false_of_ne hhd
            simp only [hhd, hb, Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [← Finset.card_filter, ih]
      exact hcnt flatPairs
    have hsum_eq :
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin I.items.length ↦ (flatPairs[e' idx]).1 = j),
          I.items[idx]) =
        ((flatPairs.filter (fun p ↦ p.1 == j)).map Prod.snd).sum := by
      have hrew :
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin I.items.length ↦ (flatPairs[e' idx]).1 = j),
            I.items[idx]) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin flatPairs.length ↦ (flatPairs[p]).1 = j),
            (flatPairs[p]).2 := by
        rw [← hfib, Finset.sum_image (fun _ _ _ _ h ↦ e'.injective h)]
        exact Finset.sum_congr rfl fun idx _ ↦ (he' idx).symm
      rw [hrew]
      have hlist_sum : ∀ l : List (Fin I.N × ℕ),
          (∑ p ∈ Finset.univ.filter (fun p : Fin l.length ↦ (l[p]).1 = j), (l[p]).2) =
          ((l.filter (fun p ↦ p.1 == j)).map Prod.snd).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [Finset.sum_filter]
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          have h0 : (hd :: tl)[(0 : Fin (tl.length + 1))] = hd := rfl
          have hs : ∀ i : Fin tl.length, (hd :: tl)[i.succ] = tl[i] := fun _ ↦ rfl
          simp only [h0, hs, List.filter_cons]
          by_cases hhd : hd.1 = j
          · simp only [hhd, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [← Finset.sum_filter, ih]
          · have hb : (hd.1 == j) = false := beq_false_of_ne hhd
            simp only [hhd, hb, Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [← Finset.sum_filter, ih]
      exact hlist_sum flatPairs
    have hflat_filter : flatPairs.filter (fun p ↦ p.1 == j) = (L j).map fun a ↦ (j, a) := by
      unfold flatPairs
      rw [List.filter_flatMap]
      have hnd : (List.finRange I.N).Nodup := List.nodup_finRange I.N
      have hmem : j ∈ List.finRange I.N := List.mem_finRange j
      have hgen : ∀ js : List (Fin I.N), js.Nodup →
          (js.flatMap fun k ↦ ((L k).map fun a ↦ (k, a)).filter fun p ↦ p.1 == j) =
          if j ∈ js then (L j).map fun a ↦ (j, a) else [] := by
        intro js
        induction js with
        | nil => intro _; simp
        | cons k rest ih =>
          intro hnd'
          rw [List.nodup_cons] at hnd'
          rw [List.flatMap_cons, ih hnd'.2]
          by_cases hkj : k = j
          · subst hkj
            have h1 : ((L k).map fun a ↦ (k, a)).filter (fun p ↦ p.1 == k) =
                (L k).map fun a ↦ (k, a) := by
              rw [List.filter_eq_self]; intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp
            simp [h1, hnd'.1]
          · have h1 : ((L k).map fun a ↦ (k, a)).filter (fun p ↦ p.1 == j) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [hkj]
            simp [h1, Ne.symm hkj]
      simpa [hmem] using hgen (List.finRange I.N) hnd
    rw [hcard_eq, hsum_eq, hflat_filter, List.length_map, List.map_map]
    exact ⟨(hL_spec j).2.1, by simpa [Function.comp_def] using (hL_spec j).2.2⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun j ↦ (Finset.univ.filter (fun idx ↦ f idx = j)).val.map (fun idx ↦ I.items[idx]),
      ?_, fun j ↦ ?_⟩
    · have hsum_val :
          (∑ j : Fin I.N, (Finset.univ.filter (fun idx ↦ f idx = j)).val.map
            (fun idx ↦ I.items[idx])) =
          (Finset.univ : Finset (Fin I.items.length)).val.map (fun idx ↦ I.items[idx]) := by
        have hmap_sum : ∀ s : Finset (Fin I.N),
            (∑ j ∈ s, (Finset.univ.filter (fun idx ↦ f idx = j)).val.map
              (fun idx ↦ I.items[idx])) =
            (∑ j ∈ s, (Finset.univ.filter (fun idx ↦ f idx = j)).val).map
              (fun idx ↦ I.items[idx]) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, Multiset.map_add, ih]
        rw [hmap_sum]
        congr 1
        ext idx
        rw [Multiset.count_sum']
        have hnd_u : (Finset.univ : Finset (Fin I.items.length)).val.Nodup := Finset.univ.nodup
        rw [Multiset.count_eq_one_of_mem hnd_u (Finset.mem_val.mpr (Finset.mem_univ idx))]
        have hcnt1 : ∀ j : Fin I.N,
            Multiset.count idx (Finset.univ.filter (fun i : Fin I.items.length ↦ f i = j)).val =
            if f idx = j then 1 else 0 := fun j ↦ by
          by_cases h : f idx = j
          · simp only [h, ↓reduceIte]
            exact Multiset.count_eq_one_of_mem (Finset.nodup _)
              (Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          · simp only [h, ↓reduceIte]
            exact Multiset.count_eq_zero.mpr
              (fun hm ↦ h (Finset.mem_filter.mp (Finset.mem_val.mp hm)).2)
        rw [Finset.sum_congr rfl fun j _ ↦ hcnt1 j]
        simp
      rw [hsum_val]
      have hfin : (Finset.univ : Finset (Fin I.items.length)).val.map (fun idx ↦ I.items[idx]) =
          ((List.finRange I.items.length).map (fun idx ↦ I.items[idx]) : Multiset ℕ) := by
        rfl
      rw [hfin]
      congr 1
      exact List.map_getElem_finRange I.items
    · constructor
      · rw [Multiset.card_map]; exact (hf j).1
      · simpa [Finset.sum_eq_multiset_sum] using (hf j).2

/-! ### Carry-free mixed-radix reduction from unary `ThreeDM` to unary `ThreePartition` -/

/-- Extract coordinate `b ∈ {0, 1, 2}` from a triple `(w, x, y)`. -/
@[expose] def tripleCoord (b : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  if b == 0 then t.1 else if b == 1 then t.2.1 else t.2.2

/-- Count occurrences of element `idx` in coordinate `b` across a triple list `T`. -/
@[expose] def countCoord (b : ℕ) (T : List (ℕ × ℕ × ℕ)) (idx : ℕ) : ℕ :=
  T.countP fun t ↦ tripleCoord b t == idx

/-- Computable pre-check certifying that a `ThreeDMInstance` has `q > 0`, `q ≤ |T|`, all entries
`< q`, and every `idx < q` occurring at least once in each of the three coordinates. -/
@[expose] def threeDMPreCheck (x : ThreeDMInstance) : Bool :=
  let q := x.q
  let T := x.triples
  !(q == 0) &&
  (q - T.length == 0) &&
  (T.all fun t ↦
    (t.1 + 1 - q == 0) && (t.2.1 + 1 - q == 0) && (t.2.2 + 1 - q == 0)) &&
  ((List.range q).all fun idx ↦
    !(countCoord 0 T idx == 0) &&
    !(countCoord 1 T idx == 0) &&
    !(countCoord 2 T idx == 0))

/-- Carry-free 4-coordinate mixed-radix packing for `ThreeDM → ThreePartition`:
- coordinate 1 (phase): radix `16`
- coordinate 2 (element ID): radix `10 * q`
- coordinate 3 (triple ID): radix `4 * k`
- coordinate 4 (item type: `10` = Pin, `11` = Socket, `15` = Token). -/
@[expose] def packItem (q k c4 c3 c2 c1 : ℕ) : ℕ :=
  c4 * (640 * q * k) + c3 * (160 * q) + c2 * 16 + c1

/-- Target sum `B = packItem q k 36 (k - 1) (3q - 1) 4`. -/
@[expose] def targetB (q k : ℕ) : ℕ :=
  packItem q k 36 (k - 1) (3 * q - 1) 4

/-- The `3k` Pin items `packItem q k 10 t 0 a` (`t < k`, `a ∈ {0, 1, 2}`). -/
@[expose] def pinItems (q k : ℕ) : List ℕ :=
  (List.range k).flatMap fun t ↦
    (List.range 3).map fun a ↦ packItem q k 10 t 0 a

/-- The `3k` Socket items for each triple `t < k` and coordinate `b ∈ {0, 1, 2}`. -/
@[expose] def socketItems (q : ℕ) (T : List (ℕ × ℕ × ℕ)) : List ℕ :=
  let k := T.length
  T.zipIdx.flatMap fun p ↦
    let tr := p.1
    let t := p.2
    [ packItem q k 11 (k - 1 - t) (3 * q - 1 - tr.1) 2,
      packItem q k 11 (k - 1 - t) (3 * q - 1 - (q + tr.2.1)) 1,
      packItem q k 11 (k - 1 - t) (3 * q - 1 - (2 * q + tr.2.2)) 0 ]

/-- The `3k` Token items: for each `b ∈ {0, 1, 2}` and `idx < q`, one `REAL` token (phase `2`)
and `countCoord b T idx - 1` `DUMMY` tokens (phase `1` for `b ∈ {0, 1}`, phase `4` for `b = 2`). -/
@[expose] def tokenItems (q : ℕ) (T : List (ℕ × ℕ × ℕ)) : List ℕ :=
  let k := T.length
  (List.range 3).flatMap fun b ↦
    (List.range q).flatMap fun idx ↦
      let c := countCoord b T idx
      let elem := b * q + idx
      let dummyPhase := if b == 2 then 4 else 1
      packItem q k 15 0 elem 2 :: List.replicate (c - 1) (packItem q k 15 0 elem dummyPhase)

/-- Fixed valid NO-instance of `3-PARTITION` (`N = 2`, `B = 15`, all items even). -/
@[expose] def noThreePartitionInstance : ThreePartitionInstance :=
  ⟨2, 15, [4, 4, 4, 6, 6, 6]⟩

/-- Polynomial-time reduction from unary `ThreeDM` to unary `ThreePartition`. -/
@[expose] def threeDMToThreePartition (x : ThreeDMInstance) : ThreePartitionInstance :=
  if threeDMPreCheck x then
    let q := x.q
    let T := x.triples
    let k := T.length
    ⟨3 * k, targetB q k, pinItems q k ++ socketItems q T ++ tokenItems q T⟩
  else
    noThreePartitionInstance

/-! ### Arithmetic and validity lemmas for the carry-free encoding -/

/-- Coordinate `0` of a triple `(w, x, y)` is `w`. -/
@[simp]
theorem tripleCoord_zero (t : ℕ × ℕ × ℕ) : tripleCoord 0 t = t.1 := rfl

/-- Coordinate `1` of a triple `(w, x, y)` is `x`. -/
@[simp]
theorem tripleCoord_one (t : ℕ × ℕ × ℕ) : tripleCoord 1 t = t.2.1 := rfl

/-- Coordinate `2` of a triple `(w, x, y)` is `y`. -/
@[simp]
theorem tripleCoord_two (t : ℕ × ℕ × ℕ) : tripleCoord 2 t = t.2.2 := rfl

/-- `countCoord b T idx` is positive iff some triple in `T` has coordinate `b` equal to `idx`. -/
theorem countCoord_pos_iff {b : ℕ} {T : List (ℕ × ℕ × ℕ)} {idx : ℕ} :
    0 < countCoord b T idx ↔ ∃ tr ∈ T, tripleCoord b tr = idx := by
  unfold countCoord
  simp only [List.countP_pos_iff, beq_iff_eq]

/-- Value of `threeDMToThreePartition x` when `threeDMPreCheck x = true`. -/
theorem threeDMToThreePartition_of_preCheck_true {x : ThreeDMInstance}
    (h : threeDMPreCheck x = true) :
    threeDMToThreePartition x =
      ⟨3 * x.triples.length, targetB x.q x.triples.length,
        pinItems x.q x.triples.length ++ socketItems x.q x.triples ++
          tokenItems x.q x.triples⟩ := by
  simp only [threeDMToThreePartition, h, ↓reduceIte]

/-- Value of `threeDMToThreePartition x` when `threeDMPreCheck x = false`. -/
theorem threeDMToThreePartition_of_preCheck_false {x : ThreeDMInstance}
    (h : threeDMPreCheck x = false) :
    threeDMToThreePartition x = noThreePartitionInstance := by
  simp only [threeDMToThreePartition, h, Bool.false_eq_true, ↓reduceIte]

/-- Specification of `threeDMPreCheck`. -/
theorem threeDMPreCheck_iff {x : ThreeDMInstance} :
    threeDMPreCheck x = true ↔
      0 < x.q ∧ x.q ≤ x.triples.length ∧
      (∀ t ∈ x.triples, t.1 < x.q ∧ t.2.1 < x.q ∧ t.2.2 < x.q) ∧
      (∀ idx < x.q, 0 < countCoord 0 x.triples idx ∧
        0 < countCoord 1 x.triples idx ∧ 0 < countCoord 2 x.triples idx) := by
  simp only [threeDMPreCheck, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq, Nat.sub_eq_zero_iff_le, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hq, hqk⟩, htri⟩, hcnt⟩
    refine ⟨Nat.pos_of_ne_zero hq, hqk, fun t ht ↦ ?_, fun idx hidx ↦ ?_⟩
    · have h := htri t ht; omega
    · have h := hcnt idx hidx; omega
  · rintro ⟨hq, hqk, htri, hcnt⟩
    refine ⟨⟨⟨by omega, hqk⟩, fun t ht ↦ ?_⟩, fun idx hidx ↦ ?_⟩
    · have h := htri t ht; omega
    · have h := hcnt idx hidx; omega

/-- Injectivity of `packItem` within its mixed-radix digit bounds. -/
theorem packItem_inj {q k c4 c3 c2 c1 d4 d3 d2 d1 : ℕ}
    (hc1 : c1 < 16) (hc2 : c2 < 10 * q) (hc3 : c3 < 4 * k)
    (hd1 : d1 < 16) (hd2 : d2 < 10 * q) (hd3 : d3 < 4 * k)
    (heq : packItem q k c4 c3 c2 c1 = packItem q k d4 d3 d2 d1) :
    c4 = d4 ∧ c3 = d3 ∧ c2 = d2 ∧ c1 = d1 := by
  unfold packItem at heq
  have h1 : c1 = d1 := by
    have hm1 : (c4 * (640 * q * k) + c3 * (160 * q) + c2 * 16 + c1) % 16 = c1 := by
      have : c4 * (640 * q * k) + c3 * (160 * q) + c2 * 16 + c1 =
          c1 + 16 * (c4 * (40 * q * k) + c3 * (10 * q) + c2) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have hm2 : (d4 * (640 * q * k) + d3 * (160 * q) + d2 * 16 + d1) % 16 = d1 := by
      have : d4 * (640 * q * k) + d3 * (160 * q) + d2 * 16 + d1 =
          d1 + 16 * (d4 * (40 * q * k) + d3 * (10 * q) + d2) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
    rw [← hm1, ← hm2, heq]
  subst h1
  have heq2 : c4 * (40 * q * k) + c3 * (10 * q) + c2 = d4 * (40 * q * k) + d3 * (10 * q) + d2 := by
    linarith
  have h2 : c2 = d2 := by
    have hm1 : (c4 * (40 * q * k) + c3 * (10 * q) + c2) % (10 * q) = c2 := by
      have : c4 * (40 * q * k) + c3 * (10 * q) + c2 = c2 + (10 * q) * (c4 * (4 * k) + c3) := by
        ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc2]
    have hm2 : (d4 * (40 * q * k) + d3 * (10 * q) + d2) % (10 * q) = d2 := by
      have : d4 * (40 * q * k) + d3 * (10 * q) + d2 = d2 + (10 * q) * (d4 * (4 * k) + d3) := by
        ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
    rw [← hm1, ← hm2, heq2]
  subst h2
  have hq0 : 0 < 10 * q := by omega
  have heq3 : c4 * (4 * k) + c3 = d4 * (4 * k) + d3 := by
    have hmul : (10 * q) * (c4 * (4 * k) + c3) = (10 * q) * (d4 * (4 * k) + d3) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq0 hmul
  have h3 : c3 = d3 := by
    have hm1 : (c4 * (4 * k) + c3) % (4 * k) = c3 := by
      rw [show c4 * (4 * k) + c3 = c3 + (4 * k) * c4 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc3]
    have hm2 : (d4 * (4 * k) + d3) % (4 * k) = d3 := by
      rw [show d4 * (4 * k) + d3 = d3 + (4 * k) * d4 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd3]
    rw [← hm1, ← hm2, heq3]
  subst h3
  have hk0 : 0 < 4 * k := by omega
  have h4 : c4 = d4 := Nat.eq_of_mul_eq_mul_right hk0 (by linarith)
  exact ⟨h4, rfl, rfl, rfl⟩

/-- Componentwise addition of three packed items. -/
theorem packItem_add3 (q k a4 a3 a2 a1 b4 b3 b2 b1 c4 c3 c2 c1 : ℕ) :
    packItem q k a4 a3 a2 a1 + packItem q k b4 b3 b2 b1 + packItem q k c4 c3 c2 c1 =
      packItem q k (a4 + b4 + c4) (a3 + b3 + c3) (a2 + b2 + c2) (a1 + b1 + c1) := by
  unfold packItem; ring

/-- Three packed items whose mixed-radix coordinates sum to `(36, k - 1, 3q - 1, 4)` sum to
`targetB q k`. -/
theorem packItem_add3_eq_targetB {q k a4 a3 a2 a1 b4 b3 b2 b1 c4 c3 c2 c1 : ℕ}
    (h4 : a4 + b4 + c4 = 36) (h3 : a3 + b3 + c3 = k - 1)
    (h2 : a2 + b2 + c2 = 3 * q - 1) (h1 : a1 + b1 + c1 = 4) :
    packItem q k a4 a3 a2 a1 + packItem q k b4 b3 b2 b1 + packItem q k c4 c3 c2 c1 =
      targetB q k := by
  rw [packItem_add3, h4, h3, h2, h1]; rfl

/-- Multiset decomposition of `pinItems q k` as a sum over `Fin k × Fin 3`. -/
theorem pinItems_toMultiset (q k : ℕ) :
    ((pinItems q k : List ℕ) : Multiset ℕ) =
      ∑ t : Fin k, ∑ a : Fin 3, ({packItem q k 10 t.1 0 a.1} : Multiset ℕ) := by
  unfold pinItems
  have hfl : ∀ l : List ℕ,
      ((l.flatMap fun t ↦ (List.range 3).map fun a ↦ packItem q k 10 t 0 a : List ℕ) :
        Multiset ℕ) =
      (l.map fun t ↦ ∑ a : Fin 3, ({packItem q k 10 t 0 a.1} : Multiset ℕ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t rest ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
      congr 1
  have hmap_fin : (List.range k).map
      (fun t ↦ ∑ a : Fin 3, ({packItem q k 10 t 0 a.1} : Multiset ℕ)) =
      (List.finRange k).map
        (fun t : Fin k ↦ ∑ a : Fin 3, ({packItem q k 10 t.1 0 a.1} : Multiset ℕ)) := by
    apply List.ext_getElem <;> simp
  rw [hfl, hmap_fin, ← Fin.sum_univ_def]

/-- Multiset decomposition of `socketItems q T` as a sum over `Fin T.length × Fin 3`. -/
theorem socketItems_toMultiset (q : ℕ) (T : List (ℕ × ℕ × ℕ)) :
    ((socketItems q T : List ℕ) : Multiset ℕ) =
      ∑ t : Fin T.length, ∑ b : Fin 3,
        ({(packItem q T.length 11 (T.length - 1 - t.1)
          (3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t])) (2 - b.1))} : Multiset ℕ) := by
  unfold socketItems
  set k := T.length
  have hfl : ∀ l : List ((ℕ × ℕ × ℕ) × ℕ),
      ((l.flatMap fun p ↦
        [packItem q k 11 (k - 1 - p.2) (3 * q - 1 - p.1.1) 2,
         packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (q + p.1.2.1)) 1,
         packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (2 * q + p.1.2.2)) 0] : List ℕ) :
        Multiset ℕ) =
      (l.map fun p ↦
        ({packItem q k 11 (k - 1 - p.2) (3 * q - 1 - p.1.1) 2} : Multiset ℕ) +
        {packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (q + p.1.2.1)) 1} +
        {packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (2 * q + p.1.2.2)) 0}).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
      congr 1
  rw [hfl]
  have hmap_zip :
      (T.zipIdx.map fun p ↦
        ({packItem q k 11 (k - 1 - p.2) (3 * q - 1 - p.1.1) 2} : Multiset ℕ) +
        {packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (q + p.1.2.1)) 1} +
        {packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (2 * q + p.1.2.2)) 0}) =
      (List.finRange k).map fun t : Fin k ↦ ∑ b : Fin 3,
        ({(packItem q k 11 (k - 1 - t.1)
          (3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t])) (2 - b.1))} : Multiset ℕ) := by
    apply List.ext_getElem
    · simp [k]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange,
        Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add,
        tripleCoord_zero, tripleCoord_one, tripleCoord_two, Nat.sub_zero, Nat.sub_self,
        show (2 : ℕ) - 1 = 1 from rfl, k]
      simp
  rw [hmap_zip, ← Fin.sum_univ_def]

/-- Multiset decomposition of `tokenItems q T` as a sum over `Fin 3 × Fin q`. -/
theorem tokenItems_toMultiset (q : ℕ) (T : List (ℕ × ℕ × ℕ)) :
    ((tokenItems q T : List ℕ) : Multiset ℕ) =
      ∑ b : Fin 3, ∑ idx : Fin q,
        (({packItem q T.length 15 0 (b.1 * q + idx.1) 2} : Multiset ℕ) +
          Multiset.replicate (countCoord b.1 T idx.1 - 1)
            (packItem q T.length 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1))) := by
  unfold tokenItems
  set k := T.length
  have hfl_b : ∀ bs : List ℕ,
      ((bs.flatMap fun b ↦ (List.range q).flatMap fun idx ↦
        packItem q k 15 0 (b * q + idx) 2 ::
          List.replicate (countCoord b T idx - 1)
            (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1)) : List ℕ) :
        Multiset ℕ) =
      (bs.map fun b ↦ ∑ idx : Fin q,
        (({packItem q k 15 0 (b * q + idx.1) 2} : Multiset ℕ) +
          Multiset.replicate (countCoord b T idx.1 - 1)
            (packItem q k 15 0 (b * q + idx.1) (if b == 2 then 4 else 1)))).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b rest ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
      congr 1
      have hfl_i : ∀ is : List ℕ,
          ((is.flatMap fun idx ↦
            packItem q k 15 0 (b * q + idx) 2 ::
              List.replicate (countCoord b T idx - 1)
                (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1)) : List ℕ) :
            Multiset ℕ) =
          (is.map fun idx ↦
            (({packItem q k 15 0 (b * q + idx) 2} : Multiset ℕ) +
              Multiset.replicate (countCoord b T idx - 1)
                (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1)))).sum := by
        intro is
        induction is with
        | nil => simp
        | cons idx rs ih2 =>
          rw [List.flatMap_cons, ← Multiset.coe_add, ih2, List.map_cons, List.sum_cons]
          congr 1
      rw [hfl_i]
      have hmap_q : (List.range q).map
          (fun idx ↦ (({packItem q k 15 0 (b * q + idx) 2} : Multiset ℕ) +
            Multiset.replicate (countCoord b T idx - 1)
              (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1)))) =
          (List.finRange q).map fun idx : Fin q ↦
            (({packItem q k 15 0 (b * q + idx.1) 2} : Multiset ℕ) +
              Multiset.replicate (countCoord b T idx.1 - 1)
                (packItem q k 15 0 (b * q + idx.1) (if b == 2 then 4 else 1))) := by
        apply List.ext_getElem <;> simp
      rw [hmap_q, ← Fin.sum_univ_def]
  rw [hfl_b]
  have hmap_3 : (List.range 3).map
      (fun b ↦ ∑ idx : Fin q,
        (({packItem q k 15 0 (b * q + idx.1) 2} : Multiset ℕ) +
          Multiset.replicate (countCoord b T idx.1 - 1)
            (packItem q k 15 0 (b * q + idx.1) (if b == 2 then 4 else 1)))) =
      (List.finRange 3).map fun b : Fin 3 ↦ ∑ idx : Fin q,
        (({packItem q k 15 0 (b.1 * q + idx.1) 2} : Multiset ℕ) +
          Multiset.replicate (countCoord b.1 T idx.1 - 1)
            (packItem q k 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1))) := by
    apply List.ext_getElem <;> simp
  rw [hmap_3, ← Fin.sum_univ_def]

private theorem packItem_bounds {q k c4 c3 c2 c1 : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hc4 : c4 = 10 ∨ c4 = 11 ∨ c4 = 15) (hc3 : c3 < k) (hc2 : c2 < 3 * q) (hc1 : c1 ≤ 4) :
    targetB q k < 4 * packItem q k c4 c3 c2 c1 ∧ 2 * packItem q k c4 c3 c2 c1 < targetB q k := by
  unfold targetB packItem
  have hM : 0 < 640 * q * k := by positivity
  have hlow : c3 * (160 * q) + c2 * 16 + c1 < 640 * q * k := by
    have h1 : c3 * (160 * q) ≤ (k - 1) * (160 * q) := Nat.mul_le_mul_right _ (by omega)
    have h2 : c2 * 16 < (3 * q) * 16 := Nat.mul_lt_mul_of_pos_right hc2 (by omega)
    have h3 : (k - 1) * (160 * q) + 160 * q = k * (160 * q) := by
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    nlinarith
  have hBlow : (k - 1) * (160 * q) + (3 * q - 1) * 16 + 4 < 640 * q * k := by
    have h3 : (k - 1) * (160 * q) + 160 * q = k * (160 * q) := by
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    have h4 : (3 * q - 1) * 16 + 4 < 160 * q := by omega
    nlinarith
  rcases hc4 with rfl | rfl | rfl <;> constructor <;> nlinarith

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_countCoord {b : ℕ} {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hb : ∀ t ∈ T, tripleCoord b t < q) :
    ((List.range q).map fun idx ↦ countCoord b T idx).sum = T.length := by
  induction T with
  | nil => simp [countCoord]
  | cons tr rest ih =>
    have hhd : tripleCoord b tr < q := hb tr (List.mem_cons_self ..)
    have htl := ih fun t ht ↦ hb t (List.mem_cons_of_mem tr ht)
    have hsplit : ∀ l : List ℕ,
        (l.map fun idx ↦ countCoord b (tr :: rest) idx).sum =
        (l.map fun idx ↦ countCoord b rest idx).sum +
        (l.map fun idx ↦ if tripleCoord b tr == idx then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rs ih2 =>
        simp only [List.map_cons, List.sum_cons, ih2]
        simp only [countCoord, List.countP_cons]
        split_ifs <;> omega
    rw [hsplit, htl, List.length_cons]
    have hone :
        ((List.range q).map fun idx ↦ if tripleCoord b tr == idx then 1 else 0).sum = 1 := by
      have hfin : ((List.range q).map fun idx ↦ if tripleCoord b tr == idx then 1 else 0).sum =
          ∑ idx ∈ Finset.range q, if tripleCoord b tr = idx then 1 else 0 := by
        rw [← List.sum_toFinset _ List.nodup_range]
        refine Finset.sum_congr (by ext x; simp) fun x _ ↦ by simp
      rw [hfin, Finset.sum_ite_eq]
      simp [hhd]
    omega

private theorem sum_weighted_countCoord {b q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hb : ∀ t ∈ T, tripleCoord b t < q) :
    ((List.range q).map fun idx ↦ countCoord b T idx * (b * q + idx)).sum =
      (T.map fun tr ↦ b * q + tripleCoord b tr).sum := by
  induction T with
  | nil => simp [countCoord]
  | cons tr rest ih =>
    have hhd : tripleCoord b tr < q := hb tr (List.mem_cons_self ..)
    have htl := ih fun t ht ↦ hb t (List.mem_cons_of_mem tr ht)
    have hsplit : ∀ l : List ℕ,
        (l.map fun idx ↦ countCoord b (tr :: rest) idx * (b * q + idx)).sum =
        (l.map fun idx ↦ countCoord b rest idx * (b * q + idx)).sum +
        (l.map fun idx ↦ if tripleCoord b tr == idx then b * q + idx else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rs ih2 =>
        simp only [List.map_cons, List.sum_cons, ih2]
        simp only [countCoord, List.countP_cons]
        cases h : (tripleCoord b tr == a) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
    rw [hsplit, htl, List.map_cons, List.sum_cons]
    have hone :
        ((List.range q).map fun idx ↦ if tripleCoord b tr == idx then b * q + idx else 0).sum =
        b * q + tripleCoord b tr := by
      have hfin :
          ((List.range q).map fun idx ↦ if tripleCoord b tr == idx then b * q + idx else 0).sum =
          ∑ idx ∈ Finset.range q, if tripleCoord b tr = idx then b * q + idx else 0 := by
        rw [← List.sum_toFinset _ List.nodup_range]
        refine Finset.sum_congr (by ext x; simp) fun x _ ↦ by simp
      rw [hfin, Finset.sum_ite_eq]
      simp [hhd]
    omega

/-- `noThreePartitionInstance` has no 3-partition. -/
theorem noThreePartitionInstance_not_mem : noThreePartitionInstance ∉ ThreePartition := by
  rintro ⟨_, S, hS_sum, hS_spec⟩
  have heven : ∀ a ∈ (noThreePartitionInstance.items : Multiset ℕ), a % 2 = 0 := by
    intro a ha
    simp only [noThreePartitionInstance, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hS0_sub : ∀ a ∈ S ⟨0, by decide⟩, a % 2 = 0 := fun a ha ↦ by
    apply heven
    rw [← hS_sum]
    exact Multiset.mem_of_le (Finset.single_le_sum (f := S) (fun _ _ ↦ Multiset.zero_le _)
      (Finset.mem_univ _)) ha
  have hsum_even : ∀ m : Multiset ℕ, (∀ a ∈ m, a % 2 = 0) → m.sum % 2 = 0 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      rw [Multiset.sum_cons]
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
      omega
  have h0 := hsum_even (S ⟨0, by decide⟩) hS0_sub
  have h15 : (S ⟨0, by decide⟩).sum = 15 := (hS_spec ⟨0, by decide⟩).2
  omega

/-- Validity of the reduced `3-PARTITION` instance whenever `threeDMPreCheck` passes. -/
theorem threeDMToThreePartition_isValid {x : ThreeDMInstance}
    (hpre : threeDMPreCheck x = true) :
    (threeDMToThreePartition x).IsValid := by
  rcases threeDMPreCheck_iff.mp hpre with ⟨hq, hqk, htri, hcnt⟩
  simp only [threeDMToThreePartition, hpre, ↓reduceIte, threePartition_isValid_iff]
  set q := x.q
  set T := x.triples
  set k := T.length
  have hk : 0 < k := lt_of_lt_of_le hq hqk
  have hhb : ∀ b < 3, ∀ t ∈ T, tripleCoord b t < q := by
    intro b hb t ht
    have h := htri t ht
    interval_cases b <;> simp [tripleCoord, h]
  have hpin_len : (pinItems q k).length = 3 * k := by
    simp [pinItems, List.length_flatMap, List.sum_replicate, mul_comm]
  have hsock_len : (socketItems q T).length = 3 * k := by
    simp [socketItems, List.length_flatMap, List.sum_replicate, mul_comm, k]
  have htok_len : (tokenItems q T).length = 3 * k := by
    unfold tokenItems
    rw [List.length_flatMap]
    have hinner : ∀ b < 3,
        ((List.range q).flatMap fun idx ↦
          packItem q k 15 0 (b * q + idx) 2 ::
            List.replicate (countCoord b T idx - 1)
              (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1))).length = k := by
      intro b hb
      rw [List.length_flatMap]
      have hmap : ((List.range q).map fun idx ↦
          (packItem q k 15 0 (b * q + idx) 2 ::
            List.replicate (countCoord b T idx - 1)
              (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1))).length) =
          (List.range q).map fun idx ↦ countCoord b T idx := by
        refine List.map_congr_left fun idx hidx ↦ ?_
        have hidx' : idx < q := List.mem_range.mp hidx
        have hpos : 0 < countCoord b T idx := by
          have hc := hcnt idx hidx'
          interval_cases b <;> omega
        simp only [List.length_cons, List.length_replicate]
        omega
      rw [hmap, sum_countCoord (hhb b hb)]
    change (([0, 1, 2] : List ℕ).map fun b ↦
      ((List.range q).flatMap fun idx ↦
        packItem q k 15 0 (b * q + idx) 2 ::
          List.replicate (countCoord b T idx - 1)
            (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1))).length).sum = 3 * k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hinner 0 (by omega), hinner 1 (by omega), hinner 2 (by omega)]
    omega
  refine ⟨by omega, by simp only [List.length_append, hpin_len, hsock_len, htok_len]; omega, ?_, ?_⟩
  · -- Range check `B < 4 a ∧ 2 a < B` for every item.
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · simp only [pinItems, List.mem_flatMap, List.mem_range, List.mem_map] at ha
      rcases ha with ⟨t, ht, idx, hidx, rfl⟩
      exact packItem_bounds hq hk (Or.inl rfl) ht (by omega) (by omega)
    · simp only [socketItems, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨⟨tr, t⟩, hp, rfl | rfl | rfl⟩
      · have hm := List.mem_zipIdx hp
        have ht : t < k := by omega
        exact packItem_bounds hq hk (Or.inr (Or.inl rfl)) (by omega) (by omega) (by omega)
      · have hm := List.mem_zipIdx hp
        have ht : t < k := by omega
        exact packItem_bounds hq hk (Or.inr (Or.inl rfl)) (by omega) (by omega) (by omega)
      · have hm := List.mem_zipIdx hp
        have ht : t < k := by omega
        exact packItem_bounds hq hk (Or.inr (Or.inl rfl)) (by omega) (by omega) (by omega)
    · simp only [tokenItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_replicate] at ha
      rcases ha with ⟨b, hb, idx, hidx, rfl | ⟨_, rfl⟩⟩
      · have hbq : b * q + idx < 3 * q := by nlinarith
        exact packItem_bounds hq hk (Or.inr (Or.inr rfl)) hk hbq (by omega)
      · have hbq : b * q + idx < 3 * q := by nlinarith
        exact packItem_bounds hq hk (Or.inr (Or.inr rfl)) hk hbq (by split_ifs <;> omega)
  · -- Total sum `(pinItems ++ socketItems ++ tokenItems).sum = 3 * k * targetB q k`.
    rw [List.sum_append, List.sum_append]
    -- Sum of Pins:
    have hpin_sum : (pinItems q k).sum =
        3 * k * (10 * (640 * q * k)) +
        3 * ((List.range k).sum) * (160 * q) + 3 * k := by
      unfold pinItems
      rw [list_sum_flatMap]
      have hinner : ∀ l : List ℕ,
          (l.map fun t ↦ ((List.range 3).map fun a ↦ packItem q k 10 t 0 a).sum).sum =
          3 * l.length * (10 * (640 * q * k)) + 3 * l.sum * (160 * q) + 3 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons t rest ih =>
          have h3 : ((List.range 3).map fun a ↦ packItem q k 10 t 0 a).sum =
              3 * (10 * (640 * q * k)) + 3 * t * (160 * q) + 3 := by
            change (([0, 1, 2] : List ℕ).map fun a ↦ packItem q k 10 t 0 a).sum = _
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, packItem]
            ring
          simp only [List.map_cons, List.sum_cons, List.length_cons, h3, ih]
          ring
      simpa [List.length_range] using hinner (List.range k)
    -- Sum of Sockets + elem sums:
    let elemSum : ℕ :=
      (T.map fun tr ↦ tr.1).sum + (T.map fun tr ↦ q + tr.2.1).sum +
      (T.map fun tr ↦ 2 * q + tr.2.2).sum
    have hsock_sum : (socketItems q T).sum + elemSum * 16 =
        3 * k * (11 * (640 * q * k)) +
        3 * ((List.range k).map fun t ↦ k - 1 - t).sum * (160 * q) +
        3 * k * (3 * q - 1) * 16 + 3 * k := by
      unfold socketItems
      rw [list_sum_flatMap]
      let sock3 : (ℕ × ℕ × ℕ) × ℕ → ℕ := fun p ↦
        ([packItem q k 11 (k - 1 - p.2) (3 * q - 1 - p.1.1) 2,
          packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (q + p.1.2.1)) 1,
          packItem q k 11 (k - 1 - p.2) (3 * q - 1 - (2 * q + p.1.2.2)) 0] : List ℕ).sum
      have hgen : ∀ (l : List ((ℕ × ℕ × ℕ) × ℕ)),
          (∀ p ∈ l, p.1.1 < q ∧ p.1.2.1 < q ∧ p.1.2.2 < q) →
          (l.map sock3).sum +
          ((l.map fun p ↦ p.1.1).sum + (l.map fun p ↦ q + p.1.2.1).sum +
            (l.map fun p ↦ 2 * q + p.1.2.2).sum) * 16 =
          3 * l.length * (11 * (640 * q * k)) +
          3 * (l.map fun p ↦ k - 1 - p.2).sum * (160 * q) +
          3 * l.length * (3 * q - 1) * 16 + 3 * l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hbd
          have hhd := hbd hd (List.mem_cons_self ..)
          have htl := ih fun p hp ↦ hbd p (List.mem_cons_of_mem hd hp)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hhd_pack :
              sock3 hd + (hd.1.1 + (q + hd.1.2.1) + (2 * q + hd.1.2.2)) * 16 =
              3 * (11 * (640 * q * k)) + 3 * (k - 1 - hd.2) * (160 * q) +
              3 * (3 * q - 1) * 16 + 3 := by
            simp only [sock3, List.sum_cons, List.sum_nil, add_zero, packItem]
            have hsum16 :
                ((3 * q - 1 - hd.1.1) * 16 + (3 * q - 1 - (q + hd.1.2.1)) * 16 +
                  (3 * q - 1 - (2 * q + hd.1.2.2)) * 16) +
                (hd.1.1 + (q + hd.1.2.1) + (2 * q + hd.1.2.2)) * 16 = 3 * (3 * q - 1) * 16 := by
              omega
            linarith
          linarith
      have hzip_bd : ∀ p ∈ T.zipIdx, p.1.1 < q ∧ p.1.2.1 < q ∧ p.1.2.2 < q := by
        intro p hp
        have hm := List.mem_zipIdx hp
        have hmem : p.1 ∈ T := by simp [hm.2]
        exact htri p.1 hmem
      have hres := hgen T.zipIdx hzip_bd
      have hzip_fst : T.zipIdx.map Prod.fst = T := by
        apply List.ext_getElem <;> simp
      have hmap1 : (T.zipIdx.map fun p ↦ p.1.1) = T.map fun tr ↦ tr.1 := by
        conv_rhs => rw [← hzip_fst, List.map_map]
        rfl
      have hmap2 : (T.zipIdx.map fun p ↦ q + p.1.2.1) = T.map fun tr ↦ q + tr.2.1 := by
        conv_rhs => rw [← hzip_fst, List.map_map]
        rfl
      have hmap3 : (T.zipIdx.map fun p ↦ 2 * q + p.1.2.2) = T.map fun tr ↦ 2 * q + tr.2.2 := by
        conv_rhs => rw [← hzip_fst, List.map_map]
        rfl
      have hmap_idx :
          (T.zipIdx.map fun p ↦ k - 1 - p.2) = (List.range k).map fun t ↦ k - 1 - t := by
        have h2 : T.zipIdx.map Prod.snd = List.range k := by
          apply List.ext_getElem
          · simp [k]
          · intro i hi1 hi2; simp
        rw [← h2, List.map_map]; rfl
      have hlen_zip : T.zipIdx.length = k := by simp [k]
      rw [hmap1, hmap2, hmap3, hmap_idx, hlen_zip] at hres
      exact hres
    -- Sum of Tokens:
    have htok_sum : (tokenItems q T).sum =
        3 * k * (15 * (640 * q * k)) + elemSum * 16 + 6 * k := by
      unfold tokenItems
      rw [list_sum_flatMap]
      have hblock : ∀ b < 3,
          ((List.range q).flatMap fun idx ↦
            packItem q k 15 0 (b * q + idx) 2 ::
              List.replicate (countCoord b T idx - 1)
                (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1))).sum =
          k * (15 * (640 * q * k)) + (T.map fun tr ↦ b * q + tripleCoord b tr).sum * 16 +
          (2 * q + (k - q) * (if b == 2 then 4 else 1)) := by
        intro b hb
        rw [list_sum_flatMap]
        set dp := if b == 2 then 4 else 1
        let tokRow : ℕ → ℕ := fun idx ↦
          (packItem q k 15 0 (b * q + idx) 2 ::
            List.replicate (countCoord b T idx - 1)
              (packItem q k 15 0 (b * q + idx) dp)).sum
        have hstep : ∀ l : List ℕ, (∀ idx ∈ l, 0 < countCoord b T idx) →
            (l.map tokRow).sum =
            (l.map fun idx ↦ countCoord b T idx).sum * (15 * (640 * q * k)) +
            (l.map fun idx ↦ countCoord b T idx * (b * q + idx)).sum * 16 +
            2 * l.length + ((l.map fun idx ↦ countCoord b T idx).sum - l.length) * dp := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a rs ih =>
            intro hpos
            have ha := hpos a (List.mem_cons_self ..)
            have hrs := ih fun idx hi ↦ hpos idx (List.mem_cons_of_mem a hi)
            have hlen_le_cnt : ∀ m : List ℕ, (∀ idx ∈ m, 0 < countCoord b T idx) →
                m.length ≤ (m.map fun idx ↦ countCoord b T idx).sum := by
              intro m
              induction m with
              | nil => intro _; simp
              | cons r rest ih2 =>
                intro hm_pos
                have hr := hm_pos r (List.mem_cons_self ..)
                have hrest := ih2 fun idx hi ↦ hm_pos idx (List.mem_cons_of_mem r hi)
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                omega
            have hge_rs : rs.length ≤ (rs.map fun idx ↦ countCoord b T idx).sum :=
              hlen_le_cnt rs fun idx hi ↦ hpos idx (List.mem_cons_of_mem a hi)
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hhd_tok :
                tokRow a =
                countCoord b T a * (15 * (640 * q * k)) +
                countCoord b T a * (b * q + a) * 16 + 2 + (countCoord b T a - 1) * dp := by
              simp only [tokRow, List.sum_cons, List.sum_replicate, smul_eq_mul, packItem]
              cases hca : countCoord b T a with
              | zero => omega
              | succ c' => simp only [Nat.add_sub_cancel]; ring
            have hsub_tot :
                countCoord b T a + (rs.map fun idx ↦ countCoord b T idx).sum - (rs.length + 1) =
                (countCoord b T a - 1) +
                ((rs.map fun idx ↦ countCoord b T idx).sum - rs.length) := by
              omega
            rw [hhd_tok, hsub_tot, add_mul, add_mul, add_mul]
            linarith
        have hpos_r : ∀ idx ∈ List.range q, 0 < countCoord b T idx := fun idx hidx ↦ by
          have hc := hcnt idx (List.mem_range.mp hidx)
          interval_cases b <;> omega
        have hres := hstep (List.range q) hpos_r
        rw [List.length_range, sum_countCoord (hhb b hb),
          sum_weighted_countCoord (hhb b hb)] at hres
        linarith
      change (([0, 1, 2] : List ℕ).map fun b ↦
        ((List.range q).flatMap fun idx ↦
          packItem q k 15 0 (b * q + idx) 2 ::
            List.replicate (countCoord b T idx - 1)
              (packItem q k 15 0 (b * q + idx) (if b == 2 then 4 else 1))).sum).sum = _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hblock 0 (by omega), hblock 1 (by omega), hblock 2 (by omega)]
      have hb0 : (0 == 2) = false := rfl
      have hb1 : (1 == 2) = false := rfl
      simp only [hb0, hb1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        zero_mul, one_mul, zero_add]
      have ht0 : (T.map fun tr ↦ tripleCoord 0 tr) = T.map fun tr ↦ tr.1 :=
        List.map_congr_left fun _ _ ↦ by simp [tripleCoord]
      have ht1 : (T.map fun tr ↦ q + tripleCoord 1 tr) = T.map fun tr ↦ q + tr.2.1 :=
        List.map_congr_left fun _ _ ↦ by simp [tripleCoord]
      have ht2 : (T.map fun tr ↦ 2 * q + tripleCoord 2 tr) = T.map fun tr ↦ 2 * q + tr.2.2 :=
        List.map_congr_left fun _ _ ↦ by simp [tripleCoord]
      rw [ht0, ht1, ht2]
      have hkq : 6 * q + 6 * (k - q) = 6 * k := by omega
      dsimp only [elemSum]
      linarith
    -- Combine `range` + reversed `range` sum: `∑ t + ∑ (k - 1 - t) = k * (k - 1)`.
    have hrange_pair :
        (List.range k).sum + ((List.range k).map fun t ↦ k - 1 - t).sum = k * (k - 1) := by
      have hgen : ∀ l : List ℕ, (∀ t ∈ l, t ≤ k - 1) →
          l.sum + (l.map fun t ↦ k - 1 - t).sum = l.length * (k - 1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro h
          have ha := h a (List.mem_cons_self ..)
          have hr := ih fun t ht ↦ h t (List.mem_cons_of_mem a ht)
          simp only [List.sum_cons, List.map_cons, List.length_cons]
          have : (rest.length + 1) * (k - 1) = rest.length * (k - 1) + (k - 1) := by ring
          omega
      simpa [List.length_range] using hgen (List.range k) fun t ht ↦ by
        have := List.mem_range.mp ht; omega
    have hpair_mul :
        3 * (List.range k).sum * (160 * q) +
        3 * ((List.range k).map fun t ↦ k - 1 - t).sum * (160 * q) =
        3 * k * ((k - 1) * (160 * q)) := by
      calc 3 * (List.range k).sum * (160 * q) +
            3 * ((List.range k).map fun t ↦ k - 1 - t).sum * (160 * q)
          = 3 * ((List.range k).sum + ((List.range k).map fun t ↦ k - 1 - t).sum) * (160 * q) := by
            ring
        _ = 3 * (k * (k - 1)) * (160 * q) := by rw [hrange_pair]
        _ = 3 * k * ((k - 1) * (160 * q)) := by ring
    unfold targetB packItem
    linarith

/-! ### Polynomial-time computability of `threeDMToThreePartition` -/

@[local fun_prop]
private theorem computableInPolyTime_tripleCoord :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ tripleCoord p.1 p.2)
      (encPair encUnary encTripleUnary) encUnary := by
  unfold tripleCoord
  have hb : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.1)
      (encPair encUnary encTripleUnary) encUnary := fst _ _
  have h1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.2.1)
      (encPair encUnary encTripleUnary) encUnary :=
    computableInPolyTime_triple_fst.comp (snd _ _)
  have h2 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.2.2.1)
      (encPair encUnary encTripleUnary) encUnary :=
    computableInPolyTime_triple_snd_fst.comp (snd _ _)
  have h3 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.2.2.2)
      (encPair encUnary encTripleUnary) encUnary :=
    computableInPolyTime_triple_snd_snd.comp (snd _ _)
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_countCoord :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦ countCoord p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encTripleUnary)) encUnary) encUnary := by
  unfold countCoord
  refine countPWithInput ((snd _ _).comp (fst _ _)) ?_
  have hb : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ) ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary (encList encTripleUnary)) encUnary) encTripleUnary)
      encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have htr : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ) ↦ q.2)
      (encPair (encPair (encPair encUnary (encList encTripleUnary)) encUnary) encTripleUnary)
      encTripleUnary := snd _ _
  have hidx : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ) ↦ q.1.2)
      (encPair (encPair (encPair encUnary (encList encTripleUnary)) encUnary) encTripleUnary)
      encUnary := (snd _ _).comp (fst _ _)
  exact unary_beq (computableInPolyTime_tripleCoord.comp (hb.prod htr)) hidx

private theorem computableInPolyTime_and {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun a ↦ f a && g a) encIn encBool := by
  have hite : ComputableInPolyTime (fun a ↦ if f a then g a else false) encIn encBool := by
    fun_prop
  have hfun : (fun a ↦ f a && g a) = (fun a ↦ if f a then g a else false) :=
    funext fun a ↦ by cases f a <;> rfl
  exact hfun ▸ hite

private theorem computableInPolyTime_not {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a ↦ !f a) encIn encBool := by
  have hite : ComputableInPolyTime (fun a ↦ if f a then false else true) encIn encBool := by
    fun_prop
  have hfun : (fun a ↦ !f a) = (fun a ↦ if f a then false else true) :=
    funext fun a ↦ by cases f a <;> rfl
  exact hfun ▸ hite

@[local fun_prop]
private theorem computableInPolyTime_threeDMPreCheck :
    ComputableInPolyTime threeDMPreCheck encThreeDMUnary encBool := by
  unfold threeDMPreCheck
  have hq := computableInPolyTime_threeDM_q
  have hT := computableInPolyTime_threeDM_triples
  have hk : ComputableInPolyTime (fun x : ThreeDMInstance ↦ x.triples.length)
      encThreeDMUnary encUnary := (length encTripleUnary).comp hT
  have h1 : ComputableInPolyTime (fun x : ThreeDMInstance ↦ !(x.q == 0))
      encThreeDMUnary encBool := computableInPolyTime_not (unary_beq hq (const 0))
  have h2 : ComputableInPolyTime (fun x : ThreeDMInstance ↦ x.q - x.triples.length == 0)
      encThreeDMUnary encBool := unary_beq (unary_sub' hq hk) (const 0)
  have h3 : ComputableInPolyTime
      (fun x : ThreeDMInstance ↦ x.triples.all fun t ↦
        (t.1 + 1 - x.q == 0) && (t.2.1 + 1 - x.q == 0) && (t.2.2 + 1 - x.q == 0))
      encThreeDMUnary encBool := by
    refine allWithInput hT ?_
    have hq' : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.1.q)
        (encPair encThreeDMUnary encTripleUnary) encUnary := hq.comp (fst _ _)
    have ht1 : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.1)
        (encPair encThreeDMUnary encTripleUnary) encUnary :=
      (fst encUnary (encPair encUnary encUnary)).comp (snd _ _)
    have ht2 : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.2.1)
        (encPair encThreeDMUnary encTripleUnary) encUnary :=
      (fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd _ _))
    have ht3 : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.2.2)
        (encPair encThreeDMUnary encTripleUnary) encUnary :=
      (snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd _ _))
    have hb1 : ComputableInPolyTime
        (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.1 + 1 - p.1.q == 0)
        (encPair encThreeDMUnary encTripleUnary) encBool :=
      unary_beq (unary_sub' (unary_add' ht1 (const 1)) hq') (const 0)
    have hb2 : ComputableInPolyTime
        (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.2.1 + 1 - p.1.q == 0)
        (encPair encThreeDMUnary encTripleUnary) encBool :=
      unary_beq (unary_sub' (unary_add' ht2 (const 1)) hq') (const 0)
    have hb3 : ComputableInPolyTime
        (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) ↦ p.2.2.2 + 1 - p.1.q == 0)
        (encPair encThreeDMUnary encTripleUnary) encBool :=
      unary_beq (unary_sub' (unary_add' ht3 (const 1)) hq') (const 0)
    exact computableInPolyTime_and (computableInPolyTime_and hb1 hb2) hb3
  have h4 : ComputableInPolyTime
      (fun x : ThreeDMInstance ↦ (List.range x.q).all fun idx ↦
        !(countCoord 0 x.triples idx == 0) &&
        !(countCoord 1 x.triples idx == 0) &&
        !(countCoord 2 x.triples idx == 0))
      encThreeDMUnary encBool := by
    refine allWithInput (range.comp hq) ?_
    have hT' : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ p.1.triples)
        (encPair encThreeDMUnary encUnary) (encList encTripleUnary) := hT.comp (fst _ _)
    have hi' : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ p.2)
        (encPair encThreeDMUnary encUnary) encUnary := snd _ _
    have hc0 : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ countCoord 0 p.1.triples p.2)
        (encPair encThreeDMUnary encUnary) encUnary :=
      computableInPolyTime_countCoord.comp (((const 0).prod hT').prod hi')
    have hc1 : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ countCoord 1 p.1.triples p.2)
        (encPair encThreeDMUnary encUnary) encUnary :=
      computableInPolyTime_countCoord.comp (((const 1).prod hT').prod hi')
    have hc2 : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ countCoord 2 p.1.triples p.2)
        (encPair encThreeDMUnary encUnary) encUnary :=
      computableInPolyTime_countCoord.comp (((const 2).prod hT').prod hi')
    exact computableInPolyTime_and
      (computableInPolyTime_and
        (computableInPolyTime_not (unary_beq hc0 (const 0)))
        (computableInPolyTime_not (unary_beq hc1 (const 0))))
      (computableInPolyTime_not (unary_beq hc2 (const 0)))
  exact computableInPolyTime_and (computableInPolyTime_and (computableInPolyTime_and h1 h2) h3) h4

private theorem computableInPolyTime_packItem' {α : Type} {encIn : α ↪ List Bool}
    {q k c4 c3 c2 c1 : α → ℕ}
    (hq : ComputableInPolyTime q encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hc4 : ComputableInPolyTime c4 encIn encUnary) (hc3 : ComputableInPolyTime c3 encIn encUnary)
    (hc2 : ComputableInPolyTime c2 encIn encUnary) (hc1 : ComputableInPolyTime c1 encIn encUnary) :
    ComputableInPolyTime (fun a ↦ packItem (q a) (k a) (c4 a) (c3 a) (c2 a) (c1 a))
      encIn encUnary := by
  unfold packItem
  fun_prop

/-- The reduction `threeDMToThreePartition` is computable in polynomial time (unary to unary). -/
theorem computableInPolyTime_threeDMToThreePartition :
    ComputableInPolyTime threeDMToThreePartition encThreeDMUnary encThreePartitionUnary := by
  unfold threeDMToThreePartition
  have hq := computableInPolyTime_threeDM_q
  have hT := computableInPolyTime_threeDM_triples
  have hk : ComputableInPolyTime (fun x : ThreeDMInstance ↦ x.triples.length)
      encThreeDMUnary encUnary := (length encTripleUnary).comp hT
  have h3k : ComputableInPolyTime (fun x : ThreeDMInstance ↦ 3 * x.triples.length)
      encThreeDMUnary encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun x : ThreeDMInstance ↦ targetB x.q x.triples.length)
      encThreeDMUnary encUnary := by
    unfold targetB
    exact computableInPolyTime_packItem' hq hk (const 36) (by fun_prop) (by fun_prop) (const 4)
  have hpins : ComputableInPolyTime (fun x : ThreeDMInstance ↦ pinItems x.q x.triples.length)
      encThreeDMUnary (encList encUnary) := by
    unfold pinItems
    refine flatMapWithInput (range.comp hk) ?_
    refine mapWithInput (encA := encUnary) (const (List.range 3)) ?_
    have hq' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.1.q)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      hq.comp ((fst _ _).comp (fst _ _))
    have hk' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.1.triples.length)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      hk.comp ((fst _ _).comp (fst _ _))
    have ht' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have ha' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary := snd _ _
    exact computableInPolyTime_packItem' hq' hk' (const 10) ht' (const 0) ha'
  have hsocks : ComputableInPolyTime (fun x : ThreeDMInstance ↦ socketItems x.q x.triples)
      encThreeDMUnary (encList encUnary) := by
    unfold socketItems
    have hzip : ComputableInPolyTime (fun x : ThreeDMInstance ↦ x.triples.zipIdx)
        encThreeDMUnary (encList (encPair encTripleUnary encUnary)) :=
      (zipIdx encTripleUnary).comp hT
    refine flatMapWithInput hzip ?_
    have hq' : ComputableInPolyTime (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.1.q)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := hq.comp (fst _ _)
    have hk' : ComputableInPolyTime
        (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.1.triples.length)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := hk.comp (fst _ _)
    have ht' : ComputableInPolyTime (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2.2)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary :=
      (snd encTripleUnary encUnary).comp (snd _ _)
    have htr1 : ComputableInPolyTime (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2.1.1)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary :=
      (fst encUnary (encPair encUnary encUnary)).comp
        ((fst encTripleUnary encUnary).comp (snd _ _))
    have htr2 : ComputableInPolyTime (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2.1.2.1)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary :=
      (fst encUnary encUnary).comp
        ((snd encUnary (encPair encUnary encUnary)).comp
          ((fst encTripleUnary encUnary).comp (snd _ _)))
    have htr3 : ComputableInPolyTime (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2.1.2.2)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary :=
      (snd encUnary encUnary).comp
        ((snd encUnary (encPair encUnary encUnary)).comp
          ((fst encTripleUnary encUnary).comp (snd _ _)))
    have hc3 : ComputableInPolyTime
        (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.1.triples.length - 1 - p.2.2)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := by fun_prop
    have hc2_0 : ComputableInPolyTime
        (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ 3 * p.1.q - 1 - p.2.1.1)
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := by fun_prop
    have hc2_1 : ComputableInPolyTime
        (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ 3 * p.1.q - 1 - (p.1.q + p.2.1.2.1))
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := by fun_prop
    have hc2_2 : ComputableInPolyTime
        (fun p : ThreeDMInstance × ((ℕ × ℕ × ℕ) × ℕ) ↦ 3 * p.1.q - 1 - (2 * p.1.q + p.2.1.2.2))
        (encPair encThreeDMUnary (encPair encTripleUnary encUnary)) encUnary := by fun_prop
    have hs0 := computableInPolyTime_packItem' hq' hk' (const 11) hc3 hc2_0 (const 2)
    have hs1 := computableInPolyTime_packItem' hq' hk' (const 11) hc3 hc2_1 (const 1)
    have hs2 := computableInPolyTime_packItem' hq' hk' (const 11) hc3 hc2_2 (const 0)
    exact cons' hs0 (cons' hs1 (cons' hs2 (const [])))
  have htoks : ComputableInPolyTime (fun x : ThreeDMInstance ↦ tokenItems x.q x.triples)
      encThreeDMUnary (encList encUnary) := by
    unfold tokenItems
    refine flatMapWithInput (encA := encUnary) (const (List.range 3)) ?_
    have hrq : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ ↦ List.range p.1.q)
        (encPair encThreeDMUnary encUnary) (encList encUnary) := range.comp (hq.comp (fst _ _))
    refine flatMapWithInput hrq ?_
    have hq' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.1.q)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      hq.comp ((fst _ _).comp (fst _ _))
    have hT' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.1.triples)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) (encList encTripleUnary) :=
      hT.comp ((fst _ _).comp (fst _ _))
    have hk' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.1.triples.length)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      hk.comp ((fst _ _).comp (fst _ _))
    have hb' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hi' : ComputableInPolyTime (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary := snd _ _
    have hc' : ComputableInPolyTime
        (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ countCoord p.1.2 p.1.1.triples p.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary :=
      computableInPolyTime_countCoord.comp ((hb'.prod hT').prod hi')
    have helem : ComputableInPolyTime
        (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ p.1.2 * p.1.1.q + p.2)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary := by fun_prop
    have hdp : ComputableInPolyTime
        (fun p : (ThreeDMInstance × ℕ) × ℕ ↦ if p.1.2 == 2 then 4 else 1)
        (encPair (encPair encThreeDMUnary encUnary) encUnary) encUnary := by fun_prop
    have hreal := computableInPolyTime_packItem' hq' hk' (const 15) (const 0) helem (const 2)
    have hdummy := computableInPolyTime_packItem' hq' hk' (const 15) (const 0) helem hdp
    have hrep : ComputableInPolyTime
        (fun p : (ThreeDMInstance × ℕ) × ℕ ↦
          List.replicate (countCoord p.1.2 p.1.1.triples p.2 - 1)
            (packItem p.1.1.q p.1.1.triples.length 15 0 (p.1.2 * p.1.1.q + p.2)
              (if p.1.2 == 2 then 4 else 1)))
        (encPair (encPair encThreeDMUnary encUnary) encUnary) (encList encUnary) :=
      replicate (by fun_prop) hdummy
    exact cons' hreal hrep
  have hall : ComputableInPolyTime
      (fun x : ThreeDMInstance ↦
        pinItems x.q x.triples.length ++ socketItems x.q x.triples ++ tokenItems x.q x.triples)
      encThreeDMUnary (encList encUnary) :=
    listAppend' (listAppend' hpins hsocks) htoks
  have hmain := computableInPolyTime_threePart_mk h3k hB hall
  have hpre := computableInPolyTime_threeDMPreCheck
  have hno : ComputableInPolyTime (fun _ : ThreeDMInstance ↦ noThreePartitionInstance)
      encThreeDMUnary encThreePartitionUnary := const noThreePartitionInstance
  change ComputableInPolyTime
    (fun x : ThreeDMInstance ↦
      if threeDMPreCheck x = true then
        ThreePartitionInstance.mk (3 * x.triples.length) (targetB x.q x.triples.length)
          (pinItems x.q x.triples.length ++ socketItems x.q x.triples ++ tokenItems x.q x.triples)
      else noThreePartitionInstance)
    encThreeDMUnary encThreePartitionUnary
  fun_prop

end Papers.arxiv_2209_12869
