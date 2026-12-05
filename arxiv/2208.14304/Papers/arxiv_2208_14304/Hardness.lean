module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Jana, Partha Sarathi Mandal,
   "Approximation Algorithms for Drone Delivery Packing Problem", arXiv:2208.14304,
   https://arxiv.org/abs/2208.14304. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BinPacking.Basic
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2208_14304.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness and ILP Formulation of DDP

This module formalizes Section 3 of Saswata Jana and Partha Sarathi
Mandal, *Approximation Algorithms for Drone Delivery Packing Problem* (`arXiv:2208.14304`):

1. **Theorem 1 (, `main.tex:208-222`)**: DDP is `NP`-hard, proved by the
   polynomial-time many-one reduction `BP ≤_P DDP` from the bin-packing decision problem (with
   interval assignment `I_j = [2j, 2j + 1]`), where bin packing is itself shown `NP`-hard via
   polynomial-time reduction from `Cslib.Complexity.Partition`.
2. **Section 3.1 ILP Formulation (`main.tex:223-257`, Eqs. (1)–(7))**: binary integer linear
   program `(y_i, x_{ij}) ∈ {0, 1}` and exact equivalence between its minimum objective value and
   `DDPInstance.opt`.

## Main definitions

* `Papers.arxiv_2208_14304.BPInstance`, `encBPInstance`, `BinPackingDecision`: binary-encoded
  bin-packing decision problem with strictly positive item sizes `0 < s_j ≤ b`.
* `Papers.arxiv_2208_14304.DDPDecisionInstance`, `encDDPDecisionInstance`, `DDPDecision`:
  binary-encoded DDP decision problem linked directly to `DDPInstance.HasFeasibleSchedule`.
* `Papers.arxiv_2208_14304.bpToDDP`: the paper's polynomial-time reduction `I_j = [2j, 2j+1]`.
* `Papers.arxiv_2208_14304.IsILPFeasible`, `ilpObjective`: the ILP formulation of Section 3.1.

## Main results

* `Papers.arxiv_2208_14304.polyTimeReducible_partition_BP`: `Partition ≤_P BP`.
* `Papers.arxiv_2208_14304.binPacking_npHard`: `BinPackingDecision` is `NP`-hard.
* `Papers.arxiv_2208_14304.polyTimeReducible_BP_DDP`: `BP ≤_P DDP` (`main.tex:221`).
* `Papers.arxiv_2208_14304.ddp_npHard`: **Theorem 1** — DDP is `NP`-hard.
* `Papers.arxiv_2208_14304.ilpOpt_eq_ddpOpt`: exact equivalence of the Section 3.1 ILP and
  `DDPInstance.opt`.
-/

public section

namespace Papers.arxiv_2208_14304

open Cslib.Algorithms.Lean.BinPacking Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-! ### 1. Bin-Packing Decision Problem and Hardness from `Partition` -/

/-- A binary-encoded bin-packing decision instance `(sizes, capacity, maxBins)`. -/
@[ext]
structure BPInstance where
  /-- Item sizes `s_1, ..., s_n`. -/
  sizes : List ℕ
  /-- Identical capacity `b` of each bin. -/
  capacity : ℕ
  /-- Target upper bound `m` on the number of bins. -/
  maxBins : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `BPInstance` via `Turing.MultiTapeTM.encPair`, `encList`, and
`encNat`. -/
def encBPInstance : BPInstance ↪ List Bool :=
  ⟨fun bp => encPair (encList encNat) (encPair encNat encNat)
      (bp.sizes, (bp.capacity, bp.maxBins)), by
    intro a b h
    have h' := (encPair (encList encNat) (encPair encNat encNat)).injective h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    exact BPInstance.ext h1 h2a h2b⟩

/-- Decision language for the **Bin-Packing Problem (BP)** (`main.tex:215-217`): positive capacity
`b > 0`, positive item sizes `0 < s_j ≤ b`, and existence of a valid packing into at most
`maxBins` bins (using `Cslib.Algorithms.Lean.BinPacking.IsPacking`). -/
def BinPackingDecision : Set BPInstance :=
  {bp | 0 < bp.capacity ∧ (∀ s ∈ bp.sizes, 0 < s ∧ s ≤ bp.capacity) ∧
    ∃ bins : List (List ℕ), IsPacking bp.capacity bp.sizes bins ∧ bins.length ≤ bp.maxBins}

/-- Membership characterization for `BinPackingDecision`. -/
theorem mem_binPackingDecision_iff (bp : BPInstance) :
    bp ∈ BinPackingDecision ↔
      0 < bp.capacity ∧ (∀ s ∈ bp.sizes, 0 < s ∧ s ≤ bp.capacity) ∧
        ∃ bins : List (List ℕ), IsPacking bp.capacity bp.sizes bins ∧ bins.length ≤ bp.maxBins := by
  rfl

/-- Polynomial-time reduction from `Cslib.Complexity.Partition` to `BinPackingDecision`: strip
zero items, map empty positive-item lists to the trivial YES instance `([1], 1, 1)`, odd sums or
oversized items to the trivial NO instance `([1, 1], 1, 1)`, and otherwise ask whether the positive
items pack into `2` bins of capacity `sum / 2`. -/
def partitionToBP (l : List ℕ) : BPInstance :=
  let pos := l.filter fun a => decide (0 < a)
  if pos.isEmpty then
    ⟨[1], 1, 1⟩
  else if decide (pos.sum % 2 = 1) || pos.any (fun a => decide (pos.sum / 2 < a)) then
    ⟨[1, 1], 1, 1⟩
  else
    ⟨pos, pos.sum / 2, 2⟩

private theorem sum_filter_pos_eq (l : List ℕ) :
    (l.filter fun a => decide (0 < a)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := by omega
      subst ha0
      simpa using ih

private theorem mem_partition_iff_filter_pos (l : List ℕ) :
    l ∈ Partition ↔ l.filter (fun a => decide (0 < a)) ∈ Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, sum_filter_pos_eq]
  constructor
  · rintro ⟨s, hs, h2s⟩
    exact ⟨s.filter fun a => decide (0 < a), hs.filter _, by rw [sum_filter_pos_eq, h2s]⟩
  · rintro ⟨s, hs, h2s⟩
    exact ⟨s, hs.trans (List.filter_sublist), h2s⟩

/-- Correctness of the reduction `Partition → BinPackingDecision`. -/
theorem partitionToBP_mem_iff (l : List ℕ) :
    partitionToBP l ∈ BinPackingDecision ↔ l ∈ Partition := by
  rw [mem_partition_iff_filter_pos l]
  set pos := l.filter fun a => decide (0 < a)
  have hpos_mem : ∀ a ∈ pos, 0 < a := fun a ha => by
    have := (List.mem_filter.mp ha).2
    simpa using this
  have hdef : partitionToBP l =
      if pos.isEmpty then ⟨[1], 1, 1⟩
      else if decide (pos.sum % 2 = 1) || pos.any (fun a => decide (pos.sum / 2 < a)) then
        ⟨[1, 1], 1, 1⟩
      else ⟨pos, pos.sum / 2, 2⟩ := rfl
  rw [hdef]
  split_ifs with hemp hbad
  · have hnil : pos = [] := List.isEmpty_iff.mp hemp
    rw [hnil]
    simp only [BinPackingDecision, Set.mem_ofPred_eq]
    constructor
    · intro _
      exact mem_Partition_iff.mpr ⟨0, Multiset.zero_le _, by simp⟩
    · intro _
      refine ⟨by omega, fun s hs => by simp at hs; omega, [[1]], ?_, by simp⟩
      exact ⟨List.Perm.refl _, by simp⟩
  · simp only [BinPackingDecision, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, bins, hpack, hlen⟩
      have htot := hpack.sum_le_mul_length
      simp only [List.sum_cons, List.sum_nil, add_zero, one_mul] at htot
      omega
    · intro hpart
      obtain ⟨s, hs, h2s⟩ := mem_Partition_iff_sublist.mp hpart
      obtain ⟨t, ht⟩ := hs.exists_perm_append
      have hst : pos.sum = s.sum + t.sum := by rw [ht.sum_eq, List.sum_append]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
      rcases hbad with hodd | ⟨a, ha, hgt⟩
      · omega
      · rcases List.mem_append.mp (ht.mem_iff.mp ha) with has | hat
        · have := List.le_sum_of_mem has
          omega
        · have := List.le_sum_of_mem hat
          omega
  · have hnil : pos ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, not_or, not_exists,
      not_and, not_lt] at hbad
    obtain ⟨heven, hle⟩ := hbad
    have hsum_pos : 0 < pos.sum := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil pos hnil
      exact lt_of_lt_of_le (hpos_mem a ha) (List.le_sum_of_mem ha)
    have hhalf_pos : 0 < pos.sum / 2 := by omega
    simp only [BinPackingDecision, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, bins, hpack, hlen⟩
      have htot := hpack.sum_eq
      match bins, hlen with
      | [], _ =>
        simp only [List.map_nil, List.sum_nil] at htot
        omega
      | [b], _ =>
        have hb := hpack.sum_le b List.mem_cons_self
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at htot
        omega
      | [b₁, b₂], _ =>
        have hb₁ := hpack.sum_le b₁ List.mem_cons_self
        have hb₂ := hpack.sum_le b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at htot
        have hsub : b₁ <+~ pos :=
          (List.sublist_append_left b₁ b₂).subperm.trans (by simpa using hpack.perm.subperm)
        exact mem_Partition_iff.mpr ⟨b₁, Multiset.coe_le.mpr hsub, by rw [Multiset.sum_coe]; omega⟩
    · intro hpart
      obtain ⟨s, hs, h2s⟩ := mem_Partition_iff_sublist.mp hpart
      obtain ⟨t, ht⟩ := hs.exists_perm_append
      have hst : pos.sum = s.sum + t.sum := by rw [ht.sum_eq, List.sum_append]
      refine ⟨hhalf_pos, fun a ha => ⟨hpos_mem a ha, hle a ha⟩, [s, t], ?_, by simp⟩
      refine ⟨by simpa using ht.symm, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega

/-- `partitionToBP` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToBP :
    ComputableInPolyTime partitionToBP (encList encNat) encBPInstance := by
  let encRaw : List ℕ × (ℕ × ℕ) ↪ List Bool :=
    encPair (encList encNat) (encPair encNat encNat)
  have hpos : ComputableInPolyTime (fun l : List ℕ => l.filter fun a => decide (0 < a))
      (encList encNat) (encList encNat) :=
    filter binary_pos
  have hemp : ComputableInPolyTime (fun l : List ℕ => (l.filter fun a => decide (0 < a)).isEmpty)
      (encList encNat) encBool :=
    (listIsEmpty' encNat).comp hpos
  have hsum : ComputableInPolyTime (fun l : List ℕ => (l.filter fun a => decide (0 < a)).sum)
      (encList encNat) encNat :=
    binary_sum.comp hpos
  have hmod : ComputableInPolyTime
      (fun l : List ℕ => (l.filter fun a => decide (0 < a)).sum % 2)
      (encList encNat) encNat :=
    binary_mod' hsum (const 2)
  have hodd : ComputableInPolyTime
      (fun l : List ℕ => decide ((l.filter fun a => decide (0 < a)).sum % 2 = 1))
      (encList encNat) encBool := by
    have hbeq : ComputableInPolyTime
        (fun l : List ℕ => ((l.filter fun a => decide (0 < a)).sum % 2) == 1)
        (encList encNat) encBool := by fun_prop
    refine hbeq.of_enc_eq fun l => congrArg encBool ?_
    rw [Bool.eq_iff_iff]
    simp
  have hhalf : ComputableInPolyTime
      (fun l : List ℕ => (l.filter fun a => decide (0 < a)).sum / 2)
      (encList encNat) encNat :=
    binary_div' hsum (const 2)
  have hany : ComputableInPolyTime
      (fun l : List ℕ =>
        (l.filter fun a => decide (0 < a)).any fun a =>
          decide ((l.filter fun a => decide (0 < a)).sum / 2 < a))
      (encList encNat) encBool :=
    anyWithInput hpos (binary_lt' (hhalf.comp (fst (encList encNat) encNat))
      (snd (encList encNat) encNat))
  have hbad : ComputableInPolyTime
      (fun l : List ℕ =>
        decide ((l.filter fun a => decide (0 < a)).sum % 2 = 1) ||
          (l.filter fun a => decide (0 < a)).any fun a =>
            decide ((l.filter fun a => decide (0 < a)).sum / 2 < a))
      (encList encNat) encBool := by fun_prop
  have hgood : ComputableInPolyTime
      (fun l : List ℕ =>
        (l.filter fun a => decide (0 < a),
          ((l.filter fun a => decide (0 < a)).sum / 2, 2)))
      (encList encNat) encRaw :=
    hpos.prod (hhalf.prod (const 2))
  have hraw : ComputableInPolyTime
      (fun l : List ℕ =>
        if (l.filter fun a => decide (0 < a)).isEmpty then ([1], (1, 1))
        else if decide ((l.filter fun a => decide (0 < a)).sum % 2 = 1) ||
            (l.filter fun a => decide (0 < a)).any fun a =>
              decide ((l.filter fun a => decide (0 < a)).sum / 2 < a) then ([1, 1], (1, 1))
        else (l.filter fun a => decide (0 < a),
          ((l.filter fun a => decide (0 < a)).sum / 2, 2)))
      (encList encNat) encRaw :=
    hemp.ite (const ([1], (1, 1))) (hbad.ite (const ([1, 1], (1, 1))) hgood)
  refine hraw.of_enc_eq fun l => ?_
  simp only [encBPInstance, encRaw, partitionToBP]
  split_ifs <;> rfl

/-- `Partition` reduces to `BinPackingDecision` in polynomial time. -/
theorem polyTimeReducible_partition_BP :
    PolyTimeReducible (encList encNat) encBPInstance Partition BinPackingDecision :=
  ⟨partitionToBP, computableInPolyTime_partitionToBP,
    fun l => (partitionToBP_mem_iff l).symm⟩

/-- `BinPackingDecision` is `NP`-hard. -/
theorem binPacking_npHard : NPHard encBPInstance BinPackingDecision :=
  Partition_npHard.trans polyTimeReducible_partition_BP

/-! ### 2. DDP Decision Problem and Reduction `BP ≤_P DDP` (Theorem 1 ) -/

/-- A binary-encoded discrete DDP decision instance `(deliveries, budget, maxDrones)`. -/
@[ext]
structure DDPDecisionInstance where
  /-- List of discrete deliveries `(launch, rendezvous, cost)`. -/
  deliveries : List (Delivery ℕ ℕ)
  /-- Drone battery budget `B`. -/
  budget : ℕ
  /-- Target upper bound `m` on the number of drones. -/
  maxDrones : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of a single discrete delivery `Delivery ℕ ℕ`. -/
def encDeliveryNat : Delivery ℕ ℕ ↪ List Bool :=
  ⟨fun d => encPair (encPair encNat encNat) encNat ((d.launch, d.rendezvous), d.cost), by
    intro a b h
    have h' := (encPair (encPair encNat encNat) encNat).injective h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
    exact Delivery.ext h1a h1b h2⟩

/-- Binary encoding of `DDPDecisionInstance`. -/
def encDDPDecisionInstance : DDPDecisionInstance ↪ List Bool :=
  ⟨fun inst => encPair (encList encDeliveryNat) (encPair encNat encNat)
      (inst.deliveries, (inst.budget, inst.maxDrones)), by
    intro a b h
    have h' := (encPair (encList encDeliveryNat) (encPair encNat encNat)).injective h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    exact DDPDecisionInstance.ext h1 h2a h2b⟩

/-- Well-formedness predicate for a discrete `DDPDecisionInstance`: positive budget `0 < B`,
nonempty intervals `t_j^L ≤ t_j^R`, and delivery costs `0 < c_j ≤ B`. -/
def DDPDecisionInstance.IsWellFormed (d : DDPDecisionInstance) : Prop :=
  0 < d.budget ∧ ∀ x ∈ d.deliveries, x.launch ≤ x.rendezvous ∧ 0 < x.cost ∧ x.cost ≤ d.budget

/-- Convert a well-formed `DDPDecisionInstance` into a canonical `DDPInstance`. -/
def DDPDecisionInstance.toDDPInstance (d : DDPDecisionInstance) (h : d.IsWellFormed) :
    DDPInstance d.deliveries.length ℕ ℕ where
  deliveries j := d.deliveries[j]
  budget := d.budget
  budget_pos := h.1
  launch_le_rendezvous j := (h.2 d.deliveries[j] (List.getElem_mem j.isLt)).1
  cost_pos j := (h.2 d.deliveries[j] (List.getElem_mem j.isLt)).2.1
  cost_le_budget j := (h.2 d.deliveries[j] (List.getElem_mem j.isLt)).2.2

/-- The **DDP decision language**: well-formed instances admitting a feasible DDP schedule with
at most `maxDrones` drones. -/
def DDPDecision : Set DDPDecisionInstance :=
  {d | ∃ h : d.IsWellFormed, ∃ m ≤ d.maxDrones, (d.toDDPInstance h).HasFeasibleSchedule m}

/-- The paper's reduction from BP to DDP (`main.tex:219`): map item `j` (`1 ≤ j ≤ n`) of size
`s_j` to delivery interval `I_j = [2j, 2j + 1]` with cost `c_j = s_j`, budget `B = b`, and target
drone bound `maxDrones = maxBins`. -/
def bpToDDP (bp : BPInstance) : DDPDecisionInstance where
  deliveries := bp.sizes.zipIdx.map fun p =>
    ⟨2 * (p.2 + 1), 2 * (p.2 + 1) + 1, p.1⟩
  budget := bp.capacity
  maxDrones := bp.maxBins

private theorem exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁ ~ l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (_ + 1) ≃ Fin (_ + 1) :=
      { toFun := Fin.cases 0 fun k => (e k).succ
        invFun := Fin.cases 0 fun k => (e.symm k).succ
        left_inv := fun i => Fin.cases rfl (fun k => by simp) i
        right_inv := fun i => Fin.cases rfl (fun k => by simp) i }
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro k
      simpa [e'] using he k
  | swap a b l =>
    let z0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let z1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap z0 z1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · have hEq : (Equiv.swap z0 z1) (0 : Fin (l.length + 2)) = z1 :=
        Equiv.swap_apply_left z0 z1
      simp only [hEq]
      rfl
    · have hEq : (Equiv.swap z0 z1) (Fin.succ 0 : Fin (l.length + 2)) = z0 :=
        Equiv.swap_apply_right z0 z1
      simp only [hEq]
      rfl
    · have hne0 : k.succ.succ ≠ z0 := fun h => by
        have := congrArg Fin.val h; simp [z0] at this
      have hne1 : k.succ.succ ≠ z1 := fun h => by
        have := congrArg Fin.val h; simp [z1] at this
      have hEq : (Equiv.swap z0 z1) k.succ.succ = k.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp [hEq]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private theorem exists_flatten_equiv {α : Type*} (bins : List (List α)) :
    ∃ e : (Σ i : Fin bins.length, Fin bins[i].length) ≃ Fin bins.flatten.length,
      ∀ p, bins[p.1][p.2] = bins.flatten[e p] := by
  induction bins with
  | nil =>
    refine ⟨⟨fun p => Fin.elim0 p.1, fun i => Fin.elim0 i,
      fun p => Fin.elim0 p.1, fun i => Fin.elim0 i⟩, fun p => Fin.elim0 p.1⟩
  | cons b bs ih =>
    obtain ⟨e, he⟩ := ih
    let toF : (Σ i : Fin (b :: bs).length, Fin (b :: bs)[i].length) →
        Fin b.length ⊕ (Σ i : Fin bs.length, Fin bs[i].length) := fun p =>
      Fin.cases (motive := fun i => Fin (b :: bs)[i].length →
          Fin b.length ⊕ (Σ i : Fin bs.length, Fin bs[i].length))
        Sum.inl (fun i' r' => Sum.inr ⟨i', r'⟩) p.1 p.2
    let invF : Fin b.length ⊕ (Σ i : Fin bs.length, Fin bs[i].length) →
        (Σ i : Fin (b :: bs).length, Fin (b :: bs)[i].length) :=
      Sum.elim (fun r => ⟨0, r⟩) (fun p => ⟨p.1.succ, p.2⟩)
    let eSigma : (Σ i : Fin (b :: bs).length, Fin (b :: bs)[i].length) ≃
        Fin b.length ⊕ (Σ i : Fin bs.length, Fin bs[i].length) :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨i, r⟩ => Fin.cases (fun _ => rfl) (fun _ _ => rfl) i r
        right_inv := fun s => by cases s <;> rfl }
    let eAppend : Fin b.length ⊕ Fin bs.flatten.length ≃ Fin (b ++ bs.flatten).length :=
      finSumFinEquiv.trans (finCongr (List.length_append).symm)
    refine ⟨eSigma.trans ((Equiv.sumCongr (Equiv.refl _) e).trans eAppend), fun ⟨i, r⟩ => ?_⟩
    refine Fin.cases (motive := fun i => ∀ r : Fin (b :: bs)[i].length,
        (b :: bs)[i][r] = (b :: bs).flatten[(eSigma.trans
          ((Equiv.sumCongr (Equiv.refl _) e).trans eAppend)) ⟨i, r⟩]) ?_ ?_ i r
    · intro r'
      change b[r'.val] = (b ++ bs.flatten)[r'.val]
      exact (List.getElem_append_left r'.isLt).symm
    · intro i' r'
      have hge : b.length ≤ b.length + (e ⟨i', r'⟩).val := Nat.le_add_right _ _
      have hlt : b.length + (e ⟨i', r'⟩).val < (b ++ bs.flatten).length := by
        rw [List.length_append]
        exact Nat.add_lt_add_left (e ⟨i', r'⟩).isLt _
      change bs[i'][r'] = (b ++ bs.flatten)[b.length + (e ⟨i', r'⟩).val]'hlt
      rw [List.getElem_append_right hge]
      simpa using he ⟨i', r'⟩

private theorem sum_filter_eq_of_equiv {n : ℕ} {f : Fin n → ℕ}
    {bins : List (List ℕ)}
    (e : Fin n ≃ Σ i : Fin bins.length, Fin bins[i].length)
    (he : ∀ j : Fin n, f j = bins[(e j).1][(e j).2])
    (i : Fin bins.length) :
    ∑ j ∈ Finset.univ.filter (fun j => (e j).1 = i), f j = bins[i].sum := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => (e j).1 = i), f j =
      ∑ p ∈ Finset.univ.filter (fun p : Σ i : Fin bins.length, Fin bins[i].length => p.1 = i),
        bins[p.1][p.2] := by
    refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩, by simp⟩
    · intro j _
      exact he j
  rw [h1]
  have h2 : ∑ p ∈ Finset.univ.filter
        (fun p : Σ i : Fin bins.length, Fin bins[i].length => p.1 = i),
        bins[p.1][p.2] = ∑ r : Fin bins[i].length, bins[i][r] := by
    refine Finset.sum_bij (fun p hp =>
        Fin.cast (by rw [(Finset.mem_filter.mp hp).2]) p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨i₁, r₁⟩ hp₁ ⟨i₂, r₂⟩ hp₂ hEq
      have hi₁ : i₁ = i := (Finset.mem_filter.mp hp₁).2
      have hi₂ : i₂ = i := (Finset.mem_filter.mp hp₂).2
      subst hi₁; subst hi₂
      simp only [Fin.cast_refl] at hEq
      subst hEq
      rfl
    · intro r _
      exact ⟨⟨i, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro ⟨i₁, r₁⟩ hp₁
      have hi₁ : i₁ = i := (Finset.mem_filter.mp hp₁).2
      subst hi₁
      rfl
  rw [h2]
  exact Fin.sum_univ_getElem bins[i]

/-- All delivery intervals produced by `bpToDDP` are pairwise compatible (`main.tex:221`). -/
theorem bpToDDP_compatible (bp : BPInstance) (h : (bpToDDP bp).IsWellFormed)
    {j k : Fin (bpToDDP bp).deliveries.length} (hne : j ≠ k) :
    ((bpToDDP bp).toDDPInstance h).Compatible j k := by
  rw [DDPInstance.compatible_iff]
  have hjL : ((bpToDDP bp).toDDPInstance h).launch j = 2 * (j.val + 1) := by
    change (((bpToDDP bp).toDDPInstance h).deliveries j).launch = 2 * (j.val + 1)
    simp [DDPDecisionInstance.toDDPInstance, bpToDDP]
  have hjR : ((bpToDDP bp).toDDPInstance h).rendezvous j = 2 * (j.val + 1) + 1 := by
    change (((bpToDDP bp).toDDPInstance h).deliveries j).rendezvous = 2 * (j.val + 1) + 1
    simp [DDPDecisionInstance.toDDPInstance, bpToDDP]
  have hkL : ((bpToDDP bp).toDDPInstance h).launch k = 2 * (k.val + 1) := by
    change (((bpToDDP bp).toDDPInstance h).deliveries k).launch = 2 * (k.val + 1)
    simp [DDPDecisionInstance.toDDPInstance, bpToDDP]
  have hkR : ((bpToDDP bp).toDDPInstance h).rendezvous k = 2 * (k.val + 1) + 1 := by
    change (((bpToDDP bp).toDDPInstance h).deliveries k).rendezvous = 2 * (k.val + 1) + 1
    simp [DDPDecisionInstance.toDDPInstance, bpToDDP]
  rw [hjL, hjR, hkL, hkR]
  have hval : j.val ≠ k.val := fun heq => hne (Fin.ext heq)
  omega

/-- Exact correctness of `bpToDDP` (`main.tex:221`): a bin-packing instance packs into `≤ m`
bins iff the transformed DDP instance schedules on `≤ m` drones. -/
theorem bpToDDP_mem_iff (bp : BPInstance) :
    bpToDDP bp ∈ DDPDecision ↔ bp ∈ BinPackingDecision := by
  have hwf_iff : (bpToDDP bp).IsWellFormed ↔
      0 < bp.capacity ∧ ∀ s ∈ bp.sizes, 0 < s ∧ s ≤ bp.capacity := by
    simp only [DDPDecisionInstance.IsWellFormed, bpToDDP, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hcap, hdel⟩
      refine ⟨hcap, fun s hs => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have hmem : (bp.sizes[i], i) ∈ bp.sizes.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simpa using hi, by simp⟩
      exact (hdel _ hmem).2
    · rintro ⟨hcap, hs⟩
      refine ⟨hcap, fun p hp => ?_⟩
      have hp1 : p.1 ∈ bp.sizes := by
        rw [List.mem_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx]
        exact List.getElem_mem hi
      exact ⟨by omega, hs p.1 hp1⟩
  constructor
  · rintro ⟨hwf, m, hm, hsched⟩
    have hm' : m ≤ bp.maxBins := hm
    have ⟨hcap, hsizes⟩ := hwf_iff.mp hwf
    refine ⟨hcap, hsizes, ?_⟩
    rw [DDPInstance.hasFeasibleSchedule_iff_exists_assignment] at hsched
    obtain ⟨assign, ha⟩ := hsched
    rw [DDPInstance.isFeasibleAssignment_iff] at ha
    let n := bp.sizes.length
    have hlen : (bpToDDP bp).deliveries.length = n := by simp [bpToDDP, n]
    let assign' : Fin n → Fin m := fun j => assign (Fin.cast hlen.symm j)
    let bins : List (List ℕ) :=
      (List.finRange m).map fun i =>
        ((List.finRange n).filter fun j => decide (assign' j = i)).map fun j => bp.sizes[j]
    refine ⟨bins, ⟨?_, ?_⟩, by simpa [bins] using hm'⟩
    · rw [List.perm_iff_count]
      intro x
      have hflat : bins.flatten.count x =
          ∑ i : Fin m,
            (Finset.univ.filter fun j : Fin n => assign' j = i ∧ bp.sizes[j] = x).card := by
        rw [List.count_flatten, List.map_map, Fin.sum_univ_def]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, List.count_eq_countP, List.countP_map, List.countP_filter]
        rw [List.countP_eq_length_filter]
        have hnodup := (List.nodup_finRange n).filter
          (fun a : Fin n => (bp.sizes[a] == x) && decide (assign' a = i))
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext j
        simp [beq_iff_eq, and_comm]
      rw [hflat]
      have hpart :
          ∑ i : Fin m,
            (Finset.univ.filter fun j : Fin n => assign' j = i ∧ bp.sizes[j] = x).card =
          (Finset.univ.filter fun j : Fin n => bp.sizes[j] = x).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext j
          simp
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hne (hj₁.1.symm.trans hj₂.1)
      rw [hpart]
      have hcnt : bp.sizes.count x =
          (Finset.univ.filter fun j : Fin n => bp.sizes[j] = x).card := by
        have hmap : bp.sizes = (List.finRange n).map fun j => bp.sizes[j] :=
          (List.map_getElem_finRange bp.sizes).symm
        conv_lhs => rw [hmap]
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        have hnodup := (List.nodup_finRange n).filter
          ((fun x_1 => x_1 == x) ∘ fun j : Fin n => bp.sizes[j])
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext j
        simp [beq_iff_eq]
      exact hcnt.symm
    · intro b hb
      simp only [bins, List.mem_map, List.mem_finRange, true_and] at hb
      obtain ⟨i, rfl⟩ := hb
      have hfeas := ((DDPInstance.isFeasibleSet_iff _ _).mp (ha i)).2
      rw [DDPInstance.setWeight_eq_sum] at hfeas
      have hsum_eq :
          (((List.finRange n).filter fun j => decide (assign' j = i)).map
            fun j => bp.sizes[j]).sum =
          ∑ j ∈ Finset.univ.filter (fun j => assign j = i),
            ((bpToDDP bp).toDDPInstance hwf).cost j := by
        have hnodup : ((List.finRange n).filter fun j => decide (assign' j = i)).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.sum_toFinset _ hnodup]
        refine Finset.sum_bij (fun j _ => Fin.cast hlen.symm j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        · intro j₁ _ j₂ _ hEq
          exact Fin.cast_injective _ hEq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨Fin.cast hlen j, ?_, by simp⟩
          simp [assign', hj]
        · intro j _
          change bp.sizes[j.val] =
            ((bp.sizes.zipIdx.map fun p =>
              Delivery.mk (2 * (p.2 + 1)) (2 * (p.2 + 1) + 1) p.1)[(Fin.cast hlen.symm j).val]).cost
          simp
      rw [hsum_eq]
      exact hfeas
  · rintro ⟨hcap, hsizes, bins, hpack, hlen⟩
    have hwf : (bpToDDP bp).IsWellFormed := hwf_iff.mpr ⟨hcap, hsizes⟩
    refine ⟨hwf, bins.length, hlen, ?_⟩
    rw [DDPInstance.hasFeasibleSchedule_iff_exists_assignment]
    obtain ⟨eFlat, heFlat⟩ := exists_flatten_equiv bins
    obtain ⟨ePerm, hePerm⟩ := exists_equiv_of_perm hpack.perm
    have hdelLen : (bpToDDP bp).deliveries.length = bp.sizes.length := by simp [bpToDDP]
    let e : Fin (bpToDDP bp).deliveries.length ≃
        Σ i : Fin bins.length, Fin bins[i].length :=
      (finCongr hdelLen).trans (ePerm.symm.trans eFlat.symm)
    have he : ∀ j : Fin (bpToDDP bp).deliveries.length,
        ((bpToDDP bp).toDDPInstance hwf).cost j = bins[(e j).1][(e j).2] := by
      intro j
      have hcost : ((bpToDDP bp).toDDPInstance hwf).cost j = bp.sizes[finCongr hdelLen j] := by
        change ((bp.sizes.zipIdx.map fun p =>
          Delivery.mk (2 * (p.2 + 1)) (2 * (p.2 + 1) + 1) p.1)[j.val]).cost =
          bp.sizes[(finCongr hdelLen j).val]
        simp
      rw [hcost]
      have h1 := hePerm (ePerm.symm (finCongr hdelLen j))
      simp only [Equiv.apply_symm_apply] at h1
      have h2 := heFlat (eFlat.symm (ePerm.symm (finCongr hdelLen j)))
      simp only [Equiv.apply_symm_apply] at h2
      exact h1.symm.trans h2.symm
    refine ⟨fun j => (e j).1, (DDPInstance.isFeasibleAssignment_iff _ _).mpr fun i =>
      (DDPInstance.isFeasibleSet_iff _ _).mpr ⟨?_, ?_⟩⟩
    · rw [DDPInstance.isCompatibleSet_iff]
      intro j _ k _ hne
      exact bpToDDP_compatible bp hwf hne
    · rw [DDPInstance.setWeight_eq_sum, sum_filter_eq_of_equiv e he i]
      exact hpack.sum_le bins[i] (List.getElem_mem i.isLt)

/-- `bpToDDP` is computable in polynomial time (`main.tex:219`). -/
theorem computableInPolyTime_bpToDDP :
    ComputableInPolyTime bpToDDP encBPInstance encDDPDecisionInstance := by
  let encRawBP : List ℕ × (ℕ × ℕ) ↪ List Bool :=
    encPair (encList encNat) (encPair encNat encNat)
  let encRawDel : (ℕ × ℕ) × ℕ ↪ List Bool :=
    encPair (encPair encNat encNat) encNat
  let encRawDDP : List ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↪ List Bool :=
    encPair (encList encRawDel) (encPair encNat encNat)
  let unpackBP : BPInstance → List ℕ × (ℕ × ℕ) :=
    fun bp => (bp.sizes, (bp.capacity, bp.maxBins))
  let raw : List ℕ × (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) := fun p =>
    (p.1.zipIdx.map fun q => ((2 * (q.2 + 1), 2 * (q.2 + 1) + 1), q.1), p.2)
  have hunpack : ComputableInPolyTime unpackBP encBPInstance encRawBP :=
    of_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun q : ℕ × ℕ => ((2 * (q.2 + 1), 2 * (q.2 + 1) + 1), q.1))
      (encPair encNat encUnary) encRawDel := by
    have hidx : ComputableInPolyTime (fun q : ℕ × ℕ => q.2)
        (encPair encNat encUnary) encNat :=
      unary_to_binary.comp (snd encNat encUnary)
    have hidx1 : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + 1)
        (encPair encNat encUnary) encNat := by fun_prop
    have hleft : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * (q.2 + 1))
        (encPair encNat encUnary) encNat :=
      binary_mul.comp ((const 2).prod hidx1)
    have hright : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * (q.2 + 1) + 1)
        (encPair encNat encUnary) encNat := by fun_prop
    exact (hleft.prod hright).prod (fst encNat encUnary)
  have hzip : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1.zipIdx)
      encRawBP (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (fst (encList encNat) (encPair encNat encNat))
  have hlist : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × ℕ) =>
        p.1.zipIdx.map fun q => ((2 * (q.2 + 1), 2 * (q.2 + 1) + 1), q.1))
      encRawBP (encList encRawDel) :=
    (map hmap).comp hzip
  have hraw : ComputableInPolyTime (fun bp => raw (unpackBP bp)) encBPInstance encRawDDP :=
    (hlist.prod (snd (encList encNat) (encPair encNat encNat))).comp hunpack
  have hlistEq : ∀ xs : List (ℕ × ℕ),
      encList encDeliveryNat (xs.map fun p => ⟨2 * (p.2 + 1), 2 * (p.2 + 1) + 1, p.1⟩) =
        encList encRawDel (xs.map fun q => ((2 * (q.2 + 1), 2 * (q.2 + 1) + 1), q.1)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, encList_cons]
      rw [ih]
      rfl
  have hEq : ∀ bp : BPInstance,
      encDDPDecisionInstance (bpToDDP bp) = encRawDDP (raw (unpackBP bp)) := by
    intro bp
    change encPair (encList encDeliveryNat) (encPair encNat encNat)
        ((bpToDDP bp).deliveries, ((bpToDDP bp).budget, (bpToDDP bp).maxDrones)) =
      encPair (encList encRawDel) (encPair encNat encNat)
        (bp.sizes.zipIdx.map (fun q => ((2 * (q.2 + 1), 2 * (q.2 + 1) + 1), q.1)),
          (bp.capacity, bp.maxBins))
    simp only [encPair_apply, bpToDDP]
    rw [hlistEq]
  exact hraw.of_enc_eq hEq

/-- `BP ≤_P DDP`: Bin Packing reduces to DDP in polynomial time (`main.tex:221`). -/
theorem polyTimeReducible_BP_DDP :
    PolyTimeReducible encBPInstance encDDPDecisionInstance BinPackingDecision DDPDecision :=
  ⟨bpToDDP, computableInPolyTime_bpToDDP, fun bp => (bpToDDP_mem_iff bp).symm⟩

/-- **Theorem 1 (, `main.tex:208-222`)**: DDP is an `NP`-hard problem. -/
theorem ddp_npHard : NPHard encDDPDecisionInstance DDPDecision :=
  binPacking_npHard.trans polyTimeReducible_BP_DDP

/-! ### 3. Integer Linear Programming (ILP) Formulation (Section 3.1, `main.tex:223-257`) -/

section ILP

variable {n : ℕ} {τ : Type*} [Preorder τ]

/-- Feasibility constraints (4)–(7) of the Section 3.1 ILP formulation of DDP
(`main.tex:242-253`). Variables `y : Fin n → ℤ` indicate opened drones and `x : Fin n → Fin n → ℤ`
indicate drone-to-delivery assignments. -/
structure IsILPFeasible (I : DDPInstance n τ ℝ) (y : Fin n → ℤ) (x : Fin n → Fin n → ℤ) :
    Prop where
  /-- Binary integrality of drone-opening variables `y_i ∈ {0, 1}` (Eq. (7)). -/
  y_binary : ∀ i : Fin n, y i = 0 ∨ y i = 1
  /-- Binary integrality of assignment variables `x_{ij} ∈ {0, 1}` (Eq. (7)). -/
  x_binary : ∀ i j : Fin n, x i j = 0 ∨ x i j = 1
  /-- Battery budget constraint `∑_j c_j x_{ij} ≤ B y_i` (Eq. (4)). -/
  budget_le : ∀ i : Fin n, ∑ j : Fin n, I.cost j * (x i j : ℝ) ≤ I.budget * (y i : ℝ)
  /-- Exact delivery coverage `∑_i x_{ij} = 1` (Eq. (5)). -/
  assign_unique : ∀ j : Fin n, ∑ i : Fin n, x i j = 1
  /-- Conflict exclusion `x_{ij} + x_{ik} ≤ 1` for conflicting deliveries `j ≠ k` (Eq. (6)). -/
  conflict_le : ∀ i j k : Fin n, j ≠ k → I.Conflicts j k → x i j + x i k ≤ 1

/-- Objective function `∑_{i ∈ M} y_i` of the Section 3.1 ILP (Eq. (3), `main.tex:239`). -/
def ilpObjective (y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, y i

/-- Every feasible ILP solution has nonnegative objective value. -/
theorem ilpObjective_nonneg {I : DDPInstance n τ ℝ} {y : Fin n → ℤ} {x : Fin n → Fin n → ℤ}
    (h : IsILPFeasible I y x) : 0 ≤ ilpObjective y :=
  Finset.sum_nonneg fun i _ => by rcases h.y_binary i with hy | hy <;> omega

/-- Every feasible `m`-drone DDP schedule (`m ≤ n`) yields a feasible ILP solution with objective
equal to `m`. -/
theorem exists_ilp_of_hasFeasibleSchedule {I : DDPInstance n τ ℝ} {m : ℕ}
    (hm : m ≤ n) (hsched : I.HasFeasibleSchedule m) :
    ∃ y x, IsILPFeasible I y x ∧ ilpObjective y = (m : ℤ) := by
  classical
  rw [DDPInstance.hasFeasibleSchedule_iff_exists_assignment] at hsched
  obtain ⟨assign, ha⟩ := hsched
  rw [DDPInstance.isFeasibleAssignment_iff] at ha
  let y : Fin n → ℤ := fun i => if i.val < m then 1 else 0
  let x : Fin n → Fin n → ℤ := fun i j => if (assign j).val = i.val then 1 else 0
  refine ⟨y, x, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [y]
    split_ifs <;> simp
  · intro i j
    simp only [x]
    split_ifs <;> simp
  · intro i
    by_cases hi : i.val < m
    · let i' : Fin m := ⟨i.val, hi⟩
      have hsum : ∑ j : Fin n, I.cost j * (x i j : ℝ) =
          I.setWeight (Finset.univ.filter fun j => assign j = i') := by
        rw [DDPInstance.setWeight_eq_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : assign j = i'
        · simp [x, hji, i']
        · have hval : (assign j).val ≠ i.val := fun hv => hji (Fin.ext hv)
          simp [x, hji, hval]
      rw [hsum]
      have hbud := ((DDPInstance.isFeasibleSet_iff _ _).mp (ha i')).2
      simpa [y, hi] using hbud
    · have hzero : ∀ j : Fin n, x i j = 0 := fun j => by
        simp only [x]
        split_ifs with hji
        · exact absurd (hji ▸ (assign j).isLt) hi
        · rfl
      simp [y, hi, hzero]
  · intro j
    have huniq : ∀ i : Fin n, x i j = if i = Fin.castLE hm (assign j) then 1 else 0 := fun i => by
      simp only [x, Fin.ext_iff, Fin.val_castLE, eq_comm]
    simp [huniq]
  · intro i j k hne hconf
    by_cases hij : (assign j).val = i.val
    · by_cases hik : (assign k).val = i.val
      · exfalso
        have hEq : assign j = assign k := Fin.ext (hij.trans hik.symm)
        have hcompSet := ((DDPInstance.isFeasibleSet_iff _ _).mp (ha (assign j))).1
        rw [DDPInstance.isCompatibleSet_iff] at hcompSet
        have hcomp : I.Compatible j k :=
          hcompSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
            k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq.symm⟩) hne
        exact I.not_compatible_of_conflicts hconf hcomp
      · simp [x, hij, hik]
    · simp only [x, hij, ite_false, zero_add]
      split_ifs <;> omega
  · simp only [ilpObjective, y]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun i : Fin n => i.val < m).card = m := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val < m) =
          Finset.univ.image (Fin.castLE hm) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩
          exact k.isLt
      rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
    exact_mod_cast hcard

/-- Every feasible ILP solution `(y, x)` induces a feasible DDP schedule using
`(ilpObjective y).toNat` drones. -/
theorem hasFeasibleSchedule_of_ilp {I : DDPInstance n τ ℝ} {y : Fin n → ℤ}
    {x : Fin n → Fin n → ℤ} (h : IsILPFeasible I y x) :
    I.HasFeasibleSchedule (ilpObjective y).toNat := by
  classical
  let used : Finset (Fin n) := Finset.univ.filter fun i => y i = 1
  have hobj : (ilpObjective y).toNat = used.card := by
    have hsum : ilpObjective y = (used.card : ℤ) := by
      have hite : ∀ i : Fin n, y i = if y i = 1 then 1 else 0 := fun i => by
        rcases h.y_binary i with hy | hy <;> simp [hy]
      calc
        ilpObjective y = ∑ i : Fin n, if y i = 1 then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => hite i
        _ = (used.card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
    omega
  rw [hobj, DDPInstance.hasFeasibleSchedule_iff_exists_assignment]
  let e : used ≃ Fin used.card := Fintype.equivFinOfCardEq (Fintype.card_coe used)
  have hex : ∀ j : Fin n, ∃ i : Fin n, x i j = 1 := by
    intro j
    by_contra hall
    push Not at hall
    have hzero : ∀ i : Fin n, x i j = 0 := fun i => by
      rcases h.x_binary i j with hx | hx
      · exact hx
      · exact absurd hx (hall i)
    have h1 := h.assign_unique j
    simp [hzero] at h1
  have hused_of_x : ∀ i j : Fin n, x i j = 1 → i ∈ used := by
    intro i j hxij
    simp only [used, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h.y_binary i with hy0 | hy1
    · exfalso
      have hbud := h.budget_le i
      rw [hy0] at hbud
      simp only [Int.cast_zero, mul_zero] at hbud
      have hpos : 0 < I.cost j * (x i j : ℝ) := by
        rw [hxij, Int.cast_one, mul_one]
        exact I.cost_pos' j
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ I.cost k * (x i k : ℝ) := fun k _ => by
        rcases h.x_binary i k with hk | hk
        · rw [hk, Int.cast_zero, mul_zero]
        · rw [hk, Int.cast_one, mul_one]
          exact (I.cost_pos' k).le
      have hle : I.cost j * (x i j : ℝ) ≤ ∑ k : Fin n, I.cost k * (x i k : ℝ) :=
        Finset.single_le_sum hnonneg (Finset.mem_univ j)
      linarith
    · exact hy1
  let assign : Fin n → Fin used.card := fun j =>
    e ⟨(hex j).choose, hused_of_x _ j (hex j).choose_spec⟩
  refine ⟨assign, (DDPInstance.isFeasibleAssignment_iff _ _).mpr fun idx =>
    (DDPInstance.isFeasibleSet_iff _ _).mpr ⟨?_, ?_⟩⟩
  · rw [DDPInstance.isCompatibleSet_iff]
    intro j hj k hk hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign] at hj hk
    have hEq : (hex j).choose = (hex k).choose :=
      congrArg Subtype.val (e.injective (hj.trans hk.symm))
    have hxj : x (hex j).choose j = 1 := (hex j).choose_spec
    have hxk : x (hex j).choose k = 1 := hEq ▸ (hex k).choose_spec
    by_contra hnotcomp
    have hconf : I.Conflicts j k := I.conflicts_of_not_compatible hne hnotcomp
    have hle := h.conflict_le (hex j).choose j k hne hconf
    omega
  · let i := (e.symm idx).1
    have hyi : y i = 1 := (Finset.mem_filter.mp (e.symm idx).2).2
    have hbud := h.budget_le i
    rw [hyi] at hbud
    simp only [Int.cast_one, mul_one] at hbud
    have hle : I.setWeight (Finset.univ.filter fun j => assign j = idx) ≤
        ∑ j : Fin n, I.cost j * (x i j : ℝ) := by
      rw [DDPInstance.setWeight_eq_sum]
      calc
        ∑ j ∈ Finset.univ.filter (fun j => assign j = idx), I.cost j
            = ∑ j ∈ Finset.univ.filter (fun j => assign j = idx), I.cost j * (x i j : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign] at hj
              have hEq : (hex j).choose = i := by
                have := congrArg e.symm hj
                simp only [Equiv.symm_apply_apply] at this
                exact congrArg Subtype.val this
              have hxij : x i j = 1 := hEq ▸ (hex j).choose_spec
              rw [hxij, Int.cast_one, mul_one]
        _ ≤ ∑ j : Fin n, I.cost j * (x i j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => by
            rcases h.x_binary i j with hx | hx
            · rw [hx, Int.cast_zero, mul_zero]
            · rw [hx, Int.cast_one, mul_one]
              exact (I.cost_pos' j).le
    exact hle.trans hbud

/-- The minimum objective value of the Section 3.1 ILP equals `I.opt`. -/
theorem ilpOpt_eq_ddpOpt (I : DDPInstance n τ ℝ) :
    sInf {m : ℕ | ∃ y x, IsILPFeasible I y x ∧ ilpObjective y = (m : ℤ)} = I.opt := by
  apply le_antisymm
  · obtain ⟨y, x, hfeas, hobj⟩ :=
      exists_ilp_of_hasFeasibleSchedule I.opt_le_card I.hasFeasibleSchedule_opt
    exact Nat.sInf_le ⟨y, x, hfeas, hobj⟩
  · have hne : {m : ℕ | ∃ y x, IsILPFeasible I y x ∧ ilpObjective y = (m : ℤ)}.Nonempty := by
      obtain ⟨y, x, hfeas, hobj⟩ :=
        exists_ilp_of_hasFeasibleSchedule le_rfl I.hasFeasibleSchedule_card
      exact ⟨n, y, x, hfeas, hobj⟩
    obtain ⟨y, x, hfeas, hobj⟩ := Nat.sInf_mem hne
    have hsched := hasFeasibleSchedule_of_ilp hfeas
    have htoNat : (ilpObjective y).toNat =
        sInf {m : ℕ | ∃ y x, IsILPFeasible I y x ∧ ilpObjective y = (m : ℤ)} := by
      omega
    rw [htoNat] at hsched
    exact I.opt_le_of_hasFeasibleSchedule hsched

end ILP

end Papers.arxiv_2208_14304
