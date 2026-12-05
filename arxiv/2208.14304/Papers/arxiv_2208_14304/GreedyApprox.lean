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

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2208_14304.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Greedy Approximation Algorithm for DDP (Section 4.1)

This module formalizes Section 4.1 (`main.tex:265-437`) of Saswata Jana and Partha Sarathi Mandal,
*Approximation Algorithms for Drone Delivery Packing Problem* (`arXiv:2208.14304`):

* **Algorithm 1 (, `GreedyAlgoForDDP`)**, **Algorithm 2 (,
  `Find`)**, and **Algorithm 3 (, `Check`)**, implemented concretely using
  `Cslib.Algorithms.Lean.TimeM.mergeSort` for sorting by launch time and
  `Cslib.DataStructure.AVLTree` as the height-balanced binary search tree `T`, tracking exact
  operation counts in `Cslib.Algorithms.Lean.TimeM ℕ`.
* **Lemma 1 (, `main.tex:394-407`)**: at least `m - Δ - 1` opened drones
  have total used energy cost at least `B / 2`.
* **Lemma 2 (, `main.tex:408-420`)**: the running time of Algorithm 1 is
  `O(n log n + n_e)` (proved with explicit constants for all `n` and cleanly for `n ≥ 2`).
* **Theorem 2 (, `main.tex:421-437`)**: Algorithm 1 produces a feasible
  all-used DDP schedule in `O(n log n + n_e)` time using at most `2 * OPT + (Δ + 1)` drones.

## Main definitions

* `Papers.arxiv_2208_14304.GreedyNode`: tree node storing remaining capacity `key`, drone
  `index`, and maximum rendezvous time `data`, ordered primarily by `key`.
* `Papers.arxiv_2208_14304.checkNode`, `findNode`: Algorithms 3 (`Check`) and 2 (`Find`) over
  `Cslib.DataStructure.AVLTree`.
* `Papers.arxiv_2208_14304.GreedyResult`, `greedyAlgoForDDP`: Algorithm 1 (`GreedyAlgoForDDP`).

## Main results

* `Papers.arxiv_2208_14304.findNode_spec`: soundness and completeness of reverse in-order search.
* `Papers.arxiv_2208_14304.findNode_time_le`: `findNode` executes in at most
  `t.cachedHeight + 2 * conflicting.card + 1` steps.
* `Papers.arxiv_2208_14304.greedyAlgoForDDP_used`: Algorithm 1 returns a feasible schedule whose
  `m` drones are all opened (nonempty).
* `Papers.arxiv_2208_14304.lemma1_factor`: Lemma 1.
* `Papers.arxiv_2208_14304.lemma1_compl`, `lemma1_compl_bigO`: Lemma 2.
* `Papers.arxiv_2208_14304.theorem2_greedy_approx`: Theorem 2.
-/

public section

namespace Papers.arxiv_2208_14304

open Cslib.Algorithms.Lean Cslib.DataStructure
open scoped Cslib.Algorithms.Lean.TimeM List

/-! ### 1. Tree Nodes, Launch-Time Sorting Entries, and Algorithms 2 & 3 (`Find`, `Check`) -/

/-- Node stored in the balanced binary search tree `T` of Algorithm 1 (`main.tex:274`):
`key` is the remaining battery capacity, `index` is the drone index, and `data` is the maximum
rendezvous time among deliveries assigned to that drone. -/
@[ext]
structure GreedyNode (τ κ : Type*) where
  /-- Remaining battery capacity `node.key` of the drone. -/
  key : κ
  /-- Unique index `node.index` of the opened drone. -/
  index : ℕ
  /-- Maximum rendezvous time `node.data` among deliveries assigned to this drone. -/
  data : τ
  deriving Repr

/-- Lexicographic linear order on `GreedyNode τ κ`, ordered primarily by remaining capacity `key`
and tie-broken by `(index, data)` so distinct drones have distinct keys in `AVLTree`. -/
instance instLinearOrderGreedyNode {τ κ : Type*} [LinearOrder τ] [LinearOrder κ] :
    LinearOrder (GreedyNode τ κ) :=
  LinearOrder.lift'
    (fun u : GreedyNode τ κ => toLex (u.key, toLex (u.index, u.data)))
    (fun a b h => by
      have h1 : a.key = b.key := congrArg (fun x => (ofLex x).1) h
      have h2 : a.index = b.index := congrArg (fun x => (ofLex (ofLex x).2).1) h
      have h3 : a.data = b.data := congrArg (fun x => (ofLex (ofLex x).2).2) h
      exact GreedyNode.ext h1 h2 h3)

/-- Ordering on `GreedyNode` is monotone in `key`: `u < v` implies `u.key ≤ v.key`. -/
theorem GreedyNode.key_le_of_lt {τ κ : Type*} [LinearOrder τ] [LinearOrder κ]
    {u v : GreedyNode τ κ} (h : u < v) : u.key ≤ v.key := by
  have hlex : toLex (u.key, toLex (u.index, u.data)) <
      toLex (v.key, toLex (v.index, v.data)) := h
  rw [Prod.Lex.lt_iff] at hlex
  rcases hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Entry used to sort deliveries by non-decreasing launch time (`main.tex:290`). -/
@[ext]
structure SortEntry (τ : Type) (n : ℕ) where
  /-- Launch time `t_j^L`. -/
  launch : τ
  /-- Delivery index `j ∈ Fin n`. -/
  idx : Fin n
  deriving Repr

/-- Lexicographic linear order on `SortEntry τ n`, ordered primarily by `launch`. -/
instance instLinearOrderSortEntry {τ : Type} {n : ℕ} [LinearOrder τ] :
    LinearOrder (SortEntry τ n) :=
  LinearOrder.lift'
    (fun e : SortEntry τ n => toLex (e.launch, e.idx))
    (fun a b h => by
      have h1 : a.launch = b.launch := congrArg (fun x => (ofLex x).1) h
      have h2 : a.idx = b.idx := congrArg (fun x => (ofLex x).2) h
      exact SortEntry.ext h1 h2)

/-- Ordering on `SortEntry` is monotone in `launch`. -/
theorem SortEntry.launch_le_of_le {τ : Type} {n : ℕ} [LinearOrder τ]
    {a b : SortEntry τ n} (h : a ≤ b) : a.launch ≤ b.launch := by
  have hlex : toLex (a.launch, a.idx) ≤ toLex (b.launch, b.idx) := h
  rw [Prod.Lex.le_iff] at hlex
  rcases hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

section FindCheck

variable {τ κ : Type} [LinearOrder τ] [LinearOrder κ]

/-- **Algorithm 3 (, `main.tex:373-392`)**: tests whether delivery `(c, tL)` fits
into `u`, updating the remaining conflict-check budget `d` and charging 1 unit of time. -/
def checkNode (u : GreedyNode τ κ) (c : κ) (tL : τ) (d : ℕ) : TimeM ℕ (Bool × ℕ) :=
  if c ≤ u.key ∧ u.data < tL then
    ⟨(true, d), 1⟩
  else if u.key < c then
    ⟨(false, 0), 1⟩
  else
    ⟨(false, d - 1), 1⟩

/-- **Algorithm 2 (, `main.tex:313-348`)**: reverse in-order traversal of the
balanced BST `t` looking for a feasible drone node for delivery `(c, tL)` with check budget `d`. -/
def findNode (t : AVLTree (GreedyNode τ κ)) (c : κ) (tL : τ) (d : ℕ) :
    TimeM ℕ (Option (GreedyNode τ κ) × ℕ) :=
  match t with
  | .nil => ⟨(none, d), 1⟩
  | .node u _ l r => do
    let (resR, d₁) ← findNode r c tL d
    if resR.isSome then
      ⟨(resR, d₁), 1⟩
    else
      let (ok, d₂) ← checkNode u c tL d₁
      if ok then
        pure (some u, d₂)
      else if d₂ = 0 then
        pure (none, 0)
      else
        findNode l c tL d₂

/-- Nodes in `t` that have sufficient remaining capacity (`c ≤ u.key`) but conflict in time
(`tL ≤ u.data`). -/
def conflictingNodes (t : AVLTree (GreedyNode τ κ)) (c : κ) (tL : τ) :
    Finset (GreedyNode τ κ) :=
  t.elements.filter fun u => c ≤ u.key ∧ tL ≤ u.data

private theorem card_conflictingNodes_node {u : GreedyNode τ κ} {h : ℕ}
    {l r : AVLTree (GreedyNode τ κ)} (ho : AVLTree.Ordered (.node u h l r))
    (c : κ) (tL : τ) :
    (conflictingNodes (.node u h l r) c tL).card =
      (if c ≤ u.key ∧ tL ≤ u.data then 1 else 0) +
        (conflictingNodes l c tL).card + (conflictingNodes r c tL).card := by
  obtain ⟨_, _, hla, har⟩ := ho
  have hnotmem : u ∉ l.elements ∪ r.elements := fun hu => by
    rcases Finset.mem_union.mp hu with hl | hr
    · exact lt_irrefl u (hla u hl)
    · exact lt_irrefl u (har u hr)
  have hdisj : Disjoint l.elements r.elements :=
    Finset.disjoint_left.mpr fun v hvl hvr => lt_asymm (hla v hvl) (har v hvr)
  have hdisjC : Disjoint (conflictingNodes l c tL) (conflictingNodes r c tL) :=
    Finset.disjoint_filter_filter hdisj
  have hnotmemC : u ∉ conflictingNodes l c tL ∪ conflictingNodes r c tL := by
    intro hu
    simp only [conflictingNodes, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact hnotmem (Finset.mem_union_left _ hl)
    · exact hnotmem (Finset.mem_union_right _ hr)
  simp only [conflictingNodes] at hdisjC hnotmemC ⊢
  simp only [AVLTree.elements_node, Finset.filter_insert, Finset.filter_union]
  split_ifs with hcu
  · rw [Finset.card_insert_of_notMem hnotmemC, Finset.card_union_of_disjoint hdisjC]
    omega
  · rw [Finset.card_union_of_disjoint hdisjC]
    omega

private theorem findNode_none_pos_imp_all_conflicting {t : AVLTree (GreedyNode τ κ)}
    {c : κ} {tL : τ} {d : ℕ}
    (hnone : (findNode t c tL d).ret.1 = none) (hpos : 0 < (findNode t c tL d).ret.2) :
    ∀ u ∈ t.elements, c ≤ u.key ∧ tL ≤ u.data := by
  induction t generalizing d with
  | nil =>
    intro u hu
    simp at hu
  | node u h l r ihl ihr =>
    simp only [findNode, TimeM.ret_bind] at hnone hpos
    generalize hR : (findNode r c tL d).ret = pR at hnone hpos
    rcases pR with ⟨resR, d₁⟩
    cases resR with
    | some v =>
      simp at hnone
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind] at hnone hpos
      by_cases hok : c ≤ u.key ∧ u.data < tL
      · simp [checkNode, hok] at hnone
      · by_cases hlt : u.key < c
        · simp [checkNode, hok, hlt] at hpos
        · simp only [checkNode, hok, hlt, ↓reduceIte] at hnone hpos
          by_cases hd0 : d₁ - 1 = 0
          · simp [hd0] at hpos
          · simp only [hd0, ↓reduceIte] at hnone hpos
            have hd1 : 0 < d₁ := by omega
            have hcu : c ≤ u.key ∧ tL ≤ u.data :=
              ⟨not_lt.mp hlt, not_lt.mp fun hlt' => hok ⟨not_lt.mp hlt, hlt'⟩⟩
            have hr_all := ihr (by rw [hR]) (by rw [hR]; exact hd1)
            have hl_all := ihl hnone hpos
            intro v hv
            rw [AVLTree.mem_elements_node] at hv
            rcases hv with rfl | hvl | hvr
            · exact hcu
            · exact hl_all v hvl
            · exact hr_all v hvr

private theorem findNode_time_le_two_mul_numNodes_add_one
    (t : AVLTree (GreedyNode τ κ)) (c : κ) (tL : τ) (d : ℕ) :
    (findNode t c tL d).time ≤ 2 * t.numNodes + 1 := by
  induction t generalizing d with
  | nil => simp [findNode]
  | node u h l r ihl ihr =>
    simp only [findNode, TimeM.time_bind, AVLTree.numNodes_node]
    generalize hR : (findNode r c tL d).ret = pR
    rcases pR with ⟨resR, d₁⟩
    cases resR with
    | some v =>
      have hr := ihr d
      simp only [Option.isSome_some, ↓reduceIte]
      omega
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
      by_cases hok : c ≤ u.key ∧ u.data < tL
      · have hr := ihr d
        simp only [checkNode, hok, and_self, ↓reduceIte, TimeM.time_pure, add_zero]
        omega
      · by_cases hlt : u.key < c
        · have hr := ihr d
          simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true, TimeM.time_pure, add_zero]
          omega
        · simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true]
          by_cases hd0 : d₁ - 1 = 0
          · have hr := ihr d
            simp only [hd0, ↓reduceIte, TimeM.time_pure, add_zero]
            omega
          · have hr := ihr d
            have hl := ihl (d₁ - 1)
            simp only [hd0, ↓reduceIte]
            omega

/-- **Exact visit/step bound for `findNode` (Algorithm 2)**: on any ordered, height-consistent
AVL tree `t`, `findNode` takes at most `t.cachedHeight + 2 * |conflictingNodes t c tL| + 1`
steps. -/
theorem findNode_time_le {t : AVLTree (GreedyNode τ κ)} (ho : t.Ordered)
    (hc : t.HeightConsistent) (c : κ) (tL : τ) (d : ℕ) :
    (findNode t c tL d).time ≤ t.cachedHeight + 2 * (conflictingNodes t c tL).card + 1 := by
  induction t generalizing d with
  | nil => simp [findNode]
  | node u h l r ihl ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    obtain ⟨hh, hcl, hcr⟩ := hc
    have hcard := card_conflictingNodes_node (h := h) ⟨hol, hor, hla, har⟩ c tL
    simp only [findNode, TimeM.time_bind, AVLTree.cachedHeight_node]
    generalize hR : (findNode r c tL d).ret = pR
    rcases pR with ⟨resR, d₁⟩
    cases resR with
    | some v =>
      have hr := ihr hor hcr d
      simp only [Option.isSome_some, ↓reduceIte]
      omega
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
      by_cases hok : c ≤ u.key ∧ u.data < tL
      · have hr := ihr hor hcr d
        simp only [checkNode, hok, and_self, ↓reduceIte, TimeM.time_pure, add_zero]
        omega
      · by_cases hlt : u.key < c
        · have hr := ihr hor hcr d
          simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true, TimeM.time_pure, add_zero]
          omega
        · simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true]
          by_cases hd0 : d₁ - 1 = 0
          · have hr := ihr hor hcr d
            simp only [hd0, ↓reduceIte, TimeM.time_pure, add_zero]
            omega
          · simp only [hd0, ↓reduceIte]
            have hd1 : 0 < d₁ := by omega
            have hcu : c ≤ u.key ∧ tL ≤ u.data :=
              ⟨not_lt.mp hlt, not_lt.mp fun hlt' => hok ⟨not_lt.mp hlt, hlt'⟩⟩
            have hr_all := findNode_none_pos_imp_all_conflicting (t := r) (c := c) (tL := tL)
              (d := d) (by rw [hR]) (by rw [hR]; exact hd1)
            have hreq : conflictingNodes r c tL = r.elements := by
              ext v
              simp only [conflictingNodes, Finset.mem_filter, and_iff_left_iff_imp]
              exact hr_all v
            have hr_num : r.numNodes = (conflictingNodes r c tL).card := by
              rw [hreq, AVLTree.card_elements hor]
            have hr_time : (findNode r c tL d).time ≤ 2 * (conflictingNodes r c tL).card + 1 := by
              rw [← hr_num]
              exact findNode_time_le_two_mul_numNodes_add_one r c tL d
            have hl_time := ihl hol hcl (d₁ - 1)
            simp only [hcu, and_self, ↓reduceIte] at hcard
            omega

/-- **Soundness and completeness of `findNode` (Algorithms 2 & 3)**: on an ordered AVL tree `t`,
whenever the check budget `d` exceeds the number of conflicting nodes in `t`, `findNode` either
returns a feasible node `u ∈ t.elements` (`c ≤ u.key ∧ u.data < tL`), or returns `none` iff no
node in `t` is feasible (setting `d' = 0` whenever some node has `u.key < c`, and otherwise
`d' = d - t.elements.card`). -/
theorem findNode_spec {t : AVLTree (GreedyNode τ κ)} (ho : t.Ordered) (c : κ) (tL : τ) {d : ℕ}
    (hd : (conflictingNodes t c tL).card < d) :
    match (findNode t c tL d).ret with
    | (some u, _) => u ∈ t.elements ∧ c ≤ u.key ∧ u.data < tL
    | (none, d') =>
      (∀ u ∈ t.elements, u.key < c ∨ tL ≤ u.data) ∧
      ((∃ u ∈ t.elements, u.key < c) → d' = 0) ∧
      ((∀ u ∈ t.elements, c ≤ u.key) → d' = d - t.elements.card) := by
  induction t generalizing d with
  | nil =>
    simp [findNode]
  | node u h l r ihl ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    have hcard := card_conflictingNodes_node (h := h) ⟨hol, hor, hla, har⟩ c tL
    have hdr : (conflictingNodes r c tL).card < d := by omega
    have hspecR := ihr hor hdr
    simp only [findNode, TimeM.ret_bind]
    generalize hR : (findNode r c tL d).ret = pR at hspecR ⊢
    rcases pR with ⟨resR, d₁⟩
    cases resR with
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact ⟨by simp [hspecR.1], hspecR.2⟩
    | none =>
      obtain ⟨hr_infeas, hr_lt, hr_ge⟩ := hspecR
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      by_cases hok : c ≤ u.key ∧ u.data < tL
      · simp [checkNode, hok]
      · by_cases hlt : u.key < c
        · simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true, TimeM.ret_pure]
          refine ⟨?_, fun _ => trivial, fun hall => absurd (hall u (by simp)) (not_le.mpr hlt)⟩
          intro v hv
          rw [AVLTree.mem_elements_node] at hv
          rcases hv with rfl | hvl | hvr
          · exact Or.inl hlt
          · exact Or.inl (lt_of_le_of_lt (GreedyNode.key_le_of_lt (hla v hvl)) hlt)
          · exact hr_infeas v hvr
        · simp only [checkNode, hok, hlt, ↓reduceIte, Bool.false_eq_true]
          have hcu : c ≤ u.key ∧ tL ≤ u.data :=
            ⟨not_lt.mp hlt, not_lt.mp fun hlt' => hok ⟨not_lt.mp hlt, hlt'⟩⟩
          have hr_ge_c : ∀ v ∈ r.elements, c ≤ v.key := fun v hv =>
            hcu.1.trans (GreedyNode.key_le_of_lt (har v hv))
          have hd1_eq : d₁ = d - r.elements.card := hr_ge hr_ge_c
          have hr_sub : r.elements = conflictingNodes r c tL := by
            ext v
            simp only [conflictingNodes, Finset.mem_filter, iff_self_and]
            intro hv
            refine ⟨hr_ge_c v hv, ?_⟩
            rcases hr_infeas v hv with hvlt | hvdata
            · exact absurd (hr_ge_c v hv) (not_le.mpr hvlt)
            · exact hvdata
          have hd0 : d₁ - 1 ≠ 0 := by
            rw [hr_sub] at hd1_eq
            simp only [hcu, and_self, ↓reduceIte] at hcard
            omega
          simp only [hd0, ↓reduceIte]
          have hdl : (conflictingNodes l c tL).card < d₁ - 1 := by
            rw [hr_sub] at hd1_eq
            simp only [hcu, and_self, ↓reduceIte] at hcard
            omega
          have hspecL := ihl hol hdl
          generalize hL : (findNode l c tL (d₁ - 1)).ret = pL at hspecL ⊢
          rcases pL with ⟨resL, d₂⟩
          cases resL with
          | some v =>
            exact ⟨by simp [hspecL.1], hspecL.2⟩
          | none =>
            obtain ⟨hl_infeas, hl_lt, hl_ge⟩ := hspecL
            refine ⟨?_, ?_, ?_⟩
            · intro v hv
              rw [AVLTree.mem_elements_node] at hv
              rcases hv with rfl | hvl | hvr
              · exact Or.inr hcu.2
              · exact hl_infeas v hvl
              · exact hr_infeas v hvr
            · rintro ⟨v, hv, hvlt⟩
              rw [AVLTree.mem_elements_node] at hv
              rcases hv with rfl | hvl | hvr
              · exact absurd hcu.1 (not_le.mpr hvlt)
              · exact hl_lt ⟨v, hvl, hvlt⟩
              · exact absurd (hr_ge_c v hvr) (not_le.mpr hvlt)
            · intro hall
              have hgeL : ∀ v ∈ l.elements, c ≤ v.key := fun v hv => hall v (by simp [hv])
              have hd2_eq := hl_ge hgeL
              have hnotmem : u ∉ l.elements ∪ r.elements := fun hu => by
                rcases Finset.mem_union.mp hu with hl | hr
                · exact lt_irrefl u (hla u hl)
                · exact lt_irrefl u (har u hr)
              have hdisj : Disjoint l.elements r.elements :=
                Finset.disjoint_left.mpr fun v hvl hvr => lt_asymm (hla v hvl) (har v hvr)
              have hcardAll : (AVLTree.elements (.node u h l r)).card =
                  1 + l.elements.card + r.elements.card := by
                rw [AVLTree.elements_node, Finset.card_insert_of_notMem hnotmem,
                  Finset.card_union_of_disjoint hdisj]
                omega
              omega

end FindCheck

/-! ### 2. Algorithm 1 (`GreedyAlgoForDDP`) Implementation and Loop Invariants -/

section GreedyAlgorithm

variable {n : ℕ} {τ : Type} [LinearOrder τ]

/-- Internal state of Algorithm 1 (`GreedyAlgoForDDP`): number of opened drones `opened`,
height-balanced AVL tree `tree`, and drone assignment sets `assign`. -/
structure GreedyState (n : ℕ) (τ : Type) where
  /-- Current number `m` of opened drones. -/
  opened : ℕ
  /-- Balanced BST `T` holding one node per opened drone. -/
  tree : AVLTree (GreedyNode τ ℝ)
  /-- Assignment set `S_i` for each drone index `i` (empty for `i ≥ opened`). -/
  assign : ℕ → Finset (Fin n)

/-- Output of Algorithm 1 (`GreedyAlgoForDDP`): number of opened drones `numDrones` and their
delivery assignments `assignments`. -/
structure GreedyResult (n : ℕ) where
  /-- Number `m` of used (opened) drones returned by Algorithm 1. -/
  numDrones : ℕ
  /-- Family of delivery assignments `{S_1, ..., S_m}`. -/
  assignments : Fin numDrones → Finset (Fin n)

/-- One iteration of the `for` loop in Algorithm 1 (`main.tex:291-309`) for delivery `j`. -/
noncomputable def greedyStep (I : DDPInstance n τ ℝ) (st : GreedyState n τ) (j : Fin n) :
    TimeM ℕ (GreedyState n τ) := do
  let d := I.intervalGraph.degree j + 1
  let (res, _) ← findNode st.tree (I.cost j) (I.launch j) d
  match res with
  | some u =>
    let data' := max (I.rendezvous j) u.data
    let u' : GreedyNode τ ℝ := ⟨u.key - I.cost j, u.index, data'⟩
    let t₁ := AVLTree.erase u st.tree
    let t₂ := AVLTree.insert u' t₁
    TimeM.tick (AVLTree.eraseVisits u st.tree + AVLTree.searchVisits u' t₁ + 1)
    pure
      { opened := st.opened
        tree := t₂
        assign := fun i => if i = u.index then insert j (st.assign i) else st.assign i }
  | none =>
    let uNew : GreedyNode τ ℝ := ⟨I.budget - I.cost j, st.opened, I.rendezvous j⟩
    let t' := AVLTree.insert uNew st.tree
    TimeM.tick (AVLTree.searchVisits uNew st.tree + 1)
    pure
      { opened := st.opened + 1
        tree := t'
        assign := fun i => if i = st.opened then {j} else st.assign i }

/-- Process a list of delivery indices sequentially via `greedyStep`. -/
noncomputable def greedyLoop (I : DDPInstance n τ ℝ) :
    List (Fin n) → GreedyState n τ → TimeM ℕ (GreedyState n τ)
  | [], st => pure st
  | j :: js, st => do
    let st' ← greedyStep I st j
    greedyLoop I js st'

/-- **Algorithm 1 (, `GreedyAlgoForDDP`, `main.tex:285-311`)**: sorts all
deliveries by non-decreasing launch time using `Cslib.Algorithms.Lean.TimeM.mergeSort` and
greedily assigns each delivery using the AVL tree `T`, recording exact operation counts in
`TimeM ℕ`. -/
noncomputable def greedyAlgoForDDP (I : DDPInstance n τ ℝ) : TimeM ℕ (GreedyResult n) := do
  let entries := (List.finRange n).map fun j => SortEntry.mk (I.launch j) j
  let sorted ← TimeM.mergeSort entries
  let init : GreedyState n τ := ⟨0, .nil, fun _ => ∅⟩
  let final ← greedyLoop I (sorted.map SortEntry.idx) init
  pure ⟨final.opened, fun i => final.assign i.val⟩

/-- Loop invariant maintained by `greedyLoop` after processing a set `done : Finset (Fin n)` of
deliveries. -/
private structure GreedyInv (I : DDPInstance n τ ℝ) (done : Finset (Fin n))
    (st : GreedyState n τ) : Prop where
  tree_valid : st.tree.Valid
  assign_empty_ge : ∀ i, st.opened ≤ i → st.assign i = ∅
  assign_nonempty : ∀ i < st.opened, (st.assign i).Nonempty
  assign_disjoint : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (st.assign i₁) (st.assign i₂)
  assign_union : ∀ j : Fin n, j ∈ done ↔ ∃ i < st.opened, j ∈ st.assign i
  assign_feasible : ∀ i < st.opened, I.IsFeasibleSet (st.assign i)
  tree_nodes_iff : ∀ u : GreedyNode τ ℝ, u ∈ st.tree.elements ↔
    u.index < st.opened ∧
    u.key = I.budget - I.setWeight (st.assign u.index) ∧
    (∀ k ∈ st.assign u.index, I.rendezvous k ≤ u.data) ∧
    (∃ k ∈ st.assign u.index, I.rendezvous k = u.data)
  tree_has_drone : ∀ i < st.opened, ∃ u ∈ st.tree.elements, u.index = i
  opened_obstruction : ∀ i₂ < st.opened, ∃ j ∈ st.assign i₂, ∀ i₁ < i₂,
    (∃ k ∈ st.assign i₁, I.Conflicts k j) ∨ I.budget < I.setWeight (st.assign i₁) + I.cost j

private theorem greedyInv_init (I : DDPInstance n τ ℝ) :
    GreedyInv I ∅ ⟨0, .nil, fun _ => ∅⟩ where
  tree_valid := AVLTree.valid_nil
  assign_empty_ge _ _ := rfl
  assign_nonempty _ hi := absurd hi (Nat.not_lt_zero _)
  assign_disjoint _ _ _ := Finset.disjoint_empty_left _
  assign_union _ := by simp
  assign_feasible _ hi := absurd hi (Nat.not_lt_zero _)
  tree_nodes_iff _ := by simp
  tree_has_drone _ hi := absurd hi (Nat.not_lt_zero _)
  opened_obstruction _ hi := absurd hi (Nat.not_lt_zero _)

private theorem card_tree_eq_opened {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : GreedyState n τ} (hinv : GreedyInv I done st) :
    st.tree.elements.card = st.opened := by
  have hinj : Set.InjOn GreedyNode.index (st.tree.elements : Set (GreedyNode τ ℝ)) := by
    intro u hu v hv hidx
    have hpu := (hinv.tree_nodes_iff u).mp hu
    have hpv := (hinv.tree_nodes_iff v).mp hv
    have hkey : u.key = v.key := by rw [hpu.2.1, hpv.2.1, hidx]
    have hdata : u.data = v.data := by
      obtain ⟨ku, hku, hdu⟩ := hpu.2.2.2
      obtain ⟨kv, hkv, hdv⟩ := hpv.2.2.2
      have h1 : u.data ≤ v.data := hdu ▸ hpv.2.2.1 ku (hidx ▸ hku)
      have h2 : v.data ≤ u.data := hdv ▸ hpu.2.2.1 kv (hidx.symm ▸ hkv)
      exact le_antisymm h1 h2
    exact GreedyNode.ext hkey hidx hdata
  have himg : st.tree.elements.image GreedyNode.index = Finset.range st.opened := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((hinv.tree_nodes_iff u).mp hu).1
    · intro hi
      exact hinv.tree_has_drone i hi
  rw [← Finset.card_range st.opened, ← himg, Finset.card_image_of_injOn hinj]

private theorem opened_le_done_card {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : GreedyState n τ} (hinv : GreedyInv I done st) :
    st.opened ≤ done.card := by
  classical
  by_cases h0 : st.opened = 0
  · omega
  · have hne0 : (st.assign 0).Nonempty := hinv.assign_nonempty 0 (Nat.pos_of_ne_zero h0)
    let j0 : Fin n := hne0.choose
    let pick : ℕ → Fin n := fun i =>
      if hi : i < st.opened then (hinv.assign_nonempty i hi).choose else j0
    have hinj : Set.InjOn pick (Finset.range st.opened : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h₁ : i₁ < st.opened := Finset.mem_range.mp hi₁
      have h₂ : i₂ < st.opened := Finset.mem_range.mp hi₂
      simp only [pick, h₁, h₂, ↓reduceDIte] at heq
      by_contra hne
      have hmem₁ := (hinv.assign_nonempty i₁ h₁).choose_spec
      have hmem₂ := (hinv.assign_nonempty i₂ h₂).choose_spec
      exact Finset.disjoint_left.mp (hinv.assign_disjoint i₁ i₂ hne) hmem₁ (heq ▸ hmem₂)
    have himg : (Finset.range st.opened).image pick ⊆ done := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have hlt : i < st.opened := Finset.mem_range.mp hi
      simp only [pick, hlt, ↓reduceDIte]
      exact (hinv.assign_union _).mpr ⟨i, hlt, (hinv.assign_nonempty i hlt).choose_spec⟩
    calc
      st.opened = (Finset.range st.opened).card := (Finset.card_range st.opened).symm
      _ = ((Finset.range st.opened).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ done.card := Finset.card_le_card himg

private theorem card_conflictingNodes_le_degree {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : GreedyState n τ} (hinv : GreedyInv I done st) {j : Fin n} (hj : j ∉ done)
    (hle : ∀ k ∈ done, I.launch k ≤ I.launch j) :
    (conflictingNodes st.tree (I.cost j) (I.launch j)).card ≤ I.intervalGraph.degree j := by
  classical
  have hex : ∀ u ∈ conflictingNodes st.tree (I.cost j) (I.launch j),
      ∃ k ∈ st.assign u.index, I.Conflicts k j := by
    intro u hu
    rw [conflictingNodes, Finset.mem_filter] at hu
    have hpu := (hinv.tree_nodes_iff u).mp hu.1
    obtain ⟨k, hk, hdata⟩ := hpu.2.2.2
    have hk_done : k ∈ done := (hinv.assign_union k).mpr ⟨u.index, hpu.1, hk⟩
    have hne : k ≠ j := fun h => hj (h ▸ hk_done)
    have hkj : I.Conflicts k j := by
      rw [DDPInstance.conflicts_iff]
      refine ⟨hne, ?_, ?_⟩
      · exact (hle k hk_done).trans (I.launch_le_rendezvous' j)
      · exact hdata ▸ hu.2.2
    exact ⟨k, hk, hkj⟩
  let f : GreedyNode τ ℝ → Fin n := fun u =>
    if hu : u ∈ conflictingNodes st.tree (I.cost j) (I.launch j) then (hex u hu).choose else j
  have hinj : Set.InjOn f (conflictingNodes st.tree (I.cost j) (I.launch j) : Set _) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h₁ : u₁ ∈ conflictingNodes st.tree (I.cost j) (I.launch j) := hu₁
    have h₂ : u₂ ∈ conflictingNodes st.tree (I.cost j) (I.launch j) := hu₂
    simp only [f, h₁, h₂, ↓reduceDIte] at heq
    have hmem₁ := (hex u₁ h₁).choose_spec.1
    have hmem₂ := (hex u₂ h₂).choose_spec.1
    have hidx : u₁.index = u₂.index := by
      by_contra hne
      exact Finset.disjoint_left.mp (hinv.assign_disjoint _ _ hne) hmem₁ (heq ▸ hmem₂)
    have hpu₁ := (hinv.tree_nodes_iff u₁).mp (Finset.mem_filter.mp h₁).1
    have hpu₂ := (hinv.tree_nodes_iff u₂).mp (Finset.mem_filter.mp h₂).1
    have hkey : u₁.key = u₂.key := by rw [hpu₁.2.1, hpu₂.2.1, hidx]
    have hdata : u₁.data = u₂.data := by
      obtain ⟨k₁, hk₁, hd₁⟩ := hpu₁.2.2.2
      obtain ⟨k₂, hk₂, hd₂⟩ := hpu₂.2.2.2
      exact le_antisymm (hd₁ ▸ hpu₂.2.2.1 k₁ (hidx ▸ hk₁))
        (hd₂ ▸ hpu₁.2.2.1 k₂ (hidx.symm ▸ hk₂))
    exact GreedyNode.ext hkey hidx hdata
  have hsub : (conflictingNodes st.tree (I.cost j) (I.launch j)).image f ⊆
      I.intervalGraph.neighborFinset j := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    simp only [f, hu, ↓reduceDIte, SimpleGraph.mem_neighborFinset, DDPInstance.intervalGraph_adj]
    exact (hex u hu).choose_spec.2.symm
  calc
    (conflictingNodes st.tree (I.cost j) (I.launch j)).card
        = ((conflictingNodes st.tree (I.cost j) (I.launch j)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (I.intervalGraph.neighborFinset j).card := Finset.card_le_card hsub
    _ = I.intervalGraph.degree j := rfl

private theorem greedyStep_inv_and_time {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : GreedyState n τ} (hinv : GreedyInv I done st) {j : Fin n} (hj : j ∉ done)
    (hle : ∀ k ∈ done, I.launch k ≤ I.launch j) :
    GreedyInv I (insert j done) (greedyStep I st j).ret ∧
      (greedyStep I st j).time ≤
        6 * Nat.log 2 (n + 1) + 2 * I.intervalGraph.degree j + 2 := by
  have hconf_le := card_conflictingNodes_le_degree hinv hj hle
  have hd : (conflictingNodes st.tree (I.cost j) (I.launch j)).card <
      I.intervalGraph.degree j + 1 := Nat.lt_succ_of_le hconf_le
  have hspec := findNode_spec hinv.tree_valid.ordered (I.cost j) (I.launch j) hd
  have hfind_time := findNode_time_le hinv.tree_valid.ordered hinv.tree_valid.heightConsistent
    (I.cost j) (I.launch j) (I.intervalGraph.degree j + 1)
  have hheight : st.tree.cachedHeight ≤ 2 * Nat.log 2 (n + 1) := by
    have hlog := hinv.tree_valid.cachedHeight_le_two_mul_log
    have hcard : st.tree.elements.card ≤ n := by
      rw [card_tree_eq_opened hinv]
      exact (opened_le_done_card hinv).trans (by simpa using Finset.card_le_univ done)
    exact hlog.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard 1)))
  have hj_not_assign : ∀ i, j ∉ st.assign i := fun i hmem => by
    by_cases hi : i < st.opened
    · exact hj ((hinv.assign_union j).mpr ⟨i, hi, hmem⟩)
    · rw [hinv.assign_empty_ge i (not_lt.mp hi)] at hmem
      exact Finset.notMem_empty j hmem
  simp only [greedyStep, TimeM.ret_bind, TimeM.time_bind]
  generalize hF : (findNode st.tree (I.cost j) (I.launch j)
      (I.intervalGraph.degree j + 1)).ret = pF at hspec ⊢
  rcases pF with ⟨res, d'⟩
  cases res with
  | some u =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    obtain ⟨hu_mem, hu_key, hu_data⟩ := hspec
    have hpu := (hinv.tree_nodes_iff u).mp hu_mem
    let data' := max (I.rendezvous j) u.data
    let u' : GreedyNode τ ℝ := ⟨u.key - I.cost j, u.index, data'⟩
    let t₁ := AVLTree.erase u st.tree
    let t₂ := AVLTree.insert u' t₁
    have ht₁_valid : t₁.Valid := AVLTree.valid_erase hinv.tree_valid u
    have ht₂_valid : t₂.Valid := AVLTree.valid_insert ht₁_valid u'
    have ht₁_el : t₁.elements = st.tree.elements.erase u :=
      AVLTree.elements_erase hinv.tree_valid.ordered u
    have ht₂_el : t₂.elements = insert u' (st.tree.elements.erase u) := by
      rw [AVLTree.elements_insert, ht₁_el]
    have hweight_ins : I.setWeight (insert j (st.assign u.index)) =
        I.cost j + I.setWeight (st.assign u.index) := by
      rw [DDPInstance.setWeight_eq_sum, DDPInstance.setWeight_eq_sum,
        Finset.sum_insert (hj_not_assign u.index)]
    constructor
    · refine ⟨ht₂_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · intro i hi
        have hne : i ≠ u.index := by omega
        simp [hne, hinv.assign_empty_ge i hi]
      · intro i hi
        split_ifs
        · exact ⟨j, Finset.mem_insert_self j _⟩
        · exact hinv.assign_nonempty i hi
      · intro i₁ i₂ hne
        by_cases h₁ : i₁ = u.index <;> by_cases h₂ : i₂ = u.index <;> simp only [h₁, h₂, ↓reduceIte]
        · exact absurd (h₁.trans h₂.symm) hne
        · subst h₁
          rw [Finset.disjoint_insert_left]
          exact ⟨hj_not_assign i₂, hinv.assign_disjoint _ _ hne⟩
        · subst h₂
          rw [Finset.disjoint_insert_right]
          exact ⟨hj_not_assign i₁, hinv.assign_disjoint _ _ hne⟩
        · exact hinv.assign_disjoint i₁ i₂ hne
      · intro k
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hk)
          · exact ⟨u.index, hpu.1, by simp⟩
          · obtain ⟨i, hi, hki⟩ := (hinv.assign_union k).mp hk
            refine ⟨i, hi, ?_⟩
            split_ifs
            · exact Finset.mem_insert_of_mem hki
            · exact hki
        · rintro ⟨i, hi, hki⟩
          split_ifs at hki with hiu
          · rcases Finset.mem_insert.mp hki with rfl | hki'
            · exact Or.inl rfl
            · exact Or.inr ((hinv.assign_union k).mpr ⟨i, hi, hki'⟩)
          · exact Or.inr ((hinv.assign_union k).mpr ⟨i, hi, hki⟩)
      · intro i hi
        split_ifs with hiu
        · subst hiu
          rw [DDPInstance.isFeasibleSet_iff]
          have hold := (DDPInstance.isFeasibleSet_iff _ _).mp (hinv.assign_feasible u.index hpu.1)
          refine ⟨?_, ?_⟩
          · rw [DDPInstance.isCompatibleSet_iff]
            intro a ha b hb hne
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hne
            · rw [DDPInstance.compatible_iff]
              exact Or.inr (lt_of_le_of_lt (hpu.2.2.1 b hb') hu_data)
            · rw [DDPInstance.compatible_iff]
              exact Or.inl (lt_of_le_of_lt (hpu.2.2.1 a ha') hu_data)
            · exact (DDPInstance.isCompatibleSet_iff _ _).mp hold.1 a ha' b hb' hne
          · rw [hweight_ins]
            linarith [hpu.2.1, hu_key]
        · exact hinv.assign_feasible i hi
      · intro v
        rw [ht₂_el, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hvne, hvmem⟩)
          · refine ⟨hpu.1, ?_, ?_, ?_⟩
            · simp only [u', ↓reduceIte]
              rw [hweight_ins, hpu.2.1]
              ring
            · intro k hk
              simp only [u', ↓reduceIte, Finset.mem_insert] at hk
              rcases hk with rfl | hk'
              · exact le_max_left _ _
              · exact (hpu.2.2.1 k hk').trans (le_max_right _ _)
            · rcases le_total (I.rendezvous j) u.data with hmax | hmax
              · obtain ⟨k, hk, hdk⟩ := hpu.2.2.2
                refine ⟨k, by simp [u', hk], ?_⟩
                simp [u', data', max_eq_right hmax, hdk]
              · refine ⟨j, by simp [u'], ?_⟩
                simp [u', data', max_eq_left hmax]
          · have hpv := (hinv.tree_nodes_iff v).mp hvmem
            have hidx_ne : v.index ≠ u.index := by
              intro hidx
              apply hvne
              have hkey : v.key = u.key := by rw [hpv.2.1, hpu.2.1, hidx]
              have hdata : v.data = u.data := by
                obtain ⟨kv, hkv, hdv⟩ := hpv.2.2.2
                obtain ⟨ku, hku, hdu⟩ := hpu.2.2.2
                exact le_antisymm (hdv ▸ hpu.2.2.1 kv (hidx ▸ hkv))
                  (hdu ▸ hpv.2.2.1 ku (hidx.symm ▸ hku))
              exact GreedyNode.ext hkey hidx hdata
            simpa [hidx_ne] using hpv
        · rintro ⟨hvlt, hvkey, hvle, hvex⟩
          by_cases hidx : v.index = u.index
          · left
            have hkey' : v.key = u'.key := by
              simp only [u']
              rw [hvkey]
              simp only [hidx, ↓reduceIte]
              rw [hweight_ins, hpu.2.1]
              ring
            have hdata' : v.data = u'.data := by
              simp only [u', data']
              have h1 : I.rendezvous j ≤ v.data := hvle j (by simp [hidx])
              obtain ⟨ku, hku, hdu⟩ := hpu.2.2.2
              have h2 : u.data ≤ v.data := hdu ▸ hvle ku (by simp [hidx, hku])
              obtain ⟨kv, hkv, hdv⟩ := hvex
              simp only [hidx, ↓reduceIte, Finset.mem_insert] at hkv
              have h3 : v.data ≤ max (I.rendezvous j) u.data := by
                rcases hkv with rfl | hkv'
                · exact hdv ▸ le_max_left _ _
                · exact hdv ▸ (hpu.2.2.1 kv hkv').trans (le_max_right _ _)
              exact le_antisymm h3 (max_le h1 h2)
            exact GreedyNode.ext hkey' hidx hdata'
          · right
            have hvmem : v ∈ st.tree.elements := (hinv.tree_nodes_iff v).mpr
              ⟨hvlt, by simpa [hidx] using hvkey, by simpa [hidx] using hvle,
                by simpa [hidx] using hvex⟩
            exact ⟨fun h => hidx (congrArg GreedyNode.index h), hvmem⟩
      · intro i hi
        by_cases hiu : i = u.index
        · exact ⟨u', by rw [ht₂_el]; exact Finset.mem_insert_self _ _, hiu.symm⟩
        · obtain ⟨v, hv, rfl⟩ := hinv.tree_has_drone i hi
          refine ⟨v, ?_, rfl⟩
          rw [ht₂_el]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hiu (congrArg GreedyNode.index h), hv⟩)
      · intro i₂ hi₂
        obtain ⟨j₂, hj₂, hobs⟩ := hinv.opened_obstruction i₂ hi₂
        refine ⟨j₂, ?_, ?_⟩
        · split_ifs
          · exact Finset.mem_insert_of_mem hj₂
          · exact hj₂
        · intro i₁ hi₁
          rcases hobs i₁ hi₁ with ⟨k, hk, hconf⟩ | hgt
          · left
            refine ⟨k, ?_, hconf⟩
            split_ifs
            · exact Finset.mem_insert_of_mem hk
            · exact hk
          · right
            split_ifs with hi₁u
            · subst hi₁u
              rw [hweight_ins]
              linarith [I.cost_pos' j]
            · exact hgt
    · have herase : AVLTree.eraseVisits u st.tree ≤ st.tree.cachedHeight :=
        AVLTree.eraseVisits_le_cachedHeight hinv.tree_valid.heightConsistent u
      have ht₁_h : t₁.cachedHeight ≤ st.tree.cachedHeight :=
        (AVLTree.cachedHeight_erase_bounds hinv.tree_valid u).1
      have hins : AVLTree.searchVisits u' t₁ ≤ t₁.cachedHeight :=
        AVLTree.searchVisits_le_cachedHeight ht₁_valid.heightConsistent u'
      change (findNode st.tree (I.cost j) (I.launch j) (I.intervalGraph.degree j + 1)).time +
          (AVLTree.eraseVisits u st.tree + AVLTree.searchVisits u' t₁ + 1) ≤ _
      omega
  | none =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    obtain ⟨hall_infeas, _, _⟩ := hspec
    let uNew : GreedyNode τ ℝ := ⟨I.budget - I.cost j, st.opened, I.rendezvous j⟩
    let t' := AVLTree.insert uNew st.tree
    have ht'_valid : t'.Valid := AVLTree.valid_insert hinv.tree_valid uNew
    have ht'_el : t'.elements = insert uNew st.tree.elements :=
      AVLTree.elements_insert uNew st.tree
    constructor
    · refine ⟨ht'_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · intro i hi
        have hne : i ≠ st.opened := by omega
        simp [hne, hinv.assign_empty_ge i (by omega)]
      · intro i hi
        split_ifs with hieq
        · exact ⟨j, Finset.mem_singleton_self j⟩
        · exact hinv.assign_nonempty i (by omega)
      · intro i₁ i₂ hne
        by_cases h₁ : i₁ = st.opened <;> by_cases h₂ : i₂ = st.opened <;>
          simp only [h₁, h₂, ↓reduceIte]
        · exact absurd (h₁.trans h₂.symm) hne
        · subst h₁
          rw [Finset.disjoint_singleton_left]
          exact hj_not_assign i₂
        · subst h₂
          rw [Finset.disjoint_singleton_right]
          exact hj_not_assign i₁
        · exact hinv.assign_disjoint i₁ i₂ hne
      · intro k
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hk)
          · exact ⟨st.opened, Nat.lt_succ_self _, by simp⟩
          · obtain ⟨i, hi, hki⟩ := (hinv.assign_union k).mp hk
            refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
            have hne : i ≠ st.opened := by omega
            simp [hne, hki]
        · rintro ⟨i, hi, hki⟩
          split_ifs at hki with hieq
          · rw [Finset.mem_singleton] at hki
            exact Or.inl hki
          · exact Or.inr ((hinv.assign_union k).mpr ⟨i, by omega, hki⟩)
      · intro i hi
        split_ifs with hieq
        · exact I.isFeasibleSet_singleton j
        · exact hinv.assign_feasible i (by omega)
      · intro v
        rw [ht'_el, Finset.mem_insert]
        constructor
        · rintro (rfl | hvmem)
          · refine ⟨Nat.lt_succ_self _, ?_, ?_, ?_⟩
            · simp [uNew, DDPInstance.setWeight_eq_sum]
            · intro k hk
              simp only [uNew, ↓reduceIte, Finset.mem_singleton] at hk
              subst hk; exact le_rfl
            · exact ⟨j, by simp [uNew], rfl⟩
          · have hpv := (hinv.tree_nodes_iff v).mp hvmem
            have hne : v.index ≠ st.opened := by omega
            exact ⟨Nat.lt_succ_of_lt hpv.1, by simpa [hne] using hpv.2.1,
              by simpa [hne] using hpv.2.2.1, by simpa [hne] using hpv.2.2.2⟩
        · rintro ⟨hvlt, hvkey, hvle, hvex⟩
          by_cases hidx : v.index = st.opened
          · left
            have hkey' : v.key = uNew.key := by
              simp only [uNew]
              rw [hvkey]
              simp only [hidx, ↓reduceIte]
              rw [DDPInstance.setWeight_eq_sum, Finset.sum_singleton]
            have hdata' : v.data = uNew.data := by
              obtain ⟨k, hk, hdk⟩ := hvex
              simp only [hidx, ↓reduceIte, Finset.mem_singleton] at hk
              subst hk
              exact hdk.symm
            exact GreedyNode.ext hkey' hidx hdata'
          · right
            have hlt : v.index < st.opened := by omega
            exact (hinv.tree_nodes_iff v).mpr ⟨hlt, by simpa [hidx] using hvkey,
              by simpa [hidx] using hvle, by simpa [hidx] using hvex⟩
      · intro i hi
        by_cases hieq : i = st.opened
        · exact ⟨uNew, by rw [ht'_el]; exact Finset.mem_insert_self _ _, hieq.symm⟩
        · obtain ⟨v, hv, rfl⟩ := hinv.tree_has_drone i (by omega)
          exact ⟨v, by rw [ht'_el]; exact Finset.mem_insert_of_mem hv, rfl⟩
      · intro i₂ hi₂
        by_cases hi₂eq : i₂ = st.opened
        · subst hi₂eq
          refine ⟨j, by simp, fun i₁ hi₁ => ?_⟩
          have hne : i₁ ≠ st.opened := by omega
          simp only [hne, ↓reduceIte]
          obtain ⟨u, hu_mem, hu_idx⟩ := hinv.tree_has_drone i₁ hi₁
          have hpu := (hinv.tree_nodes_iff u).mp hu_mem
          rcases hall_infeas u hu_mem with hlt | hdata
          · right
            rw [hpu.2.1, hu_idx] at hlt
            linarith
          · left
            obtain ⟨k, hk, hdk⟩ := hpu.2.2.2
            rw [hu_idx] at hk
            have hk_done : k ∈ done := (hinv.assign_union k).mpr ⟨i₁, hi₁, hk⟩
            refine ⟨k, hk, ?_⟩
            rw [DDPInstance.conflicts_iff]
            exact ⟨fun h => hj (h ▸ hk_done),
              (hle k hk_done).trans (I.launch_le_rendezvous' j), hdk ▸ hdata⟩
        · obtain ⟨j₂, hj₂, hobs⟩ := hinv.opened_obstruction i₂ (by omega)
          refine ⟨j₂, by simp [hi₂eq, hj₂], fun i₁ hi₁ => ?_⟩
          have hi₁ne : i₁ ≠ st.opened := by omega
          simpa [hi₁ne] using hobs i₁ hi₁
    · have hins : AVLTree.searchVisits uNew st.tree ≤ st.tree.cachedHeight :=
        AVLTree.searchVisits_le_cachedHeight hinv.tree_valid.heightConsistent uNew
      change (findNode st.tree (I.cost j) (I.launch j) (I.intervalGraph.degree j + 1)).time +
          (AVLTree.searchVisits uNew st.tree + 1) ≤ _
      omega

private theorem greedyLoop_inv_and_time (I : DDPInstance n τ ℝ) (js : List (Fin n))
    (done : Finset (Fin n)) (st : GreedyState n τ)
    (hinv : GreedyInv I done st)
    (hnodup : js.Nodup)
    (hdisj : ∀ j ∈ js, j ∉ done)
    (hsorted : js.Pairwise fun a b => I.launch a ≤ I.launch b)
    (hdone_le : ∀ k ∈ done, ∀ j ∈ js, I.launch k ≤ I.launch j) :
    GreedyInv I (done ∪ js.toFinset) (greedyLoop I js st).ret ∧
      (greedyLoop I js st).time ≤
        js.length * (6 * Nat.log 2 (n + 1) + 2) +
          2 * (js.map fun j => I.intervalGraph.degree j).sum := by
  induction js generalizing done st with
  | nil =>
    simpa [greedyLoop] using hinv
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hsorted
    have hj_not : j ∉ done := hdisj j List.mem_cons_self
    have hstep := greedyStep_inv_and_time hinv hj_not fun k hk =>
      hdone_le k hk j List.mem_cons_self
    have hdisj' : ∀ j' ∈ js, j' ∉ insert j done := fun j' hj' hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hnodup.1 hj'
      · exact hdisj j' (List.mem_cons_of_mem _ hj') hmem'
    have hdone_le' : ∀ k ∈ insert j done, ∀ j' ∈ js, I.launch k ≤ I.launch j' :=
      fun k hk j' hj' => by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hsorted.1 j' hj'
        · exact hdone_le k hk' j' (List.mem_cons_of_mem _ hj')
    have hrec := ih (insert j done) (greedyStep I st j).ret hstep.1 hnodup.2 hdisj'
      hsorted.2 hdone_le'
    have hunion : insert j done ∪ js.toFinset = done ∪ (j :: js).toFinset := by
      ext k
      simp
    rw [hunion] at hrec
    refine ⟨by simpa [greedyLoop] using hrec.1, ?_⟩
    simp only [greedyLoop, TimeM.time_bind, List.length_cons, List.map_cons, List.sum_cons]
    have ht1 := hstep.2
    have ht2 := hrec.2
    have hmul : (js.length + 1) * (6 * Nat.log 2 (n + 1) + 2) =
        js.length * (6 * Nat.log 2 (n + 1) + 2) + (6 * Nat.log 2 (n + 1) + 2) := by
      ring
    omega

private theorem greedyAlgoForDDP_final_inv (I : DDPInstance n τ ℝ) :
    let sorted := ⟪TimeM.mergeSort ((List.finRange n).map fun j => SortEntry.mk (I.launch j) j)⟫
    let final := ⟪greedyLoop I (sorted.map SortEntry.idx) ⟨0, .nil, fun _ => ∅⟩⟫
    GreedyInv I Finset.univ final ∧
      (greedyAlgoForDDP I).ret = ⟨final.opened, fun i => final.assign i.val⟩ ∧
      (greedyAlgoForDDP I).time ≤
        n * Nat.clog 2 n + n * (6 * Nat.log 2 (n + 1) + 2) + 4 * I.edgeCount := by
  let entries := (List.finRange n).map fun j => SortEntry.mk (I.launch j) j
  let sorted := ⟪TimeM.mergeSort entries⟫
  have hperm : sorted ~ entries := TimeM.mergeSort_perm entries
  have hsort : sorted.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted entries
  have hperm_idx : sorted.map SortEntry.idx ~ List.finRange n := by
    have h1 := hperm.map SortEntry.idx
    have h2 : entries.map SortEntry.idx = List.finRange n := by
      simp [entries, Function.comp_def]
    rwa [h2] at h1
  have hnodup : (sorted.map SortEntry.idx).Nodup :=
    hperm_idx.nodup_iff.mpr (List.nodup_finRange n)
  have htoFinset : (sorted.map SortEntry.idx).toFinset = Finset.univ := by
    ext j
    simp [hperm_idx.mem_iff]
  have hlaunch_eq : ∀ e ∈ sorted, e.launch = I.launch e.idx := fun e he => by
    have hmem : e ∈ entries := hperm.mem_iff.mp he
    simp only [entries, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    rfl
  have hsorted_idx : (sorted.map SortEntry.idx).Pairwise fun a b => I.launch a ≤ I.launch b := by
    rw [List.pairwise_map]
    exact hsort.imp_of_mem fun {a b} ha hb hab => by
      rw [← hlaunch_eq a ha, ← hlaunch_eq b hb]
      exact SortEntry.launch_le_of_le hab
  have hloop := greedyLoop_inv_and_time I (sorted.map SortEntry.idx) ∅ ⟨0, .nil, fun _ => ∅⟩
    (greedyInv_init I) hnodup (fun _ _ => Finset.notMem_empty _) hsorted_idx
    (fun _ hk => (Finset.notMem_empty _ hk).elim)
  rw [Finset.empty_union, htoFinset] at hloop
  refine ⟨hloop.1, rfl, ?_⟩
  have hsort_time : (TimeM.mergeSort entries).time ≤ n * Nat.clog 2 n := by
    have ht := TimeM.mergeSort_time entries
    simpa [entries] using ht
  have hlen : (sorted.map SortEntry.idx).length = n := by
    simpa using hperm_idx.length_eq
  have hdeg_sum : ((sorted.map SortEntry.idx).map fun j => I.intervalGraph.degree j).sum =
      2 * I.edgeCount := by
    have h1 := (hperm_idx.map fun j => I.intervalGraph.degree j).sum_eq
    have h2 : ((List.finRange n).map fun j => I.intervalGraph.degree j).sum =
        ∑ j : Fin n, I.intervalGraph.degree j := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]
      congr 1
      ext j
      simp
    rw [h1, h2]
    exact I.sum_degrees_eq_two_mul_edgeCount
  have htime_eq : (greedyAlgoForDDP I).time =
      (TimeM.mergeSort entries).time +
        (greedyLoop I (sorted.map SortEntry.idx) ⟨0, .nil, fun _ => ∅⟩).time := by
    simp [greedyAlgoForDDP, entries, sorted]
  rw [htime_eq]
  have hl := hloop.2
  rw [hlen, hdeg_sum] at hl
  omega

/-! ### 3. Feasibility, Lemma 1, Lemma 2, and Theorem 2 -/

/-- Algorithm 1 (`GreedyAlgoForDDP`) always returns a feasible, all-used (every opened drone
nonempty) DDP schedule (`main.tex:426`). -/
theorem greedyAlgoForDDP_used (I : DDPInstance n τ ℝ) :
    I.IsUsedSchedule (greedyAlgoForDDP I).ret.assignments := by
  obtain ⟨hinv, hret, _⟩ := greedyAlgoForDDP_final_inv I
  rw [hret, DDPInstance.isUsedSchedule_iff]
  refine ⟨⟨?_, ?_, ?_⟩, fun i => hinv.assign_nonempty i.val i.isLt⟩
  · intro j
    obtain ⟨i, hi, hji⟩ := (hinv.assign_union j).mp (Finset.mem_univ j)
    exact ⟨⟨i, hi⟩, hji⟩
  · intro i₁ i₂ hne
    exact hinv.assign_disjoint i₁.val i₂.val fun h => hne (Fin.ext h)
  · intro i
    exact hinv.assign_feasible i.val i.isLt

/-- **Lemma 1 (, `main.tex:394-407`)**: if `m` is the number of used
(opened) drones returned by Algorithm 1 (`GreedyAlgoForDDP`), then at least `m - Δ - 1` drones
have used energy cost at least `B / 2`, written cleanly without truncated subtraction as
`m ≤ |{i | W(S_i) ≥ B / 2}| + Δ + 1`. -/
theorem lemma1_factor (I : DDPInstance n τ ℝ) :
    let res := (greedyAlgoForDDP I).ret
    res.numDrones ≤
      (Finset.univ.filter fun i : Fin res.numDrones =>
        I.budget / 2 ≤ I.setWeight (res.assignments i)).card + I.maxDegree + 1 := by
  classical
  obtain ⟨hinv, hret, _⟩ := greedyAlgoForDDP_final_inv I
  dsimp only
  rw [hret]
  set final := ⟪greedyLoop I
    (⟪TimeM.mergeSort ((List.finRange n).map fun j => SortEntry.mk (I.launch j) j)⟫.map
      SortEntry.idx)
    ⟨0, .nil, fun _ => ∅⟩⟫
  let heavy : Finset (Fin final.opened) :=
    Finset.univ.filter fun i => I.budget / 2 ≤ I.setWeight (final.assign i.val)
  let light : Finset (Fin final.opened) :=
    Finset.univ.filter fun i => I.setWeight (final.assign i.val) < I.budget / 2
  have hpart : heavy.card + light.card = final.opened := by
    have hunion : heavy ∪ light = Finset.univ := by
      ext i
      simp only [heavy, light, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    have hdisj : Disjoint heavy light := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [heavy, light, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hlight : light.card ≤ I.maxDegree + 1 := by
    by_contra hgt
    push Not at hgt
    have hne : light.Nonempty := Finset.card_pos.mp (by omega)
    let imax : Fin final.opened := light.max' hne
    have himax_mem : imax ∈ light := Finset.max'_mem light hne
    have himax_lt : I.setWeight (final.assign imax.val) < I.budget / 2 :=
      (Finset.mem_filter.mp himax_mem).2
    obtain ⟨j, hj, hobs⟩ := hinv.opened_obstruction imax.val imax.isLt
    have hcj : I.cost j ≤ I.setWeight (final.assign imax.val) := by
      rw [DDPInstance.setWeight_eq_sum]
      exact Finset.single_le_sum (fun k _ => (I.cost_pos' k).le) hj
    let rest := light.erase imax
    have hrest_eq : rest.card = light.card - 1 := Finset.card_erase_of_mem himax_mem
    have hrest_card : I.maxDegree + 1 ≤ rest.card := by omega
    have hex : ∀ i ∈ rest, ∃ k ∈ final.assign i.val, I.Conflicts k j := by
      intro i hi
      have hi_mem : i ∈ light := Finset.mem_of_mem_erase hi
      have hi_ne : i ≠ imax := (Finset.mem_erase.mp hi).1
      have hi_le : i ≤ imax := Finset.le_max' light i hi_mem
      have hi_lt : i.val < imax.val := lt_of_le_of_ne hi_le (fun h => hi_ne (Fin.ext h))
      have hi_wt : I.setWeight (final.assign i.val) < I.budget / 2 :=
        (Finset.mem_filter.mp hi_mem).2
      rcases hobs i.val hi_lt with hconf | hbud
      · exact hconf
      · exfalso
        linarith
    let f : Fin final.opened → Fin n := fun i =>
      if hi : i ∈ rest then (hex i hi).choose else j
    have hinj : Set.InjOn f (rest : Set (Fin final.opened)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h₁ : i₁ ∈ rest := hi₁
      have h₂ : i₂ ∈ rest := hi₂
      simp only [f, h₁, h₂, ↓reduceDIte] at heq
      by_contra hne
      have hne' : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
      exact Finset.disjoint_left.mp (hinv.assign_disjoint _ _ hne')
        (hex i₁ h₁).choose_spec.1 (heq ▸ (hex i₂ h₂).choose_spec.1)
    have hsub : rest.image f ⊆ I.intervalGraph.neighborFinset j := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      simp only [f, hi, ↓reduceDIte, SimpleGraph.mem_neighborFinset, DDPInstance.intervalGraph_adj]
      exact (hex i hi).choose_spec.2.symm
    have hle_deg : rest.card ≤ I.intervalGraph.degree j := by
      calc
        rest.card = (rest.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (I.intervalGraph.neighborFinset j).card := Finset.card_le_card hsub
        _ = I.intervalGraph.degree j := rfl
    have hdeg := I.degree_le_maxDegree j
    omega
  have hheavy_eq : heavy = Finset.univ.filter fun i : Fin final.opened =>
      I.budget / 2 ≤ I.setWeight (final.assign i.val) := by
    ext i
    simp [heavy]
  dsimp only
  rw [← hheavy_eq]
  omega

/-- **Lemma 2 (, `main.tex:408-420`, explicit all-`n` bound)**:
Algorithm 1 (`GreedyAlgoForDDP`) runs in at most
`7 * n * Nat.clog 2 (n + 1) + 4 * n_e + 2 * n` operations. -/
theorem lemma1_compl (I : DDPInstance n τ ℝ) :
    (greedyAlgoForDDP I).time ≤ 7 * n * Nat.clog 2 (n + 1) + 4 * I.edgeCount + 2 * n := by
  obtain ⟨_, _, htime⟩ := greedyAlgoForDDP_final_inv I
  have h1 : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_monotone 2 (Nat.le_succ n)
  have h2 : Nat.log 2 (n + 1) ≤ Nat.clog 2 (n + 1) := Nat.log_le_clog 2 (n + 1)
  have hm1 : n * Nat.clog 2 n ≤ n * Nat.clog 2 (n + 1) := Nat.mul_le_mul_left n h1
  have hm2 : n * (6 * Nat.log 2 (n + 1) + 2) ≤ 6 * n * Nat.clog 2 (n + 1) + 2 * n := by
    calc
      n * (6 * Nat.log 2 (n + 1) + 2) = 6 * n * Nat.log 2 (n + 1) + 2 * n := by ring
      _ ≤ 6 * n * Nat.clog 2 (n + 1) + 2 * n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (6 * n) h2) _
  have h7 : n * Nat.clog 2 (n + 1) + 6 * n * Nat.clog 2 (n + 1) =
      7 * n * Nat.clog 2 (n + 1) := by ring
  omega

/-- **Lemma 2 (, asymptotic `O(n log n + n_e)` form for `n ≥ 2`)**:
for every `n ≥ 2`, Algorithm 1 takes at most `16 * (n * Nat.clog 2 n + n_e)` operations. -/
theorem lemma1_compl_bigO (hn : 2 ≤ n) (I : DDPInstance n τ ℝ) :
    (greedyAlgoForDDP I).time ≤ 16 * (n * Nat.clog 2 n + I.edgeCount) := by
  have h := lemma1_compl I
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have h2 : Nat.clog 2 2 ≤ Nat.clog 2 n := Nat.clog_monotone 2 hn
    have h1 : Nat.clog 2 2 = 1 := by decide
    omega
  have hclog_succ : Nat.clog 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have h2 : n + 1 ≤ 2 ^ (Nat.clog 2 n + 1) := by
      rw [pow_succ]
      omega
    exact Nat.clog_le_of_le_pow h2
  have hmul_succ : n * Nat.clog 2 (n + 1) ≤ 2 * (n * Nat.clog 2 n) := by
    have hle1 : n * Nat.clog 2 (n + 1) ≤ n * (Nat.clog 2 n + 1) :=
      Nat.mul_le_mul_left n hclog_succ
    have hle2 : n ≤ n * Nat.clog 2 n := Nat.le_mul_of_pos_right n (by omega)
    nlinarith
  have hle_n : n ≤ n * Nat.clog 2 n := Nat.le_mul_of_pos_right n (by omega)
  nlinarith

/-- **Theorem 2 (, `main.tex:421-437`)**: Algorithm 1 (`GreedyAlgoForDDP`) is
an `O(n log n + n_e)`-time approximation algorithm for DDP that outputs a feasible all-used
schedule using at most `2 * OPT + (Δ + 1)` drones. -/
theorem theorem2_greedy_approx (I : DDPInstance n τ ℝ) :
    let res := (greedyAlgoForDDP I).ret
    I.IsUsedSchedule res.assignments ∧
      (greedyAlgoForDDP I).time ≤ 7 * n * Nat.clog 2 (n + 1) + 4 * I.edgeCount + 2 * n ∧
      res.numDrones ≤ 2 * I.opt + (I.maxDegree + 1) := by
  classical
  refine ⟨greedyAlgoForDDP_used I, lemma1_compl I, ?_⟩
  set res := (greedyAlgoForDDP I).ret
  let heavy : Finset (Fin res.numDrones) :=
    Finset.univ.filter fun i => I.budget / 2 ≤ I.setWeight (res.assignments i)
  have hfac : res.numDrones ≤ heavy.card + I.maxDegree + 1 := lemma1_factor I
  have hsched : I.IsFeasibleSchedule res.assignments :=
    (greedyAlgoForDDP_used I).isFeasibleSchedule
  have htot_eq : I.totalCost = ∑ i : Fin res.numDrones, I.setWeight (res.assignments i) :=
    DDPInstance.totalCost_eq_sum_setWeight hsched
  have hheavy_le : (heavy.card : ℝ) * (I.budget / 2) ≤ I.totalCost := by
    rw [htot_eq]
    calc
      (heavy.card : ℝ) * (I.budget / 2) = ∑ _i ∈ heavy, (I.budget / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ heavy, I.setWeight (res.assignments i) :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin res.numDrones, I.setWeight (res.assignments i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
          rw [DDPInstance.setWeight_eq_sum]
          exact Finset.sum_nonneg fun j _ => (I.cost_pos' j).le
  have hopt_ub : I.totalCost ≤ (I.opt : ℝ) * I.budget := I.totalCost_le_opt_mul_budget
  have hB : (0 : ℝ) < I.budget := I.budget_pos
  have hheavy_nat : heavy.card ≤ 2 * I.opt := by
    have hreal : (heavy.card : ℝ) ≤ (2 * I.opt : ℝ) := by nlinarith
    exact_mod_cast hreal
  omega

end GreedyAlgorithm

end Papers.arxiv_2208_14304
