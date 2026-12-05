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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2208_14304.Defs
public import Papers.arxiv_2208_14304.GreedyApprox
public import Papers.arxiv_2208_14304.IntervalColouring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Approximation Algorithm for DDP using Colouring (Section 4.2)

This module formalizes Section 4.2 (`main.tex:439-568`) and the Conclusion approximation-factor
remarks (`main.tex:573-574`) of Saswata Jana and Partha Sarathi Mandal, *Approximation Algorithms
for Drone Delivery Packing Problem* (`arXiv:2208.14304`), building on the optimal `ω(G)`-colouring
in `Papers.arxiv_2208_14304.IntervalColouring`:

* **Algorithm 4 (, `GreedyAlgoModified`)** and **Algorithm 5
  (, `FindModified`)** (`main.tex:460-504`): worst-fit greedy bin packing on
  each conflict-free colour class `J_k` using `Cslib.DataStructure.AVLTree` without `node.data`.
* **Lemma 3 (, `main.tex:506-518`)**: `W(J_k) > ((m_k - 1) / 2) * B`.
* **Algorithm 6 (, `ApprxAlgoWithColouring`, `main.tex:523-533`)**.
* **Lemma 4 (, `main.tex:535-546`)**: running time `O(n log n + n_e)`.
* **Theorem 3 (, `main.tex:548-568`)**: feasibility, `O(n log n + n_e)` time,
  and drone bound `∑ m_k ≤ 2 * OPT + ω` (strictly `< 2 * OPT + ω` for `n ≥ 1`, Eq. (14)).
* **Conclusion Corollaries (`main.tex:573-574`)**: `2 * OPT + ω ≤ 2 * OPT + (Δ + 1)` and
  `∑ m_k ≤ 3 * OPT` (3-factor approximation).

## Main definitions

* `Papers.arxiv_2208_14304.ModNode`, `findModified`, `greedyAlgoModified`: Algorithms 5 and 4.
* `Papers.arxiv_2208_14304.apprxAlgoWithColouring`: Algorithm 6 (`ApprxAlgoWithColouring`).

## Main results

* `Papers.arxiv_2208_14304.lemma3_color_weight`: Lemma 3.
* `Papers.arxiv_2208_14304.lemma4_colouring_compl`, `lemma4_colouring_compl_bigO`: Lemma 4.
* `Papers.arxiv_2208_14304.theorem3_colouring_approx`: Theorem 3.
* `Papers.arxiv_2208_14304.colouring_bound_le_greedy_bound`: `2 * OPT + ω ≤ 2 * OPT + (Δ + 1)`.
* `Papers.arxiv_2208_14304.colouring_three_approx`: `3`-factor approximation (`main.tex:574`).
-/

public section

namespace Papers.arxiv_2208_14304

open Cslib.Algorithms.Lean Cslib.DataStructure
open scoped Cslib.Algorithms.Lean.TimeM

/-! ### 1. Algorithms 4 & 5 (`GreedyAlgoModified`, `FindModified`) and Lemma 3 (`lemma-color`) -/

/-- Node stored in the balanced BST `T_k` of Algorithm 4 (`GreedyAlgoModified`, `main.tex:454`):
only `key` (remaining battery capacity) and `index` (drone index) are needed, since every
colour class `J_k` is already pairwise compatible. -/
@[ext]
structure ModNode (κ : Type*) where
  /-- Remaining battery capacity `node.key`. -/
  key : κ
  /-- Unique drone index `node.index` within colour class `k`. -/
  index : ℕ
  deriving Repr

/-- Lexicographic linear order on `ModNode κ`, ordered primarily by `key`. -/
instance instLinearOrderModNode {κ : Type*} [LinearOrder κ] :
    LinearOrder (ModNode κ) :=
  LinearOrder.lift'
    (fun u : ModNode κ => toLex (u.key, u.index))
    (fun a b h => by
      have h1 : a.key = b.key := congrArg (fun x => (ofLex x).1) h
      have h2 : a.index = b.index := congrArg (fun x => (ofLex x).2) h
      exact ModNode.ext h1 h2)

/-- Ordering on `ModNode` is monotone in `key`. -/
theorem ModNode.key_le_of_lt {κ : Type*} [LinearOrder κ] {u v : ModNode κ} (h : u < v) :
    u.key ≤ v.key := by
  have hlex : toLex (u.key, u.index) < toLex (v.key, v.index) := h
  rw [Prod.Lex.lt_iff] at hlex
  rcases hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- **Algorithm 5 (, `FindModified`, `main.tex:485-504`)**: descends the right
spine of the balanced BST `t` to find the maximum-key node, returning it iff its remaining
capacity is at least `c`. -/
def findModified {κ : Type*} [LinearOrder κ] (t : AVLTree (ModNode κ)) (c : κ) :
    TimeM ℕ (Option (ModNode κ)) :=
  match t with
  | .nil => ⟨none, 1⟩
  | .node u _ _ .nil => ⟨if c ≤ u.key then some u else none, 1⟩
  | .node _ _ _ r => do
    TimeM.tick 1
    findModified r c

/-- `findModified` visits at most `t.cachedHeight + 1` nodes along the right spine. -/
theorem findModified_time_le {κ : Type*} [LinearOrder κ] {t : AVLTree (ModNode κ)}
    (hc : t.HeightConsistent) (c : κ) :
    (findModified t c).time ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [findModified]
  | node u h l r _ ihr =>
    obtain ⟨hh, _, hcr⟩ := hc
    cases r with
    | nil => simp [findModified]
    | node ru rh rl rr =>
      have hr := ihr hcr
      simp only [findModified, TimeM.time_bind, TimeM.time_tick, AVLTree.cachedHeight_node]
        at hr hh ⊢
      omega

/-- Soundness and completeness of `findModified` (Algorithm 5): returns a maximum-key node with
`c ≤ u.key` when one exists, and `none` iff every node in `t` has `v.key < c`. -/
theorem findModified_spec {κ : Type*} [LinearOrder κ] {t : AVLTree (ModNode κ)}
    (ho : t.Ordered) (c : κ) :
    match (findModified t c).ret with
    | some u => u ∈ t.elements ∧ c ≤ u.key
    | none => ∀ v ∈ t.elements, v.key < c := by
  induction t with
  | nil => simp [findModified]
  | node u h l r _ ihr =>
    obtain ⟨hol, hor, hla, har⟩ := ho
    cases r with
    | nil =>
      simp only [findModified]
      split_ifs with hcu
      · exact ⟨by simp, hcu⟩
      · intro v hv
        rw [AVLTree.mem_elements_node] at hv
        rcases hv with rfl | hvl | hvr
        · exact not_le.mp hcu
        · exact lt_of_le_of_lt (ModNode.key_le_of_lt (hla v hvl)) (not_le.mp hcu)
        · simp at hvr
    | node ru rh rl rr =>
      have hr := ihr hor
      simp only [findModified, TimeM.ret_bind]
      generalize hF : (findModified (.node ru rh rl rr) c).ret = res at hr ⊢
      cases res with
      | some v =>
        dsimp only at hr
        exact ⟨by rw [AVLTree.mem_elements_node]; exact Or.inr (Or.inr hr.1), hr.2⟩
      | none =>
        dsimp only at hr
        have hru_lt : ru.key < c := hr ru (by simp)
        have hu_le : u.key ≤ ru.key := ModNode.key_le_of_lt (har ru (by simp))
        intro v hv
        rw [AVLTree.mem_elements_node] at hv
        rcases hv with rfl | hvl | hvr
        · exact lt_of_le_of_lt hu_le hru_lt
        · exact lt_of_le_of_lt ((ModNode.key_le_of_lt (hla v hvl)).trans hu_le) hru_lt
        · exact hr v hvr

section GreedyModified

variable {n : ℕ} {τ : Type} [LinearOrder τ]

/-- Internal state of Algorithm 4 (`GreedyAlgoModified`) on a single compatible subset `J_k`. -/
structure ModState (n : ℕ) where
  /-- Current number `m_k` of opened drones for colour class `k`. -/
  opened : ℕ
  /-- Balanced BST `T_k` storing `(remaining capacity, drone index)`. -/
  tree : AVLTree (ModNode ℝ)
  /-- Delivery assignments `S_{i_k}` for each drone index `i`. -/
  assign : ℕ → Finset (Fin n)

/-- One iteration of Algorithm 4 (`GreedyAlgoModified`, `main.tex:465-481`) for delivery `j`. -/
noncomputable def greedyModifiedStep (I : DDPInstance n τ ℝ) (st : ModState n) (j : Fin n) :
    TimeM ℕ (ModState n) := do
  let res ← findModified st.tree (I.cost j)
  match res with
  | some u =>
    let u' : ModNode ℝ := ⟨u.key - I.cost j, u.index⟩
    let t₁ := AVLTree.erase u st.tree
    let t₂ := AVLTree.insert u' t₁
    TimeM.tick (AVLTree.eraseVisits u st.tree + AVLTree.searchVisits u' t₁ + 1)
    pure
      { opened := st.opened
        tree := t₂
        assign := fun i => if i = u.index then insert j (st.assign i) else st.assign i }
  | none =>
    let uNew : ModNode ℝ := ⟨I.budget - I.cost j, st.opened⟩
    let t' := AVLTree.insert uNew st.tree
    TimeM.tick (AVLTree.searchVisits uNew st.tree + 1)
    pure
      { opened := st.opened + 1
        tree := t'
        assign := fun i => if i = st.opened then {j} else st.assign i }

/-- Loop of Algorithm 4 (`GreedyAlgoModified`) over a list of compatible deliveries. -/
noncomputable def greedyModifiedLoop (I : DDPInstance n τ ℝ) :
    List (Fin n) → ModState n → TimeM ℕ (ModState n)
  | [], st => pure st
  | j :: js, st => do
    let st' ← greedyModifiedStep I st j
    greedyModifiedLoop I js st'

/-- **Algorithm 4 (, `GreedyAlgoModified`, `main.tex:460-483`)**: runs
worst-fit greedy packing over a compatible list `js` of deliveries using `AVLTree`, returning
the number of opened drones `m_k` and their assignments. -/
noncomputable def greedyAlgoModified (I : DDPInstance n τ ℝ) (js : List (Fin n)) :
    TimeM ℕ (GreedyResult n) := do
  let final ← greedyModifiedLoop I js ⟨0, .nil, fun _ => ∅⟩
  pure ⟨final.opened, fun i => final.assign i.val⟩

private structure ModInv (I : DDPInstance n τ ℝ) (done : Finset (Fin n))
    (st : ModState n) : Prop where
  tree_valid : st.tree.Valid
  assign_empty_ge : ∀ i, st.opened ≤ i → st.assign i = ∅
  assign_nonempty : ∀ i < st.opened, (st.assign i).Nonempty
  assign_disjoint : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (st.assign i₁) (st.assign i₂)
  assign_union : ∀ j : Fin n, j ∈ done ↔ ∃ i < st.opened, j ∈ st.assign i
  assign_budget : ∀ i < st.opened, I.setWeight (st.assign i) ≤ I.budget
  tree_nodes_iff : ∀ u : ModNode ℝ, u ∈ st.tree.elements ↔
    u.index < st.opened ∧ u.key = I.budget - I.setWeight (st.assign u.index)
  tree_has_drone : ∀ i < st.opened, ∃ u ∈ st.tree.elements, u.index = i
  pairwise_overfull : ∀ i₁ i₂, i₁ < i₂ → i₂ < st.opened →
    I.budget < I.setWeight (st.assign i₁) + I.setWeight (st.assign i₂)

private theorem modInv_init (I : DDPInstance n τ ℝ) :
    ModInv I ∅ ⟨0, .nil, fun _ => ∅⟩ where
  tree_valid := AVLTree.valid_nil
  assign_empty_ge _ _ := rfl
  assign_nonempty _ hi := absurd hi (Nat.not_lt_zero _)
  assign_disjoint _ _ _ := Finset.disjoint_empty_left _
  assign_union _ := by simp
  assign_budget _ hi := absurd hi (Nat.not_lt_zero _)
  tree_nodes_iff _ := by simp
  tree_has_drone _ hi := absurd hi (Nat.not_lt_zero _)
  pairwise_overfull _ _ _ hi := absurd hi (Nat.not_lt_zero _)

private theorem card_modTree_eq_opened {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : ModState n} (hinv : ModInv I done st) :
    st.tree.elements.card = st.opened := by
  have hinj : Set.InjOn ModNode.index (st.tree.elements : Set (ModNode ℝ)) := by
    intro u hu v hv hidx
    have hpu := (hinv.tree_nodes_iff u).mp hu
    have hpv := (hinv.tree_nodes_iff v).mp hv
    exact ModNode.ext (by rw [hpu.2, hpv.2, hidx]) hidx
  have himg : st.tree.elements.image ModNode.index = Finset.range st.opened := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ ((hinv.tree_nodes_iff u).mp hu).1, hinv.tree_has_drone i⟩
  rw [← Finset.card_range st.opened, ← himg, Finset.card_image_of_injOn hinj]

private theorem mod_opened_le_done_card {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : ModState n} (hinv : ModInv I done st) :
    st.opened ≤ done.card := by
  classical
  by_cases h0 : st.opened = 0
  · omega
  · let j0 : Fin n := (hinv.assign_nonempty 0 (Nat.pos_of_ne_zero h0)).choose
    let pick : ℕ → Fin n := fun i =>
      if hi : i < st.opened then (hinv.assign_nonempty i hi).choose else j0
    have hinj : Set.InjOn pick (Finset.range st.opened : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h₁ : i₁ < st.opened := Finset.mem_range.mp hi₁
      have h₂ : i₂ < st.opened := Finset.mem_range.mp hi₂
      simp only [pick, h₁, h₂, ↓reduceDIte] at heq
      by_contra hne
      exact Finset.disjoint_left.mp (hinv.assign_disjoint i₁ i₂ hne)
        (hinv.assign_nonempty i₁ h₁).choose_spec
        (heq ▸ (hinv.assign_nonempty i₂ h₂).choose_spec)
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

private theorem greedyModifiedStep_inv_and_time {I : DDPInstance n τ ℝ} {done : Finset (Fin n)}
    {st : ModState n} {cap : ℕ} (hinv : ModInv I done st) (hdone_le : done.card ≤ cap)
    {j : Fin n} (hj : j ∉ done) :
    ModInv I (insert j done) (greedyModifiedStep I st j).ret ∧
      (greedyModifiedStep I st j).time ≤ 6 * Nat.log 2 (cap + 1) + 2 := by
  have hspec := findModified_spec hinv.tree_valid.ordered (I.cost j)
  have hfind_time := findModified_time_le hinv.tree_valid.heightConsistent (I.cost j)
  have hheight : st.tree.cachedHeight ≤ 2 * Nat.log 2 (cap + 1) := by
    have hlog := hinv.tree_valid.cachedHeight_le_two_mul_log
    have hcard : st.tree.elements.card ≤ cap := by
      rw [card_modTree_eq_opened hinv]
      exact (mod_opened_le_done_card hinv).trans hdone_le
    exact hlog.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard 1)))
  have hj_not_assign : ∀ i, j ∉ st.assign i := fun i hmem => by
    by_cases hi : i < st.opened
    · exact hj ((hinv.assign_union j).mpr ⟨i, hi, hmem⟩)
    · rw [hinv.assign_empty_ge i (not_lt.mp hi)] at hmem
      exact Finset.notMem_empty j hmem
  simp only [greedyModifiedStep, TimeM.ret_bind, TimeM.time_bind]
  generalize hF : (findModified st.tree (I.cost j)).ret = res at hspec ⊢
  cases res with
  | some u =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    obtain ⟨hu_mem, hu_key⟩ := hspec
    have hpu := (hinv.tree_nodes_iff u).mp hu_mem
    let u' : ModNode ℝ := ⟨u.key - I.cost j, u.index⟩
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
        by_cases h₁ : i₁ = u.index <;> by_cases h₂ : i₂ = u.index <;>
          simp only [h₁, h₂, ↓reduceIte]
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
          rw [hweight_ins]
          linarith [hpu.2, hu_key]
        · exact hinv.assign_budget i hi
      · intro v
        rw [ht₂_el, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hvne, hvmem⟩)
          · refine ⟨hpu.1, ?_⟩
            simp only [u', ↓reduceIte]
            rw [hweight_ins, hpu.2]
            ring
          · have hpv := (hinv.tree_nodes_iff v).mp hvmem
            have hidx_ne : v.index ≠ u.index := fun hidx =>
              hvne (ModNode.ext (by rw [hpv.2, hpu.2, hidx]) hidx)
            simpa [hidx_ne] using hpv
        · rintro ⟨hvlt, hvkey⟩
          by_cases hidx : v.index = u.index
          · left
            have hkey' : v.key = u'.key := by
              simp only [u']
              rw [hvkey]
              simp only [hidx, ↓reduceIte]
              rw [hweight_ins, hpu.2]
              ring
            exact ModNode.ext hkey' hidx
          · right
            have hvmem : v ∈ st.tree.elements := (hinv.tree_nodes_iff v).mpr
              ⟨hvlt, by simpa [hidx] using hvkey⟩
            exact ⟨fun h => hidx (congrArg ModNode.index h), hvmem⟩
      · intro i hi
        by_cases hiu : i = u.index
        · exact ⟨u', by rw [ht₂_el]; exact Finset.mem_insert_self _ _, hiu.symm⟩
        · obtain ⟨v, hv, rfl⟩ := hinv.tree_has_drone i hi
          exact ⟨v, by rw [ht₂_el]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hiu (congrArg ModNode.index h), hv⟩), rfl⟩
      · intro i₁ i₂ hlt hi₂
        have hprev := hinv.pairwise_overfull i₁ i₂ hlt hi₂
        have hpos : (0 : ℝ) < I.cost j := I.cost_pos' j
        by_cases h₁ : i₁ = u.index <;> by_cases h₂ : i₂ = u.index <;>
          simp only [h₁, h₂, ↓reduceIte]
        · omega
        · subst h₁; rw [hweight_ins]; linarith
        · subst h₂; rw [hweight_ins]; linarith
        · exact hprev
    · have herase : AVLTree.eraseVisits u st.tree ≤ st.tree.cachedHeight :=
        AVLTree.eraseVisits_le_cachedHeight hinv.tree_valid.heightConsistent u
      have ht₁_h : t₁.cachedHeight ≤ st.tree.cachedHeight :=
        (AVLTree.cachedHeight_erase_bounds hinv.tree_valid u).1
      have hins : AVLTree.searchVisits u' t₁ ≤ t₁.cachedHeight :=
        AVLTree.searchVisits_le_cachedHeight ht₁_valid.heightConsistent u'
      change (findModified st.tree (I.cost j)).time +
          (AVLTree.eraseVisits u st.tree + AVLTree.searchVisits u' t₁ + 1) ≤ _
      omega
  | none =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    let uNew : ModNode ℝ := ⟨I.budget - I.cost j, st.opened⟩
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
            have hne : i ≠ st.opened := by omega
            exact ⟨i, Nat.lt_succ_of_lt hi, by simp [hne, hki]⟩
        · rintro ⟨i, hi, hki⟩
          split_ifs at hki with hieq
          · rw [Finset.mem_singleton] at hki
            exact Or.inl hki
          · exact Or.inr ((hinv.assign_union k).mpr ⟨i, by omega, hki⟩)
      · intro i hi
        split_ifs with hieq
        · rw [DDPInstance.setWeight_eq_sum, Finset.sum_singleton]
          exact I.cost_le_budget' j
        · exact hinv.assign_budget i (by omega)
      · intro v
        rw [ht'_el, Finset.mem_insert]
        constructor
        · rintro (rfl | hvmem)
          · exact ⟨Nat.lt_succ_self _, by simp [uNew, DDPInstance.setWeight_eq_sum]⟩
          · have hpv := (hinv.tree_nodes_iff v).mp hvmem
            have hne : v.index ≠ st.opened := by omega
            exact ⟨Nat.lt_succ_of_lt hpv.1, by simpa [hne] using hpv.2⟩
        · rintro ⟨hvlt, hvkey⟩
          by_cases hidx : v.index = st.opened
          · left
            have hkey' : v.key = uNew.key := by
              simp only [uNew]
              rw [hvkey]
              simp only [hidx, ↓reduceIte]
              rw [DDPInstance.setWeight_eq_sum, Finset.sum_singleton]
            exact ModNode.ext hkey' hidx
          · right
            exact (hinv.tree_nodes_iff v).mpr ⟨by omega, by simpa [hidx] using hvkey⟩
      · intro i hi
        by_cases hieq : i = st.opened
        · exact ⟨uNew, by rw [ht'_el]; exact Finset.mem_insert_self _ _, hieq.symm⟩
        · obtain ⟨v, hv, rfl⟩ := hinv.tree_has_drone i (by omega)
          exact ⟨v, by rw [ht'_el]; exact Finset.mem_insert_of_mem hv, rfl⟩
      · intro i₁ i₂ hlt hi₂
        by_cases hi₂eq : i₂ = st.opened
        · subst hi₂eq
          have hne : i₁ ≠ st.opened := by omega
          simp only [hne, ↓reduceIte]
          obtain ⟨u, hu_mem, hu_idx⟩ := hinv.tree_has_drone i₁ hlt
          have hpu := (hinv.tree_nodes_iff u).mp hu_mem
          have hult := hspec u hu_mem
          rw [hpu.2, hu_idx] at hult
          have hwj : I.setWeight {j} = I.cost j := by
            rw [DDPInstance.setWeight_eq_sum, Finset.sum_singleton]
          rw [hwj]
          linarith
        · have hne₁ : i₁ ≠ st.opened := by omega
          simp only [hne₁, hi₂eq, ↓reduceIte]
          exact hinv.pairwise_overfull i₁ i₂ hlt (by omega)
    · have hins : AVLTree.searchVisits uNew st.tree ≤ st.tree.cachedHeight :=
        AVLTree.searchVisits_le_cachedHeight hinv.tree_valid.heightConsistent uNew
      change (findModified st.tree (I.cost j)).time + (AVLTree.searchVisits uNew st.tree + 1) ≤ _
      omega

private theorem greedyModifiedLoop_inv_and_time (I : DDPInstance n τ ℝ) (js : List (Fin n))
    (done : Finset (Fin n)) (st : ModState n) {cap : ℕ}
    (hinv : ModInv I done st) (hnodup : js.Nodup)
    (hdisj : ∀ j ∈ js, j ∉ done) (hcap : done.card + js.length ≤ cap) :
    ModInv I (done ∪ js.toFinset) (greedyModifiedLoop I js st).ret ∧
      (greedyModifiedLoop I js st).time ≤ js.length * (6 * Nat.log 2 (cap + 1) + 2) := by
  induction js generalizing done st with
  | nil =>
    simpa [greedyModifiedLoop] using hinv
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    have hj_not : j ∉ done := hdisj j List.mem_cons_self
    have hstep := greedyModifiedStep_inv_and_time (cap := cap) hinv (by simp at hcap; omega) hj_not
    have hdisj' : ∀ j' ∈ js, j' ∉ insert j done := fun j' hj' hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hnodup.1 hj'
      · exact hdisj j' (List.mem_cons_of_mem _ hj') hmem'
    have hcard_ins : (insert j done).card + js.length ≤ cap := by
      rw [Finset.card_insert_of_notMem hj_not]
      simp only [List.length_cons] at hcap
      omega
    have hrec := ih (insert j done) (greedyModifiedStep I st j).ret hstep.1 hnodup.2 hdisj'
      hcard_ins
    have hunion : insert j done ∪ js.toFinset = done ∪ (j :: js).toFinset := by
      ext k
      simp
    rw [hunion] at hrec
    refine ⟨by simpa [greedyModifiedLoop] using hrec.1, ?_⟩
    simp only [greedyModifiedLoop, TimeM.time_bind, List.length_cons]
    have h1 := hstep.2
    have h2 := hrec.2
    have hmul : (js.length + 1) * (6 * Nat.log 2 (cap + 1) + 2) =
        js.length * (6 * Nat.log 2 (cap + 1) + 2) + (6 * Nat.log 2 (cap + 1) + 2) := by
      ring
    omega

private theorem greedyAlgoModified_spec (I : DDPInstance n τ ℝ) {js : List (Fin n)}
    (hnodup : js.Nodup) :
    let final := ⟪greedyModifiedLoop I js ⟨0, .nil, fun _ => ∅⟩⟫
    ModInv I js.toFinset final ∧
      (greedyAlgoModified I js).ret = ⟨final.opened, fun i => final.assign i.val⟩ ∧
      (greedyAlgoModified I js).time ≤ js.length * (6 * Nat.log 2 (js.length + 1) + 2) := by
  have hloop := greedyModifiedLoop_inv_and_time (cap := js.length) I js ∅ ⟨0, .nil, fun _ => ∅⟩
    (modInv_init I) hnodup (fun _ _ => Finset.notMem_empty _) (by simp)
  rw [Finset.empty_union] at hloop
  exact ⟨hloop.1, rfl, by simpa [greedyAlgoModified] using hloop.2⟩

/-- **Lemma 3 (, `main.tex:506-518`)**: if `m_k` is the number of drones
returned by Algorithm 4 (`GreedyAlgoModified`) on a duplicate-free list `js` of deliveries
representing `J_k = js.toFinset`, then `((m_k : ℝ) - 1) / 2 * B < W(J_k)`. -/
theorem lemma3_color_weight (I : DDPInstance n τ ℝ) {js : List (Fin n)} (hnodup : js.Nodup) :
    let m_k := (greedyAlgoModified I js).ret.numDrones
    ((m_k : ℝ) - 1) / 2 * I.budget < I.setWeight js.toFinset := by
  obtain ⟨hinv, hret, _⟩ := greedyAlgoModified_spec I hnodup
  dsimp only
  rw [hret]
  set final := ⟪greedyModifiedLoop I js ⟨0, .nil, fun _ => ∅⟩⟫
  have hB : (0 : ℝ) < I.budget := I.budget_pos
  have hbiUnion : (Finset.range final.opened).biUnion final.assign = js.toFinset := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range]
    exact (hinv.assign_union j).symm
  have hW_eq : I.setWeight js.toFinset =
      ∑ i ∈ Finset.range final.opened, I.setWeight (final.assign i) := by
    rw [DDPInstance.setWeight_eq_sum, ← hbiUnion, Finset.sum_biUnion]
    · simp_rw [DDPInstance.setWeight_eq_sum]
    · intro i₁ _ i₂ _ hne
      exact hinv.assign_disjoint i₁ i₂ hne
  have hW_nonneg : ∀ i, 0 ≤ I.setWeight (final.assign i) := fun i => by
    rw [DDPInstance.setWeight_eq_sum]
    exact Finset.sum_nonneg fun j _ => (I.cost_pos' j).le
  match hm : final.opened with
  | 0 =>
    rw [hW_eq, hm]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    linarith
  | 1 =>
    rw [hW_eq, hm]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, sub_self, zero_div, zero_mul]
    obtain ⟨j, hj⟩ := hinv.assign_nonempty 0 (by omega)
    rw [DDPInstance.setWeight_eq_sum]
    exact lt_of_lt_of_le (I.cost_pos' j)
      (Finset.single_le_sum (fun k _ => (I.cost_pos' k).le) hj)
  | m + 2 =>
    let r := (m + 2) / 2
    have hr_pos : 0 < r := by omega
    have h2r_le : 2 * r ≤ final.opened := by omega
    have hpair_gt : ∀ i ∈ Finset.range r,
        I.budget < I.setWeight (final.assign (2 * i)) + I.setWeight (final.assign (2 * i + 1)) :=
      fun i hi => by
        have hir : i < r := Finset.mem_range.mp hi
        exact hinv.pairwise_overfull (2 * i) (2 * i + 1) (by omega) (by omega)
    have hsum_gt : (r : ℝ) * I.budget <
        ∑ i ∈ Finset.range r,
          (I.setWeight (final.assign (2 * i)) + I.setWeight (final.assign (2 * i + 1))) := by
      have hne : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      calc
        (r : ℝ) * I.budget = ∑ _i ∈ Finset.range r, I.budget := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ Finset.range r,
            (I.setWeight (final.assign (2 * i)) + I.setWeight (final.assign (2 * i + 1))) :=
          Finset.sum_lt_sum_of_nonempty hne hpair_gt
    have hpair_le :
        ∑ i ∈ Finset.range r,
          (I.setWeight (final.assign (2 * i)) + I.setWeight (final.assign (2 * i + 1))) ≤
        ∑ k ∈ Finset.range (2 * r), I.setWeight (final.assign k) := by
      clear hsum_gt hpair_gt h2r_le hr_pos hm
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have hsub_le :
        ∑ k ∈ Finset.range (2 * r), I.setWeight (final.assign k) ≤
        ∑ k ∈ Finset.range final.opened, I.setWeight (final.assign k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2r_le) fun k _ _ => hW_nonneg k
    have hhalf_le : ((m + 2 : ℕ) - 1 : ℝ) / 2 ≤ (r : ℝ) := by
      have hnat : m + 1 ≤ 2 * r := by omega
      have hreal : ((m + 1 : ℕ) : ℝ) ≤ (2 * r : ℕ) := by exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith
    have hmul_le : (((m + 2 : ℕ) : ℝ) - 1) / 2 * I.budget ≤ (r : ℝ) * I.budget :=
      mul_le_mul_of_nonneg_right hhalf_le hB.le
    rw [hW_eq]
    linarith

end GreedyModified

/-! ### 2. Algorithm 6 (`ApprxAlgoWithColouring`), Lemma 4, Theorem 3, and 3-Approximation -/

section ColouringAlgorithm

variable {n : ℕ} {τ : Type} [LinearOrder τ]

/-- Partition the delivery indices into `ω` colour classes `J_0, ..., J_{ω-1}`. -/
def colorBucket (colorOf : Fin n → ℕ) (k : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (colorOf j = k)

private theorem colorBucket_nodup (colorOf : Fin n → ℕ) (k : ℕ) :
    (colorBucket colorOf k).Nodup :=
  (List.nodup_finRange n).filter _

private theorem mem_colorBucket_iff (colorOf : Fin n → ℕ) (k : ℕ) (j : Fin n) :
    j ∈ colorBucket colorOf k ↔ colorOf j = k := by
  simp [colorBucket]

/-- Run `greedyAlgoModified` sequentially on each colour class `k = 0, ..., ω - 1`, accumulating
the per-colour `GreedyResult`s and summing their time costs. -/
noncomputable def runModifiedClasses (I : DDPInstance n τ ℝ) (colorOf : Fin n → ℕ) :
    (ω : ℕ) → TimeM ℕ (Fin ω → GreedyResult n)
  | 0 => pure Fin.elim0
  | ω + 1 => do
    let prev ← runModifiedClasses I colorOf ω
    let res ← greedyAlgoModified I (colorBucket colorOf ω)
    pure (Fin.snoc prev res)

private theorem runModifiedClasses_ret_eq (I : DDPInstance n τ ℝ) (colorOf : Fin n → ℕ)
    (ω : ℕ) (k : Fin ω) :
    (runModifiedClasses I colorOf ω).ret k =
      (greedyAlgoModified I (colorBucket colorOf k.val)).ret := by
  induction ω with
  | zero => exact Fin.elim0 k
  | succ ω ih =>
    simp only [runModifiedClasses, TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro k'
      simpa using ih k'

private theorem runModifiedClasses_time_eq (I : DDPInstance n τ ℝ) (colorOf : Fin n → ℕ)
    (ω : ℕ) :
    (runModifiedClasses I colorOf ω).time =
      ∑ k : Fin ω, (greedyAlgoModified I (colorBucket colorOf k.val)).time := by
  induction ω with
  | zero => simp [runModifiedClasses]
  | succ ω ih =>
    simp only [runModifiedClasses, TimeM.time_bind, TimeM.time_pure, add_zero,
      Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

/-- Flatten a family of `ω` per-colour `GreedyResult`s into a single combined `GreedyResult`
with `∑ k : Fin ω, (results k).numDrones` drones. -/
noncomputable def combineResults {ω : ℕ} (results : Fin ω → GreedyResult n) : GreedyResult n :=
  let total := ∑ k : Fin ω, (results k).numDrones
  let e : (Σ k : Fin ω, Fin (results k).numDrones) ≃ Fin total :=
    Fintype.equivFinOfCardEq (by simp [total])
  ⟨total, fun idx => (results (e.symm idx).1).assignments (e.symm idx).2⟩

/-- **Algorithm 6 (, `ApprxAlgoWithColouring`, `main.tex:523-533`)**:
optimally colours `I.intervalGraph` with `ω(G)` colours, partitions `Fin n` into `ω(G)` compatible
classes `J_k` (charging `n` ticks for the bucket scatter pass), runs Algorithm 4
(`GreedyAlgoModified`) on each `J_k`, and returns the combined schedule of `∑_k m_k` drones. -/
noncomputable def apprxAlgoWithColouring (I : DDPInstance n τ ℝ) : TimeM ℕ (GreedyResult n) := do
  let colState ← colourIntervalGraph I
  TimeM.tick n
  let results ← runModifiedClasses I colState.colorOf colState.usedColors
  pure (combineResults results)

/-- **Lemma 4 (, `main.tex:535-546`, explicit all-`n` bound)**:
Algorithm 6 (`ApprxAlgoWithColouring`) runs in at most
`17 * n * Nat.clog 2 (n + 1) + 6 * n + n_e` operations (hence `O(n log n + n_e)`). -/
theorem lemma4_colouring_compl (I : DDPInstance n τ ℝ) :
    (apprxAlgoWithColouring I).time ≤
      17 * n * Nat.clog 2 (n + 1) + 6 * n + I.edgeCount := by
  obtain ⟨hEq, hlt, _, hcol_time⟩ := colourIntervalGraph_correct I
  set colState := (colourIntervalGraph I).ret
  have hsum_len :
      ∑ k : Fin colState.usedColors, (colorBucket colState.colorOf k.val).length = n := by
    have hcard_eq : ∀ k : Fin colState.usedColors,
        (colorBucket colState.colorOf k.val).length =
          (Finset.univ.filter fun j : Fin n => colState.colorOf j = k.val).card := fun k => by
      rw [← List.toFinset_card_of_nodup (colorBucket_nodup colState.colorOf k.val)]
      congr 1
      ext j
      simp [mem_colorBucket_iff]
    simp_rw [hcard_eq]
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.univ : Finset (Fin colState.usedColors)).biUnion
          (fun k => Finset.univ.filter fun j : Fin n => colState.colorOf j = k.val) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨⟨colState.colorOf j, hEq ▸ hlt j⟩, rfl⟩
      rw [hunion, Finset.card_fin]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact hne (Fin.ext (hj₁.symm.trans hj₂))
  have hmod_time : (runModifiedClasses I colState.colorOf colState.usedColors).time ≤
      n * (6 * Nat.log 2 (n + 1) + 2) := by
    rw [runModifiedClasses_time_eq]
    calc
      ∑ k : Fin colState.usedColors,
          (greedyAlgoModified I (colorBucket colState.colorOf k.val)).time
        ≤ ∑ k : Fin colState.usedColors,
            (colorBucket colState.colorOf k.val).length *
              (6 * Nat.log 2 ((colorBucket colState.colorOf k.val).length + 1) + 2) :=
          Finset.sum_le_sum fun k _ =>
            (greedyAlgoModified_spec I (colorBucket_nodup colState.colorOf k.val)).2.2
      _ ≤ ∑ k : Fin colState.usedColors,
            (colorBucket colState.colorOf k.val).length * (6 * Nat.log 2 (n + 1) + 2) := by
          refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_
          have hlen_le : (colorBucket colState.colorOf k.val).length ≤ n := by
            have := List.length_filter_le (fun j => decide (colState.colorOf j = k.val))
              (List.finRange n)
            simpa [colorBucket] using this
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_left 6 (Nat.log_mono_right (Nat.add_le_add_right hlen_le 1))) 2
      _ = (∑ k : Fin colState.usedColors, (colorBucket colState.colorOf k.val).length) *
            (6 * Nat.log 2 (n + 1) + 2) := (Finset.sum_mul ..).symm
      _ = n * (6 * Nat.log 2 (n + 1) + 2) := by rw [hsum_len]
  have htime_eq : (apprxAlgoWithColouring I).time =
      (colourIntervalGraph I).time + n +
        (runModifiedClasses I colState.colorOf colState.usedColors).time := by
    simp [apprxAlgoWithColouring, colState, add_assoc]
  rw [htime_eq]
  have h1 : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_monotone 2 (Nat.le_succ n)
  have h2 : Nat.log 2 (n + 1) ≤ Nat.clog 2 (n + 1) := Nat.log_le_clog 2 (n + 1)
  have hm1 : n * Nat.clog 2 n ≤ n * Nat.clog 2 (n + 1) := Nat.mul_le_mul_left n h1
  have hm2 : n * (10 * Nat.log 2 (n + 1) + 3) ≤ 10 * n * Nat.clog 2 (n + 1) + 3 * n := by
    calc
      n * (10 * Nat.log 2 (n + 1) + 3) = 10 * n * Nat.log 2 (n + 1) + 3 * n := by ring
      _ ≤ 10 * n * Nat.clog 2 (n + 1) + 3 * n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (10 * n) h2) _
  have hm3 : n * (6 * Nat.log 2 (n + 1) + 2) ≤ 6 * n * Nat.clog 2 (n + 1) + 2 * n := by
    calc
      n * (6 * Nat.log 2 (n + 1) + 2) = 6 * n * Nat.log 2 (n + 1) + 2 * n := by ring
      _ ≤ 6 * n * Nat.clog 2 (n + 1) + 2 * n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (6 * n) h2) _
  have h17 : 17 * n * Nat.clog 2 (n + 1) =
      n * Nat.clog 2 (n + 1) + 10 * n * Nat.clog 2 (n + 1) + 6 * n * Nat.clog 2 (n + 1) := by
    ring
  omega

/-- **Lemma 4 (, asymptotic `O(n log n + n_e)` form for `n ≥ 2`)**:
for every `n ≥ 2`, Algorithm 6 runs in at most `40 * (n * Nat.clog 2 n + n_e)` operations. -/
theorem lemma4_colouring_compl_bigO (hn : 2 ≤ n) (I : DDPInstance n τ ℝ) :
    (apprxAlgoWithColouring I).time ≤ 40 * (n * Nat.clog 2 n + I.edgeCount) := by
  have h := lemma4_colouring_compl I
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

/-- Algorithm 6 (`ApprxAlgoWithColouring`) returns a feasible, all-used DDP schedule
(`main.tex:553`). -/
theorem apprxAlgoWithColouring_used (I : DDPInstance n τ ℝ) :
    I.IsUsedSchedule (apprxAlgoWithColouring I).ret.assignments := by
  obtain ⟨hEq, hlt, hprop, _⟩ := colourIntervalGraph_correct I
  set colState := (colourIntervalGraph I).ret
  set results := (runModifiedClasses I colState.colorOf colState.usedColors).ret
  let finalOf (k : Fin colState.usedColors) : ModState n :=
    ⟪greedyModifiedLoop I (colorBucket colState.colorOf k.val) ⟨0, .nil, fun _ => ∅⟩⟫
  have hinvOf : ∀ k : Fin colState.usedColors,
      ModInv I (colorBucket colState.colorOf k.val).toFinset (finalOf k) := fun k =>
    (greedyAlgoModified_spec I (colorBucket_nodup colState.colorOf k.val)).1
  have hresults_eq :
      results = fun k => ⟨(finalOf k).opened, fun i => (finalOf k).assign i.val⟩ := by
    funext k
    dsimp only [results, finalOf]
    rw [runModifiedClasses_ret_eq]
    exact (greedyAlgoModified_spec I (colorBucket_nodup colState.colorOf k.val)).2.1
  have hret_eq : (apprxAlgoWithColouring I).ret = combineResults results := rfl
  rw [hret_eq, hresults_eq, DDPInstance.isUsedSchedule_iff]
  let total := ∑ k : Fin colState.usedColors, (finalOf k).opened
  let e : (Σ k : Fin colState.usedColors, Fin (finalOf k).opened) ≃ Fin total :=
    Fintype.equivFinOfCardEq (by simp [total])
  have hclass_comp : ∀ k : Fin colState.usedColors,
      I.IsCompatibleSet (colorBucket colState.colorOf k.val).toFinset := fun k => by
    rw [DDPInstance.isCompatibleSet_iff]
    intro a ha b hb hne
    rw [List.mem_toFinset, mem_colorBucket_iff] at ha hb
    by_contra hnotcomp
    exact hprop a b (I.conflicts_of_not_compatible hne hnotcomp) (ha.trans hb.symm)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    let k : Fin colState.usedColors := ⟨colState.colorOf j, hEq ▸ hlt j⟩
    have hj_mem : j ∈ (colorBucket colState.colorOf k.val).toFinset := by
      rw [List.mem_toFinset, mem_colorBucket_iff]
    obtain ⟨i, hi, hji⟩ := ((hinvOf k).assign_union j).mp hj_mem
    refine ⟨e ⟨k, ⟨i, hi⟩⟩, ?_⟩
    simp only [combineResults]
    change (finalOf (e.symm (e ⟨k, ⟨i, hi⟩⟩)).1).assign (e.symm (e ⟨k, ⟨i, hi⟩⟩)).2.val
      |> (j ∈ ·)
    rw [Equiv.symm_apply_apply]
    exact hji
  · intro idx₁ idx₂ hne
    simp only [combineResults]
    set p₁ := e.symm idx₁
    set p₂ := e.symm idx₂
    have hpne : p₁ ≠ p₂ := fun h => hne (e.symm.injective h)
    by_cases hk : p₁.1 = p₂.1
    · rcases p₁ with ⟨k₁, i₁⟩
      rcases p₂ with ⟨k₂, i₂⟩
      dsimp only at hk
      subst hk
      have hine : i₁.val ≠ i₂.val := fun hv => hpne (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
      exact (hinvOf k₁).assign_disjoint i₁.val i₂.val hine
    · rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      have hj₁' : j ∈ (colorBucket colState.colorOf p₁.1.val).toFinset :=
        ((hinvOf p₁.1).assign_union j).mpr ⟨p₁.2.val, p₁.2.isLt, hj₁⟩
      have hj₂' : j ∈ (colorBucket colState.colorOf p₂.1.val).toFinset :=
        ((hinvOf p₂.1).assign_union j).mpr ⟨p₂.2.val, p₂.2.isLt, hj₂⟩
      rw [List.mem_toFinset, mem_colorBucket_iff] at hj₁' hj₂'
      exact hk (Fin.ext (hj₁'.symm.trans hj₂'))
  · intro idx
    simp only [combineResults]
    set p := e.symm idx
    rw [DDPInstance.isFeasibleSet_iff]
    refine ⟨(hclass_comp p.1).subset ?_, (hinvOf p.1).assign_budget p.2.val p.2.isLt⟩
    intro j hj
    exact ((hinvOf p.1).assign_union j).mpr ⟨p.2.val, p.2.isLt, hj⟩
  · intro idx
    simp only [combineResults]
    set p := e.symm idx
    exact (hinvOf p.1).assign_nonempty p.2.val p.2.isLt

/-- **Theorem 3 (, `main.tex:548-568`)**: Algorithm 6
(`ApprxAlgoWithColouring`) is an `O(n log n + n_e)`-time approximation algorithm for DDP that
outputs a feasible all-used schedule using at most `2 * OPT + ω` drones (and strictly fewer than
`2 * OPT + ω` whenever `0 < n`, matching Eq. (14)). -/
theorem theorem3_colouring_approx (I : DDPInstance n τ ℝ) :
    let res := (apprxAlgoWithColouring I).ret
    I.IsUsedSchedule res.assignments ∧
      (apprxAlgoWithColouring I).time ≤ 17 * n * Nat.clog 2 (n + 1) + 6 * n + I.edgeCount ∧
      res.numDrones ≤ 2 * I.opt + I.cliqueNum ∧
      (0 < n → res.numDrones < 2 * I.opt + I.cliqueNum) := by
  obtain ⟨hEq, hlt, _, _⟩ := colourIntervalGraph_correct I
  set colState := (colourIntervalGraph I).ret
  set results := (runModifiedClasses I colState.colorOf colState.usedColors).ret
  have hnum : (apprxAlgoWithColouring I).ret.numDrones =
      ∑ k : Fin colState.usedColors, (results k).numDrones := rfl
  have hstrict_pos :
      0 < n → (apprxAlgoWithColouring I).ret.numDrones < 2 * I.opt + I.cliqueNum := by
    intro hpos
    have hω_pos : 0 < colState.usedColors := by
      have := hlt ⟨0, hpos⟩
      omega
    have hne : (Finset.univ : Finset (Fin colState.usedColors)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hω_pos⟩⟩
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin colState.usedColors)),
        (((results k).numDrones : ℝ) - 1) / 2 * I.budget <
          I.setWeight (colorBucket colState.colorOf k.val).toFinset := fun k _ => by
      dsimp only [results]
      rw [runModifiedClasses_ret_eq]
      exact lemma3_color_weight I (colorBucket_nodup colState.colorOf k.val)
    have hsum_lt :
        ∑ k : Fin colState.usedColors, (((results k).numDrones : ℝ) - 1) / 2 * I.budget <
          ∑ k : Fin colState.usedColors,
            I.setWeight (colorBucket colState.colorOf k.val).toFinset :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    have hsum_W :
        ∑ k : Fin colState.usedColors,
            I.setWeight (colorBucket colState.colorOf k.val).toFinset = I.totalCost := by
      rw [DDPInstance.totalCost_eq_sum]
      have hbiUnion : (Finset.univ : Finset (Fin colState.usedColors)).biUnion
          (fun k => (colorBucket colState.colorOf k.val).toFinset) = Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, mem_colorBucket_iff,
          true_and, iff_true]
        exact ⟨⟨colState.colorOf j, hEq ▸ hlt j⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ : Finset (Fin colState.usedColors)) : Set (Fin colState.usedColors))
          (fun k => (colorBucket colState.colorOf k.val).toFinset) := by
        intro k₁ _ k₂ _ hne'
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        rw [List.mem_toFinset, mem_colorBucket_iff] at hj₁ hj₂
        exact hne' (Fin.ext (hj₁.symm.trans hj₂))
      conv_rhs => rw [← hbiUnion, Finset.sum_biUnion hdisj]
      simp_rw [DDPInstance.setWeight_eq_sum]
    rw [hsum_W] at hsum_lt
    have hopt := I.totalCost_le_opt_mul_budget
    have hlhs :
        ∑ k : Fin colState.usedColors, (((results k).numDrones : ℝ) - 1) / 2 * I.budget =
          (((∑ k : Fin colState.usedColors, (results k).numDrones : ℕ) : ℝ) -
            (colState.usedColors : ℝ)) / 2 * I.budget := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.card_fin, Nat.cast_sum]
    rw [hlhs, ← hnum, hEq] at hsum_lt
    have hB : (0 : ℝ) < I.budget := I.budget_pos
    have hstrict : ((apprxAlgoWithColouring I).ret.numDrones : ℝ) <
        (2 * I.opt + I.cliqueNum : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast hstrict
  refine ⟨apprxAlgoWithColouring_used I, lemma4_colouring_compl I, ?_, hstrict_pos⟩
  by_cases hn : n = 0
  · subst hn
    have hω : colState.usedColors = 0 := by
      rw [hEq]
      exact I.intervalGraph.cliqueNum_of_isEmpty
    simp [hnum, hω]
  · exact (hstrict_pos (Nat.pos_of_ne_zero hn)).le

/-- **Conclusion comparison (`main.tex:573`)**: the upper bound `2 * OPT + ω` of Algorithm 6 is
never worse than the upper bound `2 * OPT + (Δ + 1)` of Algorithm 1. -/
theorem colouring_bound_le_greedy_bound (I : DDPInstance n τ ℝ) :
    2 * I.opt + I.cliqueNum ≤ 2 * I.opt + (I.maxDegree + 1) :=
  Nat.add_le_add_left I.cliqueNum_le_maxDegree_add_one (2 * I.opt)

/-- **Conclusion 3-factor approximation (`main.tex:574`)**: since `ω(G) ≤ OPT`, Algorithm 6
(`ApprxAlgoWithColouring`) is a `3`-approximation algorithm for DDP (`m ≤ 3 * OPT`). -/
theorem colouring_three_approx (I : DDPInstance n τ ℝ) :
    (apprxAlgoWithColouring I).ret.numDrones ≤ 3 * I.opt := by
  have h3 := (theorem3_colouring_approx I).2.2.1
  have hω := I.cliqueNum_le_opt
  omega

end ColouringAlgorithm

end Papers.arxiv_2208_14304
