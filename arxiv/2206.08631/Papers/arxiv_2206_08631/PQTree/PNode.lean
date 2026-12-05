module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.PQTree.QNode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P-Node Held-Karp Subset Dynamic Programming

This module implements and verifies the P-node subset dynamic programming step of the
Burkard–Deineko–Woeginger (1996) PQ-tree TSP algorithm (`arXiv:2206.08631`, Section 4.4,
Theorem 2), achieving worst-case running time `O(2 ^ k * |S| * nodeCrossPairs cs)` and exact
open-walk optimality with linear-time difference-list tour reconstruction.

## Main definitions
- `PEntry`: DP table entry `(cost, backpointer)` for P-node subsets.
- `pNodeSingleStartM`: Held-Karp subset DP over masks `m < 2 ^ k` for fixed start `(i₀, x)`.
- `reconPNode`: difference-list tour reconstructor decreasing the bitmask at each step.
- `pNodeDPM`: full P-node DP builder combining all start leaves.

## Main results
- `pNodeDPM_time_le`: `(pNodeDPM D nodes).time ≤ 12 * 2 ^ cs.length * |S| * nodeCrossPairs cs`.
- `pNodeDPM_satisfies`: soundness, optimality, and `cs.length + bounds.sum` reconstruction bound.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Algorithms.Lean
open scoped BigOperators

namespace PQTree

/-! ### Private bitmask helpers for Held-Karp subset DP -/

private theorem testBit_xor_two_pow (mask j p : ℕ) :
    (mask ^^^ 2 ^ j).testBit p = xor (mask.testBit p) (decide (j = p)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

private theorem testBit_add_two_pow_of_false :
    ∀ (j a p : ℕ), a.testBit j = false →
      (a + 2 ^ j).testBit p = (a.testBit p || decide (j = p))
  | 0, a, p, ha => by
    have heven : a % 2 = 0 := by
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at ha
      omega
    cases p with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.or_true, decide_eq_true_eq]
      omega
    | succ q =>
      have hdiv : (a + 1) / 2 = a / 2 := by omega
      simp [pow_zero, Nat.testBit_succ, hdiv]
  | j + 1, a, p, ha => by
    have hdiv_false : (a / 2).testBit j = false := by
      simpa [Nat.testBit_succ] using ha
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    cases p with
    | zero =>
      simp only [Nat.testBit_zero, Nat.succ_ne_zero, decide_false, Bool.or_false]
      have hmod : (a + 2 ^ (j + 1)) % 2 = a % 2 := by omega
      rw [hmod]
    | succ q =>
      simp only [Nat.testBit_succ, Nat.add_right_cancel_iff]
      have hdiv : (a + 2 ^ (j + 1)) / 2 = a / 2 + 2 ^ j := by omega
      rw [hdiv]
      exact testBit_add_two_pow_of_false j (a / 2) q hdiv_false

private theorem xor_two_pow_add_eq (mask j : ℕ) (h : mask.testBit j = true) :
    (mask ^^^ 2 ^ j) + 2 ^ j = mask := by
  apply Nat.eq_of_testBit_eq
  intro p
  have hfalse : (mask ^^^ 2 ^ j).testBit j = false := by
    rw [testBit_xor_two_pow, h]; simp
  rw [testBit_add_two_pow_of_false j (mask ^^^ 2 ^ j) p hfalse, testBit_xor_two_pow]
  by_cases hjp : j = p
  · subst hjp; simp [h]
  · simp [hjp]

private theorem xor_two_pow_lt {mask j : ℕ} (h : mask.testBit j = true) :
    mask ^^^ 2 ^ j < mask := by
  have hadd := xor_two_pow_add_eq mask j h
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  omega

private theorem testBit_fullMask (k j : ℕ) : (2 ^ k - 1).testBit j = decide (j < k) := by
  simp [Nat.testBit_two_pow_sub_one]

private theorem mask_eq_two_pow_of_singleton {k mask : ℕ} (hlt : mask < 2 ^ k) {i₀ : Fin k}
    (hbits : ∀ j : Fin k, mask.testBit j.val = true ↔ j = i₀) :
    mask = 2 ^ i₀.val := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < k
  · rw [Nat.testBit_two_pow]
    by_cases hpi : p = i₀.val
    · subst hpi
      have : mask.testBit i₀.val = true := (hbits i₀).2 rfl
      simp [this]
    · have hne : (⟨p, hp⟩ : Fin k) ≠ i₀ := fun heq ↦ hpi (congrArg Fin.val heq)
      have hf : mask.testBit p = false :=
        Bool.eq_false_iff.2 fun ht ↦ hne ((hbits ⟨p, hp⟩).1 ht)
      have hne' : i₀.val ≠ p := fun h ↦ hpi h.symm
      simp [hf, hne']
  · have hm : mask.testBit p = false :=
      Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hp2 : (2 ^ i₀.val).testBit p = false := by
      rw [Nat.testBit_two_pow]
      have : i₀.val ≠ p := by omega
      simp [this]
    rw [hm, hp2]

/-! ### P-node Held-Karp subset DP (`O(2 ^ k * |S| * nodeCrossPairs cs)`) -/

/-- Entry type for the P-node Held-Karp DP table: optimal open-walk cost plus optional backpointer
`(prevChild, prevExitLeaf, curEntryLeaf)` for subsets of cardinality `≥ 2`. -/
abbrev PEntry (α : Type*) (k : ℕ) : Type _ :=
  ℕ × Option (Fin k × α × α)

/-- Single mask update step of `pNodeSingleStartM`. -/
@[expose] def pNodeMaskStepM {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {k : ℕ} (children : Fin k → DPNode α) (i₀ : Fin k)
    (dp : ℕ → Fin k → α → Option (PEntry α k)) (mask : ℕ) :
    TimeM ℕ (ℕ → Fin k → α → Option (PEntry α k)) := do
  TimeM.tick 1
  if !mask.testBit i₀.val || mask == 2 ^ i₀.val then
    pure dp
  else
    let active := (List.finRange k).filter fun j ↦ decide (j ≠ i₀) && mask.testBit j.val
    let maskTbl ← tabulateM active fun j ↦ do
      let prevMask := mask ^^^ 2 ^ j.val
      let prevChildren := (List.finRange k).filter fun p ↦ prevMask.testBit p.val
      let candList := prevChildren.flatMap fun p ↦ (children p).leaves.map (p, ·)
      let enterTbl ← tabulateM (children j).leaves fun v ↦
        minByListM candList fun pu ↦
          (dp prevMask pu.1 pu.2).map fun e ↦ (e.1 + D pu.2 v, pu)
      tabulateM (children j).leaves fun y ↦
        minByListM (children j).leaves fun v ↦
          match (enterTbl v).join with
          | none => none
          | some (ce, (p, u)) =>
            ((children j).cost v y).map fun cj ↦ (ce + cj, some (p, u, v))
    pure fun m j y ↦
      if m = mask then (maskTbl j).bind fun tbl ↦ (tbl y).join else dp m j y

/-- Single-start Held-Karp DP over subsets `mask < 2 ^ k` for fixed start child `i₀` and start
leaf `x ∈ (children i₀).leaves`. -/
@[expose] def pNodeSingleStartM {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {k : ℕ} (children : Fin k → DPNode α) (i₀ : Fin k) (x : α) :
    TimeM ℕ (ℕ → Fin k → α → Option (PEntry α k)) := do
  let initTbl ← tabulateM (children i₀).leaves fun y ↦
    pure (((children i₀).cost x y).map fun c ↦ (c, (none : Option (Fin k × α × α))))
  let dp₀ : ℕ → Fin k → α → Option (PEntry α k) := fun m j y ↦
    if m = 2 ^ i₀.val ∧ j = i₀ then (initTbl y).join else none
  (List.range (2 ^ k)).foldlM (pNodeMaskStepM D children i₀) dp₀

/-- Difference-list tour reconstruction for a P-node Held-Karp table, clearing bit `cur` at each
step. -/
@[expose] def reconPNode {α : Type*} {k : ℕ} (children : Fin k → DPNode α) (i₀ : Fin k) (x : α)
    (dp : ℕ → Fin k → α → Option (PEntry α k)) :
    ℕ → ℕ → Fin k → α → List α → TimeM ℕ (List α)
  | 0, _, _, _, acc => pure acc
  | fuel + 1, mask, cur, exitLeaf, acc => do
    TimeM.tick 1
    if cur = i₀ then
      (children i₀).recon x exitLeaf acc
    else
      match dp mask cur exitLeaf with
      | some (_, some (p, u, v)) =>
        let acc₁ ← (children cur).recon v exitLeaf acc
        reconPNode children i₀ x dp fuel (mask ^^^ 2 ^ cur.val) p u acc₁
      | _ => pure acc

/-- Full P-node DP: runs `pNodeSingleStartM` for every `(i₀, x ∈ (children i₀).leaves)`. -/
@[expose] def pNodeDPM {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (nodes : List (DPNode α)) : TimeM ℕ (DPNode α) := do
  let k := nodes.length
  let children : Fin k → DPNode α := fun i ↦ nodes[i.val]'i.isLt
  let taggedLeaves : List (α × Fin k) :=
    (List.finRange k).flatMap fun i ↦ (children i).leaves.map (·, i)
  let childOf ← tabulateM (taggedLeaves.map Prod.fst) fun x ↦
    pure (taggedLeaves.find? fun p ↦ p.1 == x)
  let allDP ← tabulateM taggedLeaves fun xi ↦
    pNodeSingleStartM D children xi.2 xi.1
  let fullMask := 2 ^ k - 1
  pure
    { leaves := (nodes.map DPNode.leaves).flatten
      cost := fun x y ↦
        match (childOf x).join, (childOf y).join with
        | some (_, i₀), some (_, j) =>
          if i₀ ≠ j then
            ((allDP (x, i₀)).bind fun dp ↦ dp fullMask j y).map Prod.fst
          else none
        | _, _ => none
      recon := fun x y acc ↦
        match (childOf x).join, (childOf y).join with
        | some (_, i₀), some (_, j) =>
          if i₀ ≠ j then
            match allDP (x, i₀) with
            | some dp => reconPNode children i₀ x dp k fullMask j y acc
            | none => pure acc
          else pure acc
        | _, _ => pure acc }

/-- Subset-ordering predicate for P-node Held-Karp DP: `L` is the concatenation of permutations of
the children whose indices have their bit set in `mask`, starting with child `i₀` (head `x`) and
ending with child `j` (last `y`). -/
private def ValidChildOrder {α : Type*} (cs : List (PQTree α)) (mask : ℕ)
    (i₀ j : Fin cs.length) (x y : α) (L : List α) : Prop :=
  ∃ (ord : List (Fin cs.length)) (ls : Fin cs.length → List α),
    ord.Nodup ∧
    (∀ idx : Fin cs.length, idx ∈ ord ↔ mask.testBit idx.val = true) ∧
    (∃ hne : ord ≠ [], ord.head hne = i₀ ∧ ord.getLast hne = j) ∧
    (∀ idx, idx ∈ ord → MemPerms (cs[idx.val]'idx.isLt) (ls idx)) ∧
    L = ord.flatMap ls ∧
    ∃ hL : L ≠ [], L.head hL = x ∧ L.getLast hL = y

private theorem validChildOrder_base {α : Type*} (cs : List (PQTree α))
    (i₀ : Fin cs.length) (x y : α) (L : List α) :
    ValidChildOrder cs (2 ^ i₀.val) i₀ i₀ x y L ↔ TreeOrder (cs[i₀.val]'i₀.isLt) x y L := by
  constructor
  · rintro ⟨ord, ls, hnd, hbits, ⟨hne, hh, _⟩, hls, rfl, hL, hhL, hlL⟩
    have hord : ord = [i₀] := by
      cases ord with
      | nil => exact absurd rfl hne
      | cons a rest =>
        simp only [List.head_cons] at hh
        subst hh
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b ∈ a :: b :: rest' := by simp
          have hbit := (hbits b).1 hb
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
          have heq : b = a := Fin.ext hbit.symm
          subst heq
          simp at hnd
    subst hord
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hL hhL hlL ⊢
    exact ⟨hls i₀ (by simp), hL, hhL, hlL⟩
  · rintro ⟨hmem, hne, hh, hl⟩
    refine ⟨[i₀], fun _ ↦ L, List.nodup_singleton i₀, fun idx ↦ ?_,
      ⟨List.cons_ne_nil _ _, rfl, rfl⟩, fun idx hidx ↦ ?_, by simp, hne, hh, hl⟩
    · simp [Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
    · simp only [List.mem_singleton] at hidx
      subst hidx
      exact hmem

private theorem validChildOrder_step {α : Type*} (cs : List (PQTree α))
    (hprop : ∀ c ∈ cs, c.Proper)
    {mask : ℕ} {i₀ j : Fin cs.length}
    (hj : mask.testBit j.val = true) (hne_ij : j ≠ i₀) (x y : α) (L : List α) :
    ValidChildOrder cs mask i₀ j x y L ↔
      ∃ (p : Fin cs.length) (u v : α) (L₁ L₂ : List α),
        (mask ^^^ 2 ^ j.val).testBit p.val = true ∧
        ValidChildOrder cs (mask ^^^ 2 ^ j.val) i₀ p x u L₁ ∧
        TreeOrder (cs[j.val]'j.isLt) v y L₂ ∧
        L = L₁ ++ L₂ := by
  let prevMask := mask ^^^ 2 ^ j.val
  constructor
  · rintro ⟨ord, ls, hnd, hbits, ⟨hne, hh, hl⟩, hls, rfl, hL, hhL, hlL⟩
    have hsplit : ord = ord.dropLast ++ [j] := by
      have := List.dropLast_append_getLast hne
      rw [hl] at this
      exact this.symm
    have hne_dl : ord.dropLast ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append] at hsplit
      have hh' := (list_head_eq_of_eq hsplit hne).symm.trans hh
      exact hne_ij hh'
    have hnd_dl : ord.dropLast.Nodup := hnd.sublist (List.dropLast_sublist ord)
    have hnotmem_j : j ∉ ord.dropLast := by
      rw [hsplit] at hnd
      intro hmem
      have := (List.nodup_append.1 hnd).2.2 j hmem j (by simp)
      exact this rfl
    have hbits_dl :
        ∀ idx : Fin cs.length, idx ∈ ord.dropLast ↔ prevMask.testBit idx.val = true := by
      intro idx
      rw [show prevMask.testBit idx.val = xor (mask.testBit idx.val) (decide (j.val = idx.val))
        from testBit_xor_two_pow mask j.val idx.val]
      by_cases hidx : idx = j
      · subst hidx
        simp [hnotmem_j, hj]
      · have hval : j.val ≠ idx.val := fun h ↦ hidx (Fin.ext h.symm)
        have hmem_iff : idx ∈ ord.dropLast ↔ idx ∈ ord := by
          rw [hsplit]; simp [hidx]
        rw [hmem_iff, hbits idx]
        simp [hval]
    let p := ord.dropLast.getLast hne_dl
    have hp_bit : prevMask.testBit p.val = true := (hbits_dl p).1 (List.getLast_mem hne_dl)
    have hhead_dl : ord.dropLast.head hne_dl = i₀ := by
      have h1 := (list_head_eq_of_eq hsplit hne).symm.trans hh
      simpa [List.head_append_of_ne_nil hne_dl] using h1
    let L₁ := ord.dropLast.flatMap ls
    let L₂ := ls j
    have hmem_j : MemPerms (cs[j.val]'j.isLt) L₂ := hls j (by rw [hsplit]; simp)
    have hne₂ : L₂ ≠ [] := hmem_j.nonempty (hprop _ (List.getElem_mem j.isLt))
    have hne₁ : L₁ ≠ [] := by
      have hi₀_mem : i₀ ∈ ord.dropLast := by rw [← hhead_dl]; exact List.head_mem hne_dl
      have hmem_i₀ : MemPerms (cs[i₀.val]'i₀.isLt) (ls i₀) :=
        hls i₀ (by rw [hsplit]; exact List.mem_append_left _ hi₀_mem)
      have hne_i₀ := hmem_i₀.nonempty (hprop _ (List.getElem_mem i₀.isLt))
      intro hnil
      have := List.flatMap_eq_nil_iff.1 hnil i₀ hi₀_mem
      exact hne_i₀ this
    have hcat : ord.flatMap ls = L₁ ++ L₂ := by
      conv_lhs => rw [hsplit]
      simp [L₁, L₂]
    have hhL' : L₁.head hne₁ = x := by
      have h1 := (list_head_eq_of_eq hcat hL).symm.trans hhL
      simpa [List.head_append_of_ne_nil hne₁] using h1
    have hlL' : L₂.getLast hne₂ = y := by
      have h1 := (list_getLast_eq_of_eq hcat hL).symm.trans hlL
      simpa [List.getLast_append_of_ne_nil _ hne₂] using h1
    refine ⟨p, L₁.getLast hne₁, L₂.head hne₂, L₁, L₂, hp_bit, ?_, ⟨hmem_j, hne₂, rfl, hlL'⟩, hcat⟩
    exact ⟨ord.dropLast, ls, hnd_dl, hbits_dl, ⟨hne_dl, hhead_dl, rfl⟩,
      fun idx hidx ↦ hls idx (by rw [hsplit]; exact List.mem_append_left _ hidx),
      rfl, hne₁, hhL', rfl⟩
  · rintro ⟨p, u, v, L₁, L₂, _,
      ⟨ord₁, ls₁, hnd₁, hbits₁, ⟨hne₁, hh₁, _⟩, hls₁, rfl, hL₁, hhL₁, _⟩,
      ⟨hmem₂, hne₂, _, hl₂⟩, rfl⟩
    have hj_notmem : j ∉ ord₁ := by
      intro hmem
      have := (hbits₁ j).1 hmem
      rw [testBit_xor_two_pow, hj] at this
      simp at this
    let ls : Fin cs.length → List α := fun idx ↦ if idx = j then L₂ else ls₁ idx
    have hord_nd : (ord₁ ++ [j]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd₁, List.nodup_singleton j, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq ↦ hj_notmem (heq ▸ ha)
    have hord_bits : ∀ idx : Fin cs.length, idx ∈ ord₁ ++ [j] ↔ mask.testBit idx.val = true := by
      intro idx
      simp only [List.mem_append, List.mem_singleton, hbits₁ idx]
      rw [testBit_xor_two_pow]
      by_cases hidx : idx = j
      · subst hidx; simp [hj]
      · have hval : j.val ≠ idx.val := fun h ↦ hidx (Fin.ext h.symm)
        simp [hidx, hval]
    have hne_app : ord₁ ++ [j] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
    have hflat₁ : ord₁.flatMap ls = ord₁.flatMap ls₁ := by
      refine List.flatMap_congr fun idx hidx ↦ ?_
      have hne_idx : idx ≠ j := fun h ↦ hj_notmem (h ▸ hidx)
      simp [ls, hne_idx]
    refine ⟨ord₁ ++ [j], ls, hord_nd, hord_bits,
      ⟨hne_app, by rw [List.head_append_of_ne_nil hne₁]; exact hh₁,
        List.getLast_append_singleton ord₁⟩,
      fun idx hidx ↦ ?_, by simp [List.flatMap_append, hflat₁, ls],
      List.append_ne_nil_of_left_ne_nil hL₁ _,
      by rw [List.head_append_of_ne_nil hL₁]; exact hhL₁,
      by rw [List.getLast_append_of_ne_nil _ hne₂]; exact hl₂⟩
    by_cases hidx_j : idx = j
    · subst hidx_j; simp [ls, hmem₂]
    · simp only [List.mem_append, List.mem_singleton, hidx_j, or_false] at hidx
      simp [ls, hidx_j, hls₁ idx hidx]

private theorem memPerms_pNode_iff_validChildOrder {α : Type*} (cs : List (PQTree α))
    (h2 : 2 ≤ cs.length) (x y : α) (L : List α) :
    TreeOrder (.pNode cs) x y L ↔
      ∃ i₀ j : Fin cs.length, i₀ ≠ j ∧ ValidChildOrder cs (2 ^ cs.length - 1) i₀ j x y L := by
  constructor
  · rintro ⟨hmem, hneL, hhL, hlL⟩
    cases hmem with
    | pNode _ σ ls hls =>
      let ord := (List.finRange cs.length).map σ
      have hne_ord : ord ≠ [] := by
        intro h
        have hlen0 : cs.length = 0 := by simpa [ord] using congrArg List.length h
        omega
      have hnd_ord : ord.Nodup := (List.nodup_finRange cs.length).map σ.injective
      have hbits_ord :
          ∀ idx : Fin cs.length, idx ∈ ord ↔ (2 ^ cs.length - 1).testBit idx.val = true := by
        intro idx
        rw [testBit_fullMask, decide_eq_true_eq]
        simp only [ord, List.mem_map, List.mem_finRange, true_and, idx.isLt, iff_true]
        exact ⟨σ.symm idx, by simp⟩
      have hhead_ord : ord.head hne_ord = σ ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem_zero]
        simp [ord]
      have hlast_ord : ord.getLast hne_ord = σ ⟨cs.length - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp only [ord, List.length_map, List.length_finRange, List.getElem_map,
          List.getElem_finRange]
        exact congrArg σ (Fin.ext rfl)
      have hne_ij : σ ⟨0, by omega⟩ ≠ σ ⟨cs.length - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (σ.injective h)
        dsimp at this; omega
      refine ⟨σ ⟨0, by omega⟩, σ ⟨cs.length - 1, by omega⟩, hne_ij,
        ord, ls, hnd_ord, hbits_ord, ⟨hne_ord, hhead_ord, hlast_ord⟩,
        fun idx _ ↦ hls idx, by simp [ord, List.flatMap_map], hneL, hhL, hlL⟩
  · rintro ⟨_, _, _, ord, ls, hnd, hbits, _, hls, rfl, hneL, hhL, hlL⟩
    have hcov : ∀ idx : Fin cs.length, idx ∈ ord := fun idx ↦
      (hbits idx).2 (by rw [testBit_fullMask]; simp [idx.isLt])
    have hlen : ord.length = cs.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      have huniv : ord.toFinset = Finset.univ := by
        ext idx; simp [hcov idx]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    let f : Fin cs.length → Fin cs.length := fun i ↦ ord[i.val]'(by omega)
    have hinj : Function.Injective f := fun a b hab ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
    let σ : Equiv.Perm (Fin cs.length) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    have hord_eq : ord = (List.finRange cs.length).map σ := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk _
      simp [σ, f]
    have hflat : ord.flatMap ls = (List.finRange cs.length).flatMap fun i ↦ ls (σ i) := by
      conv_lhs => rw [hord_eq]
      rw [List.flatMap_map]
    have hh' := (list_head_eq_of_eq hflat hneL).symm.trans hhL
    have hl' := (list_getLast_eq_of_eq hflat hneL).symm.trans hlL
    rw [hflat]
    exact ⟨MemPerms.pNode cs σ ls (fun idx ↦ hls idx (hcov idx)), hflat ▸ hneL, hh', hl'⟩

private theorem pNodeMaskStepM_ret {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {k : ℕ} (children : Fin k → DPNode α) (i₀ : Fin k)
    (dp : ℕ → Fin k → α → Option (PEntry α k)) (mask : ℕ)
    (hbi₀ : mask.testBit i₀.val = true) (hne_pow : mask ≠ 2 ^ i₀.val) (m : ℕ) (j : Fin k) (y : α) :
    (pNodeMaskStepM D children i₀ dp mask).ret m j y =
      if m = mask then
        if j ≠ i₀ ∧ mask.testBit j.val = true then
          if y ∈ (children j).leaves then
            (minByListM (children j).leaves fun v ↦
              match (if v ∈ (children j).leaves then
                (minByListM (((List.finRange k).filter fun p ↦
                    (mask ^^^ 2 ^ j.val).testBit p.val).flatMap fun p ↦
                    (children p).leaves.map (p, ·)) fun pu ↦
                  (dp (mask ^^^ 2 ^ j.val) pu.1 pu.2).map fun e ↦ (e.1 + D pu.2 v, pu)).ret
              else none) with
              | none => none
              | some (ce, (p, u)) =>
                ((children j).cost v y).map fun cj ↦ (ce + cj, some (p, u, v))).ret
          else none
        else none
      else dp m j y := by
  have hcond : (!mask.testBit i₀.val || mask == 2 ^ i₀.val) = false := by
    simp [hbi₀, hne_pow]
  unfold pNodeMaskStepM
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
  by_cases hm : m = mask
  · simp only [hm, ↓reduceIte]
    rw [tabulateM_ret]
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hj : j ≠ i₀ ∧ mask.testBit j.val = true
    · obtain ⟨hj1, hj2⟩ := hj
      simp only [hj1, hj2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.bind_some,
        TimeM.ret_bind]
      rw [tabulateM_ret]
      by_cases hy : y ∈ (children j).leaves
      · simp only [hy, ↓reduceIte, Option.join_some]
        congr 2
        funext v
        rw [tabulateM_ret]
        split_ifs <;> rfl
      · simp [hy]
    · simp [hj]
  · simp [hm]

private theorem pNodeSingleStartM_spec {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (children : Fin cs.length → DPNode α) (bounds : Fin cs.length → ℕ)
    (hprop : ∀ c ∈ cs, c.Proper)
    (hch : ∀ i : Fin cs.length,
      (children i).leaves = cs[i.val].leavesList ∧
      (children i).Satisfies D (TreeOrder cs[i.val]) (bounds i))
    (i₀ : Fin cs.length) (x : α) :
    let dp := (pNodeSingleStartM D children i₀ x).ret
    ∀ (m : ℕ), m < 2 ^ cs.length → m.testBit i₀.val = true →
      ∀ (j : Fin cs.length) (y : α),
        (∀ c bp, dp m j y = some (c, bp) →
          (∀ L, ValidChildOrder cs m i₀ j x y L → c ≤ openWalkCost D L) ∧
          (j = i₀ → m = 2 ^ i₀.val ∧ (children i₀).cost x y = some c) ∧
          (j ≠ i₀ → m.testBit j.val = true ∧
            ∃ p u v cp cj, bp = some (p, u, v) ∧
              (m ^^^ 2 ^ j.val).testBit p.val = true ∧
              (∃ bp', dp (m ^^^ 2 ^ j.val) p u = some (cp, bp')) ∧
              (children j).cost v y = some cj ∧ c = cp + D u v + cj)) ∧
        (dp m j y = none → ∀ L, ¬ValidChildOrder cs m i₀ j x y L) := by
  let k := cs.length
  let initTbl := (tabulateM (children i₀).leaves fun y ↦
    pure (((children i₀).cost x y).map fun c ↦ (c, (none : Option (Fin k × α × α))))).ret
  let dp₀ : ℕ → Fin k → α → Option (PEntry α k) := fun m j y ↦
    if m = 2 ^ i₀.val ∧ j = i₀ then (initTbl y).join else none
  let Inv (M : ℕ) (dp : ℕ → Fin k → α → Option (PEntry α k)) : Prop :=
    (∀ m, M ≤ m → m ≠ 2 ^ i₀.val → ∀ j y, dp m j y = none) ∧
    (∀ j y, dp (2 ^ i₀.val) j y =
      if j = i₀ then ((children i₀).cost x y).map (·, none) else none) ∧
    (∀ m, m < M → m < 2 ^ k → m.testBit i₀.val = true →
      ∀ (j : Fin k) (y : α),
        (∀ c bp, dp m j y = some (c, bp) →
          (∀ L, ValidChildOrder cs m i₀ j x y L → c ≤ openWalkCost D L) ∧
          (j = i₀ → m = 2 ^ i₀.val ∧ (children i₀).cost x y = some c) ∧
          (j ≠ i₀ → m.testBit j.val = true ∧
            ∃ p u v cp cj, bp = some (p, u, v) ∧
              (m ^^^ 2 ^ j.val).testBit p.val = true ∧
              (∃ bp', dp (m ^^^ 2 ^ j.val) p u = some (cp, bp')) ∧
              (children j).cost v y = some cj ∧ c = cp + D u v + cj)) ∧
        (dp m j y = none → ∀ L, ¬ValidChildOrder cs m i₀ j x y L))
  have hdp0_base : ∀ j y, dp₀ (2 ^ i₀.val) j y =
      if j = i₀ then ((children i₀).cost x y).map (·, none) else none := by
    intro j y
    simp only [dp₀, true_and]
    by_cases hj : j = i₀
    · simp only [hj, ↓reduceIte, initTbl, tabulateM_ret, TimeM.ret_pure]
      by_cases hy : y ∈ (children i₀).leaves
      · simp [hy]
      · simp only [hy, ↓reduceIte, Option.join_none]
        cases hc : (children i₀).cost x y with
        | none => rfl
        | some c =>
          obtain ⟨L, ⟨hmem, hne, _, hl⟩, _, _, _⟩ := ((hch i₀).2.1 x y c hc).2 []
          have hx_in : y ∈ (children i₀).leaves := by
            rw [(hch i₀).1, ← hl]
            exact hmem.mem_leavesList (List.getLast_mem hne)
          exact absurd hx_in hy
    · simp [hj]
  have hinv0 : Inv 0 dp₀ := ⟨fun m _ hne j y ↦ by simp [dp₀, hne], hdp0_base,
    fun m hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  have hfold_inv : ∀ M, M ≤ 2 ^ k →
      Inv M (((List.range M).foldlM (pNodeMaskStepM D children i₀) dp₀).ret) := by
    intro M
    induction M with
    | zero => intro _; exact hinv0
    | succ M ih =>
      intro hMle
      have hprev := ih (by omega)
      rw [List.range_succ, List.foldlM_append]
      simp only [List.foldlM_cons, List.foldlM_nil, TimeM.ret_bind, TimeM.ret_pure]
      set dp := ((List.range M).foldlM (pNodeMaskStepM D children i₀) dp₀).ret
      change Inv (M + 1) (pNodeMaskStepM D children i₀ dp M).ret
      obtain ⟨hzero, hbase, hdone⟩ := hprev
      by_cases hskip : (!M.testBit i₀.val || M == 2 ^ i₀.val) = true
      · have hret : (pNodeMaskStepM D children i₀ dp M).ret = dp := by
          simp [pNodeMaskStepM, hskip]
        rw [hret]
        refine ⟨fun m hm hne j y ↦ hzero m (by omega) hne j y, hbase, fun m hm hm2 hbi₀ j y ↦ ?_⟩
        by_cases hlt : m < M
        · exact hdone m hlt hm2 hbi₀ j y
        · have hmM : m = M := by omega
          subst hmM
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hskip
          have hm_pow : m = 2 ^ i₀.val := hskip.resolve_left (by simp [hbi₀])
          subst hm_pow
          constructor
          · intro c bp hc
            rw [hbase j y] at hc
            by_cases hj : j = i₀
            · simp only [hj, ↓reduceIte] at hc
              cases hc0 : (children i₀).cost x y with
              | none => simp [hc0] at hc
              | some c₀ =>
                simp only [hc0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
                obtain ⟨rfl, rfl⟩ := hc
                refine ⟨fun L hL ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hj hne⟩
                rw [hj] at hL
                exact ((hch i₀).2.1 x y c₀ hc0).1 L ((validChildOrder_base cs i₀ x y L).1 hL)
            · simp [hj] at hc
          · intro hnone L hL
            rw [hbase j y] at hnone
            by_cases hj : j = i₀
            · simp only [hj, ↓reduceIte, Option.map_eq_none_iff] at hnone
              rw [hj] at hL
              exact (hch i₀).2.2 x y hnone L ((validChildOrder_base cs i₀ x y L).1 hL)
            · obtain ⟨ord, _, _, hbits, ⟨hne, _, hl⟩, _, _, _⟩ := hL
              have hbit := (hbits j).1 (hl ▸ List.getLast_mem hne)
              rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
              exact hj (Fin.ext hbit.symm)
      · have hM_bi₀ : M.testBit i₀.val = true := by
          cases h : M.testBit i₀.val
          · exfalso; apply hskip; simp [h]
          · rfl
        have hM_ne_pow : M ≠ 2 ^ i₀.val := fun heq ↦ hskip (by simp [heq])
        have hstep_ret := pNodeMaskStepM_ret D children i₀ dp M hM_bi₀ hM_ne_pow
        refine ⟨fun m hm hne j y ↦ ?_, fun j y ↦ ?_, ?_⟩
        · rw [hstep_ret]
          simp only [show m ≠ M by omega, ↓reduceIte]
          exact hzero m (by omega) hne j y
        · rw [hstep_ret]
          simp only [hM_ne_pow.symm, ↓reduceIte]
          exact hbase j y
        intro m hm hm2 hbi₀ j y
        by_cases hlt : m < M
        · have hprev_m := hdone m hlt hm2 hbi₀ j y
          have hm_ne : m ≠ M := by omega
          constructor
          · intro c bp hc
            rw [hstep_ret] at hc
            simp only [hm_ne, ↓reduceIte] at hc
            obtain ⟨hle, heq_i₀, hne_i₀⟩ := hprev_m.1 c bp hc
            refine ⟨hle, heq_i₀, fun hne_ji ↦ ?_⟩
            obtain ⟨hbitj, p, u, v, cp, cj, hbp, hpbit, ⟨bp', hdp_prev⟩, hcj, hceq⟩ := hne_i₀ hne_ji
            have hprev_lt : m ^^^ 2 ^ j.val < m := xor_two_pow_lt hbitj
            refine ⟨hbitj, p, u, v, cp, cj, hbp, hpbit, ⟨bp', ?_⟩, hcj, hceq⟩
            rw [hstep_ret]
            simp only [show m ^^^ 2 ^ j.val ≠ M by omega, ↓reduceIte]
            exact hdp_prev
          · intro hnone L hL
            rw [hstep_ret] at hnone
            simp only [hm_ne, ↓reduceIte] at hnone
            exact hprev_m.2 hnone L hL
        · have hmM : m = M := by omega
          subst hmM
          constructor
          · intro c bp hc
            rw [hstep_ret] at hc
            simp only [↓reduceIte] at hc
            split_ifs at hc with hj_act hy
            obtain ⟨hne_ji, hbitj⟩ := hj_act
            let prevMask := m ^^^ 2 ^ j.val
            have hprev_lt : prevMask < m := xor_two_pow_lt hbitj
            have hprev_bi₀ : prevMask.testBit i₀.val = true := by
              rw [testBit_xor_two_pow, hM_bi₀]
              have : j.val ≠ i₀.val := fun h ↦ hne_ji (Fin.ext h)
              simp [this]
            obtain ⟨⟨v', hv', hfv'⟩, hmin_le⟩ := minByListM_spec_some hc
            simp only [hv', ↓reduceIte] at hfv'
            cases henter : (minByListM (((List.finRange k).filter fun p ↦
                prevMask.testBit p.val).flatMap fun p ↦ (children p).leaves.map (p, ·)) fun pu ↦
                (dp prevMask pu.1 pu.2).map fun e ↦ (e.1 + D pu.2 v', pu)).ret with
            | none => rw [henter] at hfv'; simp at hfv'
            | some ce_pu =>
              rcases ce_pu with ⟨ce, p', u'⟩
              rw [henter] at hfv'
              cases hcj : (children j).cost v' y with
              | none => simp [hcj] at hfv'
              | some cj =>
                simp only [hcj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfv'
                obtain ⟨rfl, rfl⟩ := hfv'
                obtain ⟨⟨⟨p'', u''⟩, hpu_mem, hfpu⟩, _⟩ := minByListM_spec_some henter
                cases hdp_p : dp prevMask p'' u'' with
                | none => simp [hdp_p] at hfpu
                | some e_p =>
                  simp only [hdp_p, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfpu
                  obtain ⟨rfl, rfl, rfl⟩ := hfpu
                  have hp_bit : prevMask.testBit p''.val = true := by
                    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange,
                      true_and, List.mem_map, Prod.mk.injEq] at hpu_mem
                    obtain ⟨p0, hp0, u0, _, rfl, _⟩ := hpu_mem
                    exact hp0
                  refine ⟨?_, fun h ↦ absurd h hne_ji, fun _ ↦ ⟨hbitj, p'', u'', v', e_p.1, cj,
                    rfl, hp_bit, ⟨e_p.2, by
                      rw [hstep_ret]
                      simp only [show m ^^^ 2 ^ j.val ≠ m by omega, ↓reduceIte]
                      exact hdp_p⟩,
                    hcj, rfl⟩⟩
                  intro L hL
                  obtain ⟨pL, uL, vL, L₁, L₂, hpL_bit, hL₁, hL₂, rfl⟩ :=
                    (validChildOrder_step cs hprop hbitj hne_ji x y L).1 hL
                  have hprev_spec := hdone prevMask hprev_lt (by omega) hprev_bi₀ pL uL
                  have hdpL : ∃ cpL bpL, dp prevMask pL uL = some (cpL, bpL) ∧
                      cpL ≤ openWalkCost D L₁ := by
                    cases hd : dp prevMask pL uL with
                    | none => exact absurd hL₁ (hprev_spec.2 hd L₁)
                    | some eL => exact ⟨eL.1, eL.2, rfl, (hprev_spec.1 eL.1 eL.2 hd).1 L₁ hL₁⟩
                  have hcjL : ∃ cjL, (children j).cost vL y = some cjL ∧
                      cjL ≤ openWalkCost D L₂ := by
                    cases hc2 : (children j).cost vL y with
                    | none => exact absurd hL₂ ((hch j).2.2 vL y hc2 L₂)
                    | some cjL => exact ⟨cjL, rfl, ((hch j).2.1 vL y cjL hc2).1 L₂ hL₂⟩
                  obtain ⟨cpL, bpL, hdpL_eq, hcpL_le⟩ := hdpL
                  obtain ⟨cjL, hcjL_eq, hcjL_le⟩ := hcjL
                  have hvL : vL ∈ (children j).leaves := by
                    obtain ⟨hmem2, hne2, hh2, _⟩ := hL₂
                    rw [(hch j).1, ← hh2]; exact hmem2.mem_leavesList (List.head_mem hne2)
                  have huL : uL ∈ (children pL).leaves := by
                    obtain ⟨ord₁, ls₁, _, _, ⟨hne1, _, hl1⟩, hls₁, rfl, hneL1, _, hlL1⟩ := hL₁
                    have hsplit1 := (List.dropLast_append_getLast hne1).symm
                    rw [hl1] at hsplit1
                    have hmem_pL : MemPerms (cs[pL.val]'pL.isLt) (ls₁ pL) :=
                      hls₁ pL (hl1 ▸ List.getLast_mem hne1)
                    have hne_pL := hmem_pL.nonempty (hprop _ (List.getElem_mem pL.isLt))
                    have hflat1 : ord₁.flatMap ls₁ = (ord₁.dropLast.flatMap ls₁) ++ ls₁ pL := by
                      conv_lhs => rw [hsplit1]; simp
                    have hl1' := (list_getLast_eq_of_eq hflat1 hneL1).symm.trans hlL1
                    rw [List.getLast_append_of_ne_nil _ hne_pL] at hl1'
                    rw [(hch pL).1, ← hl1']
                    exact hmem_pL.mem_leavesList (List.getLast_mem hne_pL)
                  have hpuL_mem : (pL, uL) ∈ (((List.finRange k).filter fun p ↦
                      prevMask.testBit p.val).flatMap fun p ↦ (children p).leaves.map (p, ·)) := by
                    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange,
                      true_and, List.mem_map]
                    exact ⟨pL, hpL_bit, uL, huL, rfl⟩
                  cases henterL : (minByListM (((List.finRange k).filter fun p ↦
                      prevMask.testBit p.val).flatMap fun p ↦ (children p).leaves.map (p, ·))
                      fun pu ↦ (dp prevMask pu.1 pu.2).map fun e ↦ (e.1 + D pu.2 vL, pu)).ret with
                  | none =>
                    have := minByListM_spec_none.1 henterL (pL, uL) hpuL_mem
                    simp [hdpL_eq] at this
                  | some ce_puL =>
                    rcases ce_puL with ⟨ceL, pL', uL'⟩
                    have hceL_le : ceL ≤ cpL + D uL vL :=
                      (minByListM_spec_some henterL).2 (pL, uL) hpuL_mem (cpL + D uL vL) (pL, uL)
                        (by simp [hdpL_eq])
                    have htot_le : e_p.1 + D u'' v' + cj ≤ ceL + cjL :=
                      hmin_le vL hvL (ceL + cjL) (some (pL', uL', vL)) (by
                        simp only [hvL, ↓reduceIte]
                        rw [henterL, hcjL_eq]
                        rfl)
                    obtain ⟨_, _, _, _, _, _, _, hneL1, _, hlL1⟩ := hL₁
                    obtain ⟨_, hneL2, hhL2, _⟩ := hL₂
                    rw [openWalkCost_append D hneL1 hneL2, hlL1, hhL2]
                    omega
          · intro hnone L hL
            rw [hstep_ret] at hnone
            simp only [↓reduceIte] at hnone
            by_cases hji₀ : j = i₀
            · rw [hji₀] at hL
              obtain ⟨ord, _, hnd, hbits, ⟨hne, hh, hl⟩, _, _, _⟩ := hL
              have hord1 : ord = [i₀] := by
                cases ord with
                | nil => exact absurd rfl hne
                | cons a rest =>
                  simp only [List.head_cons] at hh
                  subst hh
                  cases rest with
                  | nil => rfl
                  | cons b rest' =>
                    have hl' : (b :: rest').getLast (List.cons_ne_nil _ _) = a := by
                      simpa using hl
                    have hmem : a ∈ b :: rest' := hl' ▸ List.getLast_mem (List.cons_ne_nil _ _)
                    exact absurd hmem (List.nodup_cons.1 hnd).1
              subst hord1
              have heq_pow := mask_eq_two_pow_of_singleton hm2 (i₀ := i₀) (fun idx ↦ by
                rw [← hbits idx]; simp)
              exact hM_ne_pow heq_pow
            · have hbitj : m.testBit j.val = true := by
                obtain ⟨ord, _, _, hbits, ⟨hne, _, hl⟩, _, _, _⟩ := hL
                exact (hbits j).1 (hl ▸ List.getLast_mem hne)
              obtain ⟨pL, uL, vL, L₁, L₂, hpL_bit, hL₁, hL₂, _⟩ :=
                (validChildOrder_step cs hprop hbitj hji₀ x y L).1 hL
              have hy : y ∈ (children j).leaves := by
                obtain ⟨hmem2, hne2, _, hl2⟩ := hL₂
                rw [(hch j).1, ← hl2]; exact hmem2.mem_leavesList (List.getLast_mem hne2)
              have hvL : vL ∈ (children j).leaves := by
                obtain ⟨hmem2, hne2, hh2, _⟩ := hL₂
                rw [(hch j).1, ← hh2]; exact hmem2.mem_leavesList (List.head_mem hne2)
              simp only [hji₀, hbitj, ne_eq, not_false_eq_true, and_self, hy, ↓reduceIte] at hnone
              have hnone_v := minByListM_spec_none.1 hnone vL hvL
              simp only [hvL, ↓reduceIte] at hnone_v
              let prevMask := m ^^^ 2 ^ j.val
              have hprev_lt : prevMask < m := xor_two_pow_lt hbitj
              have hprev_bi₀ : prevMask.testBit i₀.val = true := by
                rw [testBit_xor_two_pow, hM_bi₀]
                have : j.val ≠ i₀.val := fun h ↦ hji₀ (Fin.ext h)
                simp [this]
              cases hdpL : dp prevMask pL uL with
              | none =>
                exact (hdone prevMask hprev_lt (by omega) hprev_bi₀ pL uL).2 hdpL L₁ hL₁
              | some eL =>
                cases hcjL : (children j).cost vL y with
                | none => exact (hch j).2.2 vL y hcjL L₂ hL₂
                | some cjL =>
                  have huL : uL ∈ (children pL).leaves := by
                    obtain ⟨ord₁, ls₁, _, _, ⟨hne1, _, hl1⟩, hls₁, rfl, hneL1, _, hlL1⟩ := hL₁
                    have hsplit1 := (List.dropLast_append_getLast hne1).symm
                    rw [hl1] at hsplit1
                    have hmem_pL : MemPerms (cs[pL.val]'pL.isLt) (ls₁ pL) :=
                      hls₁ pL (hl1 ▸ List.getLast_mem hne1)
                    have hne_pL := hmem_pL.nonempty (hprop _ (List.getElem_mem pL.isLt))
                    have hflat1 : ord₁.flatMap ls₁ = (ord₁.dropLast.flatMap ls₁) ++ ls₁ pL := by
                      conv_lhs => rw [hsplit1]; simp
                    have hl1' := (list_getLast_eq_of_eq hflat1 hneL1).symm.trans hlL1
                    rw [List.getLast_append_of_ne_nil _ hne_pL] at hl1'
                    rw [(hch pL).1, ← hl1']
                    exact hmem_pL.mem_leavesList (List.getLast_mem hne_pL)
                  have hpuL_mem : (pL, uL) ∈ (((List.finRange k).filter fun p ↦
                      prevMask.testBit p.val).flatMap fun p ↦ (children p).leaves.map (p, ·)) := by
                    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
                      List.mem_map]
                    exact ⟨pL, hpL_bit, uL, huL, rfl⟩
                  cases henterL : (minByListM (((List.finRange k).filter fun p ↦
                      prevMask.testBit p.val).flatMap fun p ↦ (children p).leaves.map (p, ·))
                      fun pu ↦ (dp prevMask pu.1 pu.2).map fun e ↦ (e.1 + D pu.2 vL, pu)).ret with
                  | none =>
                    have := minByListM_spec_none.1 henterL (pL, uL) hpuL_mem
                    simp [hdpL] at this
                  | some ce_puL =>
                    rw [henterL, hcjL] at hnone_v
                    simp at hnone_v
  have hfull := (hfold_inv (2 ^ k) le_rfl).2.2
  intro dp m hm hbi₀ j y
  have heq : dp = ((List.range (2 ^ k)).foldlM (pNodeMaskStepM D children i₀) dp₀).ret := rfl
  rw [heq]
  exact hfull m hm hm hbi₀ j y

private theorem reconPNode_spec {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (children : Fin cs.length → DPNode α) (bounds : Fin cs.length → ℕ)
    (hprop : ∀ c ∈ cs, c.Proper)
    (hch : ∀ i : Fin cs.length,
      (children i).leaves = cs[i.val].leavesList ∧
      (children i).Satisfies D (TreeOrder cs[i.val]) (bounds i))
    (i₀ : Fin cs.length) (x : α) :
    let dp := (pNodeSingleStartM D children i₀ x).ret
    ∀ (s : ℕ) (fuel : ℕ) (m : ℕ),
      m < 2 ^ cs.length → m.testBit i₀.val = true →
      (Finset.univ.filter fun idx : Fin cs.length ↦ m.testBit idx.val = true).card = s →
      s ≤ fuel →
      ∀ (j : Fin cs.length) (y : α) (c : ℕ) (bp : Option (Fin cs.length × α × α)),
        dp m j y = some (c, bp) →
        ∀ acc, ∃ L, ValidChildOrder cs m i₀ j x y L ∧ openWalkCost D L = c ∧
          (reconPNode children i₀ x dp fuel m j y acc).ret = L ++ acc ∧
          (reconPNode children i₀ x dp fuel m j y acc).time ≤
            s + ∑ idx ∈ Finset.univ.filter (fun idx : Fin cs.length ↦ m.testBit idx.val = true),
              bounds idx := by
  intro dp s
  induction s with
  | zero =>
    intro _ m _ hbi₀ hcard
    exfalso
    have hmem : i₀ ∈ Finset.univ.filter (fun idx : Fin cs.length ↦ m.testBit idx.val = true) := by
      simp [hbi₀]
    have := Finset.card_pos.2 ⟨i₀, hmem⟩
    omega
  | succ s ih =>
    intro fuel m hm hbi₀ hcard hfuel j y c bp hdp acc
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hspec := (pNodeSingleStartM_spec D cs children bounds hprop hch i₀ x m hm hbi₀ j y).1
        c bp hdp
      by_cases hji₀ : j = i₀
      · obtain ⟨hm_eq, hc₀⟩ := hspec.2.1 hji₀
        subst hm_eq
        obtain ⟨L, hL, hcost, hret, htime⟩ := ((hch i₀).2.1 x y c hc₀).2 acc
        have hfilt : (Finset.univ.filter fun idx : Fin cs.length ↦
            (2 ^ i₀.val).testBit idx.val = true) = {i₀} := by
          ext idx
          simp [Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
        rw [hji₀]
        refine ⟨L, (validChildOrder_base cs i₀ x y L).2 hL, hcost, ?_, ?_⟩
        · simp [reconPNode, hret]
        · simp only [reconPNode, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, hfilt,
            Finset.sum_singleton]
          omega
      · obtain ⟨hbitj, p, u, v, cp, cj, hbp, hpbit, ⟨bp', hdp_prev⟩, hcj, hceq⟩ := hspec.2.2 hji₀
        let prevMask := m ^^^ 2 ^ j.val
        have hprev_lt : prevMask < m := xor_two_pow_lt hbitj
        have hprev_bi₀ : prevMask.testBit i₀.val = true := by
          rw [testBit_xor_two_pow, hbi₀]
          have : j.val ≠ i₀.val := fun h ↦ hji₀ (Fin.ext h)
          simp [this]
        have hfilt_eq :
            (Finset.univ.filter fun idx : Fin cs.length ↦ m.testBit idx.val = true) =
            insert j (Finset.univ.filter fun idx : Fin cs.length ↦
              prevMask.testBit idx.val = true) := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, prevMask,
            testBit_xor_two_pow]
          by_cases hidx : idx = j
          · subst hidx; simp [hbitj]
          · have hval : j.val ≠ idx.val := fun h ↦ hidx (Fin.ext h.symm)
            simp [hidx, hval]
        have hj_notmem : j ∉ Finset.univ.filter
            (fun idx : Fin cs.length ↦ prevMask.testBit idx.val = true) := by
          simp [prevMask, hbitj]
        have hcard_prev : (Finset.univ.filter
            (fun idx : Fin cs.length ↦ prevMask.testBit idx.val = true)).card = s := by
          rw [hfilt_eq, Finset.card_insert_of_notMem hj_notmem] at hcard
          omega
        obtain ⟨L₂, hL₂, hcost₂, hret₂, htime₂⟩ := ((hch j).2.1 v y cj hcj).2 acc
        obtain ⟨L₁, hL₁, hcost₁, hret₁, htime₁⟩ :=
          ih fuel' prevMask (by omega) hprev_bi₀ hcard_prev (by omega) p u cp bp' hdp_prev
            (L₂ ++ acc)
        have hne₁_ex : ∃ h : L₁ ≠ [], L₁.getLast h = u := by
          obtain ⟨_, _, _, _, _, _, _, hne₁, _, hl₁⟩ := hL₁; exact ⟨hne₁, hl₁⟩
        have hne₂_ex : ∃ h : L₂ ≠ [], L₂.head h = v := by
          obtain ⟨_, hne₂, hh₂, _⟩ := hL₂; exact ⟨hne₂, hh₂⟩
        obtain ⟨hne₁, hl₁⟩ := hne₁_ex
        obtain ⟨hne₂, hh₂⟩ := hne₂_ex
        refine ⟨L₁ ++ L₂, (validChildOrder_step cs hprop hbitj hji₀ x y (L₁ ++ L₂)).2
          ⟨p, u, v, L₁, L₂, hpbit, hL₁, hL₂, rfl⟩, ?_, ?_, ?_⟩
        · rw [openWalkCost_append D hne₁ hne₂, hl₁, hh₂, hcost₁, hcost₂, hceq]
        · simp only [reconPNode, hji₀, ↓reduceIte, hdp, hbp, TimeM.ret_bind, hret₂,
            List.append_assoc]
          exact hret₁
        · simp only [reconPNode, hji₀, ↓reduceIte, hdp, hbp, TimeM.time_bind, TimeM.time_tick,
            hret₂, hfilt_eq, Finset.sum_insert hj_notmem]
          change 1 + (((children j).recon v y acc).time +
            (reconPNode children i₀ x dp fuel' prevMask p u (L₂ ++ acc)).time) ≤ _
          omega

private theorem foldlM_time_le {γ β : Type*} (l : List γ) (step : β → γ → TimeM ℕ β)
    (init : β) (B : ℕ) (hB : ∀ b g, g ∈ l → (step b g).time ≤ B) :
    (l.foldlM step init).time ≤ l.length * B := by
  induction l generalizing init with
  | nil => simp
  | cons g t ih =>
    simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons, Nat.succ_mul]
    have h1 := hB init g (by simp)
    have h2 := ih (step init g).ret fun b g' hg' ↦ hB b g' (by simp [hg'])
    omega

private theorem list_map_sum_eq_toFinset_sum {γ : Type*} [DecidableEq γ]
    (l : List γ) (hnd : l.Nodup) (f : γ → ℕ) :
    (l.map f).sum = ∑ j ∈ l.toFinset, f j := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have hx' : x ∉ t.toFinset := by simpa using hx
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx', ih hnd']

private theorem pNodeSingleStartM_time_le {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (children : Fin cs.length → DPNode α)
    (hprop : ∀ c ∈ cs, c.Proper)
    (hch : ∀ i : Fin cs.length, (children i).leaves = cs[i.val].leavesList)
    (i₀ : Fin cs.length) (x : α) :
    (pNodeSingleStartM D children i₀ x).time ≤
      cs[i₀.val].leavesList.length +
      2 ^ cs.length * (1 + 2 * nodeCrossPairs cs +
        3 * ∑ j ∈ Finset.univ.erase i₀, cs[j.val].leavesList.length ^ 2) := by
  let k := cs.length
  let a : Fin k → ℕ := fun i ↦ cs[i.val].leavesList.length
  unfold pNodeSingleStartM
  simp only [TimeM.time_bind, tabulateM_time, TimeM.time_pure, zero_add, list_map_const_sum, hch,
    mul_one]
  refine Nat.add_le_add_left ?_ _
  have hstep_le : ∀ (dp : ℕ → Fin k → α → Option (PEntry α k)) (mask : ℕ),
      mask ∈ List.range (2 ^ k) →
      (pNodeMaskStepM D children i₀ dp mask).time ≤
      1 + 2 * nodeCrossPairs cs + 3 * ∑ j ∈ Finset.univ.erase i₀, a j ^ 2 := by
    intro dp mask _
    unfold pNodeMaskStepM
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs with hskip
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, tabulateM_time, minByListM_time,
        list_map_const_sum]
      rw [add_assoc]
      refine Nat.add_le_add_left ?_ 1
      let active := (List.finRange k).filter fun j ↦ decide (j ≠ i₀) && mask.testBit j.val
      have hact_nd : active.Nodup := (List.nodup_finRange k).filter _
      have hact_sub : active.toFinset ⊆ Finset.univ.erase i₀ := by
        intro j hj
        simp only [active, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hj
        exact Finset.mem_erase.2 ⟨hj.1, Finset.mem_univ _⟩
      rw [list_map_sum_eq_toFinset_sum active hact_nd]
      have hterm : ∀ j ∈ active.toFinset,
          (children j).leaves.length *
              ((((List.finRange k).filter fun p ↦ (mask ^^^ 2 ^ j.val).testBit p.val).flatMap
                  fun p ↦ (children p).leaves.map (p, ·)).length + 1) +
            (children j).leaves.length * ((children j).leaves.length + 1) + 1 ≤
          2 * (∑ p ∈ Finset.univ.erase j, a j * a p) + 3 * a j ^ 2 := by
        intro j hj
        simp only [active, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hj
        have hp_le :
            (((List.finRange k).filter fun p ↦ (mask ^^^ 2 ^ j.val).testBit p.val).flatMap
              fun p ↦ (children p).leaves.map (p, ·)).length ≤
            ∑ p ∈ Finset.univ.erase j, a p := by
          rw [List.length_flatMap]
          let prevL := (List.finRange k).filter fun p ↦ (mask ^^^ 2 ^ j.val).testBit p.val
          have hnd_p : prevL.Nodup := (List.nodup_finRange k).filter _
          have hsub_p : prevL.toFinset ⊆ Finset.univ.erase j := by
            intro p hp
            simp only [prevL, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              testBit_xor_two_pow] at hp
            refine Finset.mem_erase.2 ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
            subst heq
            simp [hj.2] at hp
          have heq_p : (prevL.map fun p ↦ ((children p).leaves.map (p, ·)).length).sum =
              ∑ p ∈ prevL.toFinset, a p := by
            have hmp : (prevL.map fun p ↦ ((children p).leaves.map (p, ·)).length) =
                prevL.map a := by
              refine List.map_congr_left fun p _ ↦ ?_
              simp [hch p, a]
            rw [hmp, list_map_sum_eq_toFinset_sum prevL hnd_p]
          rw [heq_p]
          exact Finset.sum_le_sum_of_subset hsub_p
        have hpos_j : 1 ≤ a j := (hprop _ (List.getElem_mem j.isLt)).leavesList_length_pos
        have hpos_i₀ : 1 ≤ a i₀ := (hprop _ (List.getElem_mem i₀.isLt)).leavesList_length_pos
        have hsum_pos : 1 ≤ ∑ p ∈ Finset.univ.erase j, a p :=
          hpos_i₀.trans (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.2 ⟨hj.1.symm, Finset.mem_univ _⟩))
        rw [hch j]
        change a j * _ + a j * (a j + 1) + 1 ≤
          2 * (∑ p ∈ Finset.univ.erase j, a j * a p) + 3 * a j ^ 2
        rw [← Finset.mul_sum]
        have h1 : a j * ((((List.finRange k).filter fun p ↦
            (mask ^^^ 2 ^ j.val).testBit p.val).flatMap
            fun p ↦ (children p).leaves.map (p, ·)).length + 1) ≤
            2 * (a j * ∑ p ∈ Finset.univ.erase j, a p) := by nlinarith
        have h2 : a j * (a j + 1) + 1 ≤ 3 * a j ^ 2 := by nlinarith
        linarith
      calc
        ∑ j ∈ active.toFinset, _
          ≤ ∑ j ∈ active.toFinset,
              (2 * (∑ p ∈ Finset.univ.erase j, a j * a p) + 3 * a j ^ 2) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.univ.erase i₀,
              (2 * (∑ p ∈ Finset.univ.erase j, a j * a p) + 3 * a j ^ 2) :=
            Finset.sum_le_sum_of_subset hact_sub
        _ = 2 * (∑ j ∈ Finset.univ.erase i₀, ∑ p ∈ Finset.univ.erase j, a j * a p) +
              3 * (∑ j ∈ Finset.univ.erase i₀, a j ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * nodeCrossPairs cs + 3 * ∑ j ∈ Finset.univ.erase i₀, a j ^ 2 := by
            rw [nodeCrossPairs_eq_fin_sum]
            change 2 * _ + 3 * _ ≤
              2 * (∑ j : Fin k, ∑ p ∈ Finset.univ.erase j, a j * a p) + 3 * _
            have hle_nc : (∑ j ∈ Finset.univ.erase i₀, ∑ p ∈ Finset.univ.erase j, a j * a p) ≤
                ∑ j : Fin k, ∑ p ∈ Finset.univ.erase j, a j * a p :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ _)
            omega
  refine (foldlM_time_le (List.range (2 ^ k)) (pNodeMaskStepM D children i₀) _ _ hstep_le).trans ?_
  simp only [List.length_range, k, a, le_refl]

private theorem list_map_sum_le_mul {γ : Type*} (l : List γ) (f : γ → ℕ) (B : ℕ)
    (hf : ∀ z ∈ l, f z ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons z t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := hf z (by simp)
    have h2 := ih fun w hw ↦ hf w (by simp [hw])
    omega

private theorem list_finRange_map_sum (m : ℕ) (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i ↦ f i.succ))

private theorem list_map_eq_fin_sum {γ : Type*} (l : List γ) (f : γ → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]

/-- Running time bound for a P-node: `O(2 ^ k * |S| * nodeCrossPairs cs)`. -/
theorem pNodeDPM_time_le {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (nodes : List (DPNode α))
    (hlen : nodes.length = cs.length) (h2 : 2 ≤ cs.length)
    (hprop : ∀ c ∈ cs, c.Proper)
    (hleaves : ∀ i (hi : i < cs.length), (nodes[i]'(by omega)).leaves = cs[i].leavesList) :
    (pNodeDPM D nodes).time ≤
      12 * 2 ^ cs.length * (cs.map fun c ↦ c.leavesList.length).sum * nodeCrossPairs cs := by
  let k := cs.length
  let S := (cs.map fun c ↦ c.leavesList.length).sum
  let a : Fin k → ℕ := fun i ↦ cs[i.val].leavesList.length
  have hsum_a : ∑ i : Fin k, a i = S := (list_map_eq_fin_sum cs fun c ↦ c.leavesList.length).symm
  have ha_le_S : ∀ i : Fin k, a i ≤ S := fun i ↦ by
    rw [← hsum_a]
    exact Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hch_len : ∀ i : Fin nodes.length,
      (nodes[i.val]'i.isLt).leaves.length = a ⟨i.val, by omega⟩ :=
    fun i ↦ by rw [hleaves i.val (by omega)]
  have htag_len : ((List.finRange nodes.length).flatMap fun i ↦
      (nodes[i.val]'i.isLt).leaves.map (·, i)).length = S := by
    rw [List.length_flatMap, list_finRange_map_sum]
    have heq : (∑ i : Fin nodes.length, ((nodes[i.val]'i.isLt).leaves.map (·, i)).length) =
        ∑ i : Fin k, a i := by
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      rw [List.length_map, hch_len i]
      exact congrArg a (Fin.ext rfl)
    rw [heq, hsum_a]
  unfold pNodeDPM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero, tabulateM_time, List.length_map,
    list_map_const_sum, zero_add, mul_one]
  rw [htag_len]
  let children : Fin nodes.length → DPNode α := fun i ↦ nodes[i.val]'i.isLt
  have htag_sum :
      (((List.finRange nodes.length).flatMap fun i ↦
          (children i).leaves.map (·, i)).map fun xi ↦
        (pNodeSingleStartM D children xi.2 xi.1).time + 1).sum ≤
      ∑ i : Fin k, a i * (a i + 1 + 2 ^ k * (1 + 2 * nodeCrossPairs cs +
        3 * ∑ j ∈ Finset.univ.erase i, a j ^ 2)) := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, list_finRange_map_sum]
    have hreidx :
        (∑ i : Fin nodes.length,
            ((children i).leaves.map fun x ↦ (pNodeSingleStartM D children i x).time + 1).sum) =
        ∑ i : Fin k,
            ((children ((finCongr hlen).symm i)).leaves.map fun x ↦
              (pNodeSingleStartM D children ((finCongr hlen).symm i) x).time + 1).sum := by
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      simp
    simp only [Function.comp_def, List.map_map]
    rw [hreidx]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let i' : Fin nodes.length := (finCongr hlen).symm i
    have hle_each : ∀ x ∈ (children i').leaves,
        (pNodeSingleStartM D children i' x).time + 1 ≤
        a i + 1 + 2 ^ k * (1 + 2 * nodeCrossPairs cs +
          3 * ∑ j ∈ Finset.univ.erase i, a j ^ 2) := by
      intro x _
      let children' : Fin cs.length → DPNode α := fun j ↦ nodes[j.val]'(by omega)
      have htime_eq : (pNodeSingleStartM D children i' x).time =
          (pNodeSingleStartM D children' i x).time := by
        have htr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c₁ : Fin k₁ → DPNode α) (c₂ : Fin k₂ → DPNode α)
            (hcc : ∀ j : Fin k₁, c₁ j = c₂ (finCongr hk j)) (idx : Fin k₁),
            (pNodeSingleStartM D c₁ idx x).time =
              (pNodeSingleStartM D c₂ (finCongr hk idx) x).time := by
          intro k₁ k₂ hk c₁ c₂ hcc idx
          subst hk
          have : c₁ = c₂ := funext hcc
          subst this
          rfl
        have h := htr hlen children children' (fun j ↦ rfl) i'
        simpa [i'] using h
      rw [htime_eq]
      have hbd := pNodeSingleStartM_time_le D cs children' hprop
        (fun j ↦ hleaves j.val j.isLt) i x
      change (pNodeSingleStartM D children' i x).time ≤
        a i + 2 ^ k * (1 + 2 * nodeCrossPairs cs + 3 * ∑ j ∈ Finset.univ.erase i, a j ^ 2) at hbd
      omega
    have hlen_i' : (children i').leaves.length = a i := by
      have := hch_len i'
      simpa [children, i'] using this
    calc
      ((children i').leaves.map fun x ↦ (pNodeSingleStartM D children i' x).time + 1).sum
        ≤ (children i').leaves.length * _ := list_map_sum_le_mul _ _ _ hle_each
      _ = a i * _ := by rw [hlen_i']
  have hsq_le : ∑ i : Fin k, a i ^ 2 ≤ S * nodeCrossPairs cs := by
    rw [nodeCrossPairs_eq_fin_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hne : (Finset.univ.erase i : Finset (Fin k)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hc := congrArg Finset.card hempty
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at hc
      omega
    obtain ⟨j, hj⟩ := hne
    have hj_pos : 1 ≤ a j := (hprop _ (List.getElem_mem j.isLt)).leavesList_length_pos
    have hsum_j : 1 ≤ ∑ p ∈ Finset.univ.erase i, a p :=
      hj_pos.trans (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) hj)
    have hleS := ha_le_S i
    change a i ^ 2 ≤ S * ∑ p ∈ Finset.univ.erase i, a i * a p
    rw [← Finset.mul_sum]
    calc a i ^ 2 = a i * a i := sq _
      _ ≤ S * a i := Nat.mul_le_mul_right _ hleS
      _ = S * (a i * 1) := by ring
      _ ≤ S * (a i * ∑ p ∈ Finset.univ.erase i, a p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_j)
  have hcube_le : ∑ i : Fin k, a i * (∑ j ∈ Finset.univ.erase i, a j ^ 2) ≤
      S * nodeCrossPairs cs := by
    rw [nodeCrossPairs_eq_fin_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hleS := ha_le_S j
    change a i * a j ^ 2 ≤ S * (a i * a j)
    calc a i * a j ^ 2 = a j * (a i * a j) := by ring
      _ ≤ S * (a i * a j) := Nat.mul_le_mul_right _ hleS
  have hnc_pos : 1 ≤ nodeCrossPairs cs := by
    have := length_le_nodeCrossPairs h2 hprop
    omega
  have hpow_ge : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) h2
    simpa using this
  have hexpand :
      ∑ i : Fin k, a i * (a i + 1 + 2 ^ k * (1 + 2 * nodeCrossPairs cs +
        3 * ∑ j ∈ Finset.univ.erase i, a j ^ 2)) =
      (∑ i : Fin k, a i ^ 2) + S +
      2 ^ k * (S * (1 + 2 * nodeCrossPairs cs)) +
      3 * 2 ^ k * (∑ i : Fin k, a i * ∑ j ∈ Finset.univ.erase i, a j ^ 2) := by
    have hpt : ∀ i : Fin k,
        a i * (a i + 1 + 2 ^ k * (1 + 2 * nodeCrossPairs cs +
          3 * ∑ j ∈ Finset.univ.erase i, a j ^ 2)) =
        a i ^ 2 + a i + 2 ^ k * (a i * (1 + 2 * nodeCrossPairs cs)) +
          3 * 2 ^ k * (a i * ∑ j ∈ Finset.univ.erase i, a j ^ 2) := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_a]
  have hS_le : S ≤ S * nodeCrossPairs cs := Nat.le_mul_of_pos_right S hnc_pos
  have hS_le_pow : S * nodeCrossPairs cs ≤ 2 ^ k * S * nodeCrossPairs cs := by
    nlinarith
  change S + _ ≤ 12 * 2 ^ k * S * nodeCrossPairs cs
  nlinarith

private theorem pNodeSingleStartM_transport {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c₁ : Fin k₁ → DPNode α) (c₂ : Fin k₂ → DPNode α)
    (hcc : ∀ i : Fin k₁, c₁ i = c₂ (finCongr hk i)) (i₀ : Fin k₁) (x : α)
    (m : ℕ) (j : Fin k₁) (y : α) :
    ((pNodeSingleStartM D c₁ i₀ x).ret m j y).map Prod.fst =
      ((pNodeSingleStartM D c₂ (finCongr hk i₀) x).ret m (finCongr hk j) y).map Prod.fst ∧
    (∀ fuel acc,
      reconPNode c₁ i₀ x (pNodeSingleStartM D c₁ i₀ x).ret fuel m j y acc =
      reconPNode c₂ (finCongr hk i₀) x (pNodeSingleStartM D c₂ (finCongr hk i₀) x).ret
        fuel m (finCongr hk j) y acc) := by
  subst hk
  have : c₁ = c₂ := funext hcc
  subst this
  exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Correctness, optimality, and linear reconstruction time of `pNodeDPM`. -/
theorem pNodeDPM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (nodes : List (DPNode α)) (bounds : List ℕ)
    (hlen : nodes.length = cs.length) (hblen : bounds.length = cs.length)
    (hvalid : (pNode cs).Valid)
    (hnodes : ∀ i (hi : i < cs.length),
      (nodes[i]'(by omega)).leaves = cs[i].leavesList ∧
      (nodes[i]'(by omega)).Satisfies D (TreeOrder cs[i]) (bounds[i]'(by omega))) :
    (pNodeDPM D nodes).ret.Satisfies D (TreeOrder (.pNode cs))
      (cs.length + bounds.sum) := by
  have h2 : 2 ≤ cs.length := ((proper_pNode_iff cs).1 hvalid.1).1
  have hprop : ∀ c ∈ cs, c.Proper := ((proper_pNode_iff cs).1 hvalid.1).2
  let e : Fin nodes.length ≃ Fin cs.length := finCongr hlen
  let children : Fin nodes.length → DPNode α := fun i ↦ nodes[i.val]'i.isLt
  let children' : Fin cs.length → DPNode α := fun i ↦ nodes[i.val]'(by omega)
  let bFin : Fin cs.length → ℕ := fun i ↦ bounds[i.val]'(by omega)
  have hch' : ∀ i : Fin cs.length,
      (children' i).leaves = cs[i.val].leavesList ∧
      (children' i).Satisfies D (TreeOrder cs[i.val]) (bFin i) := fun i ↦ hnodes i.val i.isLt
  have hch : ∀ i : Fin nodes.length, (children i).leaves = cs[(e i).val].leavesList := fun i ↦
    (hnodes i.val (by omega)).1
  have hb_sum : ∑ i : Fin cs.length, bFin i = bounds.sum := by
    have haux := list_map_eq_fin_sum bounds id
    simp only [List.map_id, id_eq] at haux
    rw [haux]
    exact Fintype.sum_equiv (finCongr hblen.symm) _ _ fun _ ↦ rfl
  let taggedLeaves : List (α × Fin nodes.length) :=
    (List.finRange nodes.length).flatMap fun i ↦ (children i).leaves.map (·, i)
  have htag_mem : ∀ x i, (x, i) ∈ taggedLeaves ↔ x ∈ cs[(e i).val].leavesList := by
    intro x i
    simp only [taggedLeaves, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      Prod.mk.injEq, hch]
    constructor
    · rintro ⟨j, x', hx', rfl, rfl⟩; exact hx'
    · intro hx; exact ⟨i, x, hx, rfl, rfl⟩
  have hchildOf_ret : ∀ x,
      ((tabulateM (taggedLeaves.map Prod.fst) fun z ↦
          pure (taggedLeaves.find? fun p ↦ p.1 == z)).ret x).join =
      taggedLeaves.find? fun p ↦ p.1 == x := by
    intro x
    rw [tabulateM_ret]
    by_cases hx : x ∈ taggedLeaves.map Prod.fst
    · simp [hx]
    · simp only [hx, ↓reduceIte, Option.join_none]
      symm
      rw [List.find?_eq_none]
      intro p hp
      simp only [beq_iff_eq]
      intro heq
      exact hx (List.mem_map.2 ⟨p, hp, heq⟩)
  have hfind_eq : ∀ x (i : Fin nodes.length), x ∈ cs[(e i).val].leavesList →
      (taggedLeaves.find? fun p ↦ p.1 == x) = some (x, i) := by
    intro x i hx
    cases hf : taggedLeaves.find? fun p ↦ p.1 == x with
    | none =>
      have := (List.find?_eq_none.1 hf) (x, i) ((htag_mem x i).2 hx)
      simp at this
    | some p =>
      have hpmem := List.mem_of_find?_eq_some hf
      have hpeq : p.1 = x := beq_iff_eq.1 (by simpa using List.find?_some hf)
      have hp_in : x ∈ cs[(e p.2).val].leavesList := (htag_mem x p.2).1 (by rwa [← hpeq])
      have hi_eq : p.2 = i := by
        by_contra hne
        exact hvalid.disjoint_children_pNode (fun h ↦ hne (e.injective h)) hp_in hx
      exact congrArg some (Prod.ext hpeq hi_eq)
  let fullMask := 2 ^ cs.length - 1
  have hfull_eq : 2 ^ nodes.length - 1 = fullMask := by rw [hlen]
  have hfull_lt : fullMask < 2 ^ cs.length := by
    have : 0 < 2 ^ cs.length := Nat.two_pow_pos _
    omega
  have hfull_bit : ∀ i : Fin cs.length, fullMask.testBit i.val = true := fun i ↦ by
    rw [testBit_fullMask]; simp [i.isLt]
  have hfull_filt : (Finset.univ.filter fun idx : Fin cs.length ↦
      fullMask.testBit idx.val = true) = Finset.univ := by
    ext idx; simp [hfull_bit idx]
  have horder_mem : ∀ (i₀ j : Fin cs.length) (x y : α) (L : List α),
      ValidChildOrder cs fullMask i₀ j x y L →
      x ∈ cs[i₀.val].leavesList ∧ y ∈ cs[j.val].leavesList := by
    intro i₀ j x y L ⟨ord, ls, _, _, ⟨hne, hh, hl⟩, hls, hL_eq, hneL, hhL, hlL⟩
    subst hL_eq
    constructor
    · cases ord with
      | nil => exact absurd rfl hne
      | cons a rest =>
        simp only [List.head_cons] at hh
        subst hh
        have hmem_a := hls a (by simp)
        have hne_a := hmem_a.nonempty (hprop _ (List.getElem_mem a.isLt))
        simp only [List.flatMap_cons] at hneL hhL
        rw [List.head_append_of_ne_nil hne_a] at hhL
        rw [← hhL]; exact hmem_a.mem_leavesList (List.head_mem hne_a)
    · have hsp := (List.dropLast_append_getLast hne).symm
      rw [hl] at hsp
      have hmem_j := hls j (hl ▸ List.getLast_mem hne)
      have hne_j := hmem_j.nonempty (hprop _ (List.getElem_mem j.isLt))
      have hflat : ord.flatMap ls = (ord.dropLast.flatMap ls) ++ ls j := by
        conv_lhs => rw [hsp]; simp
      have hl1 := (list_getLast_eq_of_eq hflat hneL).symm.trans hlL
      rw [List.getLast_append_of_ne_nil _ hne_j] at hl1
      rw [← hl1]; exact hmem_j.mem_leavesList (List.getLast_mem hne_j)
  have hpCost : ∀ x y, (pNodeDPM D nodes).ret.cost x y =
      match taggedLeaves.find? (fun p ↦ p.1 == x), taggedLeaves.find? (fun p ↦ p.1 == y) with
      | some (_, i₀), some (_, j) =>
        if i₀ ≠ j then
          ((if (x, i₀) ∈ taggedLeaves then
              some (pNodeSingleStartM D children i₀ x).ret
            else none).bind fun dp ↦ dp fullMask j y).map Prod.fst
        else none
      | _, _ => none := by
    intro x y
    unfold pNodeDPM
    dsimp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [hchildOf_ret x, hchildOf_ret y, hfull_eq]
    cases taggedLeaves.find? (fun p ↦ p.1 == x) with
    | none => rfl
    | some px =>
      cases taggedLeaves.find? (fun p ↦ p.1 == y) with
      | none => rfl
      | some py =>
        simp only [tabulateM_ret]
        rfl
  have hpRecon : ∀ x y acc, (pNodeDPM D nodes).ret.recon x y acc =
      match taggedLeaves.find? (fun p ↦ p.1 == x), taggedLeaves.find? (fun p ↦ p.1 == y) with
      | some (_, i₀), some (_, j) =>
        if i₀ ≠ j then
          match (if (x, i₀) ∈ taggedLeaves then some (pNodeSingleStartM D children i₀ x).ret
            else none) with
          | some dp => reconPNode children i₀ x dp nodes.length fullMask j y acc
          | none => pure acc
        else pure acc
      | _, _ => pure acc := by
    intro x y acc
    unfold pNodeDPM
    dsimp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [hchildOf_ret x, hchildOf_ret y, hfull_eq]
    cases taggedLeaves.find? (fun p ↦ p.1 == x) with
    | none => rfl
    | some px =>
      cases taggedLeaves.find? (fun p ↦ p.1 == y) with
      | none => rfl
      | some py =>
        simp only [tabulateM_ret]
        by_cases hne : px.2 ≠ py.2
        · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases hmem : (x, px.2) ∈ taggedLeaves
          · dsimp only [taggedLeaves, children] at hmem ⊢
            simp only [hmem, ↓reduceIte]
          · dsimp only [taggedLeaves, children] at hmem ⊢
            simp only [hmem, ↓reduceIte]
        · simp only [hne, ↓reduceIte]
  constructor
  · intro x y c hc
    rw [hpCost] at hc
    cases hfx : taggedLeaves.find? (fun p ↦ p.1 == x) with
    | none => rw [hfx] at hc; simp at hc
    | some px =>
      cases hfy : taggedLeaves.find? (fun p ↦ p.1 == y) with
      | none => rw [hfx, hfy] at hc; simp at hc
      | some py =>
        rcases px with ⟨px1, pxi⟩
        rcases py with ⟨py1, pyj⟩
        rw [hfx, hfy] at hc
        dsimp only at hc
        by_cases hne_ij : pxi ≠ pyj
        · simp only [hne_ij, ne_eq, not_false_eq_true, ↓reduceIte] at hc
          have hx_in : x ∈ cs[(e pxi).val].leavesList := by
            have hpm := List.mem_of_find?_eq_some hfx
            have hpe : px1 = x := beq_iff_eq.1 (by simpa using List.find?_some hfx)
            exact (htag_mem x pxi).1 (by rwa [← hpe])
          have hy_in : y ∈ cs[(e pyj).val].leavesList := by
            have hpm := List.mem_of_find?_eq_some hfy
            have hpe : py1 = y := beq_iff_eq.1 (by simpa using List.find?_some hfy)
            exact (htag_mem y pyj).1 (by rwa [← hpe])
          have hmem_tag : (x, pxi) ∈ taggedLeaves := (htag_mem x pxi).2 hx_in
          simp only [hmem_tag, ↓reduceIte, Option.bind_some] at hc
          have htr := pNodeSingleStartM_transport D hlen children children' (fun _ ↦ rfl)
            pxi x fullMask pyj y
          rw [htr.1] at hc
          cases hdp_val : (pNodeSingleStartM D children' (e pxi) x).ret fullMask (e pyj) y with
          | none => rw [hdp_val] at hc; simp at hc
          | some eVal =>
            rw [hdp_val] at hc
            simp only [Option.map_some] at hc
            obtain rfl := Option.some.inj hc
            refine ⟨fun L hL ↦ ?_, fun acc ↦ ?_⟩
            · obtain ⟨i₀, j, _, hV⟩ := (memPerms_pNode_iff_validChildOrder cs h2 x y L).1 hL
              obtain ⟨hx_i₀, hy_j⟩ := horder_mem i₀ j x y L hV
              have hi₀_eq : i₀ = e pxi := by
                by_contra hne; exact hvalid.disjoint_children_pNode hne hx_i₀ hx_in
              have hj_eq : j = e pyj := by
                by_contra hne; exact hvalid.disjoint_children_pNode hne hy_j hy_in
              subst hi₀_eq; subst hj_eq
              exact ((pNodeSingleStartM_spec D cs children' bFin hprop hch' (e pxi) x fullMask
                hfull_lt (hfull_bit (e pxi)) (e pyj) y).1 eVal.1 eVal.2 hdp_val).1 L hV
            · obtain ⟨L, hL, hcost, hret, htime⟩ := reconPNode_spec D cs children' bFin hprop hch'
                (e pxi) x cs.length cs.length fullMask hfull_lt (hfull_bit (e pxi))
                (by simp [hfull_filt]) le_rfl (e pyj) y eVal.1 eVal.2 hdp_val acc
              have hne_e : e pxi ≠ e pyj := fun h ↦ hne_ij (e.injective h)
              have hrec_eq : (pNodeDPM D nodes).ret.recon x y acc =
                  reconPNode children' (e pxi) x (pNodeSingleStartM D children' (e pxi) x).ret
                    cs.length fullMask (e pyj) y acc := by
                rw [hpRecon, hfx, hfy]
                dsimp only
                simp only [hne_ij, ne_eq, not_false_eq_true, ↓reduceIte, hmem_tag, hlen]
                exact htr.2 cs.length acc
              refine ⟨L, (memPerms_pNode_iff_validChildOrder cs h2 x y L).2
                ⟨e pxi, e pyj, hne_e, hL⟩, hcost, ?_, ?_⟩
              · rw [hrec_eq]; exact hret
              · rw [hrec_eq]; simpa [hfull_filt, hb_sum] using htime
        · simp [hne_ij] at hc
  · intro x y hnone L hL
    obtain ⟨i₀, j, hne_ij, hV⟩ := (memPerms_pNode_iff_validChildOrder cs h2 x y L).1 hL
    obtain ⟨hx_in, hy_in⟩ := horder_mem i₀ j x y L hV
    have hfx := hfind_eq x (e.symm i₀) (by simpa using hx_in)
    have hfy := hfind_eq y (e.symm j) (by simpa using hy_in)
    have hne_sym : e.symm i₀ ≠ e.symm j := fun h ↦ hne_ij (e.symm.injective h)
    have hmem_tag : (x, e.symm i₀) ∈ taggedLeaves :=
      (htag_mem x (e.symm i₀)).2 (by simpa using hx_in)
    rw [hpCost, hfx, hfy] at hnone
    dsimp only at hnone
    simp only [hne_sym, ne_eq, not_false_eq_true, ↓reduceIte, hmem_tag, Option.bind_some] at hnone
    have htr := pNodeSingleStartM_transport D hlen children children' (fun _ ↦ rfl)
      (e.symm i₀) x fullMask (e.symm j) y
    rw [htr.1] at hnone
    simp only [e, Equiv.apply_symm_apply, Option.map_eq_none_iff] at hnone
    exact (pNodeSingleStartM_spec D cs children' bFin hprop hch' i₀ x fullMask hfull_lt
      (hfull_bit i₀) j y).2 hnone L hV

/-- Leaves list returned by `pNodeDPM`. -/
theorem pNodeDPM_leaves {α : Type*} [DecidableEq α] (D : α → α → ℕ) (nodes : List (DPNode α)) :
    (pNodeDPM D nodes).ret.leaves = (nodes.map DPNode.leaves).flatten := rfl

end PQTree

end Papers.arxiv_2206_08631
