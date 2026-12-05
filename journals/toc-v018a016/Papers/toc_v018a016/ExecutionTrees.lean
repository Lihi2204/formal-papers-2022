module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.ExecutionSizeTwo

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option

/-!
# Binary Execution Trees and Loopless Realizations

This module establishes the exact correspondence between loopless size-2 tensor-network executions
and binary execution trees `BinTree D.V` (§4.4) used throughout Per Austrin, Petteri Kaski, and
Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Execution → Binary execution tree** (`Execution.exists_binTree_of_allCardEqTwo`).
* **Binary execution tree → Size-2 execution** (`BinTree.exists_execution_of_isExecTree`).
* **Minimum-cost execution tree** (`HyperTensorNetwork.netCost_le_execTreeCost`,
  `exists_minCost_execTree_of_loopless`).
* **Loopless realization reduction** (`Realization.exists_loopless_le_cost`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-- Substitute a subtree `s` at every occurrence of leaf `v` in a `BinTree`. -/
def binTreeSubst {α β : Type*} (f : α → BinTree β) : BinTree α → BinTree β
  | .leaf a => f a
  | .node l r => .node (binTreeSubst f l) (binTreeSubst f r)

/-- Substitution on a leaf node. -/
@[simp]
theorem binTreeSubst_leaf {α β : Type*} (f : α → BinTree β) (a : α) :
    binTreeSubst f (.leaf a) = f a := by
  rw [binTreeSubst]

/-- Substitution on an internal node. -/
@[simp]
theorem binTreeSubst_node {α β : Type*} (f : α → BinTree β) (l r : BinTree α) :
    binTreeSubst f (.node l r) = .node (binTreeSubst f l) (binTreeSubst f r) := by
  rw [binTreeSubst]

/-- For a loopless network `D`, every mode incident to a single vertex `v` lies in
`D.subBoundary {v}`. -/
theorem HyperTensorNetwork.IsLoopless.subBoundary_singleton {F : Type*}
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless) (v : D.V) :
    D.subBoundary {v} = D.incidentModes {v} := by
  ext e
  rw [D.mem_subBoundary_iff, D.mem_incidentModes_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_cases hb : D.boundary e
  · exact Or.inl hb
  · right
    rcases h with ⟨u, hu, hinc⟩
    rw [Finset.mem_singleton] at hu
    rw [hu] at hinc
    have hne1 : (Finset.univ.filter fun w : D.V => D.inc w e).card ≠ 1 :=
      fun h1 => hloop e ⟨hb, h1⟩
    have hpos : 0 < (Finset.univ.filter fun w : D.V => D.inc w e).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun w : D.V => D.inc w e).card)
    by_cases h1 : w₁ = v
    · exact ⟨w₂, by simpa [← h1] using hne.symm, (Finset.mem_filter.mp hw₂).2⟩
    · exact ⟨w₁, by simpa using h1, (Finset.mem_filter.mp hw₁).2⟩

/-- In a loopless network `D`, contracting `{u, v}` gives `nodeCost D (.leaf u) (.leaf v) =
D.contractCost {u, v}`. -/
theorem HyperTensorNetwork.IsLoopless.nodeCost_leaf_leaf {F : Type*}
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless) (u v : D.V) :
    D.nodeCost (.leaf u) (.leaf v) = D.contractCost {u, v} := by
  rw [D.nodeCost_eq_prod, D.contractCost_eq_prod, treeFinset_leaf, treeFinset_leaf,
    hloop.subBoundary_singleton u, hloop.subBoundary_singleton v]
  congr 1
  ext e
  simp only [Finset.mem_union, HyperTensorNetwork.mem_incidentModes_iff, Finset.mem_singleton,
    Finset.mem_insert, exists_eq_left]
  constructor
  · rintro (hu | hv)
    · exact ⟨u, Or.inl rfl, hu⟩
    · exact ⟨v, Or.inr rfl, hv⟩
  · rintro ⟨w, rfl | rfl, hw⟩
    · exact Or.inl hw
    · exact Or.inr hw

/-- Boundary invariance under lifting a subset `S` of `(D / W).V` back to `D.V`:
replacing `none` by `W` preserves `subBoundary` (under `E(D / W) ↪ E(D)`). -/
private theorem subBoundary_lift_contract {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) (W : Finset D.V) (hW : W.Nonempty)
    (S : Finset (D.contract W hW).V) (liftS : Finset D.V)
    (hmem_lift : ∀ v : D.V, v ∈ liftS ↔
      (v ∈ W ∧ (none : (D.contract W hW).V) ∈ S) ∨
      (∃ hv : v ∉ W, (some ⟨v, hv⟩ : (D.contract W hW).V) ∈ S)) :
    ((D.contract W hW).subBoundary S).map
      (⟨Subtype.val, Subtype.val_injective⟩ : (D.contract W hW).E ↪ D.E) =
      D.subBoundary liftS := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rw [HyperTensorNetwork.mem_subBoundary_iff] at he' ⊢
    rcases he' with ⟨⟨x, hxS, hxinc⟩, hbd⟩
    refine ⟨?_, ?_⟩
    · cases x with
      | none =>
        rcases hxinc with ⟨u, huW, huinc⟩
        exact ⟨u, (hmem_lift u).mpr (Or.inl ⟨huW, hxS⟩), huinc⟩
      | some u =>
        exact ⟨u.1, (hmem_lift u.1).mpr (Or.inr ⟨u.2, hxS⟩), hxinc⟩
    · rcases hbd with hb | ⟨y, hyS, hyinc⟩
      · exact Or.inl hb
      · cases y with
        | none =>
          rcases hyinc with ⟨u, huW, huinc⟩
          refine Or.inr ⟨u, fun huL => ?_, huinc⟩
          rcases (hmem_lift u).mp huL with ⟨_, hn⟩ | ⟨hu', _⟩
          · exact hyS hn
          · exact hu' huW
        | some u =>
          refine Or.inr ⟨u.1, fun huL => ?_, hyinc⟩
          rcases (hmem_lift u.1).mp huL with ⟨huW, _⟩ | ⟨_, hs⟩
          · exact u.2 huW
          · exact hyS hs
  · intro he
    rw [HyperTensorNetwork.mem_subBoundary_iff] at he
    rcases he with ⟨⟨u, huL, huinc⟩, hbd⟩
    have he_mem : D.boundary e ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e := by
      by_cases huW : u ∈ W
      · rcases hbd with hb | ⟨v, hvL, hvinc⟩
        · exact Or.inl hb
        · by_cases hvW : v ∈ W
          · rcases (hmem_lift u).mp huL with ⟨_, hn⟩ | ⟨hnu, _⟩
            · exact False.elim (hvL ((hmem_lift v).mpr (Or.inl ⟨hvW, hn⟩)))
            · exact False.elim (hnu huW)
          · exact Or.inr ⟨v, hvW, hvinc⟩
      · exact Or.inr ⟨u, huW, huinc⟩
    let e' : (D.contract W hW).E := ⟨e, he_mem⟩
    refine Finset.mem_map.mpr ⟨e', ?_, rfl⟩
    rw [HyperTensorNetwork.mem_subBoundary_iff]
    refine ⟨?_, ?_⟩
    · rcases (hmem_lift u).mp huL with ⟨huW, hn⟩ | ⟨huW, hs⟩
      · exact ⟨none, hn, u, huW, huinc⟩
      · exact ⟨some ⟨u, huW⟩, hs, huinc⟩
    · rcases hbd with hb | ⟨v, hvL, hvinc⟩
      · exact Or.inl hb
      · by_cases hvW : v ∈ W
        · refine Or.inr ⟨none, fun hn => hvL ((hmem_lift v).mpr (Or.inl ⟨hvW, hn⟩)), v, hvW, hvinc⟩
        · exact Or.inr ⟨some ⟨v, hvW⟩, fun hs => hvL ((hmem_lift v).mpr (Or.inr ⟨hvW, hs⟩)), hvinc⟩

/-- Expand the contracted vertex `none` to `.node (.leaf u) (.leaf v)` and unwrap `some w`. -/
private def expandPairTree {α : Type*} [DecidableEq α] (u v : α) :
    Option {w : α // w ∉ ({u, v} : Finset α)} → BinTree α
  | none => .node (.leaf u) (.leaf v)
  | some w => .leaf w.1

/-- Characterization of the leaf finset of a binary tree after expanding a contracted pair
`{u, v}` back into `.node (.leaf u) (.leaf v)`. -/
private theorem mem_treeFinset_binTreeSubst_option {α : Type*} [DecidableEq α]
    (u v : α) [DecidableEq (Option {x : α // x ∉ ({u, v} : Finset α)})]
    (s : BinTree (Option {x : α // x ∉ ({u, v} : Finset α)})) (w : α) :
    w ∈ treeFinset (binTreeSubst (expandPairTree u v) s) ↔
      (w ∈ ({u, v} : Finset α) ∧
        (none : Option {x : α // x ∉ ({u, v} : Finset α)}) ∈ treeFinset s) ∨
      (∃ hw : w ∉ ({u, v} : Finset α),
        (some ⟨w, hw⟩ : Option {x : α // x ∉ ({u, v} : Finset α)}) ∈ treeFinset s) := by
  induction s with
  | leaf x =>
    cases x with
    | none =>
      simp [binTreeSubst, expandPairTree, treeFinset_node, treeFinset_leaf]
    | some z =>
      simp only [binTreeSubst, expandPairTree, treeFinset_leaf, Finset.mem_singleton, reduceCtorEq,
        and_false, false_or, Option.some.injEq]
      exact ⟨fun h => ⟨h ▸ z.2, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩
  | node l r ihl ihr =>
    simp only [binTreeSubst, treeFinset_node, Finset.mem_union, ihl, ihr]
    constructor
    · rintro ((⟨hw, hn⟩ | ⟨hw, hs⟩) | (⟨hw, hn⟩ | ⟨hw, hs⟩))
      · exact Or.inl ⟨hw, Or.inl hn⟩
      · exact Or.inr ⟨hw, Or.inl hs⟩
      · exact Or.inl ⟨hw, Or.inr hn⟩
      · exact Or.inr ⟨hw, Or.inr hs⟩
    · rintro (⟨hw, hn | hn⟩ | ⟨hw, hs | hs⟩)
      · exact Or.inl (Or.inl ⟨hw, hn⟩)
      · exact Or.inr (Or.inl ⟨hw, hn⟩)
      · exact Or.inl (Or.inr ⟨hw, hs⟩)
      · exact Or.inr (Or.inr ⟨hw, hs⟩)

/-- **Execution → Binary execution tree**: Every size-2 execution of a loopless network `D` induces
a binary execution tree `t : BinTree D.V` with identical cost and opCount. -/
theorem Execution.exists_binTree_of_allCardEqTwo {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless)
    (E : HyperTensorNetwork.Execution D) (h2 : E.AllCardEqTwo) :
    ∃ t : BinTree D.V, D.IsExecTree t ∧ D.execTreeCost t = E.cost ∧
      D.execTreeOpCount t = E.opCount := by
  induction E with
  | @done D₀ hcard _ =>
    have hne : Nonempty D₀.V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    have hsub : Subsingleton D₀.V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    refine ⟨.leaf v₀, ⟨List.nodup_singleton _, ?_⟩, by simp, by simp⟩
    ext v; simp [Subsingleton.elim v v₀]
  | @step D₀ W hW hvalid rest ih =>
    rcases h2 with ⟨hW2, hrest2⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hW2
    obtain ⟨t', ht'_part, ht'_cost, ht'_op⟩ := ih (hloop.contract {u, v} hW) hrest2
    let f : (D₀.contract {u, v} hW).V → BinTree D₀.V := expandPairTree u v
    let t := binTreeSubst f t'
    have hsub_eq : ∀ s : BinTree (D₀.contract {u, v} hW).V,
        ((D₀.contract {u, v} hW).subBoundary (treeFinset s)).map
          (⟨Subtype.val, Subtype.val_injective⟩ : (D₀.contract {u, v} hW).E ↪ D₀.E) =
        D₀.subBoundary (treeFinset (binTreeSubst f s)) := fun s =>
      subBoundary_lift_contract D₀ {u, v} hW (treeFinset s)
        (treeFinset (binTreeSubst f s))
        (@mem_treeFinset_binTreeSubst_option _ D₀.instDecEqV u v
          (D₀.contract {u, v} hW).instDecEqV s)
    have hnode_eq : ∀ l r : BinTree (D₀.contract {u, v} hW).V,
        D₀.nodeCost (binTreeSubst f l) (binTreeSubst f r) =
          (D₀.contract {u, v} hW).nodeCost l r := by
      intro l r
      rw [D₀.nodeCost_eq_prod, (D₀.contract {u, v} hW).nodeCost_eq_prod,
        ← hsub_eq l, ← hsub_eq r, ← Finset.map_union, Finset.prod_map]
      rfl
    let noneV : (D₀.contract {u, v} hW).V := none
    have htree_metrics : ∀ s : BinTree (D₀.contract {u, v} hW).V,
        (treeLeaves s).Nodup →
        (D₀.execTreeCost (binTreeSubst f s) =
          if noneV ∈ treeLeaves s then
            max (D₀.contractCost {u, v}) ((D₀.contract {u, v} hW).execTreeCost s)
          else
            (D₀.contract {u, v} hW).execTreeCost s) ∧
        (D₀.execTreeOpCount (binTreeSubst f s) =
          if noneV ∈ treeLeaves s then
            D₀.contractCost {u, v} + (D₀.contract {u, v} hW).execTreeOpCount s
          else
            (D₀.contract {u, v} hW).execTreeOpCount s) := by
      intro s
      induction s with
      | leaf x =>
        intro _
        simp only [binTreeSubst_leaf, HyperTensorNetwork.execTreeCost_leaf,
          HyperTensorNetwork.execTreeOpCount_leaf, treeLeaves_leaf, List.mem_singleton]
        by_cases hx : x = noneV
        · have hfx : f x = .node (.leaf u) (.leaf v) := by rw [hx]; rfl
          rw [hfx]
          have htrue : (noneV = x) = True := eq_true hx.symm
          simp only [htrue, ↓reduceIte, HyperTensorNetwork.execTreeCost_node,
            HyperTensorNetwork.execTreeCost_leaf, HyperTensorNetwork.execTreeOpCount_node,
            HyperTensorNetwork.execTreeOpCount_leaf, hloop.nodeCost_leaf_leaf,
            max_eq_left (Nat.zero_le _), add_zero, and_self]
        · obtain ⟨w, hw⟩ : ∃ w, x = (some w : (D₀.contract {u, v} hW).V) := by
            cases x with
            | none => exact False.elim (hx rfl)
            | some w => exact ⟨w, rfl⟩
          have hfx : f x = .leaf w.1 := by rw [hw]; rfl
          rw [hfx]
          have hfalse : (noneV = x) = False := eq_false (Ne.symm hx)
          simp only [hfalse, ↓reduceIte, HyperTensorNetwork.execTreeCost_leaf,
            HyperTensorNetwork.execTreeOpCount_leaf, and_self]
      | node l r ihl ihr =>
        intro hnd
        rw [treeLeaves_node, List.nodup_append] at hnd
        obtain ⟨hlc, hlo⟩ := ihl hnd.1
        obtain ⟨hrc, hro⟩ := ihr hnd.2.1
        have hdisj : ¬ (noneV ∈ treeLeaves l ∧ noneV ∈ treeLeaves r) :=
          fun ⟨h1, h2⟩ => hnd.2.2 noneV h1 noneV h2 rfl
        have hmem_app : noneV ∈ treeLeaves (BinTree.node l r) ↔
            noneV ∈ treeLeaves l ∨ noneV ∈ treeLeaves r := by
          rw [treeLeaves_node, List.mem_append]
        simp only [binTreeSubst, HyperTensorNetwork.execTreeCost_node,
          HyperTensorNetwork.execTreeOpCount_node, hnode_eq l r, hlc, hrc, hlo, hro, hmem_app]
        by_cases hl : noneV ∈ treeLeaves l <;> by_cases hr : noneV ∈ treeLeaves r
        · exact False.elim (hdisj ⟨hl, hr⟩)
        · simp only [hl, hr, ↓reduceIte, true_or]
          exact ⟨by omega, by omega⟩
        · simp only [hl, hr, ↓reduceIte, or_true]
          exact ⟨by omega, by omega⟩
        · simp only [hl, hr, ↓reduceIte, or_self, and_self]
    have ht_part : D₀.IsExecTree t := by
      have hleaves_mem : ∀ s : BinTree (Option {w : D₀.V // w ∉ ({u, v} : Finset D₀.V)}),
          (treeLeaves s).Nodup →
          (treeLeaves (binTreeSubst (expandPairTree u v) s)).Nodup ∧
          ∀ w : D₀.V,
            w ∈ treeLeaves (binTreeSubst (expandPairTree u v) s) ↔
              (w ∈ ({u, v} : Finset D₀.V) ∧ none ∈ treeLeaves s) ∨
              (∃ hw : w ∉ ({u, v} : Finset D₀.V), some ⟨w, hw⟩ ∈ treeLeaves s) := by
        intro s
        induction s with
        | leaf x =>
          intro _
          cases x with
          | none =>
            refine ⟨by simp [binTreeSubst, expandPairTree, huv], fun w => ?_⟩
            simp [binTreeSubst, expandPairTree]
          | some w =>
            refine ⟨by simp [binTreeSubst, expandPairTree], fun z => ?_⟩
            simp only [binTreeSubst, expandPairTree, treeLeaves_leaf, List.mem_singleton,
              reduceCtorEq,
              and_false, false_or, Option.some.injEq]
            exact ⟨fun h => ⟨h ▸ w.2, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩
        | node l r ihl ihr =>
          intro hnd
          rw [treeLeaves_node, List.nodup_append] at hnd
          obtain ⟨hndl, hmeml⟩ := ihl hnd.1
          obtain ⟨hndr, hmemr⟩ := ihr hnd.2.1
          refine ⟨List.nodup_append.mpr ⟨hndl, hndr, fun w hwl z hzr hwz => ?_⟩, fun w => ?_⟩
          · subst hwz
            rcases (hmeml w).mp hwl with ⟨hwuv, hnl⟩ | ⟨hwuv, hsl⟩ <;>
            rcases (hmemr w).mp hzr with ⟨hwuv', hnr⟩ | ⟨hwuv', hsr⟩
            · exact hnd.2.2 none hnl none hnr rfl
            · exact hwuv' hwuv
            · exact hwuv hwuv'
            · exact hnd.2.2 (some ⟨w, hwuv⟩) hsl (some ⟨w, hwuv'⟩) hsr rfl
          · simp only [binTreeSubst, treeLeaves_node, List.mem_append, hmeml, hmemr]
            constructor
            · rintro ((⟨hw, hn⟩ | ⟨hw, hs⟩) | (⟨hw, hn⟩ | ⟨hw, hs⟩))
              · exact Or.inl ⟨hw, Or.inl hn⟩
              · exact Or.inr ⟨hw, Or.inl hs⟩
              · exact Or.inl ⟨hw, Or.inr hn⟩
              · exact Or.inr ⟨hw, Or.inr hs⟩
            · rintro (⟨hw, hn | hn⟩ | ⟨hw, hs | hs⟩)
              · exact Or.inl (Or.inl ⟨hw, hn⟩)
              · exact Or.inr (Or.inl ⟨hw, hn⟩)
              · exact Or.inl (Or.inr ⟨hw, hs⟩)
              · exact Or.inr (Or.inr ⟨hw, hs⟩)
      obtain ⟨hnd, hmem⟩ := hleaves_mem t' ht'_part.1
      refine ⟨hnd, ?_⟩
      ext w
      rw [← mem_treeLeaves_iff_mem_leafSet]
      dsimp only [t]
      refine (hmem w).trans ?_
      simp only [Set.mem_univ, iff_true]
      by_cases hw : w ∈ ({u, v} : Finset D₀.V)
      · exact Or.inl ⟨hw, (mem_treeLeaves_iff_mem_leafSet t' _).mpr (by rw [ht'_part.2]; trivial)⟩
      · exact Or.inr ⟨hw, (mem_treeLeaves_iff_mem_leafSet t' _).mpr (by rw [ht'_part.2]; trivial)⟩
    have hnone_mem : noneV ∈ treeLeaves t' :=
      (mem_treeLeaves_iff_mem_leafSet t' noneV).mpr (by rw [ht'_part.2]; trivial)
    obtain ⟨hcost, hop⟩ := htree_metrics t' ht'_part.1
    simp only [hnone_mem, ↓reduceIte] at hcost hop
    exact ⟨t, ht_part, hcost.trans (by rw [ht'_cost, HyperTensorNetwork.Execution.cost_step]),
      hop.trans (by rw [ht'_op, HyperTensorNetwork.Execution.opCount_step])⟩

/-- Lift a binary tree avoiding `{u', v'}` into `Option {w // w ∉ {u', v'}}`. -/
private def liftBinTree {α : Type*} [DecidableEq α] (u' v' : α) :
    ∀ (s : BinTree α), (∀ w ∈ treeLeaves s, w ∉ ({u', v'} : Finset α)) →
      BinTree (Option {w : α // w ∉ ({u', v'} : Finset α)})
  | .leaf a, ha => .leaf (some ⟨a, ha a (by simp [treeLeaves])⟩)
  | .node a b, hab => .node
      (liftBinTree u' v' a fun w hw => hab w (by simp [treeLeaves, hw]))
      (liftBinTree u' v' b fun w hw => hab w (by simp [treeLeaves, hw]))

/-- Locate a cherry `(u, v)` inside any non-leaf `BinTree` and replace that cherry with `none`
while wrapping all other leaves with `some`. -/
private theorem exists_cherry_collapse {α : Type*} [DecidableEq α] :
    ∀ (t : BinTree α), (treeLeaves t).Nodup → (∀ a, t ≠ .leaf a) →
      ∃ (u v : α), u ≠ v ∧ ∃ (t' : BinTree (Option {w : α // w ∉ ({u, v} : Finset α)})),
        (treeLeaves t').Nodup ∧
        (∀ x, x ∈ treeLeaves t' ↔
          match x with
          | none => True
          | some w => w.1 ∈ treeLeaves t) ∧
        binTreeSubst (expandPairTree u v) t' = t := by
  intro t
  induction t with
  | leaf a => intro _ h; exact False.elim (h a rfl)
  | node l r ihl ihr =>
    intro hnd _
    rw [treeLeaves_node, List.nodup_append] at hnd
    cases l with
    | leaf u =>
      cases r with
      | leaf v =>
        have huv : u ≠ v := fun h => hnd.2.2 u (by simp ) v (by simp ) h
        refine ⟨u, v, huv, .leaf none, List.nodup_singleton _, fun x => ?_, rfl⟩
        cases x with
        | none => simp
        | some w =>
          simp only [treeLeaves_node, treeLeaves_leaf, List.mem_singleton, reduceCtorEq, false_iff,
            List.mem_append]
          rintro (h | h) <;> exact w.2 (by simp [h])
      | node rl rr =>
        obtain ⟨u', v', huv', tr', htr'_nd, htr'_mem, htr'_eq⟩ :=
          ihr hnd.2.1 (fun _ h => by cases h)
        have hu_notin : u ∉ ({u', v'} : Finset α) := by
          intro hm
          have hmem_r : u ∈ (treeLeaves (BinTree.node rl rr)) := by
            rw [← htr'_eq]
            have hnone : none ∈ treeLeaves tr' := (htr'_mem none).mpr trivial
            clear htr'_eq htr'_mem htr'_nd hnd ihr ihl
            induction tr' with
            | leaf x =>
              cases x with
              | none =>
                simp only [binTreeSubst, expandPairTree, treeLeaves_node, treeLeaves_leaf,
                  List.mem_append,
                  List.mem_singleton]
                simpa using hm
              | some _ => simp  at hnone
            | node a b iha ihb =>
              simp only [binTreeSubst, treeLeaves_node, List.mem_append] at hnone ⊢
              rcases hnone with h | h
              · exact Or.inl (iha h)
              · exact Or.inr (ihb h)
          exact hnd.2.2 u (by simp ) u hmem_r rfl
        refine ⟨u', v', huv', .node (.leaf (some ⟨u, hu_notin⟩)) tr', ?_, fun x => ?_, ?_⟩
        · rw [treeLeaves_node, List.nodup_append]
          refine ⟨List.nodup_singleton _, htr'_nd, fun a ha b hb heq => ?_⟩
          simp only [treeLeaves_leaf, List.mem_singleton] at ha
          subst ha; subst heq
          have hu_r : u ∈ (treeLeaves (BinTree.node rl rr)) := (htr'_mem _).mp hb
          exact hnd.2.2 u (by simp ) u hu_r rfl
        · cases x with
          | none =>
            simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
              reduceCtorEq, false_or,
              iff_true]
            exact (htr'_mem none).mpr trivial
          | some w =>
            simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
              Option.some.injEq,
              Subtype.ext_iff, htr'_mem]
        · simp [binTreeSubst, expandPairTree, htr'_eq]
    | node ll lr =>
      obtain ⟨u', v', huv', tl', htl'_nd, htl'_mem, htl'_eq⟩ :=
        ihl hnd.1 (fun _ h => by cases h)
      have hr_notin : ∀ w ∈ treeLeaves r, w ∉ ({u', v'} : Finset α) := by
        intro w hwr hm
        have hmem_l : w ∈ (treeLeaves (BinTree.node ll lr)) := by
          rw [← htl'_eq]
          have hnone : none ∈ treeLeaves tl' := (htl'_mem none).mpr trivial
          clear htl'_eq htl'_mem htl'_nd hnd ihl ihr
          induction tl' with
          | leaf x =>
            cases x with
            | none =>
              simp only [binTreeSubst, expandPairTree, treeLeaves_node, treeLeaves_leaf,
                List.mem_append,
                List.mem_singleton]
              simpa using hm
            | some _ => simp  at hnone
          | node a b iha ihb =>
            simp only [binTreeSubst, treeLeaves_node, List.mem_append] at hnone ⊢
            rcases hnone with h | h
            · exact Or.inl (iha h)
            · exact Or.inr (ihb h)
        exact hnd.2.2 w hmem_l w hwr rfl
      have hliftR_spec : ∀ (s : BinTree α) (hs : ∀ w ∈ treeLeaves s, w ∉ ({u', v'} : Finset α)),
          (treeLeaves s).Nodup →
          (treeLeaves (liftBinTree u' v' s hs)).Nodup ∧
          (∀ x, x ∈ (treeLeaves (liftBinTree u' v' s hs)) ↔
            match x with | none => False | some w => w.1 ∈ treeLeaves s) ∧
          binTreeSubst (expandPairTree u' v') (liftBinTree u' v' s hs) = s := by
        intro s
        induction s with
        | leaf a =>
          intro hs _
          refine ⟨List.nodup_singleton _, fun x => ?_, rfl⟩
          cases x with
          | none => simp [liftBinTree]
          | some w => simp [liftBinTree, Subtype.ext_iff, eq_comm]
        | node a b iha ihb =>
          intro hs hnds
          rw [treeLeaves_node, List.nodup_append] at hnds
          obtain ⟨hnda, hmema, heqa⟩ := iha (fun w hw => hs w (by simp [hw])) hnds.1
          obtain ⟨hndb, hmemb, heqb⟩ := ihb (fun w hw => hs w (by simp [hw])) hnds.2.1
          refine ⟨List.nodup_append.mpr ⟨hnda, hndb, fun x hx y hy hxy => ?_⟩, fun x => ?_, ?_⟩
          · subst hxy
            cases x with
            | none => exact (hmema none).mp hx
            | some w => exact hnds.2.2 w.1 ((hmema _).mp hx) w.1 ((hmemb _).mp hy) rfl
          · cases x with
            | none => simp [liftBinTree, hmema, hmemb]
            | some w => simp [liftBinTree, hmema, hmemb]
          · simp [liftBinTree, heqa, heqb]
      obtain ⟨hr'_nd, hr'_mem, hr'_eq⟩ := hliftR_spec r hr_notin hnd.2.1
      refine ⟨u', v', huv', .node tl' (liftBinTree u' v' r hr_notin), ?_, fun x => ?_, ?_⟩
      · rw [treeLeaves_node, List.nodup_append]
        refine ⟨htl'_nd, hr'_nd, fun a ha b hb heq => ?_⟩
        subst heq
        cases a with
        | none => exact (hr'_mem none).mp hb
        | some w => exact hnd.2.2 w.1 ((htl'_mem _).mp ha) w.1 ((hr'_mem _).mp hb) rfl
      · cases x with
        | none =>
          simp only [treeLeaves_node, List.mem_append, iff_true]
          exact Or.inl ((htl'_mem none).mpr trivial)
        | some w =>
          simp only [treeLeaves_node, List.mem_append, htl'_mem, hr'_mem]
      · simp [binTreeSubst, htl'_eq, hr'_eq]

/-- **Binary execution tree → Size-2 execution**: Every binary execution tree `t` partitioning
`V(D)` of a loopless network `D` yields a size-2 execution `E : Execution D` with identical cost
and opCount. -/
theorem BinTree.exists_execution_of_isExecTree {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless)
    {t : BinTree D.V} (ht : D.IsExecTree t) :
    ∃ E : HyperTensorNetwork.Execution D,
      E.AllCardEqTwo ∧ E.cost = D.execTreeCost t ∧ E.opCount = D.execTreeOpCount t := by
  suffices h : ∀ k (D : HyperTensorNetwork.{u} F), D.IsLoopless → Fintype.card D.V ≤ k →
      ∀ (t : BinTree D.V), D.IsExecTree t →
        ∃ E : HyperTensorNetwork.Execution D,
          E.AllCardEqTwo ∧ E.cost = D.execTreeCost t ∧ E.opCount = D.execTreeOpCount t from
    h (Fintype.card D.V) D hloop le_rfl t ht
  intro k
  induction k with
  | zero =>
    intro D _ hk t ht
    obtain ⟨v⟩ := treeFinset_nonempty t
    have hpos : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ k ih =>
    intro D hloop hk t ht
    cases t with
    | leaf v =>
      have hcard1 : Fintype.card D.V = 1 := by
        have hsub : Subsingleton D.V := ⟨fun a b => by
          have ha : a ∈ (BinTree.leaf v).leafSet := by rw [ht.2]; trivial
          have hb : b ∈ (BinTree.leaf v).leafSet := by rw [ht.2]; trivial
          rw [BinTree.leafSet_leaf] at ha hb
          exact ha.trans hb.symm⟩
        exact Fintype.card_eq_one_iff.mpr ⟨v, fun a => Subsingleton.elim a v⟩
      exact ⟨.done hcard1 hloop, trivial, by simp, by simp⟩
    | node tl tr =>
      let t0 : BinTree D.V := .node tl tr
      obtain ⟨u, v, huv, t', ht'_nd, ht'_mem, ht'_eq⟩ :=
        exists_cherry_collapse t0 ht.1 (fun _ h => by dsimp only [t0] at h; cases h)
      have hW : ({u, v} : Finset D.V).Nonempty := Finset.insert_nonempty u {v}
      have hW2 : ({u, v} : Finset D.V).card = 2 := Finset.card_pair huv
      have hcard' : Fintype.card (D.contract {u, v} hW).V ≤ k := by
        change Fintype.card (Option {w : D.V // w ∉ ({u, v} : Finset D.V)}) ≤ k
        rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, hW2]
        have hge2 : 2 ≤ Fintype.card D.V := by
          have := Finset.card_le_univ ({u, v} : Finset D.V)
          omega
        omega
      let t'V : BinTree (D.contract {u, v} hW).V := t'
      have ht'_part : (D.contract {u, v} hW).IsExecTree t'V := by
        refine ⟨ht'_nd, ?_⟩
        ext x
        rw [← mem_treeLeaves_iff_mem_leafSet]
        let xO : Option {w : D.V // w ∉ ({u, v} : Finset D.V)} := x
        change xO ∈ treeLeaves t' ↔ xO ∈ Set.univ
        rw [ht'_mem xO]
        simp only [Set.mem_univ, iff_true]
        cases xO with
        | none => trivial
        | some w => exact (mem_treeLeaves_iff_mem_leafSet t0 w.1).mpr (by rw [ht.2]; trivial)
      obtain ⟨rest, hrest2, hrest_cost, hrest_op⟩ :=
        ih (D.contract {u, v} hW) (hloop.contract {u, v} hW) hcard' t'V ht'_part
      let f : (D.contract {u, v} hW).V → BinTree D.V := expandPairTree u v
      have hnode_eq : ∀ l r : BinTree (D.contract {u, v} hW).V,
          D.nodeCost (binTreeSubst f l) (binTreeSubst f r) =
            (D.contract {u, v} hW).nodeCost l r := by
        intro l r
        rw [D.nodeCost_eq_prod, (D.contract {u, v} hW).nodeCost_eq_prod]
        have hl := subBoundary_lift_contract D {u, v} hW (treeFinset l)
          (treeFinset (binTreeSubst f l))
          (@mem_treeFinset_binTreeSubst_option _ D.instDecEqV u v
            (D.contract {u, v} hW).instDecEqV l)
        have hr := subBoundary_lift_contract D {u, v} hW (treeFinset r)
          (treeFinset (binTreeSubst f r))
          (@mem_treeFinset_binTreeSubst_option _ D.instDecEqV u v
            (D.contract {u, v} hW).instDecEqV r)
        rw [← hl, ← hr, ← Finset.map_union, Finset.prod_map]
        rfl
      let noneV : (D.contract {u, v} hW).V := none
      have htree_metrics : ∀ s : BinTree (D.contract {u, v} hW).V,
          (treeLeaves s).Nodup →
          (D.execTreeCost (binTreeSubst f s) =
            if noneV ∈ treeLeaves s then
              max (D.contractCost {u, v}) ((D.contract {u, v} hW).execTreeCost s)
            else (D.contract {u, v} hW).execTreeCost s) ∧
          (D.execTreeOpCount (binTreeSubst f s) =
            if noneV ∈ treeLeaves s then
              D.contractCost {u, v} + (D.contract {u, v} hW).execTreeOpCount s
            else (D.contract {u, v} hW).execTreeOpCount s) := by
        intro s
        induction s with
        | leaf x =>
          intro _
          simp only [binTreeSubst_leaf, HyperTensorNetwork.execTreeCost_leaf,
            HyperTensorNetwork.execTreeOpCount_leaf, treeLeaves_leaf, List.mem_singleton]
          by_cases hx : x = noneV
          · have hfx : f x = .node (.leaf u) (.leaf v) := by rw [hx]; rfl
            rw [hfx]
            have htrue : (noneV = x) = True := eq_true hx.symm
            simp only [htrue, ↓reduceIte, HyperTensorNetwork.execTreeCost_node,
              HyperTensorNetwork.execTreeCost_leaf, HyperTensorNetwork.execTreeOpCount_node,
              HyperTensorNetwork.execTreeOpCount_leaf, hloop.nodeCost_leaf_leaf,
              max_eq_left (Nat.zero_le _), add_zero, and_self]
          · obtain ⟨w, hw⟩ : ∃ w, x = (some w : (D.contract {u, v} hW).V) := by
              cases x with
              | none => exact False.elim (hx rfl)
              | some w => exact ⟨w, rfl⟩
            have hfx : f x = .leaf w.1 := by rw [hw]; rfl
            rw [hfx]
            have hfalse : (noneV = x) = False := eq_false (Ne.symm hx)
            simp only [hfalse, ↓reduceIte, HyperTensorNetwork.execTreeCost_leaf,
              HyperTensorNetwork.execTreeOpCount_leaf, and_self]
        | node l r ihl ihr =>
          intro hnd
          rw [treeLeaves_node, List.nodup_append] at hnd
          obtain ⟨hlc, hlo⟩ := ihl hnd.1
          obtain ⟨hrc, hro⟩ := ihr hnd.2.1
          have hdisj : ¬ (noneV ∈ treeLeaves l ∧ noneV ∈ treeLeaves r) :=
            fun ⟨h1, h2⟩ => hnd.2.2 noneV h1 noneV h2 rfl
          have hmem_app : noneV ∈ treeLeaves (BinTree.node l r) ↔
              noneV ∈ treeLeaves l ∨ noneV ∈ treeLeaves r := by
            rw [treeLeaves_node, List.mem_append]
          simp only [binTreeSubst, HyperTensorNetwork.execTreeCost_node,
            HyperTensorNetwork.execTreeOpCount_node, hnode_eq l r, hlc, hrc, hlo, hro, hmem_app]
          by_cases hl : noneV ∈ treeLeaves l <;> by_cases hr : noneV ∈ treeLeaves r
          · exact False.elim (hdisj ⟨hl, hr⟩)
          · simp only [hl, hr, ↓reduceIte, true_or]; exact ⟨by omega, by omega⟩
          · simp only [hl, hr, ↓reduceIte, or_true]; exact ⟨by omega, by omega⟩
          · simp only [hl, hr, ↓reduceIte, or_self, and_self]
      have hnone_mem : noneV ∈ treeLeaves t'V := (ht'_mem none).mpr trivial
      obtain ⟨hcost, hop⟩ := htree_metrics t'V ht'_nd
      simp only [hnone_mem, ↓reduceIte] at hcost hop
      have hsubst_eq : binTreeSubst f t'V = t0 := ht'_eq
      rw [hsubst_eq] at hcost hop
      have hvalid : D.ValidStep {u, v} := Or.inl (by omega)
      refine ⟨.step {u, v} hW hvalid rest, ⟨hW2, hrest2⟩, ?_, ?_⟩
      · rw [HyperTensorNetwork.Execution.cost_step, hrest_cost, hcost]
      · rw [HyperTensorNetwork.Execution.opCount_step, hrest_op, hop]

/-- Upper bound `D.netCost ≤ D.execTreeCost t` for any binary execution tree of a loopless `D`. -/
theorem HyperTensorNetwork.netCost_le_execTreeCost {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless)
    {t : BinTree D.V} (ht : D.IsExecTree t) :
    D.netCost ≤ D.execTreeCost t := by
  obtain ⟨E, _, hcost, _⟩ := BinTree.exists_execution_of_isExecTree hloop ht
  rw [← hcost]
  exact D.netCost_le_of_execution E

/-- Every nonempty loopless tensor network admits a minimum-cost binary execution tree. -/
theorem exists_minCost_execTree_of_loopless {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) [Nonempty D.V] (hloop : D.IsLoopless) :
    ∃ t : BinTree D.V, D.IsExecTree t ∧ D.execTreeCost t = D.netCost := by
  obtain ⟨E, hEcost, hE2⟩ := exists_minCost_execution_card_eq_two_of_loopless D hloop
  obtain ⟨t, ht, htcost, _⟩ := Execution.exists_binTree_of_allCardEqTwo hloop E hE2
  exact ⟨t, ht, htcost.trans hEcost⟩

/-- Every realization `R : Realization A` can be replaced by a realization `R'` whose core and
attached network are loopless and whose cost satisfies `R'.cost ≤ R.cost`. -/
theorem Realization.exists_loopless_le_cost {F : Type*} [CommSemiring F]
    {A : SocketedMap.{u} F} (R : Realization A) :
    ∃ R' : Realization A, R'.core.IsLoopless ∧ (R'.attach 0).IsLoopless ∧ R'.cost ≤ R.cost := by
  classical
  have hattach_loopless : ∀ (R' : Realization A), R'.core.IsLoopless →
      (R'.attach 0).IsLoopless := by
    intro R' hll e ⟨hnb, hcard1⟩
    by_cases hbd : R'.core.boundary e
    · cases hbe : R'.boundaryEquiv ⟨e, hbd⟩ with
      | inr m => exact hnb ⟨hbd, m, hbe⟩
      | inl p =>
        rcases p with ⟨k, m⟩
        rcases R'.core.nondeg e with ⟨u, hu⟩
        let a : (R'.attach 0).V := Sum.inl u
        let b : (R'.attach 0).V := Sum.inr k
        have hle : ({a, b} : Finset (R'.attach 0).V).card ≤ 1 := by
          rw [← hcard1]
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rcases Finset.mem_singleton.mp hx' with rfl
            exact ⟨hbd, m, hbe⟩
        have hab : a ≠ b :=
          fun h => nomatch (show (Sum.inl u : R'.core.V ⊕ Fin A.arity) = Sum.inr k from h)
        rw [Finset.card_pair hab] at hle
        omega
    · have hcard_core : (Finset.univ.filter fun u : R'.core.V => R'.core.inc u e).card = 1 := by
        rw [← hcard1]
        refine Finset.card_bij (fun u _ => Sum.inl u) ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        · intro _ _ _ _ h; exact Sum.inl.inj h
        · intro x hx
          cases x with
          | inl u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
          | inr k => exact False.elim (hbd (Finset.mem_filter.mp hx).2.1)
      exact hll e ⟨hbd, by convert hcard_core⟩
  suffices h : ∀ k (R : Realization A),
      (Finset.univ.filter fun e : R.core.E => R.core.IsLoop e).card ≤ k →
      ∃ R' : Realization A, R'.core.IsLoopless ∧ R'.cost ≤ R.cost by
    obtain ⟨R', hll, hle⟩ := h _ R le_rfl
    exact ⟨R', hll, hattach_loopless R' hll, hle⟩
  intro k
  induction k with
  | zero =>
    intro R hk
    have hll : R.core.IsLoopless := fun e he => by
      have hpos : 0 < (Finset.univ.filter fun e' : R.core.E => R.core.IsLoop e').card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      omega
    exact ⟨R, hll, le_rfl⟩
  | succ k ih =>
    intro R hk
    by_cases hll : R.core.IsLoopless
    · exact ⟨R, hll, le_rfl⟩
    · rw [HyperTensorNetwork.isLoopless_iff] at hll
      push Not at hll
      rcases hll with ⟨e, he⟩
      rcases R.core.nondeg e with ⟨v, hv⟩
      have hW : ({v} : Finset R.core.V).Nonempty := Finset.singleton_nonempty v
      let core' := R.core.contract {v} hW
      let bEq := R.core.contractBoundaryEquiv {v} hW
      let R₁ : Realization A :=
        { core := core'
          boundaryEquiv := bEq.trans R.boundaryEquiv
          idxEquiv := fun b => R.idxEquiv (bEq b)
          value_eq := fun x => by
            have hinv := value_contract R.core {v} hW
              (fun b => (R.idxEquiv b).symm (x (R.boundaryEquiv b)))
            exact hinv.trans (R.value_eq x) }
      have he_attach_loop : (R.attach 0).IsLoop e := by
        refine ⟨fun ⟨hb, _⟩ => he.1 hb, ?_⟩
        rw [← he.2]
        refine Finset.card_bij (fun x hx =>
          match x with
          | .inl u => u
          | .inr k => False.elim (he.1 (Finset.mem_filter.mp hx).2.1)) ?_ ?_ ?_
        · intro x hx
          cases x with
          | inl u => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          | inr k => exact False.elim (he.1 (Finset.mem_filter.mp hx).2.1)
        · intro x₁ hx₁ x₂ hx₂ heq
          cases x₁ with
          | inl u₁ =>
            cases x₂ with
            | inl u₂ => exact congrArg Sum.inl heq
            | inr k => exact False.elim (he.1 (Finset.mem_filter.mp hx₂).2.1)
          | inr k => exact False.elim (he.1 (Finset.mem_filter.mp hx₁).2.1)
        · intro u hu
          exact ⟨.inl u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      let vA : (R.attach 0).V := Sum.inl v
      have hWA : ({vA} : Finset (R.attach 0).V).Nonempty := Finset.singleton_nonempty vA
      let eE_map : ((R.attach 0).contract {vA} hWA).E ≃ (R₁.attach 0).E :=
        { toFun := fun x => ⟨x.1, by
            rcases x.2 with ⟨hb, _⟩ | ⟨y, hy, hi⟩
            · exact Or.inl hb
            · cases y with
              | inl u => exact Or.inr ⟨u, (fun h =>
                  hy (Finset.mem_singleton.mpr (congrArg Sum.inl (Finset.mem_singleton.mp h)))),
                  hi⟩
              | inr k => exact Or.inl hi.1⟩
          invFun := fun x => ⟨x.1, by
            rcases x.2 with hb | ⟨u, hu, hi⟩
            · cases hbe : R.boundaryEquiv ⟨x.1, hb⟩ with
              | inr m => exact Or.inl ⟨hb, m, hbe⟩
              | inl p =>
                rcases p with ⟨k, m⟩
                exact Or.inr ⟨.inr k, (fun h =>
                  nomatch (show (Sum.inr k : R.core.V ⊕ Fin A.arity) = Sum.inl v from
                    Finset.mem_singleton.mp h)), hb, m, hbe⟩
            · exact Or.inr ⟨.inl u, (fun h =>
                hu (Finset.mem_singleton.mpr (Sum.inl.inj
                  (show (Sum.inl u : R.core.V ⊕ Fin A.arity) = Sum.inl v from
                    Finset.mem_singleton.mp h)))), hi⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have φ : SameTopology ((R.attach 0).contract {vA} hWA) (R₁.attach 0) :=
        { eV :=
            { toFun := fun x =>
                match x with
                | none => .inl none
                | some ⟨.inl u, hu⟩ => .inl (some ⟨u, fun h =>
                    hu (Finset.mem_singleton.mpr (congrArg Sum.inl (Finset.mem_singleton.mp h)))⟩)
                | some ⟨.inr k, _⟩ => .inr k
              invFun := fun y =>
                match y with
                | .inl none => none
                | .inl (some u) => some ⟨.inl u.1, fun h =>
                    u.2 (Finset.mem_singleton.mpr (Sum.inl.inj
                      (show (Sum.inl u.1 : R.core.V ⊕ Fin A.arity) = Sum.inl v from
                        Finset.mem_singleton.mp h)))⟩
                | .inr k => some ⟨.inr k, fun h =>
                    nomatch (show (Sum.inr k : R.core.V ⊕ Fin A.arity) = Sum.inl v from
                      Finset.mem_singleton.mp h)⟩
              left_inv := fun x => by rcases x with _ | ⟨_ | _, _⟩ <;> rfl
              right_inv := fun y => by rcases y with (_ | _) | _ <;> rfl }
          eE := eE_map
          eIdx _ := Equiv.refl _
          inc_iff := fun x y => by
            rcases x with _ | ⟨_ | u, hu⟩
            · change (∃ w ∈ ({v} : Finset R.core.V), R.core.inc w y.1) ↔
                ∃ z ∈ ({vA} : Finset (R.attach 0).V), (R.attach 0).inc z y.1
              simp only [Finset.mem_singleton, exists_eq_left]
              exact Iff.rfl
            · exact Iff.rfl
            · let e₁ : R₁.core.E := eE_map y
              let e₀ : R.core.E := e₁.1
              change R₁.isInputMode u e₁ ↔ R.isInputMode u e₀
              rw [R₁.isInputMode_iff, R.isInputMode_iff]
              exact Iff.rfl
          boundary_iff := fun y => by
            let e₁ : R₁.core.E := eE_map y
            let e₀ : R.core.E := e₁.1
            change R₁.isOutputMode e₁ ↔ R.isOutputMode e₀
            rw [R₁.isOutputMode_iff, R.isOutputMode_iff]
            exact Iff.rfl }
      have hcost_le : R₁.cost ≤ R.cost := by
        have : Nonempty (R.attach 0).V := ⟨vA⟩
        obtain ⟨E₀, hE₀⟩ := (R.attach 0).exists_minCost_execution
        obtain ⟨E₁, hE₁⟩ := exists_execution_contract_singleton_le (D := R.attach 0) (v := vA)
          ⟨e, he_attach_loop, hv⟩ E₀
        have hle1 : ((R.attach 0).contract {vA} hWA).netCost ≤ R.cost :=
          ((R.attach 0).contract {vA} hWA).netCost_le_of_execution E₁ |>.trans (hE₁.trans_eq hE₀)
        change (R₁.attach 0).netCost ≤ R.cost
        rw [← φ.netCost_eq]
        exact hle1
      have hloops_lt :
          (Finset.univ.filter fun e' : R₁.core.E => R₁.core.IsLoop e').card <
          (Finset.univ.filter fun e' : R.core.E => R.core.IsLoop e').card := by
        let emb : R₁.core.E ↪ R.core.E := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (Finset.univ.filter fun e' : R₁.core.E => R₁.core.IsLoop e').map emb ⊂
            Finset.univ.filter fun e' : R.core.E => R.core.IsLoop e' := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, fun hm => ?_⟩
            rcases Finset.mem_map.mp hm with ⟨e', _, rfl⟩
            rcases e'.2 with hb | ⟨u, hu, hui⟩
            · exact he.1 hb
            · have hsub2 : ({u, v} : Finset R.core.V) ⊆
                  Finset.univ.filter fun x => R.core.inc x e'.1 :=
                Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩)
                  (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
              have huv : u ≠ v := by simpa using hu
              have h2 := (Finset.card_pair huv).symm.le.trans (Finset.card_le_card hsub2)
              have hcard1 :
                  (Finset.univ.filter fun x : R.core.V => R.core.inc x e'.1).card = 1 := by
                convert he.2
              omega
          · intro x hx
            rcases Finset.mem_map.mp hx with ⟨e', he', rfl⟩
            rcases Finset.mem_filter.mp he' with ⟨_, he'⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1, ?_⟩
            have hnot_v : ¬ R.core.inc v e'.1 := by
              intro hvi
              rcases e'.2 with hb | ⟨u, hu, hui⟩
              · exact he'.1 hb
              · let a : R₁.core.V := none
                let b : R₁.core.V := some ⟨u, hu⟩
                have hle : ({a, b} : Finset R₁.core.V).card ≤ 1 := by
                  rw [← he'.2]
                  refine Finset.card_le_card fun y hy => ?_
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact ⟨v, Finset.mem_singleton_self v, hvi⟩
                  · rcases Finset.mem_singleton.mp hy' with rfl
                    exact hui
                have hab : a ≠ b :=
                  fun h => nomatch (show (none : Option _) = some _ from h)
                rw [Finset.card_pair hab] at hle
                omega
            rw [← he'.2]
            refine Finset.card_bij (fun u hu =>
              some ⟨u, fun h => hnot_v (Finset.mem_singleton.mp h ▸ (Finset.mem_filter.mp hu).2)⟩)
              ?_ ?_ ?_
            · intro u hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val (Option.some.inj h)
            · intro y hy
              cases y with
              | none =>
                rcases (Finset.mem_filter.mp hy).2 with ⟨w, hw, hwi⟩
                rw [Finset.mem_singleton] at hw
                rw [hw] at hwi
                exact False.elim (hnot_v hwi)
              | some u =>
                exact ⟨u.1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
        have hlt := Finset.card_lt_card hsub
        rwa [Finset.card_map] at hlt
      obtain ⟨R', hll', hle'⟩ := ih R₁ (by omega)
      exact ⟨R', hll', hle'.trans hcost_le⟩

end Papers.toc_v018a016
