module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2208_00782.MappingDecomp

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Schema-Preserving Edit Operations, Edit Sequences, and Lemma 1

Formalization of Section 3.2 (*Schema-preserving edit operations*), Section 3.3 equation (5)
(`distance_def_sequence`), and Part 1 of Lemma 1 (`lemma_1`) of Šopík and Strenáčik
(`arXiv:2208.00782`).

## Main definitions

- `TreeStep`, `EditStep`: elementary schema-preserving leaf edit operations (Value relabel,
  leaf deletion, leaf insertion; Section 3.2).
- `TreeSeq`, `EditSeq`: finite sequences of schema-preserving edit operations and their total
  costs `γ(S) = ∑_{i=1}^{|S|} γ(s_i)` (Section 3.3).
- `EditMapping.ofOptRLTEquiv`, `TreeStep.toMapping`, `EditStep.toMapping`, `EditSeq.toMapping`:
  canonical edit distance mapping `(M, T₁, T₂)` induced by an edit sequence `S` (independent of
  the cost function `γ`).
- `editDist`: edit distance `d(T₁, T₂) = inf { γ(S) | S : T₁ → T₂ }` (equation (5)).

## Main results

- `lemma_1_mapping_le_seq`: if `(M, T₁, T₂)` is the mapping of edit sequence `S`, then
  `γ(M) ≤ γ(S)` (Lemma 1, part 1; `main.tex:414–416`).
- `editDist_eq_sInf_seqCost`: definitional identity for equation (5).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section ZeroCostIsoMapping

variable {Num : Type u}

/-- Identity edit mapping on any optional RLT `T`. -/
def EditMapping.id (T : Option (RLT Num)) : EditMapping T T where
  pairs := (optPositions T).image fun v ↦ (v, v)
  mem_positions p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact ⟨hv, hv⟩
  same_type p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    exact ⟨rfl, rfl⟩
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_image] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, rfl⟩ := hp₂
    exact Iff.rfl
  parent_mem p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    by_cases hv0 : v = []
    · subst hv0; exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨hv0, hv0, Finset.mem_image.mpr ⟨v.dropLast, ?_, rfl⟩⟩
      cases T with
      | none => simp at hv
      | some A => exact RawRLT.dropLast_mem_positions hv
  edge_label_eq p hp _ _ := by
    rw [Finset.mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    rfl

/-- The identity edit mapping has cost `0` under every cost function `γ`. -/
@[simp] theorem EditMapping.cost_id (γ : CostFunction Num) (T : Option (RLT Num)) :
    (EditMapping.id T).cost γ = 0 := by
  have hunmL : (EditMapping.id T).unmatchedLeft = ∅ := by
    ext v; simp [EditMapping.unmatchedLeft_eq_sdiff, EditMapping.id]
  have hunmR : (EditMapping.id T).unmatchedRight = ∅ := by
    ext v; simp [EditMapping.unmatchedRight_eq_sdiff, EditMapping.id]
  rw [EditMapping.cost_eq_sum, hunmL, hunmR, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [EditMapping.id, Finset.mem_image] at hp
  obtain ⟨v, _, rfl⟩ := hp
  exact γ.cost_self _

/-- Canonical zero-cost edit distance mapping induced by an HMIL tree isomorphism
`OptRLTEquiv T₁ T₂`, independent of the cost function `γ`. -/
noncomputable def EditMapping.ofOptRLTEquiv {T₁ T₂ : Option (RLT Num)} (h : OptRLTEquiv T₁ T₂) :
    EditMapping T₁ T₂ :=
  Classical.choose (EditMapping.exists_zero_cost_of_optRLTEquiv (unitCost Num) h)

/-- `EditMapping.ofOptRLTEquiv h` has cost `0` under EVERY cost function `γ`. -/
theorem EditMapping.cost_ofOptRLTEquiv (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (h : OptRLTEquiv T₁ T₂) : (EditMapping.ofOptRLTEquiv h).cost γ = 0 := by
  set M := EditMapping.ofOptRLTEquiv h
  have hunit : M.cost (unitCost Num) = 0 :=
    Classical.choose_spec (EditMapping.exists_zero_cost_of_optRLTEquiv (unitCost Num) h)
  have hnonneg1 : 0 ≤ ∑ p ∈ M.pairs,
      (unitCost Num).cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) :=
    Finset.sum_nonneg fun p hp ↦ (unitCost Num).cost_nonneg (M.compatible_of_mem hp)
  have hnonneg2 : 0 ≤ ∑ v ∈ M.unmatchedLeft,
      (unitCost Num).cost (optNodeLabelAt T₁ v) none :=
    Finset.sum_nonneg fun _ _ ↦ (unitCost Num).cost_nonneg (compatible_none_right _)
  have hnonneg3 : 0 ≤ ∑ w ∈ M.unmatchedRight,
      (unitCost Num).cost none (optNodeLabelAt T₂ w) :=
    Finset.sum_nonneg fun _ _ ↦ (unitCost Num).cost_nonneg (compatible_none_left _)
  rw [EditMapping.cost_eq_sum] at hunit
  have h1 : ∑ p ∈ M.pairs,
      (unitCost Num).cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) = 0 := by linarith
  have h2 : ∑ v ∈ M.unmatchedLeft,
      (unitCost Num).cost (optNodeLabelAt T₁ v) none = 0 := by linarith
  have h3 : ∑ w ∈ M.unmatchedRight,
      (unitCost Num).cost none (optNodeLabelAt T₂ w) = 0 := by linarith
  have hpairs : ∀ p ∈ M.pairs, optNodeLabelAt T₁ p.1 = optNodeLabelAt T₂ p.2 := by
    intro p hp
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q hq ↦ (unitCost Num).cost_nonneg (M.compatible_of_mem hq))).mp h1 p hp
    exact unitCost_isStrict Num _ _ (M.compatible_of_mem hp) h0
  have hunmL : M.unmatchedLeft = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ (unitCost Num).cost_nonneg (compatible_none_right _))).mp h2 v hv
    have heq := unitCost_isStrict Num _ _ (compatible_none_right _) h0
    have hsome := optNodeLabelAt_isSome_of_mem (Finset.mem_sdiff.mp hv).1
    rw [heq] at hsome
    simp at hsome
  have hunmR : M.unmatchedRight = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ (unitCost Num).cost_nonneg (compatible_none_left _))).mp h3 w hw
    have heq := unitCost_isStrict Num _ _ (compatible_none_left _) h0
    have hsome := optNodeLabelAt_isSome_of_mem (Finset.mem_sdiff.mp hw).1
    rw [← heq] at hsome
    simp at hsome
  rw [EditMapping.cost_eq_sum, hunmL, hunmR, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [hpairs p hp]
  exact γ.cost_self _

end ZeroCostIsoMapping

section ListValidityHelpers

variable {Num : Type u}

private theorem map_eraseIdx {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | hd :: tl, i + 1 => by
    simp only [List.eraseIdx_cons_succ, List.map_cons]
    exact congrArg (f hd :: ·) (map_eraseIdx f tl i)

private theorem map_insertIdx {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ) (a : α), (l.insertIdx i a).map f = (l.map f).insertIdx i (f a)
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, _ => rfl
  | hd :: tl, i + 1, a => by
    simp only [List.insertIdx_succ_cons, List.map_cons]
    exact congrArg (f hd :: ·) (map_insertIdx f tl i a)

/-- Validity of an Object node is preserved by `eraseIdx`. -/
theorem isValid_object_eraseIdx {cs : List (String × RawRLT Num)}
    (h : (RawRLT.object cs).IsValid) (i : Fin cs.length) :
    (RawRLT.object (cs.eraseIdx i.val)).IsValid := by
  cases h with
  | object _ hnd hcs =>
    refine .object _ ?_ ?_
    · rw [map_eraseIdx]
      exact hnd.eraseIdx i.val
    · intro p hp
      exact hcs p (List.mem_of_mem_eraseIdx hp)

/-- Validity of an Object node is preserved by inserting a fresh key and valid child. -/
theorem isValid_object_insertIdx {cs : List (String × RawRLT Num)}
    (h : (RawRLT.object cs).IsValid) {i : ℕ} (hi : i ≤ cs.length)
    {k : String} (hk : k ∉ cs.map Prod.fst) {c : RawRLT Num} (hc : c.IsValid) :
    (RawRLT.object (cs.insertIdx i (k, c))).IsValid := by
  cases h with
  | object _ hnd hcs =>
    refine .object _ ?_ ?_
    · rw [map_insertIdx]
      exact (List.Perm.nodup_iff (List.perm_insertIdx k (cs.map Prod.fst) (by simpa using hi))).mpr
        (List.nodup_cons.mpr ⟨hk, hnd⟩)
    · intro p hp
      have hmem := (List.Perm.mem_iff (List.perm_insertIdx (k, c) cs hi)).mp hp
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hc
      · exact hcs p htl

/-- Validity of an Object node is preserved by replacing child `i` with a valid child. -/
theorem isValid_object_set {cs : List (String × RawRLT Num)}
    (h : (RawRLT.object cs).IsValid) (i : Fin cs.length)
    {c' : RawRLT Num} (hc' : c'.IsValid) :
    (RawRLT.object (cs.set i.val ((cs[i.val]).1, c'))).IsValid := by
  cases h with
  | object _ hnd hcs =>
    refine .object _ ?_ ?_
    · have hmap : (cs.set i.val ((cs[i.val]).1, c')).map Prod.fst = cs.map Prod.fst := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          by_cases hji : j = i.val
          · subst hji; simp
          · simp [List.getElem_set_ne (Ne.symm hji)]
      rw [hmap]
      exact hnd
    · intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      by_cases hji : j = i.val
      · subst hji; simpa using hc'
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hcs _ (List.getElem_mem (by simpa using hj))

/-- Validity of a Bag node is preserved by `eraseIdx`. -/
theorem isValid_bag_eraseIdx {cs : List (RawRLT Num)}
    (h : (RawRLT.bag cs).IsValid) (i : Fin cs.length) :
    (RawRLT.bag (cs.eraseIdx i.val)).IsValid := by
  cases h with
  | bag _ hcs =>
    exact .bag _ fun c hc ↦ hcs c (List.mem_of_mem_eraseIdx hc)

/-- Validity of a Bag node is preserved by inserting a valid child. -/
theorem isValid_bag_insertIdx {cs : List (RawRLT Num)}
    (h : (RawRLT.bag cs).IsValid) {i : ℕ} (hi : i ≤ cs.length)
    {c : RawRLT Num} (hc : c.IsValid) :
    (RawRLT.bag (cs.insertIdx i c)).IsValid := by
  cases h with
  | bag _ hcs =>
    refine .bag _ fun x hx ↦ ?_
    rcases List.mem_cons.mp ((List.Perm.mem_iff (List.perm_insertIdx c cs hi)).mp hx) with
      rfl | htl
    · exact hc
    · exact hcs x htl

/-- Validity of a Bag node is preserved by replacing child `i` with a valid child. -/
theorem isValid_bag_set {cs : List (RawRLT Num)}
    (h : (RawRLT.bag cs).IsValid) (i : Fin cs.length)
    {c' : RawRLT Num} (hc' : c'.IsValid) :
    (RawRLT.bag (cs.set i.val c')).IsValid := by
  cases h with
  | bag _ hcs =>
    refine .bag _ fun x hx ↦ ?_
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    by_cases hji : j = i.val
    · subst hji; simpa using hc'
    · simp only [List.getElem_set_ne (Ne.symm hji)]
      exact hcs _ (List.getElem_mem (by simpa using hj))

/-- Deletion cost of any leaf equals `γ.delCost` of its root label. -/
theorem delTreeCost_of_isLeaf (γ : CostFunction Num) {T : RawRLT Num}
    (hleaf : T.isLeaf) : delTreeCost γ T = γ.delCost T.rootLabel := by
  rw [delTreeCost_eq_sum, (RawRLT.isLeaf_iff_positions_eq_singleton T).mp hleaf,
    Finset.sum_singleton, RawRLT.nodeLabelAt_nil, CostFunction.delCost_eq_cost]

/-- Insertion cost of any leaf equals `γ.insCost` of its root label. -/
theorem insTreeCost_of_isLeaf (γ : CostFunction Num) {T : RawRLT Num}
    (hleaf : T.isLeaf) : insTreeCost γ T = γ.insCost T.rootLabel := by
  rw [← delTreeCost_eq_insTreeCost, delTreeCost_of_isLeaf γ hleaf, γ.delCost_eq_insCost]

end ListValidityHelpers

section EditOperations

variable {Num : Type u}

/-- Elementary schema-preserving edit step on non-empty valid RLTs: Value leaf relabeling, leaf
deletion under an inner node, leaf insertion under an inner node, or recursive action inside a
child subtree (Section 3.2). -/
inductive TreeStep {Num : Type u} : RLT Num → RLT Num → Type u
  /-- Relabel a Value leaf to a value of the same data type. -/
  | relabel (v₁ v₂ : JsonValue Num) (hτ : v₁.dataType = v₂.dataType) :
      TreeStep (RLT.value v₁) (RLT.value v₂)
  /-- Delete leaf child `i` from an Object node. -/
  | objDelLeaf (cs : List (String × RawRLT Num)) (h : (RawRLT.object cs).IsValid)
      (i : Fin cs.length) (hleaf : (cs[i.val]).2.isLeaf) :
      TreeStep ⟨.object cs, h⟩ ⟨.object (cs.eraseIdx i.val), isValid_object_eraseIdx h i⟩
  /-- Insert leaf child `(k, leaf)` at position `i` of an Object node with fresh key `k`. -/
  | objInsLeaf (cs : List (String × RawRLT Num)) (h : (RawRLT.object cs).IsValid)
      (i : ℕ) (hi : i ≤ cs.length) (k : String) (hk : k ∉ cs.map Prod.fst)
      (leaf : RLT Num) (hleaf : leaf.isLeaf) :
      TreeStep ⟨.object cs, h⟩
        ⟨.object (cs.insertIdx i (k, leaf.raw)), isValid_object_insertIdx h hi hk leaf.valid⟩
  /-- Apply an elementary `TreeStep` inside child `i` of an Object node. -/
  | objChild (cs : List (String × RawRLT Num)) (h : (RawRLT.object cs).IsValid)
      (i : Fin cs.length) {c' : RLT Num}
      (step : TreeStep ⟨(cs[i.val]).2,
        by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩ c') :
      TreeStep ⟨.object cs, h⟩
        ⟨.object (cs.set i.val ((cs[i.val]).1, c'.raw)), isValid_object_set h i c'.valid⟩
  /-- Delete leaf child `i` from a Bag node. -/
  | bagDelLeaf (cs : List (RawRLT Num)) (h : (RawRLT.bag cs).IsValid)
      (i : Fin cs.length) (hleaf : cs[i.val].isLeaf) :
      TreeStep ⟨.bag cs, h⟩ ⟨.bag (cs.eraseIdx i.val), isValid_bag_eraseIdx h i⟩
  /-- Insert leaf child `leaf` at position `i` of a Bag node. -/
  | bagInsLeaf (cs : List (RawRLT Num)) (h : (RawRLT.bag cs).IsValid)
      (i : ℕ) (hi : i ≤ cs.length) (leaf : RLT Num) (hleaf : leaf.isLeaf) :
      TreeStep ⟨.bag cs, h⟩
        ⟨.bag (cs.insertIdx i leaf.raw), isValid_bag_insertIdx h hi leaf.valid⟩
  /-- Apply an elementary `TreeStep` inside child `i` of a Bag node. -/
  | bagChild (cs : List (RawRLT Num)) (h : (RawRLT.bag cs).IsValid)
      (i : Fin cs.length) {c' : RLT Num}
      (step : TreeStep ⟨cs[i.val],
        by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩ c') :
      TreeStep ⟨.bag cs, h⟩
        ⟨.bag (cs.set i.val c'.raw), isValid_bag_set h i c'.valid⟩

/-- Cost `γ(s)` of a `TreeStep` (Section 3.3). -/
@[expose] def TreeStep.cost (γ : CostFunction Num) : {A B : RLT Num} → TreeStep A B → ℝ
  | _, _, .relabel v₁ v₂ _ => γ.cost (some (.value v₁)) (some (.value v₂))
  | _, _, .objDelLeaf cs _ i _ => γ.delCost (cs[i.val]).2.rootLabel
  | _, _, .objInsLeaf _ _ _ _ _ _ leaf _ => γ.insCost leaf.rootLabel
  | _, _, .objChild _ _ _ step => step.cost γ
  | _, _, .bagDelLeaf cs _ i _ => γ.delCost cs[i.val].rootLabel
  | _, _, .bagInsLeaf _ _ _ _ leaf _ => γ.insCost leaf.rootLabel
  | _, _, .bagChild _ _ _ step => step.cost γ

/-- Cost of a Value relabeling step. -/
@[simp] theorem TreeStep.cost_relabel (γ : CostFunction Num) (v₁ v₂ : JsonValue Num)
    (hτ : v₁.dataType = v₂.dataType) :
    (TreeStep.relabel v₁ v₂ hτ).cost γ = γ.cost (some (.value v₁)) (some (.value v₂)) := rfl

/-- Cost of deleting an Object leaf child. -/
@[simp] theorem TreeStep.cost_objDelLeaf (γ : CostFunction Num) (cs : List (String × RawRLT Num))
    (h : (RawRLT.object cs).IsValid) (i : Fin cs.length) (hleaf : (cs[i.val]).2.isLeaf) :
    (TreeStep.objDelLeaf cs h i hleaf).cost γ = γ.delCost (cs[i.val]).2.rootLabel := rfl

/-- Cost of inserting an Object leaf child. -/
@[simp] theorem TreeStep.cost_objInsLeaf (γ : CostFunction Num) (cs : List (String × RawRLT Num))
    (h : (RawRLT.object cs).IsValid) (i : ℕ) (hi : i ≤ cs.length) (k : String)
    (hk : k ∉ cs.map Prod.fst) (leaf : RLT Num) (hleaf : leaf.isLeaf) :
    (TreeStep.objInsLeaf cs h i hi k hk leaf hleaf).cost γ = γ.insCost leaf.rootLabel := rfl

/-- Cost of an Object child step. -/
@[simp] theorem TreeStep.cost_objChild (γ : CostFunction Num) (cs : List (String × RawRLT Num))
    (h : (RawRLT.object cs).IsValid) (i : Fin cs.length) {c' : RLT Num}
    (step : TreeStep ⟨(cs[i.val]).2,
      by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩ c') :
    (TreeStep.objChild cs h i step).cost γ = step.cost γ := rfl

/-- Cost of deleting a Bag leaf child. -/
@[simp] theorem TreeStep.cost_bagDelLeaf (γ : CostFunction Num) (cs : List (RawRLT Num))
    (h : (RawRLT.bag cs).IsValid) (i : Fin cs.length) (hleaf : cs[i.val].isLeaf) :
    (TreeStep.bagDelLeaf cs h i hleaf).cost γ = γ.delCost cs[i.val].rootLabel := rfl

/-- Cost of inserting a Bag leaf child. -/
@[simp] theorem TreeStep.cost_bagInsLeaf (γ : CostFunction Num) (cs : List (RawRLT Num))
    (h : (RawRLT.bag cs).IsValid) (i : ℕ) (hi : i ≤ cs.length) (leaf : RLT Num)
    (hleaf : leaf.isLeaf) :
    (TreeStep.bagInsLeaf cs h i hi leaf hleaf).cost γ = γ.insCost leaf.rootLabel := rfl

/-- Cost of a Bag child step. -/
@[simp] theorem TreeStep.cost_bagChild (γ : CostFunction Num) (cs : List (RawRLT Num))
    (h : (RawRLT.bag cs).IsValid) (i : Fin cs.length) {c' : RLT Num}
    (step : TreeStep ⟨cs[i.val],
      by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩ c') :
    (TreeStep.bagChild cs h i step).cost γ = step.cost γ := rfl

/-- Elementary schema-preserving edit step on optional RLTs (including deleting or inserting a
root leaf into the empty tree `Λ = none`; Section 3.2). -/
inductive EditStep {Num : Type u} : Option (RLT Num) → Option (RLT Num) → Type u
  /-- Lift a non-empty `TreeStep`. -/
  | lift {A B : RLT Num} (s : TreeStep A B) : EditStep (some A) (some B)
  /-- Delete a single-node root leaf, yielding the empty tree `Λ`. -/
  | delRoot (leaf : RLT Num) (hleaf : leaf.isLeaf) : EditStep (some leaf) none
  /-- Insert a single-node root leaf into the empty tree `Λ`. -/
  | insRoot (leaf : RLT Num) (hleaf : leaf.isLeaf) : EditStep none (some leaf)

/-- Cost `γ(s)` of an `EditStep` (Section 3.3). -/
@[expose] def EditStep.cost (γ : CostFunction Num) :
    {T₁ T₂ : Option (RLT Num)} → EditStep T₁ T₂ → ℝ
  | _, _, .lift s => s.cost γ
  | _, _, .delRoot leaf _ => γ.delCost leaf.rootLabel
  | _, _, .insRoot leaf _ => γ.insCost leaf.rootLabel

/-- Cost of a lifted `TreeStep`. -/
@[simp] theorem EditStep.cost_lift (γ : CostFunction Num) {A B : RLT Num} (s : TreeStep A B) :
    (EditStep.lift s).cost γ = s.cost γ := rfl

/-- Cost of deleting a root leaf. -/
@[simp] theorem EditStep.cost_delRoot (γ : CostFunction Num) (leaf : RLT Num)
    (hleaf : leaf.isLeaf) :
    (EditStep.delRoot leaf hleaf).cost γ = γ.delCost leaf.rootLabel := rfl

/-- Cost of inserting a root leaf. -/
@[simp] theorem EditStep.cost_insRoot (γ : CostFunction Num) (leaf : RLT Num)
    (hleaf : leaf.isLeaf) :
    (EditStep.insRoot leaf hleaf).cost γ = γ.insCost leaf.rootLabel := rfl

/-- Sequence of elementary schema-preserving edit operations on non-empty concrete RLTs. -/
inductive TreeSeq {Num : Type u} : RLT Num → RLT Num → Type u
  /-- Empty sequence on identical trees. -/
  | nil (A : RLT Num) : TreeSeq A A
  /-- Prepend one `TreeStep`. -/
  | cons {A B C : RLT Num} (s : TreeStep A B) (rest : TreeSeq B C) : TreeSeq A C

/-- Total cost `γ(S) = ∑ γ(s_i)` of a `TreeSeq`. -/
@[expose] def TreeSeq.cost (γ : CostFunction Num) : {A B : RLT Num} → TreeSeq A B → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons s rest => s.cost γ + rest.cost γ

/-- Cost of an empty `TreeSeq` is `0`. -/
@[simp] theorem TreeSeq.cost_nil (γ : CostFunction Num) (A : RLT Num) :
    (TreeSeq.nil A).cost γ = 0 := rfl

/-- Cost of a non-empty `TreeSeq` splits as head step plus tail sequence. -/
@[simp] theorem TreeSeq.cost_cons (γ : CostFunction Num) {A B C : RLT Num} (s : TreeStep A B)
    (rest : TreeSeq B C) :
    (TreeSeq.cons s rest).cost γ = s.cost γ + rest.cost γ := rfl

/-- Concatenation of two `TreeSeq`s. -/
def TreeSeq.append : {A B C : RLT Num} → TreeSeq A B → TreeSeq B C → TreeSeq A C
  | _, _, _, .nil _, S₂ => S₂
  | _, _, _, .cons s rest, S₂ => .cons s (rest.append S₂)

/-- Cost of concatenating two `TreeSeq`s is the sum of their costs. -/
theorem TreeSeq.cost_append (γ : CostFunction Num) {A B C : RLT Num}
    (S₁ : TreeSeq A B) (S₂ : TreeSeq B C) :
    (S₁.append S₂).cost γ = S₁.cost γ + S₂.cost γ := by
  induction S₁ with
  | nil _ => simp [TreeSeq.append]
  | cons s rest ih =>
    simp only [TreeSeq.append, TreeSeq.cost_cons, ih]
    linarith

/-- Sequence of schema-preserving edit operations transforming `T₁` into `T₂` (up to HMIL
equivalence of unordered Bag children and Object key ordering; Sections 3.2–3.3). -/
inductive EditSeq {Num : Type u} : Option (RLT Num) → Option (RLT Num) → Type u
  /-- Zero-step transformation between HMIL-equivalent trees. -/
  | nil {T₁ T₂ : Option (RLT Num)} (h : OptRLTEquiv T₁ T₂) : EditSeq T₁ T₂
  /-- Prepend one schema-preserving edit step. -/
  | cons {T₁ Tmid T₂ : Option (RLT Num)} (s : EditStep T₁ Tmid) (rest : EditSeq Tmid T₂) :
      EditSeq T₁ T₂

/-- Total cost `γ(S) = ∑_{i=1}^{|S|} γ(s_i)` of an edit sequence (Section 3.3). -/
@[expose] def EditSeq.cost (γ : CostFunction Num) :
    {T₁ T₂ : Option (RLT Num)} → EditSeq T₁ T₂ → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons s rest => s.cost γ + rest.cost γ

/-- Cost of an empty `EditSeq` is `0`. -/
@[simp] theorem EditSeq.cost_nil (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (h : OptRLTEquiv T₁ T₂) :
    (EditSeq.nil h).cost γ = 0 := rfl

/-- Cost of a non-empty `EditSeq` splits as head step plus tail sequence. -/
@[simp] theorem EditSeq.cost_cons (γ : CostFunction Num) {T₁ Tmid T₂ : Option (RLT Num)}
    (s : EditStep T₁ Tmid) (rest : EditSeq Tmid T₂) :
    (EditSeq.cons s rest).cost γ = s.cost γ + rest.cost γ := rfl

/-- Lift a `TreeSeq A B` followed by an `EditSeq (some B) T₂` into `EditSeq (some A) T₂`. -/
def TreeSeq.prependEditSeq {A B : RLT Num} {T₂ : Option (RLT Num)} :
    TreeSeq A B → EditSeq (some B) T₂ → EditSeq (some A) T₂
  | .nil _, E => E
  | .cons s rest, E => .cons (.lift s) (rest.prependEditSeq E)

/-- Cost of `TreeSeq.prependEditSeq`. -/
theorem TreeSeq.cost_prependEditSeq (γ : CostFunction Num) {A B : RLT Num} {T₂ : Option (RLT Num)}
    (S : TreeSeq A B) (E : EditSeq (some B) T₂) :
    (S.prependEditSeq E).cost γ = S.cost γ + E.cost γ := by
  induction S with
  | nil _ => simp [TreeSeq.prependEditSeq]
  | cons s rest ih =>
    simp only [TreeSeq.prependEditSeq, EditSeq.cost_cons, EditStep.cost_lift, TreeSeq.cost_cons, ih]
    linarith

/-- Every `TreeStep` has non-negative cost. -/
theorem TreeStep.cost_nonneg (γ : CostFunction Num) {A B : RLT Num} (s : TreeStep A B) :
    0 ≤ s.cost γ := by
  induction s with
  | relabel v₁ v₂ hτ =>
    exact γ.cost_nonneg ((compatible_value_value_iff v₁ v₂).mpr hτ)
  | objDelLeaf _ _ _ _ => exact γ.delCost_nonneg _
  | objInsLeaf _ _ _ _ _ _ _ _ => exact γ.insCost_nonneg _
  | objChild _ _ _ _ ih => exact ih
  | bagDelLeaf _ _ _ _ => exact γ.delCost_nonneg _
  | bagInsLeaf _ _ _ _ _ _ => exact γ.insCost_nonneg _
  | bagChild _ _ _ _ ih => exact ih

/-- Every `EditStep` has non-negative cost. -/
theorem EditStep.cost_nonneg (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (s : EditStep T₁ T₂) : 0 ≤ s.cost γ := by
  cases s with
  | lift s => exact s.cost_nonneg γ
  | delRoot _ _ => exact γ.delCost_nonneg _
  | insRoot _ _ => exact γ.insCost_nonneg _

/-- Every `EditSeq` has non-negative cost. -/
theorem EditSeq.cost_nonneg (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)} (S : EditSeq T₁ T₂) :
    0 ≤ S.cost γ := by
  induction S with
  | nil _ => exact le_refl 0
  | cons s _ ih => exact add_nonneg (s.cost_nonneg γ) ih

end EditOperations

section StepMappings

variable {Num : Type u}

/-- Cast an edit mapping along endpoint equalities. -/
private def EditMapping.cast {A A' B B' : Option (RLT Num)} (h₁ : A = A') (h₂ : B = B')
    (M : EditMapping A B) : EditMapping A' B' :=
  h₁ ▸ h₂ ▸ M

private theorem EditMapping.cost_cast (γ : CostFunction Num) {A A' B B' : Option (RLT Num)}
    (h₁ : A = A') (h₂ : B = B') (M : EditMapping A B) :
    (M.cast h₁ h₂).cost γ = M.cost γ := by
  subst h₁; subst h₂; rfl

/-- Index bijection for `eraseIdx`: pairs every index `j ≠ i` with its shifted index in
`cs.eraseIdx i`. -/
private def eraseIdxPairs {α : Type*} (cs : List α) (i : Fin cs.length) :
    Finset (Fin cs.length × Fin (cs.eraseIdx i.val).length) :=
  (Finset.univ : Finset (Fin (cs.eraseIdx i.val).length)).image fun j ↦
    (⟨if j.val < i.val then j.val else j.val + 1, by
      have hlen : (cs.eraseIdx i.val).length = cs.length - 1 := List.length_eraseIdx_of_lt i.isLt
      split_ifs <;> omega⟩, j)

private theorem eraseIdxPairs_one_to_one {α : Type*} (cs : List α) (i : Fin cs.length) :
    ∀ p₁ ∈ eraseIdxPairs cs i, ∀ p₂ ∈ eraseIdxPairs cs i, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
  intro p₁ hp₁ p₂ hp₂
  rw [eraseIdxPairs, Finset.mem_image] at hp₁ hp₂
  obtain ⟨j₁, _, rfl⟩ := hp₁
  obtain ⟨j₂, _, rfl⟩ := hp₂
  constructor
  · intro hfst
    have hv := congrArg Fin.val hfst
    dsimp only at hv ⊢
    split_ifs at hv <;> exact Fin.ext (by omega)
  · intro hsnd
    subst hsnd; rfl

private theorem eraseIdxPairs_getElem {α : Type*} (cs : List α) (i : Fin cs.length)
    {p : Fin cs.length × Fin (cs.eraseIdx i.val).length} (hp : p ∈ eraseIdxPairs cs i) :
    cs[p.1.val] = (cs.eraseIdx i.val)[p.2.val] := by
  rw [eraseIdxPairs, Finset.mem_image] at hp
  obtain ⟨j, _, rfl⟩ := hp
  dsimp only
  split_ifs with hlt
  · exact (List.getElem_eraseIdx_of_lt j.isLt hlt).symm
  · exact (List.getElem_eraseIdx_of_ge j.isLt (by omega)).symm

private theorem eraseIdxPairs_unmatchedLeft {α : Type*} (cs : List α) (i : Fin cs.length) :
    Finset.univ \ (eraseIdxPairs cs i).image Prod.fst = {i} := by
  have hlen : (cs.eraseIdx i.val).length = cs.length - 1 := List.length_eraseIdx_of_lt i.isLt
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, eraseIdxPairs,
    Finset.mem_singleton]
  constructor
  · intro hnot
    by_contra hne
    have hval : x.val ≠ i.val := fun h ↦ hne (Fin.ext h)
    by_cases hlt : x.val < i.val
    · refine hnot ⟨(x, ⟨x.val, by omega⟩), ⟨⟨x.val, by omega⟩, ?_⟩, rfl⟩
      exact Prod.ext (Fin.ext (by simp [hlt])) rfl
    · refine hnot ⟨(x, ⟨x.val - 1, by omega⟩), ⟨⟨x.val - 1, by omega⟩, ?_⟩, rfl⟩
      have hge : ¬(x.val - 1 < i.val) := by omega
      exact Prod.ext (Fin.ext (by simp [hge]; omega)) rfl
  · rintro rfl ⟨_, ⟨j, rfl⟩, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    split_ifs at hv <;> omega

private theorem eraseIdxPairs_unmatchedRight {α : Type*} (cs : List α) (i : Fin cs.length) :
    Finset.univ \ (eraseIdxPairs cs i).image Prod.snd = ∅ := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, eraseIdxPairs,
    Finset.notMem_empty, iff_false, not_not]
  exact ⟨_, ⟨j, rfl⟩, rfl⟩

/-- Index bijection for `insertIdx`: pairs every index `j` of `cs` with its shifted index in
`cs.insertIdx i x`. -/
private def insertIdxPairs {α : Type*} (cs : List α) (i : ℕ) (hi : i ≤ cs.length) (x : α) :
    Finset (Fin cs.length × Fin (cs.insertIdx i x).length) :=
  (Finset.univ : Finset (Fin cs.length)).image fun j ↦
    (j, ⟨if j.val < i then j.val else j.val + 1, by
      have hlen : (cs.insertIdx i x).length = cs.length + 1 :=
        List.length_insertIdx_of_le_length hi x
      split_ifs <;> omega⟩)

private theorem insertIdxPairs_one_to_one {α : Type*} (cs : List α) (i : ℕ) (hi : i ≤ cs.length)
    (x : α) :
    ∀ p₁ ∈ insertIdxPairs cs i hi x, ∀ p₂ ∈ insertIdxPairs cs i hi x,
      p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
  intro p₁ hp₁ p₂ hp₂
  rw [insertIdxPairs, Finset.mem_image] at hp₁ hp₂
  obtain ⟨j₁, _, rfl⟩ := hp₁
  obtain ⟨j₂, _, rfl⟩ := hp₂
  constructor
  · intro hfst; subst hfst; rfl
  · intro hsnd
    have hv := congrArg Fin.val hsnd
    dsimp only at hv ⊢
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem insertIdxPairs_getElem {α : Type*} (cs : List α) (i : ℕ) (hi : i ≤ cs.length)
    (x : α) {p : Fin cs.length × Fin (cs.insertIdx i x).length}
    (hp : p ∈ insertIdxPairs cs i hi x) :
    cs[p.1.val] = (cs.insertIdx i x)[p.2.val] := by
  rw [insertIdxPairs, Finset.mem_image] at hp
  obtain ⟨j, _, rfl⟩ := hp
  dsimp only
  split_ifs with hlt
  · exact (List.getElem_insertIdx_of_lt hlt _).symm
  · have hgt : i < j.val + 1 := by omega
    exact (List.getElem_insertIdx_of_gt hgt _).symm

private theorem insertIdxPairs_unmatchedLeft {α : Type*} (cs : List α) (i : ℕ) (hi : i ≤ cs.length)
    (x : α) : Finset.univ \ (insertIdxPairs cs i hi x).image Prod.fst = ∅ := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, insertIdxPairs,
    Finset.notMem_empty, iff_false, not_not]
  exact ⟨_, ⟨j, rfl⟩, rfl⟩

private theorem insertIdxPairs_unmatchedRight {α : Type*} (cs : List α) (i : ℕ) (hi : i ≤ cs.length)
    (x : α) :
    Finset.univ \ (insertIdxPairs cs i hi x).image Prod.snd =
      {⟨i, by rw [List.length_insertIdx_of_le_length hi x]; omega⟩} := by
  have hlen : (cs.insertIdx i x).length = cs.length + 1 :=
    List.length_insertIdx_of_le_length hi x
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, insertIdxPairs,
    Finset.mem_singleton]
  constructor
  · intro hnot
    by_contra hne
    have hval : y.val ≠ i := fun h ↦ hne (Fin.ext h)
    by_cases hlt : y.val < i
    · refine hnot ⟨(⟨y.val, by omega⟩, y), ⟨⟨y.val, by omega⟩, ?_⟩, rfl⟩
      exact Prod.ext rfl (Fin.ext (by simp [hlt]))
    · refine hnot ⟨(⟨y.val - 1, by omega⟩, y), ⟨⟨y.val - 1, by omega⟩, ?_⟩, rfl⟩
      have hge : ¬(y.val - 1 < i) := by omega
      exact Prod.ext rfl (Fin.ext (by simp [hge]; omega))
  · rintro rfl ⟨_, ⟨j, rfl⟩, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    split_ifs at hv <;> omega

/-- Canonical edit distance mapping induced by a single `TreeStep` (independent of `γ`). -/
def TreeStep.toMapping : {A B : RLT Num} → TreeStep A B → EditMapping (some A) (some B)
  | _, _, .relabel _ _ hτ => EditMapping.ofValuePair hτ
  | _, _, .objDelLeaf cs h i _ =>
    EditMapping.ofObjChildren h (isValid_object_eraseIdx h i) (eraseIdxPairs cs i)
      (eraseIdxPairs_one_to_one cs i)
      (fun _ hp ↦ congrArg Prod.fst (eraseIdxPairs_getElem cs i hp))
      (fun a b ↦
        if hab : (a, b) ∈ eraseIdxPairs cs i then
          EditMapping.cast rfl
            (congrArg some (RLT.ext (congrArg Prod.snd (eraseIdxPairs_getElem cs i hab))))
            (EditMapping.id _)
        else EditMapping.empty _ _)
  | _, _, .objInsLeaf cs h i hi k hk leaf _ =>
    EditMapping.ofObjChildren h (isValid_object_insertIdx h hi hk leaf.valid)
      (insertIdxPairs cs i hi (k, leaf.raw))
      (insertIdxPairs_one_to_one cs i hi (k, leaf.raw))
      (fun _ hp ↦ congrArg Prod.fst (insertIdxPairs_getElem cs i hi (k, leaf.raw) hp))
      (fun a b ↦
        if hab : (a, b) ∈ insertIdxPairs cs i hi (k, leaf.raw) then
          EditMapping.cast rfl
            (congrArg some
              (RLT.ext (congrArg Prod.snd (insertIdxPairs_getElem cs i hi (k, leaf.raw) hab))))
            (EditMapping.id _)
        else EditMapping.empty _ _)
  | _, _, .objChild cs h i (c' := c') step =>
    let cs' := cs.set i.val ((cs[i.val]).1, c'.raw)
    let h' := isValid_object_set h i c'.valid
    let P : Finset (Fin cs.length × Fin cs'.length) :=
      Finset.univ.image fun j ↦ (j, ⟨j.val, by simp [cs']⟩)
    EditMapping.ofObjChildren h h' P
      (by
        intro p₁ hp₁ p₂ hp₂
        rw [Finset.mem_image] at hp₁ hp₂
        obtain ⟨j₁, _, rfl⟩ := hp₁
        obtain ⟨j₂, _, rfl⟩ := hp₂
        exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
          fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩)
      (by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨j, _, rfl⟩ := hp
        by_cases hji : j.val = i.val
        · simp [hji]
        · simp [List.getElem_set_ne (Ne.symm hji)])
      (fun a b ↦
        if hba : a.val = b.val then
          if hai : a = i then
            EditMapping.cast
              (congrArg some (RLT.ext (by simp [hai])))
              (congrArg some (RLT.ext (by simp [← hba, hai])))
              step.toMapping
          else
            EditMapping.cast rfl
              (congrArg some (RLT.ext (by
                simp [← hba, List.getElem_set_ne (fun h ↦ hai (Fin.ext h.symm))])))
              (EditMapping.id _)
        else EditMapping.empty _ _)
  | _, _, .bagDelLeaf cs h i _ =>
    EditMapping.ofBagChildren h (isValid_bag_eraseIdx h i) (eraseIdxPairs cs i)
      (eraseIdxPairs_one_to_one cs i)
      (fun a b ↦
        if hab : (a, b) ∈ eraseIdxPairs cs i then
          EditMapping.cast rfl
            (congrArg some (RLT.ext (eraseIdxPairs_getElem cs i hab)))
            (EditMapping.id _)
        else EditMapping.empty _ _)
  | _, _, .bagInsLeaf cs h i hi leaf _ =>
    EditMapping.ofBagChildren h (isValid_bag_insertIdx h hi leaf.valid)
      (insertIdxPairs cs i hi leaf.raw)
      (insertIdxPairs_one_to_one cs i hi leaf.raw)
      (fun a b ↦
        if hab : (a, b) ∈ insertIdxPairs cs i hi leaf.raw then
          EditMapping.cast rfl
            (congrArg some (RLT.ext (insertIdxPairs_getElem cs i hi leaf.raw hab)))
            (EditMapping.id _)
        else EditMapping.empty _ _)
  | _, _, .bagChild cs h i (c' := c') step =>
    let cs' := cs.set i.val c'.raw
    let h' := isValid_bag_set h i c'.valid
    let P : Finset (Fin cs.length × Fin cs'.length) :=
      Finset.univ.image fun j ↦ (j, ⟨j.val, by simp [cs']⟩)
    EditMapping.ofBagChildren h h' P
      (by
        intro p₁ hp₁ p₂ hp₂
        rw [Finset.mem_image] at hp₁ hp₂
        obtain ⟨j₁, _, rfl⟩ := hp₁
        obtain ⟨j₂, _, rfl⟩ := hp₂
        exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
          fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩)
      (fun a b ↦
        if hba : a.val = b.val then
          if hai : a = i then
            EditMapping.cast
              (congrArg some (RLT.ext (by simp [hai])))
              (congrArg some (RLT.ext (by simp [← hba, hai])))
              step.toMapping
          else
            EditMapping.cast rfl
              (congrArg some (RLT.ext (by
                simp [← hba, List.getElem_set_ne (fun h ↦ hai (Fin.ext h.symm))])))
              (EditMapping.id _)
        else EditMapping.empty _ _)

/-- The canonical mapping of any `TreeStep` has cost equal to the step's cost. -/
theorem TreeStep.cost_toMapping (γ : CostFunction Num) {A B : RLT Num} (s : TreeStep A B) :
    s.toMapping.cost γ = s.cost γ := by
  induction s with
  | relabel v₁ v₂ hτ =>
    exact EditMapping.cost_ofValuePair γ hτ
  | objDelLeaf cs h i hleaf =>
    rw [TreeStep.toMapping, EditMapping.cost_ofObjChildren, eraseIdxPairs_unmatchedLeft,
      eraseIdxPairs_unmatchedRight, Finset.sum_empty, add_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_zero, zero_add]
    · exact delTreeCost_of_isLeaf γ hleaf
    · intro ij hij
      simp only [hij, dite_true, EditMapping.cost_cast, EditMapping.cost_id]
  | objInsLeaf cs h i hi k hk leaf hleaf =>
    rw [TreeStep.toMapping, EditMapping.cost_ofObjChildren, insertIdxPairs_unmatchedLeft,
      insertIdxPairs_unmatchedRight, Finset.sum_empty, add_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_zero, zero_add]
    · have hget : ((cs.insertIdx i (k, leaf.raw))[i]'(by
          rw [List.length_insertIdx_of_le_length hi _]; omega)).2 = leaf.raw := by
        simp [List.getElem_insertIdx_self]
      rw [hget]
      exact insTreeCost_of_isLeaf γ hleaf
    · intro ij hij
      simp only [hij, dite_true, EditMapping.cost_cast, EditMapping.cost_id]
  | @objChild cs h i c' step ih =>
    rw [TreeStep.toMapping, EditMapping.cost_ofObjChildren]
    have hL : Finset.univ \ (Finset.univ.image fun j : Fin cs.length ↦
        (j, (⟨j.val, by simp⟩ : Fin (cs.set i.val ((cs[i.val]).1, c'.raw)).length))).image
          Prod.fst = ∅ := by
      ext j; simp
    have hR : Finset.univ \ (Finset.univ.image fun j : Fin cs.length ↦
        (j, (⟨j.val, by simp⟩ : Fin (cs.set i.val ((cs[i.val]).1, c'.raw)).length))).image
          Prod.snd = ∅ := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false, not_not]
      exact ⟨(⟨j.val, by simpa using j.isLt⟩, j), ⟨⟨j.val, by simpa using j.isLt⟩, rfl⟩, rfl⟩
    rw [hL, hR, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    rw [Finset.sum_eq_single i]
    · simp only [dite_true, EditMapping.cost_cast]
      exact ih
    · intro j _ hji
      simp only [dite_true, hji, dite_false, EditMapping.cost_cast, EditMapping.cost_id]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  | bagDelLeaf cs h i hleaf =>
    rw [TreeStep.toMapping, EditMapping.cost_ofBagChildren, eraseIdxPairs_unmatchedLeft,
      eraseIdxPairs_unmatchedRight, Finset.sum_empty, add_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_zero, zero_add]
    · exact delTreeCost_of_isLeaf γ hleaf
    · intro ij hij
      simp only [hij, dite_true, EditMapping.cost_cast, EditMapping.cost_id]
  | bagInsLeaf cs h i hi leaf hleaf =>
    rw [TreeStep.toMapping, EditMapping.cost_ofBagChildren, insertIdxPairs_unmatchedLeft,
      insertIdxPairs_unmatchedRight, Finset.sum_empty, add_zero, Finset.sum_singleton]
    rw [Finset.sum_eq_zero, zero_add]
    · have hget : (cs.insertIdx i leaf.raw)[i]'(by
          rw [List.length_insertIdx_of_le_length hi _]; omega) = leaf.raw := by
        simp [List.getElem_insertIdx_self]
      rw [hget]
      exact insTreeCost_of_isLeaf γ hleaf
    · intro ij hij
      simp only [hij, dite_true, EditMapping.cost_cast, EditMapping.cost_id]
  | @bagChild cs h i c' step ih =>
    rw [TreeStep.toMapping, EditMapping.cost_ofBagChildren]
    have hL : Finset.univ \ (Finset.univ.image fun j : Fin cs.length ↦
        (j, (⟨j.val, by simp⟩ : Fin (cs.set i.val c'.raw).length))).image Prod.fst = ∅ := by
      ext j; simp
    have hR : Finset.univ \ (Finset.univ.image fun j : Fin cs.length ↦
        (j, (⟨j.val, by simp⟩ : Fin (cs.set i.val c'.raw).length))).image Prod.snd = ∅ := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false, not_not]
      exact ⟨(⟨j.val, by simpa using j.isLt⟩, j), ⟨⟨j.val, by simpa using j.isLt⟩, rfl⟩, rfl⟩
    rw [hL, hR, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    rw [Finset.sum_eq_single i]
    · simp only [dite_true, EditMapping.cost_cast]
      exact ih
    · intro j _ hji
      simp only [dite_true, hji, dite_false, EditMapping.cost_cast, EditMapping.cost_id]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs

/-- Canonical edit distance mapping induced by an `EditStep`. -/
def EditStep.toMapping : {T₁ T₂ : Option (RLT Num)} → EditStep T₁ T₂ → EditMapping T₁ T₂
  | _, _, .lift s => s.toMapping
  | _, _, .delRoot leaf _ => EditMapping.empty (some leaf) none
  | _, _, .insRoot leaf _ => EditMapping.empty none (some leaf)

/-- The canonical mapping of any `EditStep` has cost equal to the step's cost. -/
theorem EditStep.cost_toMapping (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (s : EditStep T₁ T₂) : s.toMapping.cost γ = s.cost γ := by
  cases s with
  | lift s => exact s.cost_toMapping γ
  | delRoot leaf hleaf =>
    rw [EditStep.toMapping, EditMapping.cost_empty_some_none]
    exact delTreeCost_of_isLeaf γ hleaf
  | insRoot leaf hleaf =>
    rw [EditStep.toMapping, EditMapping.cost_empty_none_some]
    exact insTreeCost_of_isLeaf γ hleaf

/-- Canonical edit distance mapping `(M, T₁, T₂)` induced by an edit sequence `S`
(Section 3.4, Lemma 1). -/
noncomputable def EditSeq.toMapping :
    {T₁ T₂ : Option (RLT Num)} → EditSeq T₁ T₂ → EditMapping T₁ T₂
  | _, _, .nil h => EditMapping.ofOptRLTEquiv h
  | _, _, .cons s rest => s.toMapping.comp rest.toMapping

/-- **Lemma 1 (Part 1)** of Šopík–Strenáčik (`main.tex:414–416`): if `(M, T₁, T₂)` is the
mapping of an edit sequence `S` transforming `T₁` to `T₂`, then `γ(M) ≤ γ(S)`. -/
theorem lemma_1_mapping_le_seq (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (S : EditSeq T₁ T₂) : S.toMapping.cost γ ≤ S.cost γ := by
  induction S with
  | nil h =>
    rw [EditSeq.toMapping, EditMapping.cost_ofOptRLTEquiv, EditSeq.cost]
  | cons s rest ih =>
    rw [EditSeq.toMapping, EditSeq.cost]
    have hcomp := EditMapping.cost_comp_le γ s.toMapping rest.toMapping
    rw [s.cost_toMapping γ] at hcomp
    linarith

/-- Tree edit distance `d(T₁, T₂)` defined as the infimum of edit sequence costs transforming
`T₁` to `T₂` (Section 3.3, equation (5): `distance_def_sequence`). -/
noncomputable def editDist {Num : Type u} (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) : ℝ :=
  sInf { c : ℝ | ∃ S : EditSeq T₁ T₂, S.cost γ = c }

/-- Unfolding `editDist` to its defining `sInf` of edit sequence costs. -/
theorem editDist_eq_sInf_seqCost {Num : Type u} (γ : CostFunction Num)
    (T₁ T₂ : Option (RLT Num)) :
    editDist γ T₁ T₂ = sInf { c : ℝ | ∃ S : EditSeq T₁ T₂, S.cost γ = c } := by
  rfl

end StepMappings

end Papers.arxiv_2208_00782
