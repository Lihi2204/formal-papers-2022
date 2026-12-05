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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2208_00782.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Edit Distance Mappings and Cost Algebra

Formalization of Section 3.4 (*Edit distance mapping*, conditions 1–5 and equations (6)–(7)) of
Šopík and Strenáčik (`arXiv:2208.00782`), together with tree deletion/insertion costs, mapping
symmetry, and composition subadditivity.

## Main definitions

- `delTreeCost`, `insTreeCost`: total deletion and insertion costs of a concrete tree.
- `EditMapping`: valid edit distance mapping `(M, T₁, T₂)` between optional RLTs (including `Λ`,
  equation (6)).
- `EditMapping.unmatchedLeft`, `EditMapping.unmatchedRight`, `EditMapping.cost`: unmatched node
  sets `N₁, N₂` and mapping cost `γ(M)` (equation (7)).
- `EditMapping.empty`, `EditMapping.symm`, `EditMapping.comp`: algebraic operations on edit
  distance mappings.

## Main results

- `delTreeCost_object`, `delTreeCost_bag`, `insTreeCost_object`, `insTreeCost_bag`: recursive
  deletion and insertion cost identities (Section 4, equations (10)–(11)).
- `EditMapping.length_eq_of_mem`, `EditMapping.root_mem_of_mem`,
  `EditMapping.no_descendant_pair_of_not_mem`, `EditMapping.no_descendant_of_unmatchedLeft`:
  depth-preservation and ancestor/subtree-closure properties (Condition 4).
- `EditMapping.cost_symm`: `γ(M⁻¹) = γ(M)`.
- `EditMapping.cost_comp_le`: `γ(M₁ ∘ M₂) ≤ γ(M₁) + γ(M₂)` (the triangle/composition inequality
  underlying Lemma 1).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section TreeDelInsCosts

/-- Total cost `∑_{v ∈ T} γ(v, λ)` of deleting every node of a concrete `RawRLT`. -/
@[expose] def delTreeCost {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) : ℝ :=
  ∑ v ∈ T.positions, γ.cost (T.nodeLabelAt v) none

/-- Expresses `delTreeCost` as a sum over all positions of `T`. -/
theorem delTreeCost_eq_sum {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) :
    delTreeCost γ T = ∑ v ∈ T.positions, γ.cost (T.nodeLabelAt v) none := rfl

/-- Total cost `∑_{w ∈ T} γ(λ, w)` of inserting every node of a concrete `RawRLT`. -/
@[expose] def insTreeCost {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) : ℝ :=
  ∑ w ∈ T.positions, γ.cost none (T.nodeLabelAt w)

/-- Deleting a tree costs the same as inserting it, by symmetry of `γ`. -/
theorem delTreeCost_eq_insTreeCost {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) :
    delTreeCost γ T = insTreeCost γ T := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact γ.cost_symm _ _ (compatible_none_right _)

/-- `delTreeCost` is non-negative. -/
theorem delTreeCost_nonneg {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) :
    0 ≤ delTreeCost γ T :=
  Finset.sum_nonneg fun _ _ ↦ γ.cost_nonneg (compatible_none_right _)

/-- `insTreeCost` is non-negative. -/
theorem insTreeCost_nonneg {Num : Type u} (γ : CostFunction Num) (T : RawRLT Num) :
    0 ≤ insTreeCost γ T :=
  Finset.sum_nonneg fun _ _ ↦ γ.cost_nonneg (compatible_none_left _)

/-- Deletion cost of a `Value` leaf equals `γ(v, λ)`. -/
@[simp] theorem delTreeCost_value {Num : Type u} (γ : CostFunction Num) (val : JsonValue Num) :
    delTreeCost γ (.value val) = γ.delCost (.value val) := by
  simp [delTreeCost, RawRLT.positions_value, CostFunction.delCost_eq_cost]

/-- Insertion cost of a `Value` leaf equals `γ(λ, v)`. -/
@[simp] theorem insTreeCost_value {Num : Type u} (γ : CostFunction Num) (val : JsonValue Num) :
    insTreeCost γ (.value val) = γ.insCost (.value val) := by
  simp [insTreeCost, RawRLT.positions_value, CostFunction.insCost_eq_cost]

private theorem disjoint_objChildPositions {Num : Type u} (idx : ℕ) (c : RawRLT Num)
    (cs : List (String × RawRLT Num)) :
    Disjoint (c.positions.image (idx :: ·)) (objChildPositions (idx + 1) cs) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_image] at hp1
  obtain ⟨q, _, rfl⟩ := hp1
  rw [mem_objChildPositions_iff] at hp2
  obtain ⟨i, _, _, heq, _⟩ := hp2
  injection heq with hhead
  omega

private theorem disjoint_bagChildPositions {Num : Type u} (idx : ℕ) (c : RawRLT Num)
    (cs : List (RawRLT Num)) :
    Disjoint (c.positions.image (idx :: ·)) (bagChildPositions (idx + 1) cs) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_image] at hp1
  obtain ⟨q, _, rfl⟩ := hp1
  rw [mem_bagChildPositions_iff] at hp2
  obtain ⟨i, _, _, heq, _⟩ := hp2
  injection heq with hhead
  omega

private theorem nil_notMem_objChildPositions {Num : Type u} (base : ℕ)
    (cs : List (String × RawRLT Num)) : [] ∉ objChildPositions base cs := by
  intro h
  rw [mem_objChildPositions_iff] at h
  obtain ⟨_, _, _, heq, _⟩ := h
  cases heq

private theorem nil_notMem_bagChildPositions {Num : Type u} (base : ℕ)
    (cs : List (RawRLT Num)) : [] ∉ bagChildPositions base cs := by
  intro h
  rw [mem_bagChildPositions_iff] at h
  obtain ⟨_, _, _, heq, _⟩ := h
  cases heq

private theorem sum_objChildPositions {Num : Type u} (f : List ℕ → ℝ) :
    ∀ (base : ℕ) (cs : List (String × RawRLT Num)),
      ∑ p ∈ objChildPositions base cs, f p =
        ∑ i : Fin cs.length, ∑ q ∈ (cs[i.val]).2.positions, f ((base + i.val) :: q)
  | _, [] => by simp [objChildPositions]
  | base, (k, c) :: cs => by
    rw [objChildPositions, Finset.sum_union (disjoint_objChildPositions base c cs),
      Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
      sum_objChildPositions f (base + 1) cs]
    symm
    have hsucc := Fin.sum_univ_succ (n := cs.length)
      (f := fun i : Fin (cs.length + 1) ↦
        ∑ q ∈ (((k, c) :: cs)[i.val]).2.positions, f ((base + i.val) :: q))
    refine hsucc.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Nat.add_assoc, Nat.add_comm 1 i.val]

private theorem sum_bagChildPositions {Num : Type u} (f : List ℕ → ℝ) :
    ∀ (base : ℕ) (cs : List (RawRLT Num)),
      ∑ p ∈ bagChildPositions base cs, f p =
        ∑ i : Fin cs.length, ∑ q ∈ cs[i.val].positions, f ((base + i.val) :: q)
  | _, [] => by simp [bagChildPositions]
  | base, c :: cs => by
    rw [bagChildPositions, Finset.sum_union (disjoint_bagChildPositions base c cs),
      Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
      sum_bagChildPositions f (base + 1) cs]
    symm
    have hsucc := Fin.sum_univ_succ (n := cs.length)
      (f := fun i : Fin (cs.length + 1) ↦
        ∑ q ∈ ((c :: cs)[i.val]).positions, f ((base + i.val) :: q))
    refine hsucc.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Nat.add_assoc, Nat.add_comm 1 i.val]

/-- Recursive deletion cost of an Object tree (Section 4, equation (10)). -/
theorem delTreeCost_object {Num : Type u} (γ : CostFunction Num)
    (cs : List (String × RawRLT Num)) :
    delTreeCost γ (.object cs) =
      (∑ i : Fin cs.length, delTreeCost γ (cs[i.val]).2) + γ.delCost .object := by
  simp only [delTreeCost, RawRLT.positions_object]
  rw [Finset.sum_insert (nil_notMem_objChildPositions 0 cs), sum_objChildPositions, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp [RawRLT.nodeLabelAt_object_cons cs i.isLt]

/-- Recursive deletion cost of a Bag tree (Section 4, equation (10)). -/
theorem delTreeCost_bag {Num : Type u} (γ : CostFunction Num) (cs : List (RawRLT Num)) :
    delTreeCost γ (.bag cs) =
      (∑ i : Fin cs.length, delTreeCost γ cs[i.val]) + γ.delCost .bag := by
  simp only [delTreeCost, RawRLT.positions_bag]
  rw [Finset.sum_insert (nil_notMem_bagChildPositions 0 cs), sum_bagChildPositions, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp [RawRLT.nodeLabelAt_bag_cons cs i.isLt]

/-- Recursive insertion cost of an Object tree (Section 4, equation (11)). -/
theorem insTreeCost_object {Num : Type u} (γ : CostFunction Num)
    (cs : List (String × RawRLT Num)) :
    insTreeCost γ (.object cs) =
      γ.insCost .object + ∑ i : Fin cs.length, insTreeCost γ (cs[i.val]).2 := by
  rw [← delTreeCost_eq_insTreeCost, delTreeCost_object, γ.delCost_eq_insCost, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ delTreeCost_eq_insTreeCost γ _

/-- Recursive insertion cost of a Bag tree (Section 4, equation (11)). -/
theorem insTreeCost_bag {Num : Type u} (γ : CostFunction Num) (cs : List (RawRLT Num)) :
    insTreeCost γ (.bag cs) =
      γ.insCost .bag + ∑ i : Fin cs.length, insTreeCost γ cs[i.val] := by
  rw [← delTreeCost_eq_insTreeCost, delTreeCost_bag, γ.delCost_eq_insCost, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ delTreeCost_eq_insTreeCost γ _

/-- Under a strict cost function, deleting any tree has strictly positive cost. -/
theorem delTreeCost_pos_of_strict {Num : Type u} {γ : CostFunction Num} (hγ : γ.IsStrict)
    (T : RawRLT Num) : 0 < delTreeCost γ T := by
  have hmem : [] ∈ T.positions := RawRLT.nil_mem_positions T
  have hle : γ.delCost T.rootLabel ≤ delTreeCost γ T := by
    refine Finset.single_le_sum (f := fun v ↦ γ.cost (T.nodeLabelAt v) none)
      (fun v _ ↦ γ.cost_nonneg (compatible_none_right _)) hmem
  exact lt_of_lt_of_le (hγ.delCost_pos T.rootLabel) hle

/-- Under a strict cost function, inserting any tree has strictly positive cost. -/
theorem insTreeCost_pos_of_strict {Num : Type u} {γ : CostFunction Num} (hγ : γ.IsStrict)
    (T : RawRLT Num) : 0 < insTreeCost γ T := by
  rw [← delTreeCost_eq_insTreeCost]
  exact delTreeCost_pos_of_strict hγ T

end TreeDelInsCosts

section EditMappingDef

/-- An edit distance mapping `(M, T₁, T₂)` between two optional Rooted Labeled Trees
(Section 3.4, conditions 1–3 and 5; condition 4 follows as a theorem). -/
@[ext]
structure EditMapping {Num : Type u} (T₁ T₂ : Option (RLT Num)) where
  /-- Finite set of matched node-position pairs `(v, w)`. -/
  pairs : Finset (List ℕ × List ℕ)
  /-- Every matched pair consists of valid node positions in `T₁` and `T₂`. -/
  mem_positions : ∀ p ∈ pairs, p.1 ∈ optPositions T₁ ∧ p.2 ∈ optPositions T₂
  /-- Condition 1: matched nodes share node type `ν` and data type `τ`. -/
  same_type : ∀ p ∈ pairs,
    optNodeTypeAt T₁ p.1 = optNodeTypeAt T₂ p.2 ∧
    optDataTypeAt T₁ p.1 = optDataTypeAt T₂ p.2
  /-- Condition 2: the mapping is one-to-one (`v₁ = v₂ ↔ w₁ = w₂`). -/
  one_to_one : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2
  /-- Condition 3: roots pair only with roots, and parents of matched nodes are matched. -/
  parent_mem : ∀ p ∈ pairs,
    (p.1 = [] ∧ p.2 = []) ∨
    (p.1 ≠ [] ∧ p.2 ≠ [] ∧ (p.1.dropLast, p.2.dropLast) ∈ pairs)
  /-- Condition 5: incoming edge labels from Object parents coincide. -/
  edge_label_eq : ∀ p ∈ pairs, p.1 ≠ [] →
    optNodeTypeAt T₁ p.1.dropLast = some .object →
    optEdgeLabelAt T₁ p.1 = optEdgeLabelAt T₂ p.2

variable {Num : Type u} {T₁ T₂ : Option (RLT Num)}

/-- Unmatched node set `N₁` in `T₁` (Section 3.4). -/
@[expose] def EditMapping.unmatchedLeft (M : EditMapping T₁ T₂) : Finset (List ℕ) :=
  optPositions T₁ \ M.pairs.image Prod.fst

/-- Characterization of `EditMapping.unmatchedLeft` as a set difference. -/
theorem EditMapping.unmatchedLeft_eq_sdiff (M : EditMapping T₁ T₂) :
    M.unmatchedLeft = optPositions T₁ \ M.pairs.image Prod.fst := rfl

/-- Unmatched node set `N₂` in `T₂` (Section 3.4). -/
@[expose] def EditMapping.unmatchedRight (M : EditMapping T₁ T₂) : Finset (List ℕ) :=
  optPositions T₂ \ M.pairs.image Prod.snd

/-- Characterization of `EditMapping.unmatchedRight` as a set difference. -/
theorem EditMapping.unmatchedRight_eq_sdiff (M : EditMapping T₁ T₂) :
    M.unmatchedRight = optPositions T₂ \ M.pairs.image Prod.snd := rfl

/-- Cost `γ(M)` of an edit distance mapping (Section 3.4, equation (7)). -/
@[expose] def EditMapping.cost (γ : CostFunction Num) (M : EditMapping T₁ T₂) : ℝ :=
  (∑ p ∈ M.pairs, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) +
  (∑ v ∈ M.unmatchedLeft, γ.cost (optNodeLabelAt T₁ v) none) +
  (∑ w ∈ M.unmatchedRight, γ.cost none (optNodeLabelAt T₂ w))

/-- Expresses `EditMapping.cost` as the sum over matched, unmatched-left, and unmatched-right
nodes (equation (7)). -/
theorem EditMapping.cost_eq_sum (γ : CostFunction Num) (M : EditMapping T₁ T₂) :
    M.cost γ =
      (∑ p ∈ M.pairs, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) +
      (∑ v ∈ M.unmatchedLeft, γ.cost (optNodeLabelAt T₁ v) none) +
      (∑ w ∈ M.unmatchedRight, γ.cost none (optNodeLabelAt T₂ w)) := rfl

/-- Every matched pair in `M` carries compatible node labels. -/
theorem EditMapping.compatible_of_mem (M : EditMapping T₁ T₂) {p : List ℕ × List ℕ}
    (hp : p ∈ M.pairs) : Compatible (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) :=
  compatible_optNodeLabelAt (M.mem_positions p hp).1 (M.mem_positions p hp).2
    (M.same_type p hp).1 (M.same_type p hp).2

/-- The cost of any edit distance mapping is non-negative. -/
theorem EditMapping.cost_nonneg (γ : CostFunction Num) (M : EditMapping T₁ T₂) :
    0 ≤ M.cost γ := by
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun p hp ↦ γ.cost_nonneg (M.compatible_of_mem hp)
  · exact Finset.sum_nonneg fun _ _ ↦ γ.cost_nonneg (compatible_none_right _)
  · exact Finset.sum_nonneg fun _ _ ↦ γ.cost_nonneg (compatible_none_left _)

/-- Matched pairs always lie at equal depth in `T₁` and `T₂`. -/
theorem EditMapping.length_eq_of_mem (M : EditMapping T₁ T₂) {p : List ℕ × List ℕ}
    (hp : p ∈ M.pairs) : p.1.length = p.2.length := by
  obtain ⟨v, w⟩ := p
  induction hn : v.length generalizing v w with
  | zero =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero hn
    subst hv
    rcases M.parent_mem ([], w) hp with ⟨_, rfl⟩ | ⟨hne, _, _⟩
    · rfl
    · exact absurd rfl hne
  | succ n ih =>
    have hvne : v ≠ [] := by intro h; subst h; simp at hn
    rcases M.parent_mem (v, w) hp with ⟨h0, _⟩ | ⟨_, hwne, hpar⟩
    · exact absurd h0 hvne
    · have hlen : v.dropLast.length = n := by simp [List.length_dropLast, hn]
      have hrec := ih v.dropLast w.dropLast hpar hlen
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hwne
      simp only [List.length_dropLast] at hrec
      dsimp only
      omega

private theorem take_dropLast_eq_take {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).dropLast = l.take k := by
  rw [List.take_succ_eq_append_getElem hk, List.dropLast_concat]

/-- Ancestor closure: every prefix pair `(v.take k, w.take k)` of a matched pair `(v, w)` is
matched. -/
theorem EditMapping.take_mem_of_mem (M : EditMapping T₁ T₂) {v w : List ℕ}
    (hp : (v, w) ∈ M.pairs) : ∀ k ≤ v.length, (v.take k, w.take k) ∈ M.pairs := by
  have hlen : v.length = w.length := M.length_eq_of_mem hp
  suffices ∀ d ≤ v.length, (v.take (v.length - d), w.take (v.length - d)) ∈ M.pairs by
    intro k hk
    have h := this (v.length - k) (Nat.sub_le _ _)
    have hsub : v.length - (v.length - k) = k := Nat.sub_sub_self hk
    simpa [hsub] using h
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.take_length, hlen, List.take_length]
    exact hp
  | succ d ih =>
    intro hd
    have hprev := ih (Nat.le_of_succ_le hd)
    have hsub : v.length - d = (v.length - (d + 1)) + 1 := by omega
    have hlt : v.length - (d + 1) < v.length := by omega
    have hne : v.take (v.length - d) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at this
      omega
    rcases M.parent_mem _ hprev with ⟨h0, _⟩ | ⟨_, _, hpar⟩
    · exact absurd h0 hne
    · rw [hsub, take_dropLast_eq_take v hlt, take_dropLast_eq_take w (hlen ▸ hlt)] at hpar
      exact hpar

/-- If `(v, w) ∈ M`, then the root pair `([], [])` is in `M`. -/
theorem EditMapping.root_mem_of_mem (M : EditMapping T₁ T₂) {p : List ℕ × List ℕ}
    (hp : p ∈ M.pairs) : ([], []) ∈ M.pairs := by
  simpa using M.take_mem_of_mem hp 0 (Nat.zero_le _)

/-- If `([], []) ∉ M`, then `M` is empty (Section 4.1). -/
theorem EditMapping.eq_empty_of_root_not_mem (M : EditMapping T₁ T₂)
    (h : ([], []) ∉ M.pairs) : M.pairs = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact h (M.root_mem_of_mem hp)

/-- If `(i :: q₁, j :: q₂) ∈ M`, then the child root pair `([i], [j])` is in `M`. -/
theorem EditMapping.head_mem_of_cons_mem (M : EditMapping T₁ T₂) {i j : ℕ} {q₁ q₂ : List ℕ}
    (hp : (i :: q₁, j :: q₂) ∈ M.pairs) : ([i], [j]) ∈ M.pairs := by
  simpa using M.take_mem_of_mem hp 1 (Nat.succ_le_succ (Nat.zero_le _))

/-- Condition 4 (Section 3.4): if `(v, w) ∉ M` at equal depths, no descendant pair
`(v ++ s₁, w ++ s₂)` belongs to `M`. -/
theorem EditMapping.no_descendant_pair_of_not_mem (M : EditMapping T₁ T₂) {v w s₁ s₂ : List ℕ}
    (hlen : v.length = w.length) (hnot : (v, w) ∉ M.pairs) :
    (v ++ s₁, w ++ s₂) ∉ M.pairs := by
  intro hmem
  have hk := M.take_mem_of_mem hmem v.length (by simp)
  rw [List.take_left, hlen, List.take_left] at hk
  exact hnot hk

/-- Condition 4 (unmatched-left form): no descendant of an unmatched node `v ∈ N₁` is matched. -/
theorem EditMapping.no_descendant_of_unmatchedLeft (M : EditMapping T₁ T₂) {v s w : List ℕ}
    (hv : v ∈ M.unmatchedLeft) : (v ++ s, w) ∉ M.pairs := by
  intro hmem
  have hk := M.take_mem_of_mem hmem v.length (by simp)
  rw [List.take_left] at hk
  rw [EditMapping.unmatchedLeft, Finset.mem_sdiff, Finset.mem_image] at hv
  exact hv.2 ⟨(v, w.take v.length), hk, rfl⟩

/-- Condition 4 (unmatched-right form): no descendant of an unmatched node `w ∈ N₂` is matched. -/
theorem EditMapping.no_descendant_of_unmatchedRight (M : EditMapping T₁ T₂) {v w s : List ℕ}
    (hw : w ∈ M.unmatchedRight) : (v, w ++ s) ∉ M.pairs := by
  intro hmem
  have hlen : v.length = (w ++ s).length := M.length_eq_of_mem hmem
  have hk := M.take_mem_of_mem hmem w.length (by simp [hlen])
  rw [List.take_left] at hk
  rw [EditMapping.unmatchedRight, Finset.mem_sdiff, Finset.mem_image] at hw
  exact hw.2 ⟨(v.take w.length, w), hk, rfl⟩

end EditMappingDef

section MappingAlgebra

variable {Num : Type u}

/-- The empty edit distance mapping `∅` between any two optional RLTs. -/
@[expose] def EditMapping.empty (T₁ T₂ : Option (RLT Num)) : EditMapping T₁ T₂ where
  pairs := ∅
  mem_positions := by simp
  same_type := by simp
  one_to_one := by simp
  parent_mem := by simp
  edge_label_eq := by simp

/-- Cost of the empty mapping between `Λ` and `Λ` is `0`. -/
@[simp] theorem EditMapping.cost_empty_none_none (γ : CostFunction Num) :
    (EditMapping.empty (none : Option (RLT Num)) none).cost γ = 0 := by
  simp [EditMapping.cost, EditMapping.empty, EditMapping.unmatchedLeft,
    EditMapping.unmatchedRight]

/-- Cost of the empty mapping from `A` to `Λ` is `delTreeCost γ A.raw`. -/
@[simp] theorem EditMapping.cost_empty_some_none (γ : CostFunction Num) (A : RLT Num) :
    (EditMapping.empty (some A) none).cost γ = delTreeCost γ A.raw := by
  simp [EditMapping.cost, EditMapping.empty, EditMapping.unmatchedLeft,
    EditMapping.unmatchedRight, delTreeCost]

/-- Cost of the empty mapping from `Λ` to `B` is `insTreeCost γ B.raw`. -/
@[simp] theorem EditMapping.cost_empty_none_some (γ : CostFunction Num) (B : RLT Num) :
    (EditMapping.empty none (some B)).cost γ = insTreeCost γ B.raw := by
  simp [EditMapping.cost, EditMapping.empty, EditMapping.unmatchedLeft,
    EditMapping.unmatchedRight, insTreeCost]

/-- Cost of the empty mapping between `A` and `B` is `delTreeCost A + insTreeCost B`. -/
@[simp] theorem EditMapping.cost_empty_some_some (γ : CostFunction Num) (A B : RLT Num) :
    (EditMapping.empty (some A) (some B)).cost γ =
      delTreeCost γ A.raw + insTreeCost γ B.raw := by
  simp [EditMapping.cost, EditMapping.empty, EditMapping.unmatchedLeft,
    EditMapping.unmatchedRight, delTreeCost, insTreeCost]

/-- Any mapping with `pairs = ∅` has the same cost as `EditMapping.empty`. -/
theorem EditMapping.cost_eq_cost_empty_of_pairs_eq_empty (γ : CostFunction Num)
    {T₁ T₂ : Option (RLT Num)} (M : EditMapping T₁ T₂) (h : M.pairs = ∅) :
    M.cost γ = (EditMapping.empty T₁ T₂).cost γ := by
  have heq : M = EditMapping.empty T₁ T₂ := EditMapping.ext h
  rw [heq]

/-- Every mapping from `some A` to `none` is empty. -/
theorem EditMapping.eq_empty_of_right_none {A : RLT Num} (M : EditMapping (some A) none) :
    M = EditMapping.empty (some A) none := by
  apply EditMapping.ext
  change M.pairs = ∅
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have h2 := (M.mem_positions p hp).2
  simp at h2

/-- Every mapping from `none` to `some B` is empty. -/
theorem EditMapping.eq_empty_of_left_none {B : RLT Num} (M : EditMapping none (some B)) :
    M = EditMapping.empty none (some B) := by
  apply EditMapping.ext
  change M.pairs = ∅
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have h1 := (M.mem_positions p hp).1
  simp at h1

/-- Every mapping from `none` to `none` is empty. -/
theorem EditMapping.eq_empty_none_none (M : EditMapping (none : Option (RLT Num)) none) :
    M = EditMapping.empty none none := by
  apply EditMapping.ext
  change M.pairs = ∅
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have h1 := (M.mem_positions p hp).1
  simp at h1

/-- Reverse (inverse) of an edit distance mapping. -/
def EditMapping.symm {T₁ T₂ : Option (RLT Num)} (M : EditMapping T₁ T₂) : EditMapping T₂ T₁ where
  pairs := M.pairs.image Prod.swap
  mem_positions p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨(M.mem_positions q hq).2, (M.mem_positions q hq).1⟩
  same_type p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨(M.same_type q hq).1.symm, (M.same_type q hq).2.symm⟩
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_image] at hp₁ hp₂
    obtain ⟨q₁, hq₁, rfl⟩ := hp₁
    obtain ⟨q₂, hq₂, rfl⟩ := hp₂
    exact (M.one_to_one q₁ hq₁ q₂ hq₂).symm
  parent_mem p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases M.parent_mem q hq with ⟨h1, h2⟩ | ⟨h1, h2, hpar⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1, Finset.mem_image.mpr ⟨(q.1.dropLast, q.2.dropLast), hpar, rfl⟩⟩
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases M.parent_mem q hq with ⟨_, h2⟩ | ⟨h1, _, hpar⟩
    · exact absurd h2 hne
    · have hpar_type := (M.same_type _ hpar).1
      exact (M.edge_label_eq q hq h1 (hpar_type.trans hobj)).symm

/-- Reversing an edit distance mapping preserves its cost. -/
theorem EditMapping.cost_symm (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (M : EditMapping T₁ T₂) : M.symm.cost γ = M.cost γ := by
  have hfst : M.symm.pairs.image Prod.fst = M.pairs.image Prod.snd := by
    ext x
    simp [EditMapping.symm]
  have hsnd : M.symm.pairs.image Prod.snd = M.pairs.image Prod.fst := by
    ext x
    simp [EditMapping.symm]
  have h1 : ∑ p ∈ M.symm.pairs, γ.cost (optNodeLabelAt T₂ p.1) (optNodeLabelAt T₁ p.2) =
      ∑ p ∈ M.pairs, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) := by
    rw [EditMapping.symm, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact γ.cost_symm _ _ (compatible_symm (M.compatible_of_mem hp))
  have h2 : ∑ v ∈ M.symm.unmatchedLeft, γ.cost (optNodeLabelAt T₂ v) none =
      ∑ w ∈ M.unmatchedRight, γ.cost none (optNodeLabelAt T₂ w) := by
    simp only [EditMapping.unmatchedLeft, EditMapping.unmatchedRight, hfst]
    refine Finset.sum_congr rfl fun w _ ↦ γ.cost_symm _ _ (compatible_none_right _)
  have h3 : ∑ w ∈ M.symm.unmatchedRight, γ.cost none (optNodeLabelAt T₁ w) =
      ∑ v ∈ M.unmatchedLeft, γ.cost (optNodeLabelAt T₁ v) none := by
    simp only [EditMapping.unmatchedLeft, EditMapping.unmatchedRight, hsnd]
    refine Finset.sum_congr rfl fun v _ ↦ γ.cost_symm _ _ (compatible_none_left _)
  simp only [EditMapping.cost, h1, h2, h3]
  linarith

/-- Relational composition `M₁ ∘ M₂` of two edit distance mappings. -/
def EditMapping.comp {T₁ T₂ T₃ : Option (RLT Num)}
    (M₁ : EditMapping T₁ T₂) (M₂ : EditMapping T₂ T₃) : EditMapping T₁ T₃ where
  pairs := (optPositions T₁ ×ˢ optPositions T₃).filter fun p ↦
    ∃ w ∈ optPositions T₂, (p.1, w) ∈ M₁.pairs ∧ (w, p.2) ∈ M₂.pairs
  mem_positions p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1
  same_type p hp := by
    rw [Finset.mem_filter] at hp
    obtain ⟨_, w, _, h1, h2⟩ := hp
    exact ⟨(M₁.same_type _ h1).1.trans (M₂.same_type _ h2).1,
      (M₁.same_type _ h1).2.trans (M₂.same_type _ h2).2⟩
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_filter] at hp₁ hp₂
    obtain ⟨_, w₁, _, h11, h12⟩ := hp₁
    obtain ⟨_, w₂, _, h21, h22⟩ := hp₂
    constructor
    · intro hfst
      have hw : w₁ = w₂ := (M₁.one_to_one _ h11 _ h21).mp hfst
      subst hw
      exact (M₂.one_to_one _ h12 _ h22).mp rfl
    · intro hsnd
      have hw : w₁ = w₂ := (M₂.one_to_one _ h12 _ h22).mpr hsnd
      subst hw
      exact (M₁.one_to_one _ h11 _ h21).mpr rfl
  parent_mem p hp := by
    rw [Finset.mem_filter] at hp
    obtain ⟨_, w, _, h1, h2⟩ := hp
    rcases M₁.parent_mem _ h1 with ⟨hv, hw⟩ | ⟨hv, hw, hpar1⟩
    · subst hw
      rcases M₂.parent_mem _ h2 with ⟨_, hz⟩ | ⟨hne, _, _⟩
      · exact Or.inl ⟨hv, hz⟩
      · exact absurd rfl hne
    · rcases M₂.parent_mem _ h2 with ⟨hw0, _⟩ | ⟨_, hz, hpar2⟩
      · exact absurd hw0 hw
      · refine Or.inr ⟨hv, hz, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(M₁.mem_positions _ hpar1).1, (M₂.mem_positions _ hpar2).2⟩,
          w.dropLast, (M₁.mem_positions _ hpar1).2, hpar1, hpar2⟩⟩
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_filter] at hp
    obtain ⟨_, w, _, h1, h2⟩ := hp
    rcases M₁.parent_mem _ h1 with ⟨hv, _⟩ | ⟨_, hw, hpar1⟩
    · exact absurd hv hne
    · have hwobj : optNodeTypeAt T₂ w.dropLast = some .object :=
        (M₁.same_type _ hpar1).1.symm.trans hobj
      exact (M₁.edge_label_eq _ h1 hne hobj).trans (M₂.edge_label_eq _ h2 hw hwobj)

/-- Membership characterization for `(M₁.comp M₂).pairs`. -/
theorem EditMapping.mem_comp_pairs_iff {T₁ T₂ T₃ : Option (RLT Num)}
    (M₁ : EditMapping T₁ T₂) (M₂ : EditMapping T₂ T₃) (v z : List ℕ) :
    (v, z) ∈ (M₁.comp M₂).pairs ↔ ∃ w, (v, w) ∈ M₁.pairs ∧ (w, z) ∈ M₂.pairs := by
  simp only [EditMapping.comp, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨_, w, _, h1, h2⟩
    exact ⟨w, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨⟨(M₁.mem_positions _ h1).1, (M₂.mem_positions _ h2).2⟩, w,
      (M₁.mem_positions _ h1).2, h1, h2⟩

/-- Core Zhang–Shasha subadditivity theorem: composition of edit distance mappings satisfies
`γ(M₁ ∘ M₂) ≤ γ(M₁) + γ(M₂)` (Section 3.4, Lemma 1). -/
theorem EditMapping.cost_comp_le (γ : CostFunction Num) {T₁ T₂ T₃ : Option (RLT Num)}
    (M₁ : EditMapping T₁ T₂) (M₂ : EditMapping T₂ T₃) :
    (M₁.comp M₂).cost γ ≤ M₁.cost γ + M₂.cost γ := by
  let A₁ := M₁.pairs.filter fun p ↦ p.2 ∈ M₂.pairs.image Prod.fst
  let B₁ := M₁.pairs.filter fun p ↦ p.2 ∉ M₂.pairs.image Prod.fst
  let A₂ := M₂.pairs.filter fun q ↦ q.1 ∈ M₁.pairs.image Prod.snd
  let B₂ := M₂.pairs.filter fun q ↦ q.1 ∉ M₁.pairs.image Prod.snd
  -- Step 1: Split M₁.pairs = A₁ ⊔ B₁ and M₂.pairs = A₂ ⊔ B₂.
  have hM₁_split :
      ∑ p ∈ M₁.pairs, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) =
        (∑ p ∈ A₁, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) +
        (∑ p ∈ B₁, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hM₂_split :
      ∑ q ∈ M₂.pairs, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2) =
        (∑ q ∈ A₂, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2)) +
        (∑ q ∈ B₂, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Step 2: Bound the matched-pair sum of `M₁.comp M₂` via A₁ and A₂.
  have hcomp_pairs :
      ∑ p ∈ (M₁.comp M₂).pairs, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₃ p.2) ≤
        (∑ p ∈ A₁, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) +
        (∑ q ∈ A₂, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2)) := by
    have hbij : ∀ p ∈ (M₁.comp M₂).pairs, ∃ w, (p.1, w) ∈ M₁.pairs ∧ (w, p.2) ∈ M₂.pairs := by
      intro p hp
      exact (M₁.mem_comp_pairs_iff M₂ p.1 p.2).mp hp
    choose mid hmid₁ hmid₂ using hbij
    have htri : ∑ p ∈ (M₁.comp M₂).pairs,
          γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₃ p.2) ≤
        ∑ p ∈ (M₁.comp M₂).pairs.attach,
          (γ.cost (optNodeLabelAt T₁ p.1.1) (optNodeLabelAt T₂ (mid p.1 p.2)) +
           γ.cost (optNodeLabelAt T₂ (mid p.1 p.2)) (optNodeLabelAt T₃ p.1.2)) := by
      rw [← Finset.sum_attach (M₁.comp M₂).pairs]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact γ.cost_triangle _ _ _
        ((M₁.comp M₂).compatible_of_mem p.2)
        (M₁.compatible_of_mem (hmid₁ p.1 p.2))
        (M₂.compatible_of_mem (hmid₂ p.1 p.2))
    rw [Finset.sum_add_distrib] at htri
    have hsum₁ : ∑ p ∈ (M₁.comp M₂).pairs.attach,
          γ.cost (optNodeLabelAt T₁ p.1.1) (optNodeLabelAt T₂ (mid p.1 p.2)) =
        ∑ p ∈ A₁, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) := by
      refine Finset.sum_bij (fun p _ ↦ (p.1.1, mid p.1 p.2)) ?_ ?_ ?_ ?_
      · intro p _
        refine Finset.mem_filter.mpr ⟨hmid₁ p.1 p.2, Finset.mem_image.mpr
          ⟨(mid p.1 p.2, p.1.2), hmid₂ p.1 p.2, rfl⟩⟩
      · intro p₁ _ p₂ _ heq
        apply Subtype.ext
        have hfst : p₁.1.1 = p₂.1.1 := (Prod.mk.inj heq).1
        have hsnd : p₁.1.2 = p₂.1.2 := ((M₁.comp M₂).one_to_one p₁.1 p₁.2 p₂.1 p₂.2).mp hfst
        exact Prod.ext hfst hsnd
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_image] at hq
        obtain ⟨hq₁, ⟨r, hr₂, hrw⟩⟩ := hq
        have hp : (q.1, r.2) ∈ (M₁.comp M₂).pairs :=
          (M₁.mem_comp_pairs_iff M₂ q.1 r.2).mpr ⟨q.2, hq₁, hrw ▸ hr₂⟩
        refine ⟨⟨(q.1, r.2), hp⟩, Finset.mem_attach _ _, ?_⟩
        have hmeq : mid (q.1, r.2) hp = q.2 :=
          (M₁.one_to_one _ (hmid₁ _ hp) _ hq₁).mp rfl
        exact Prod.ext rfl hmeq
      · intro _ _; rfl
    have hsum₂ : ∑ p ∈ (M₁.comp M₂).pairs.attach,
          γ.cost (optNodeLabelAt T₂ (mid p.1 p.2)) (optNodeLabelAt T₃ p.1.2) =
        ∑ q ∈ A₂, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2) := by
      refine Finset.sum_bij (fun p _ ↦ (mid p.1 p.2, p.1.2)) ?_ ?_ ?_ ?_
      · intro p _
        refine Finset.mem_filter.mpr ⟨hmid₂ p.1 p.2, Finset.mem_image.mpr
          ⟨(p.1.1, mid p.1 p.2), hmid₁ p.1 p.2, rfl⟩⟩
      · intro p₁ _ p₂ _ heq
        apply Subtype.ext
        have hsnd : p₁.1.2 = p₂.1.2 := (Prod.mk.inj heq).2
        have hfst : p₁.1.1 = p₂.1.1 := ((M₁.comp M₂).one_to_one p₁.1 p₁.2 p₂.1 p₂.2).mpr hsnd
        exact Prod.ext hfst hsnd
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_image] at hq
        obtain ⟨hq₂, ⟨r, hr₁, hrw⟩⟩ := hq
        have hp : (r.1, q.2) ∈ (M₁.comp M₂).pairs :=
          (M₁.mem_comp_pairs_iff M₂ r.1 q.2).mpr ⟨q.1, hrw ▸ hr₁, hq₂⟩
        refine ⟨⟨(r.1, q.2), hp⟩, Finset.mem_attach _ _, ?_⟩
        have hmeq : mid (r.1, q.2) hp = q.1 :=
          (M₂.one_to_one _ (hmid₂ _ hp) _ hq₂).mpr rfl
        exact Prod.ext hmeq rfl
      · intro _ _; rfl
    rw [hsum₁, hsum₂] at htri
    exact htri
  -- Step 3: Bound `(M₁.comp M₂).unmatchedLeft`.
  have hunmL_eq : (M₁.comp M₂).unmatchedLeft = M₁.unmatchedLeft ∪ B₁.image Prod.fst := by
    ext v
    simp only [EditMapping.unmatchedLeft, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      B₁, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hnot⟩
      by_cases h1 : ∃ p ∈ M₁.pairs, p.1 = v
      · obtain ⟨⟨v', w⟩, hvw, rfl⟩ := h1
        refine Or.inr ⟨(v', w), ⟨hvw, ?_⟩, rfl⟩
        rintro ⟨⟨w', z⟩, hwz, rfl⟩
        exact hnot ⟨(v', z), (M₁.mem_comp_pairs_iff M₂ v' z).mpr ⟨w', hvw, hwz⟩, rfl⟩
      · exact Or.inl ⟨hv, h1⟩
    · rintro (⟨hv, hnot1⟩ | ⟨⟨v', w⟩, ⟨hvw, hnot2⟩, rfl⟩)
      · refine ⟨hv, ?_⟩
        rintro ⟨⟨v', z⟩, hvz, rfl⟩
        obtain ⟨w, h1, _⟩ := (M₁.mem_comp_pairs_iff M₂ v' z).mp hvz
        exact hnot1 ⟨(v', w), h1, rfl⟩
      · refine ⟨(M₁.mem_positions _ hvw).1, ?_⟩
        rintro ⟨⟨v'', z⟩, hvz, hv_eq⟩
        dsimp only at hv_eq
        subst hv_eq
        obtain ⟨w', h1, h2⟩ := (M₁.mem_comp_pairs_iff M₂ v'' z).mp hvz
        have hw : w' = w := (M₁.one_to_one _ h1 _ hvw).mp rfl
        subst hw
        exact hnot2 ⟨(w', z), h2, rfl⟩
  have hdisjL : Disjoint M₁.unmatchedLeft (B₁.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [EditMapping.unmatchedLeft, Finset.mem_sdiff, Finset.mem_image] at hv1
    rw [Finset.mem_image] at hv2
    obtain ⟨p, hp, rfl⟩ := hv2
    exact hv1.2 ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
  have hcomp_unmL :
      ∑ v ∈ (M₁.comp M₂).unmatchedLeft, γ.cost (optNodeLabelAt T₁ v) none ≤
        (∑ v ∈ M₁.unmatchedLeft, γ.cost (optNodeLabelAt T₁ v) none) +
        (∑ p ∈ B₁, γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2)) +
        (∑ w ∈ M₂.unmatchedLeft, γ.cost (optNodeLabelAt T₂ w) none) := by
    rw [hunmL_eq, Finset.sum_union hdisjL]
    have hB₁_inj : Set.InjOn Prod.fst (B₁ : Set (List ℕ × List ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (Finset.mem_filter.mp hp₁).1
      have h2 := (Finset.mem_filter.mp hp₂).1
      exact Prod.ext hfst ((M₁.one_to_one p₁ h1 p₂ h2).mp hfst)
    rw [Finset.sum_image hB₁_inj]
    have htriB₁ : ∑ p ∈ B₁, γ.cost (optNodeLabelAt T₁ p.1) none ≤
        ∑ p ∈ B₁, (γ.cost (optNodeLabelAt T₁ p.1) (optNodeLabelAt T₂ p.2) +
                   γ.cost (optNodeLabelAt T₂ p.2) none) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      exact γ.cost_triangle _ _ _
        (compatible_none_right _)
        (M₁.compatible_of_mem (Finset.mem_filter.mp hp).1)
        (compatible_none_right _)
    rw [Finset.sum_add_distrib] at htriB₁
    have hB₁_snd_sub : B₁.image Prod.snd ⊆ M₂.unmatchedLeft := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      rw [Finset.mem_filter] at hp
      exact Finset.mem_sdiff.mpr ⟨(M₁.mem_positions p hp.1).2, hp.2⟩
    have hB₁_snd_inj : Set.InjOn Prod.snd (B₁ : Set (List ℕ × List ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hsnd
      have h1 := (Finset.mem_filter.mp hp₁).1
      have h2 := (Finset.mem_filter.mp hp₂).1
      exact Prod.ext ((M₁.one_to_one p₁ h1 p₂ h2).mpr hsnd) hsnd
    have hB₁_le_unm : ∑ p ∈ B₁, γ.cost (optNodeLabelAt T₂ p.2) none ≤
        ∑ w ∈ M₂.unmatchedLeft, γ.cost (optNodeLabelAt T₂ w) none := by
      have himg := Finset.sum_image (f := fun w ↦ γ.cost (optNodeLabelAt T₂ w) none) hB₁_snd_inj
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB₁_snd_sub
        fun _ _ _ ↦ γ.cost_nonneg (compatible_none_right _)
    linarith
  -- Step 4: Bound `(M₁.comp M₂).unmatchedRight`.
  have hunmR_eq : (M₁.comp M₂).unmatchedRight = M₂.unmatchedRight ∪ B₂.image Prod.snd := by
    ext z
    simp only [EditMapping.unmatchedRight, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      B₂, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hnot⟩
      by_cases h2 : ∃ q ∈ M₂.pairs, q.2 = z
      · obtain ⟨⟨w, z'⟩, hwz, rfl⟩ := h2
        refine Or.inr ⟨(w, z'), ⟨hwz, ?_⟩, rfl⟩
        rintro ⟨⟨v, w'⟩, hvw, rfl⟩
        exact hnot ⟨(v, z'), (M₁.mem_comp_pairs_iff M₂ v z').mpr ⟨w', hvw, hwz⟩, rfl⟩
      · exact Or.inl ⟨hz, h2⟩
    · rintro (⟨hz, hnot2⟩ | ⟨⟨w, z'⟩, ⟨hwz, hnot1⟩, rfl⟩)
      · refine ⟨hz, ?_⟩
        rintro ⟨⟨v, z'⟩, hvz, rfl⟩
        obtain ⟨w, _, h2⟩ := (M₁.mem_comp_pairs_iff M₂ v z').mp hvz
        exact hnot2 ⟨(w, z'), h2, rfl⟩
      · refine ⟨(M₂.mem_positions _ hwz).2, ?_⟩
        rintro ⟨⟨v, z''⟩, hvz, hz_eq⟩
        dsimp only at hz_eq
        subst hz_eq
        obtain ⟨w', h1, h2⟩ := (M₁.mem_comp_pairs_iff M₂ v z'').mp hvz
        have hw : w' = w := (M₂.one_to_one _ h2 _ hwz).mpr rfl
        subst hw
        exact hnot1 ⟨(v, w'), h1, rfl⟩
  have hdisjR : Disjoint M₂.unmatchedRight (B₂.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [EditMapping.unmatchedRight, Finset.mem_sdiff, Finset.mem_image] at hz1
    rw [Finset.mem_image] at hz2
    obtain ⟨q, hq, rfl⟩ := hz2
    exact hz1.2 ⟨q, (Finset.mem_filter.mp hq).1, rfl⟩
  have hcomp_unmR :
      ∑ z ∈ (M₁.comp M₂).unmatchedRight, γ.cost none (optNodeLabelAt T₃ z) ≤
        (∑ z ∈ M₂.unmatchedRight, γ.cost none (optNodeLabelAt T₃ z)) +
        (∑ w ∈ M₁.unmatchedRight, γ.cost none (optNodeLabelAt T₂ w)) +
        (∑ q ∈ B₂, γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2)) := by
    rw [hunmR_eq, Finset.sum_union hdisjR]
    have hB₂_inj : Set.InjOn Prod.snd (B₂ : Set (List ℕ × List ℕ)) := by
      intro q₁ hq₁ q₂ hq₂ hsnd
      have h1 := (Finset.mem_filter.mp hq₁).1
      have h2 := (Finset.mem_filter.mp hq₂).1
      exact Prod.ext ((M₂.one_to_one q₁ h1 q₂ h2).mpr hsnd) hsnd
    rw [Finset.sum_image hB₂_inj]
    have htriB₂ : ∑ q ∈ B₂, γ.cost none (optNodeLabelAt T₃ q.2) ≤
        ∑ q ∈ B₂, (γ.cost none (optNodeLabelAt T₂ q.1) +
                   γ.cost (optNodeLabelAt T₂ q.1) (optNodeLabelAt T₃ q.2)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      exact γ.cost_triangle _ _ _
        (compatible_none_left _)
        (compatible_none_left _)
        (M₂.compatible_of_mem (Finset.mem_filter.mp hq).1)
    rw [Finset.sum_add_distrib] at htriB₂
    have hB₂_fst_sub : B₂.image Prod.fst ⊆ M₁.unmatchedRight := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      rw [Finset.mem_filter] at hq
      exact Finset.mem_sdiff.mpr ⟨(M₂.mem_positions q hq.1).1, hq.2⟩
    have hB₂_fst_inj : Set.InjOn Prod.fst (B₂ : Set (List ℕ × List ℕ)) := by
      intro q₁ hq₁ q₂ hq₂ hfst
      have h1 := (Finset.mem_filter.mp hq₁).1
      have h2 := (Finset.mem_filter.mp hq₂).1
      exact Prod.ext hfst ((M₂.one_to_one q₁ h1 q₂ h2).mp hfst)
    have hB₂_le_unm : ∑ q ∈ B₂, γ.cost none (optNodeLabelAt T₂ q.1) ≤
        ∑ w ∈ M₁.unmatchedRight, γ.cost none (optNodeLabelAt T₂ w) := by
      have himg := Finset.sum_image (f := fun w ↦ γ.cost none (optNodeLabelAt T₂ w)) hB₂_fst_inj
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB₂_fst_sub
        fun _ _ _ ↦ γ.cost_nonneg (compatible_none_left _)
    linarith
  -- Step 5: Combine all three bounds.
  simp only [EditMapping.cost, hM₁_split, hM₂_split]
  linarith

end MappingAlgebra

end Papers.arxiv_2208_00782
