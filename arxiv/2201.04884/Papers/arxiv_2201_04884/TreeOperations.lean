module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinan Hu, Yuejian Peng, "The Ramsey Number
   for a Forest versus Disjoint Union of Complete Graphs", arXiv:2201.04884,
   https://arxiv.org/abs/2201.04884. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Stretching and Expanding Operations on Finite Trees

This module formalizes the **Stretching** and **Expanding** tree surgery operations on canonical
`SimpleGraph` carriers and proves that any finite tree on `n` vertices can be transformed into any
other tree on `n` vertices by applying a finite sequence of Stretching and Expanding steps,
formalizing Section 1.1 and Section 2.2 of Sinan Hu and Yuejian Peng,
*The Ramsey Number for a Forest versus Disjoint Union of Complete Graphs* (`arXiv:2201.04884v2`).

## Main declarations

- **Leaf-relocation surgery**:
  - `relocateLeaf`, `relocateLeafCongr`, `relocateLeafIsoAttachLeaf`: leaf deletion and
    reattachment on `V`, together with its canonical isomorphism with
    `(G.induce {x : V | x ≠ b}).adjoinLeaf ⟨a, hab⟩`.
  - `isTree_induce_ne_of_isLeaf`, `isTree_relocateLeaf`,
    `isTree_induce_compl_of_subset_leafSet`: leaf-deletion and leaf-relocation tree-preservation
    theorems.
  - `three_le_ncard_leafSet_of_not_iso_pathGraph`, `exists_third_leaf_of_not_iso_pathGraph`:
    non-path finite trees have at least three leaves, supplying an untouched third leaf across
    leaf relocation.
- **Stretching and Expanding operations**:
  - `IsStretchedAt`, `IsStretched`: Stretching a finite tree `T` (`n ≥ 3`) at a leaf `a` by
    relocating another leaf `b ≠ a` to `a`.
  - `IsExpandedAt`, `IsExpanded`: Expanding a finite tree `T` (`n ≥ 4`) at a vertex `u`
    (`2 ≤ d ≤ n - 2`) having one non-leaf neighbor `z₀` and `d - 1` leaf neighbors by relocating
    a leaf `b ∉ N[u]` to `u`.
- **Preservation properties and tree reachability**:
  - `TreeSurgeryStep`, `IsStretchingPreserving`, `IsExpandingPreserving`.
  - `reflTransGen_treeSurgeryStep_of_isTree`,
    `exists_reflTransGen_treeSurgeryStep_iso_of_isTree`: reachability between any two finite trees
    of equal order via Stretching and Expanding.
  - `of_isStretchingPreserving_of_isExpandingPreserving`,
    `of_isStretchingPreserving_of_isExpandingPreserving_iso`: propagation of Stretching- and
    Expanding-preserving properties across finite trees of equal order.
- **Concrete witnesses**:
  - `isExpanded_pathGraph_four_clawGraph_three`,
    `not_isStretched_pathGraph_four_clawGraph_three`,
    `isStretched_clawGraph_three_pathGraph_four`, `not_isExpanded_clawGraph_three`.

## Source correspondence

Corresponds to `HSNPYJ.tex` (`arXiv:2201.04884v2`):
- Section 1.1 (lines 182–188): Stretching (`IsStretchedAt`, `IsStretched`) and Expanding
  (`IsExpandedAt`, `IsExpanded`), built over `relocateLeaf` and `relocateLeafIsoAttachLeaf`.
- Definition 1.3 (`\label{defi}`, lines 190–192): `IsStretchingPreserving`,
  `IsExpandingPreserving`.
- Proposition 1.4 (`\label{remark}`, lines 195–197) and Section 2.2 (lines 426–496):
  `reflTransGen_treeSurgeryStep_of_isTree`, `exists_reflTransGen_treeSurgeryStep_iso_of_isTree`.
- Corollary 1.5 (`\label{111}`, lines 201–203):
  `of_isStretchingPreserving_of_isExpandingPreserving`,
  `of_isStretchingPreserving_of_isExpandingPreserving_iso` (transferring a Stretching- and
  Expanding-preserving property across finite trees of equal order).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_04884

open SimpleGraph

/-! ### 1. Concrete Leaf-Relocation Surgery and Delete-and-Attach Isomorphism -/

section RelocateLeaf
variable {V W : Type*}

/-- Relocate vertex `b` to `a` in `G`: delete all edges incident to `b` in `G` and, when `a ≠ b`,
make `b` adjacent solely to `a`. When `a ≠ b`, this realizes on `V` the operation of deleting `b`
from `G` and adding a new vertex connected solely to `a`. -/
def relocateLeaf (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ≠ b ∧ y ≠ b ∧ G.Adj x y) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hx, hy, hadj⟩ ↦ Or.inl ⟨hy, hx, hadj.symm⟩)
    fun h' ↦ h'.elim (fun ⟨hx, hy⟩ ↦ Or.inr (Or.inr ⟨hy, hx⟩))
      fun ⟨hx, hy⟩ ↦ Or.inr (Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem relocateLeaf_def (G : SimpleGraph V) (a b x y : V) :
    (relocateLeaf G a b).Adj x y ↔
      x ≠ y ∧ ((x ≠ b ∧ y ≠ b ∧ G.Adj x y) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := Iff.rfl
@[simp, grind =] theorem relocateLeaf_adj {G : SimpleGraph V} {a b x y : V} :
    (relocateLeaf G a b).Adj x y ↔
      x ≠ y ∧ ((x ≠ b ∧ y ≠ b ∧ G.Adj x y) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := Iff.rfl
/-- Decidability of adjacency in `relocateLeaf G a b`. -/
instance instDecidableRelRelocateLeafAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (a b : V) : DecidableRel (relocateLeaf G a b).Adj := fun x y ↦
  inferInstanceAs <|
    Decidable (x ≠ y ∧ ((x ≠ b ∧ y ≠ b ∧ G.Adj x y) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)))

/-- Away from `b`, `relocateLeaf G a b` has the exact same edges as `G`. -/
theorem relocateLeaf_adj_of_ne {G : SimpleGraph V} {a b x y : V} (hx : x ≠ b) (hy : y ≠ b) :
    (relocateLeaf G a b).Adj x y ↔ G.Adj x y := by
  rw [relocateLeaf_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ hadj) fun h' ↦
      h'.elim (fun ⟨_, hy'⟩ ↦ (hy hy').elim) fun ⟨hx', _⟩ ↦ (hx hx').elim,
    fun hadj ↦ ⟨hadj.ne, Or.inl ⟨hx, hy, hadj⟩⟩⟩
/-- When `a ≠ b`, the relocated vertex `b` is adjacent on the right solely to `a`. -/
theorem relocateLeaf_adj_right {G : SimpleGraph V} {a b x : V} (hab : a ≠ b) :
    (relocateLeaf G a b).Adj x b ↔ x = a := by
  rw [relocateLeaf_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ h.elim (fun ⟨_, hbb, _⟩ ↦ (hbb rfl).elim) fun h' ↦
    h'.elim (fun ⟨hxa, _⟩ ↦ hxa) fun ⟨hxb, _⟩ ↦ (hne hxb).elim, ?_⟩
  rintro rfl
  exact ⟨hab, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
/-- When `a ≠ b`, the relocated vertex `b` is adjacent on the left solely to `a`. -/
theorem relocateLeaf_adj_left {G : SimpleGraph V} {a b y : V} (hab : a ≠ b) :
    (relocateLeaf G a b).Adj b y ↔ y = a := by
  rw [adj_comm, relocateLeaf_adj_right hab]
@[simp] theorem induce_ne_relocateLeaf (G : SimpleGraph V) (a b : V) :
    (relocateLeaf G a b).induce {x : V | x ≠ b} = G.induce {x : V | x ≠ b} := by
  ext x y; exact relocateLeaf_adj_of_ne x.2 y.2

/-- In `relocateLeaf G a b` with `a ≠ b`, the neighborhood of `b` is `{a}`. -/
theorem neighborSet_relocateLeaf_self (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (relocateLeaf G a b).neighborSet b = {a} := by
  ext y; rw [mem_neighborSet, relocateLeaf_adj_left hab, Set.mem_singleton_iff]
/-- In `relocateLeaf G a b` with `a ≠ b`, the relocated vertex `b` is a leaf. -/
theorem isLeaf_relocateLeaf_self (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (relocateLeaf G a b).IsLeaf b :=
  isLeaf_iff_exists_neighborSet_eq_singleton.mpr ⟨a, neighborSet_relocateLeaf_self G hab⟩
/-- In `relocateLeaf G a b` (`a ≠ b`), the neighborhood of `a` is
`insert b (G.neighborSet a \ {b})`. -/
theorem neighborSet_relocateLeaf_target (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (relocateLeaf G a b).neighborSet a = insert b (G.neighborSet a \ {b}) := by
  ext y; by_cases hyb : y = b
  · subst hyb; rw [mem_neighborSet, relocateLeaf_adj_right hab]; simp
  · rw [mem_neighborSet, relocateLeaf_adj_of_ne hab hyb]; simp [hyb, mem_neighborSet]
/-- For `x ≠ a` and `x ≠ b`, `(relocateLeaf G a b).neighborSet x = G.neighborSet x \ {b}`. -/
theorem neighborSet_relocateLeaf_of_ne (G : SimpleGraph V) {a b x : V} (hxa : x ≠ a)
    (hxb : x ≠ b) : (relocateLeaf G a b).neighborSet x = G.neighborSet x \ {b} := by
  ext y; by_cases hyb : y = b
  · subst hyb
    refine iff_of_false (fun h ↦ ?_) (fun h ↦ h.2 rfl)
    rcases h.2 with ⟨_, hbb, _⟩ | ⟨hxa', _⟩ | ⟨hxb', _⟩
    · exact hbb rfl
    · exact hxa hxa'
    · exact hxb hxb'
  · rw [mem_neighborSet, relocateLeaf_adj_of_ne hxb hyb]; simp [hyb, mem_neighborSet]
/-- Any leaf `c` of `G` distinct from `a` and `b` and non-adjacent to `b` remains a leaf in
`relocateLeaf G a b`. -/
theorem isLeaf_relocateLeaf_of_ne {G : SimpleGraph V} {a b c : V} (hc : G.IsLeaf c) (hca : c ≠ a)
    (hcb : c ≠ b) (hnot : ¬ G.Adj c b) : (relocateLeaf G a b).IsLeaf c := by
  rw [isLeaf_iff_exists_neighborSet_eq_singleton] at hc ⊢
  obtain ⟨w, hw⟩ := hc; refine ⟨w, ?_⟩
  rw [neighborSet_relocateLeaf_of_ne G hca hcb, sdiff_eq_left.mpr
    (Set.disjoint_singleton_right.mpr hnot), hw]

/-- Graph isomorphism congruence for `relocateLeaf`. -/
def relocateLeafCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (a b : V) :
    relocateLeaf G a b ≃g relocateLeaf H (e a) (e b) where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp [relocateLeaf_adj, e.injective.ne_iff, e.injective.eq_iff, e.map_rel_iff]
@[simp] theorem relocateLeafCongr_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a b x : V) : relocateLeafCongr e a b x = e x := by
  simp [relocateLeafCongr]
@[simp] theorem relocateLeafCongr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : V) (y : W) : (relocateLeafCongr e a b).symm y = e.symm y := by
  simp only [relocateLeafCongr]; rfl

/-- Canonical isomorphism identifying `relocateLeaf G a b` (`a ≠ b`) with the graph obtained by
deleting `b` (`G.induce {x : V | x ≠ b}`) and attaching a fresh leaf `none` to `⟨a, hab⟩`. -/
noncomputable def relocateLeafIsoAttachLeaf (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    relocateLeaf G a b ≃g (G.induce {x : V | x ≠ b}).adjoinLeaf ⟨a, hab⟩ := by
  classical
  refine
    { toFun := fun x ↦ if hx : x = b then none else some ⟨x, hx⟩
      invFun := fun | none => b | some x => x.1
      left_inv := fun x ↦ by by_cases hx : x = b <;> simp [hx]
      right_inv := fun | none => by simp | some ⟨x, hx⟩ => by have hx' : x ≠ b := hx; simp [hx']
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x = b <;> by_cases hy : y = b
  · subst hx hy
    simp only [↓reduceDIte]
    exact iff_of_false (attachLeaf_adj_none_none _ _) (fun h ↦ h.1 rfl)
  · subst hx
    simp only [↓reduceDIte, hy, attachLeaf_adj_none_some, Subtype.ext_iff,
      relocateLeaf_adj_left hab]
  · subst hy
    simp only [hx, ↓reduceDIte, attachLeaf_adj_some_none, Subtype.ext_iff,
      relocateLeaf_adj_right hab]
  · simp only [hx, hy, ↓reduceDIte, attachLeaf_adj_some_some]
    exact (relocateLeaf_adj_of_ne hx hy).symm
@[simp] theorem relocateLeafIsoAttachLeaf_apply_self (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    relocateLeafIsoAttachLeaf G hab b = none := by
  classical simp [relocateLeafIsoAttachLeaf]
@[simp] theorem relocateLeafIsoAttachLeaf_apply_of_ne (G : SimpleGraph V) {a b x : V}
    (hab : a ≠ b) (hx : x ≠ b) : relocateLeafIsoAttachLeaf G hab x = some ⟨x, hx⟩ := by
  classical simp [relocateLeafIsoAttachLeaf, hx]
@[simp] theorem relocateLeafIsoAttachLeaf_symm_apply_none (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) : (relocateLeafIsoAttachLeaf G hab).symm none = b := by
  simp [relocateLeafIsoAttachLeaf]
@[simp] theorem relocateLeafIsoAttachLeaf_symm_apply_some (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (x : {x : V | x ≠ b}) :
    (relocateLeafIsoAttachLeaf G hab).symm (some x) = x.1 := by
  simp [relocateLeafIsoAttachLeaf]

private lemma notMem_uniquePath_support_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree) {x y z : V}
    (hz : T.IsLeaf z) (hzx : z ≠ x) (hzy : z ≠ y) : z ∉ (hT.uniquePath x y).support := by
  intro hmem
  have hpath := hT.uniquePath_isPath x y
  obtain ⟨p₁, p₂, -, -, happ⟩ := hpath.mem_support_iff_exists_append.mp hmem
  have hp₂_ne : ¬ p₂.Nil := Walk.not_nil_of_ne hzy
  have h1 : p₁.penultimate = p₂.snd :=
    hz.eq_of_adj (p₁.adj_penultimate (Walk.not_nil_of_ne hzx.symm)).symm (p₂.adj_snd hp₂_ne)
  have hpm₁ : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have hpm₂ : p₂.snd ∈ p₂.support.tail := by
    rw [← Walk.support_tail_of_not_nil p₂ hp₂_ne]
    exact p₂.tail.start_mem_support
  have happ_s : (hT.uniquePath x y).support = p₁.support ++ p₂.support.tail := by
    rw [happ, Walk.support_append]
  have hnd := List.nodup_append.mp (happ_s ▸ hpath.support_nodup)
  exact hnd.2.2 p₁.penultimate hpm₁ p₂.snd hpm₂ h1

/-- Deleting any leaf `b` from a tree `T` produces a tree on `{x : V | x ≠ b}`. -/
theorem isTree_induce_ne_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree) {b : V} (hb : T.IsLeaf b) :
    (T.induce {x : V | x ≠ b}).IsTree := by
  have ⟨u, hbu, _⟩ := hb
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, hbu.ne'⟩⟩⟩, hT.isAcyclic.induce _⟩
  exact ⟨(hT.uniquePath x.1 y.1).induce {z : V | z ≠ b} fun z hz (hzb : z = b) ↦
    notMem_uniquePath_support_of_isLeaf hT hb (Ne.symm x.2) (Ne.symm y.2) (hzb ▸ hz)⟩

/-- Relocating any leaf `b` of a tree `T` to a vertex `a ≠ b` produces a tree. -/
theorem isTree_relocateLeaf {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (hab : a ≠ b)
    (hb : T.IsLeaf b) : (relocateLeaf T a b).IsTree :=
  (relocateLeafIsoAttachLeaf T hab).isTree_iff.mpr
    (isTree_attachLeaf (isTree_induce_ne_of_isLeaf hT hb) ⟨a, hab⟩)

end RelocateLeaf

/-! ### 2. Structural Leaf Lemmas on Finite Trees -/

section TreeLeafLemmas
variable {V : Type*} {T : SimpleGraph V}

/-- In a finite tree on at least `3` vertices, no two leaves are adjacent. -/
theorem isTree_not_adj_of_isLeaf [Finite V] (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) {u v : V}
    (hu : T.IsLeaf u) (hv : T.IsLeaf v) : ¬ T.Adj u v :=
  hT.connected.not_adj_of_isLeaf_of_isLeaf hcard hu hv

/-- Deleting any subset `L ⊆ T.leafSet` of leaves from a finite tree `T` on at least `3` vertices
leaves a tree on `Lᶜ`. -/
theorem isTree_induce_compl_of_subset_leafSet [Finite V] (hT : T.IsTree) (hcard : 3 ≤ Nat.card V)
    {L : Set V} (hL : L ⊆ T.leafSet) : (T.induce Lᶜ).IsTree := by
  obtain ⟨r, hr⟩ := hT.connected.exists_isNonLeaf hcard
  have hrL : r ∈ Lᶜ := fun hmem ↦ hr.not_isLeaf (hL hmem)
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨r, hrL⟩⟩⟩, hT.isAcyclic.induce _⟩
  refine ⟨(hT.uniquePath x.1 y.1).induce Lᶜ fun z hz ↦ ?_⟩
  by_contra hzL; rw [Set.notMem_compl_iff] at hzL
  exact notMem_uniquePath_support_of_isLeaf hT (hL hzL)
    (fun h ↦ x.2 (by rwa [← h])) (fun h ↦ y.2 (by rwa [← h])) hz

private lemma exists_leaf_in_sector [Finite V] (hT : T.IsTree) {x y : V}
    (hy : hT.IsChild x x y) : ∃ l ∈ hT.sector x y, T.IsLeaf l := by
  cases nonempty_fintype V; classical
  let S : Finset V := Finset.univ.filter fun v ↦ v ∈ hT.sector x y
  have hS : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hT.self_mem_sector x y⟩⟩
  obtain ⟨l, hlS, hl_max⟩ := Finset.exists_max_image S (fun v ↦ T.dist x v) hS
  have hl_sec : l ∈ hT.sector x y := (Finset.mem_filter.mp hlS).2
  have hlx : l ≠ x := fun h ↦ hT.notMem_sector_of_isChild hy (h ▸ hl_sec)
  refine ⟨l, hl_sec, hT.treeParent x l, (hT.adj_treeParent hlx).symm, fun w hlw ↦ ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hlw with hchild | hpar
  · exfalso
    have hw_sec : w ∈ hT.sector x y := hT.isAncestor_trans hl_sec hchild.isAncestor
    have hle := hl_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_sec⟩)
    have hdist := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    omega
  · exact ((hT.isChild_treeParent hlx).unique_parent hpar).symm

/-- Every finite tree admitting a vertex of degree at least `3` has at least `3` leaves. -/
theorem three_le_ncard_leafSet_of_three_le_ncard_neighborSet [Finite V] (hT : T.IsTree)
    {x : V} (hx : 3 ≤ (T.neighborSet x).ncard) : 3 ≤ T.leafSet.ncard := by
  cases nonempty_fintype V; classical
  have hcard_nb : 2 < (T.neighborSet x).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']; omega
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hcard_nb
  rw [Set.mem_toFinset, mem_neighborSet] at hy₁ hy₂ hy₃
  have hc₁ : hT.IsChild x x y₁ := ⟨hy₁, hT.isAncestor_root x y₁⟩
  have hc₂ : hT.IsChild x x y₂ := ⟨hy₂, hT.isAncestor_root x y₂⟩
  have hc₃ : hT.IsChild x x y₃ := ⟨hy₃, hT.isAncestor_root x y₃⟩
  obtain ⟨l₁, hl₁_sec, hl₁⟩ := exists_leaf_in_sector hT hc₁
  obtain ⟨l₂, hl₂_sec, hl₂⟩ := exists_leaf_in_sector hT hc₂
  obtain ⟨l₃, hl₃_sec, hl₃⟩ := exists_leaf_in_sector hT hc₃
  have hne12 : l₁ ≠ l₂ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ h12) hl₁_sec (h ▸ hl₂_sec)
  have hne13 : l₁ ≠ l₃ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₃ h13) hl₁_sec (h ▸ hl₃_sec)
  have hne23 : l₂ ≠ l₃ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₂ hc₃ h23) hl₂_sec (h ▸ hl₃_sec)
  have hsub : ({l₁, l₂, l₃} : Set V) ⊆ T.leafSet := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact hl₁
    · exact (Set.mem_insert_iff.mp hz').elim (fun h ↦ h ▸ hl₂)
        fun h ↦ Set.mem_singleton_iff.mp h ▸ hl₃
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hnot1 : l₁ ∉ ({l₂, l₃} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne12, hne13⟩
  rwa [Set.ncard_insert_of_notMem hnot1 (Set.toFinite _), Set.ncard_pair hne23] at hle

/-- Every finite tree `T` not isomorphic to `pathGraph (Nat.card V)` has at least `3` leaves. -/
theorem three_le_ncard_leafSet_of_not_iso_pathGraph [Finite V] (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Nat.card V))) : 3 ≤ T.leafSet.ncard := by
  cases nonempty_fintype V; classical
  have hex : ∃ x : V, 3 ≤ (T.neighborSet x).ncard := by
    by_contra hle; push Not at hle
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by
      rw [← ncard_neighborSet]; have := hle x; omega
    rw [Nat.card_eq_fintype_card] at hnp
    exact hnp ⟨e⟩
  obtain ⟨x, hx⟩ := hex
  exact three_le_ncard_leafSet_of_three_le_ncard_neighborSet hT hx

/-- In any non-path finite tree `T` with a vertex `a` and a leaf `b ≠ a`, there exists a leaf `c`
of `T` distinct from `a` and `b` that remains a leaf in `relocateLeaf T a b`. -/
theorem exists_third_leaf_of_not_iso_pathGraph [Finite V] (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Nat.card V))) {a b : V} (hb : T.IsLeaf b) (hab : a ≠ b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ T.IsLeaf c ∧ (relocateLeaf T a b).IsLeaf c := by
  have h3l : 3 ≤ T.leafSet.ncard := three_le_ncard_leafSet_of_not_iso_pathGraph hT hnp
  have hcard : 3 ≤ Nat.card V := by
    have hle := Set.ncard_le_ncard (Set.subset_univ T.leafSet) (Set.toFinite _)
    rw [Set.ncard_univ] at hle; omega
  have hlt : ({a, b} : Set V).ncard < T.leafSet.ncard := by rw [Set.ncard_pair hab]; omega
  obtain ⟨c, hcL, hcab⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
  exact ⟨c, hcab.1, hcab.2, hcL,
    isLeaf_relocateLeaf_of_ne hcL hcab.1 hcab.2 (isTree_not_adj_of_isLeaf hT hcard hcL hb)⟩

end TreeLeafLemmas

/-! ### 3. Stretching and Expanding Operations -/

section StretchAndExpand
variable {V V' W W' : Type*}

/-- `T'` is obtained by **Stretching** a finite tree `T` (`3 ≤ Nat.card V`) at a leaf `a`:
deleting a leaf `b ≠ a` of `T` and adding a new vertex connected solely to `a`. -/
def IsStretchedAt (T : SimpleGraph V) (a : V) (T' : SimpleGraph V') : Prop :=
  3 ≤ Nat.card V ∧ T.IsTree ∧ T.IsLeaf a ∧
    ∃ b : V, b ≠ a ∧ T.IsLeaf b ∧ Nonempty (T' ≃g relocateLeaf T a b)
theorem isStretchedAt_def (T : SimpleGraph V) (a : V) (T' : SimpleGraph V') :
    IsStretchedAt T a T' ↔
      3 ≤ Nat.card V ∧ T.IsTree ∧ T.IsLeaf a ∧
        ∃ b : V, b ≠ a ∧ T.IsLeaf b ∧ Nonempty (T' ≃g relocateLeaf T a b) := Iff.rfl
@[simp, grind =] theorem isStretchedAt_iff {T : SimpleGraph V} {a : V} {T' : SimpleGraph V'} :
    IsStretchedAt T a T' ↔
      3 ≤ Nat.card V ∧ T.IsTree ∧ T.IsLeaf a ∧
        ∃ b : V, b ≠ a ∧ T.IsLeaf b ∧ Nonempty (T' ≃g relocateLeaf T a b) := Iff.rfl

/-- `T'` is obtained by **Stretching** `T` at some leaf `a` of `T`. -/
def IsStretched (T : SimpleGraph V) (T' : SimpleGraph V') : Prop :=
  ∃ a : V, IsStretchedAt T a T'
theorem isStretched_def (T : SimpleGraph V) (T' : SimpleGraph V') :
    IsStretched T T' ↔ ∃ a : V, IsStretchedAt T a T' := Iff.rfl
@[simp, grind =] theorem isStretched_iff {T : SimpleGraph V} {T' : SimpleGraph V'} :
    IsStretched T T' ↔ ∃ a : V, IsStretchedAt T a T' := Iff.rfl

/-- The source graph of `IsStretchedAt` is a tree. -/
theorem IsStretchedAt.isTree_left {T : SimpleGraph V} {a : V} {T' : SimpleGraph V'}
    (h : IsStretchedAt T a T') : T.IsTree := h.2.1
/-- The target graph of `IsStretchedAt` is a tree. -/
theorem IsStretchedAt.isTree_right {T : SimpleGraph V} {a : V} {T' : SimpleGraph V'}
    (h : IsStretchedAt T a T') : T'.IsTree :=
  let ⟨_, hT, _, _, hba, hb, ⟨e⟩⟩ := h; e.isTree_iff.mpr (isTree_relocateLeaf hT hba.symm hb)
/-- `IsStretchedAt` preserves vertex cardinality (`Nat.card V' = Nat.card V`). -/
theorem IsStretchedAt.card_eq {T : SimpleGraph V} {a : V} {T' : SimpleGraph V'}
    (h : IsStretchedAt T a T') : Nat.card V' = Nat.card V :=
  let ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h; Nat.card_congr e.toEquiv
/-- The source graph of `IsStretched` is a tree. -/
theorem IsStretched.isTree_left {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsStretched T T') : T.IsTree := let ⟨_, ha⟩ := h; ha.isTree_left
/-- The target graph of `IsStretched` is a tree. -/
theorem IsStretched.isTree_right {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsStretched T T') : T'.IsTree := let ⟨_, ha⟩ := h; ha.isTree_right
/-- `IsStretched` preserves vertex cardinality (`Nat.card V' = Nat.card V`). -/
theorem IsStretched.card_eq {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsStretched T T') : Nat.card V' = Nat.card V := let ⟨_, ha⟩ := h; ha.card_eq

/-- Graph isomorphisms preserve `IsStretchedAt`. -/
theorem isStretchedAt_iff_of_iso {T : SimpleGraph V} {G : SimpleGraph W} {T' : SimpleGraph V'}
    {G' : SimpleGraph W'} (e : T ≃g G) (e' : T' ≃g G') (a : V) :
    IsStretchedAt T a T' ↔ IsStretchedAt G (e a) G' := by
  refine ⟨fun ⟨hc, hT, ha, b, hba, hb, ⟨f⟩⟩ ↦ ?_, fun ⟨hc, hG, ha, b, hba, hb, ⟨f⟩⟩ ↦ ?_⟩
  · exact ⟨Nat.card_congr e.toEquiv.symm ▸ hc, e.isTree_iff.mp hT, (e.isLeaf_iff a).mp ha,
      e b, e.injective.ne hba, (e.isLeaf_iff b).mp hb,
      ⟨e'.symm.trans (f.trans (relocateLeafCongr e a b))⟩⟩
  · refine ⟨Nat.card_congr e.toEquiv ▸ hc, e.isTree_iff.mpr hG, (e.isLeaf_iff a).mpr ha,
      e.symm b, fun h ↦ hba (by rw [← h, e.apply_symm_apply]),
      (e.isLeaf_iff (e.symm b)).mpr (by simpa using hb), ⟨e'.trans (f.trans ?_)⟩⟩
    exact (relocateLeafCongr e.symm (e a) b).trans (by rw [e.symm_apply_apply])
/-- Graph isomorphisms preserve `IsStretched`. -/
theorem isStretched_iff_of_iso {T : SimpleGraph V} {G : SimpleGraph W} {T' : SimpleGraph V'}
    {G' : SimpleGraph W'} (e : T ≃g G) (e' : T' ≃g G') :
    IsStretched T T' ↔ IsStretched G G' :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨e a, (isStretchedAt_iff_of_iso e e' a).mp ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨e.symm a, (isStretchedAt_iff_of_iso e e' (e.symm a)).mpr (by simpa using ha)⟩⟩

private lemma isLeaf_pathGraph_endpoints_or {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi : (pathGraph n).IsLeaf i) : i.1 = 0 ∨ i.1 = n - 1 := by
  rcases i with ⟨iv, hiv⟩
  change iv = 0 ∨ iv = n - 1
  by_contra hmid; push Not at hmid
  have h1 : (pathGraph n).Adj ⟨iv, hiv⟩ ⟨iv - 1, by omega⟩ := by
    rw [pathGraph_adj]; dsimp only; omega
  have h2 : (pathGraph n).Adj ⟨iv, hiv⟩ ⟨iv + 1, by omega⟩ := by
    rw [pathGraph_adj]; dsimp only; omega
  have heq := congrArg Fin.val (hi.eq_of_adj h1 h2); dsimp only at heq; omega

private def relocatePathGraphZeroLastIso {n : ℕ} (hn : 3 ≤ n) :
    relocateLeaf (pathGraph n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ≃g pathGraph n where
  toFun := fun ⟨iv, hiv⟩ ↦ if hi : iv = n - 1 then ⟨0, by omega⟩ else ⟨iv + 1, by omega⟩
  invFun := fun ⟨jv, hjv⟩ ↦ if hj : jv = 0 then ⟨n - 1, by omega⟩ else ⟨jv - 1, by omega⟩
  left_inv := fun ⟨iv, hiv⟩ ↦ by
    ext; by_cases hi : iv = n - 1 <;> simp [hi]
  right_inv := fun ⟨jv, hjv⟩ ↦ by
    ext; by_cases hj : jv = 0
    · simp [hj]
    · have hne : jv - 1 ≠ n - 1 := by omega
      simp only [hj, ↓reduceDIte, hne]; omega
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
    by_cases hx : xv = n - 1 <;> by_cases hy : yv = n - 1
    · simp [hx, hy]
    · simp only [dite_eq_ite, hx, Equiv.coe_fn_mk, ↓reduceDIte, hy, pathGraph_adj, zero_add,
        Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, or_false,
        relocateLeaf_adj, ne_eq, Fin.ext_iff, not_true_eq_false, not_false_eq_true, true_and,
        false_and, false_or, iff_and_self]
      omega
    · simp only [dite_eq_ite, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, pathGraph_adj,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, zero_add, Nat.right_eq_add,
        false_or, relocateLeaf_adj, ne_eq, Fin.ext_iff, not_false_eq_true, not_true_eq_false,
        false_and, and_true, or_false, true_and]
    · simp only [dite_eq_ite, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, pathGraph_adj,
        Nat.add_right_cancel_iff, relocateLeaf_adj, ne_eq, Fin.ext_iff, not_false_eq_true,
        true_and, and_false, false_and, or_self, or_false, iff_and_self]
      omega

/-- Stretching a tree isomorphic to `pathGraph n` yields a tree isomorphic to `pathGraph n`. -/
theorem IsStretched.nonempty_iso_pathGraph {T : SimpleGraph V} {T' : SimpleGraph V'} {n : ℕ}
    (h : IsStretched T T') (hp : Nonempty (T ≃g pathGraph n)) :
    Nonempty (T' ≃g pathGraph n) := by
  obtain ⟨eT⟩ := hp
  obtain ⟨a, hcard, _, ha, b, hba, hb, ⟨e'⟩⟩ := (isStretched_iff_of_iso eT Iso.refl).mp h
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  rcases isLeaf_pathGraph_endpoints_or hcard ha with ha0 | ha1 <;>
    rcases isLeaf_pathGraph_endpoints_or hcard hb with hb0 | hb1
  · exact absurd (Fin.ext (hb0.trans ha0.symm)) hba
  · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
    have hb_eq : b = ⟨n - 1, by omega⟩ := Fin.ext hb1
    rw [ha_eq, hb_eq] at e'
    exact ⟨e'.trans (relocatePathGraphZeroLastIso hcard)⟩
  · have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext ha1
    have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb0
    let rev := TauCeti.pathGraphRevIso n
    have hrev_a : rev a = ⟨0, by omega⟩ := by
      ext; simp only [ha_eq, TauCeti.pathGraphRevIso_apply, Fin.val_rev, rev]; omega
    have hrev_b : rev b = ⟨n - 1, by omega⟩ := by ext; simp [rev, Fin.val_rev, hb_eq]
    have hcongr := relocateLeafCongr rev a b
    rw [hrev_a, hrev_b] at hcongr
    exact ⟨e'.trans (hcongr.trans (relocatePathGraphZeroLastIso hcard))⟩
  · exact absurd (Fin.ext (hb1.trans ha1.symm)) hba

/-- `T'` is obtained by **Expanding** a finite tree `T` (`4 ≤ Nat.card V`) at a vertex `u`:
`u` has `2 ≤ d ≤ n - 2` neighbors consisting of one non-leaf `z₀` and `d - 1` leaves, and `T'` is
obtained by deleting a leaf `b ∉ N[u]` of `T` and adding a new vertex connected solely to `u`. -/
def IsExpandedAt (T : SimpleGraph V) (u : V) (T' : SimpleGraph V') : Prop :=
  4 ≤ Nat.card V ∧ T.IsTree ∧
    2 ≤ (T.neighborSet u).ncard ∧ (T.neighborSet u).ncard ≤ Nat.card V - 2 ∧
    (∃ z₀ : V, T.Adj u z₀ ∧ ¬ T.IsLeaf z₀ ∧ ∀ z : V, T.Adj u z → z ≠ z₀ → T.IsLeaf z) ∧
    ∃ b : V, b ≠ u ∧ ¬ T.Adj u b ∧ T.IsLeaf b ∧ Nonempty (T' ≃g relocateLeaf T u b)
theorem isExpandedAt_def (T : SimpleGraph V) (u : V) (T' : SimpleGraph V') :
    IsExpandedAt T u T' ↔
      4 ≤ Nat.card V ∧ T.IsTree ∧
        2 ≤ (T.neighborSet u).ncard ∧ (T.neighborSet u).ncard ≤ Nat.card V - 2 ∧
        (∃ z₀ : V, T.Adj u z₀ ∧ ¬ T.IsLeaf z₀ ∧ ∀ z : V, T.Adj u z → z ≠ z₀ → T.IsLeaf z) ∧
        ∃ b : V, b ≠ u ∧ ¬ T.Adj u b ∧ T.IsLeaf b ∧
          Nonempty (T' ≃g relocateLeaf T u b) := Iff.rfl
@[simp, grind =] theorem isExpandedAt_iff {T : SimpleGraph V} {u : V} {T' : SimpleGraph V'} :
    IsExpandedAt T u T' ↔
      4 ≤ Nat.card V ∧ T.IsTree ∧
        2 ≤ (T.neighborSet u).ncard ∧ (T.neighborSet u).ncard ≤ Nat.card V - 2 ∧
        (∃ z₀ : V, T.Adj u z₀ ∧ ¬ T.IsLeaf z₀ ∧ ∀ z : V, T.Adj u z → z ≠ z₀ → T.IsLeaf z) ∧
        ∃ b : V, b ≠ u ∧ ¬ T.Adj u b ∧ T.IsLeaf b ∧
          Nonempty (T' ≃g relocateLeaf T u b) := Iff.rfl

/-- `T'` is obtained by **Expanding** `T` at some vertex `u` of `T`. -/
def IsExpanded (T : SimpleGraph V) (T' : SimpleGraph V') : Prop :=
  ∃ u : V, IsExpandedAt T u T'
theorem isExpanded_def (T : SimpleGraph V) (T' : SimpleGraph V') :
    IsExpanded T T' ↔ ∃ u : V, IsExpandedAt T u T' := Iff.rfl
@[simp, grind =] theorem isExpanded_iff {T : SimpleGraph V} {T' : SimpleGraph V'} :
    IsExpanded T T' ↔ ∃ u : V, IsExpandedAt T u T' := Iff.rfl

/-- The source graph of `IsExpandedAt` is a tree. -/
theorem IsExpandedAt.isTree_left {T : SimpleGraph V} {u : V} {T' : SimpleGraph V'}
    (h : IsExpandedAt T u T') : T.IsTree := h.2.1
/-- The target graph of `IsExpandedAt` is a tree. -/
theorem IsExpandedAt.isTree_right {T : SimpleGraph V} {u : V} {T' : SimpleGraph V'}
    (h : IsExpandedAt T u T') : T'.IsTree :=
  let ⟨_, hT, _, _, _, _, hbu, _, hb, ⟨e⟩⟩ := h
  e.isTree_iff.mpr (isTree_relocateLeaf hT hbu.symm hb)
/-- `IsExpandedAt` preserves vertex cardinality (`Nat.card V' = Nat.card V`). -/
theorem IsExpandedAt.card_eq {T : SimpleGraph V} {u : V} {T' : SimpleGraph V'}
    (h : IsExpandedAt T u T') : Nat.card V' = Nat.card V :=
  let ⟨_, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := h; Nat.card_congr e.toEquiv
/-- The source graph of `IsExpanded` is a tree. -/
theorem IsExpanded.isTree_left {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsExpanded T T') : T.IsTree := let ⟨_, hu⟩ := h; hu.isTree_left
/-- The target graph of `IsExpanded` is a tree. -/
theorem IsExpanded.isTree_right {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsExpanded T T') : T'.IsTree := let ⟨_, hu⟩ := h; hu.isTree_right
/-- `IsExpanded` preserves vertex cardinality (`Nat.card V' = Nat.card V`). -/
theorem IsExpanded.card_eq {T : SimpleGraph V} {T' : SimpleGraph V'}
    (h : IsExpanded T T') : Nat.card V' = Nat.card V := let ⟨_, hu⟩ := h; hu.card_eq

private lemma ncard_neighborSet_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : (G.neighborSet u).ncard = (H.neighborSet (e u)).ncard := by
  have himg : e '' G.neighborSet u = H.neighborSet (e u) := Set.ext fun y ↦
    ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ e.map_adj_iff.mpr hx,
      fun hy ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `IsExpandedAt`. -/
theorem isExpandedAt_iff_of_iso {T : SimpleGraph V} {G : SimpleGraph W} {T' : SimpleGraph V'}
    {G' : SimpleGraph W'} (e : T ≃g G) (e' : T' ≃g G') (u : V) :
    IsExpandedAt T u T' ↔ IsExpandedAt G (e u) G' := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hnb : (T.neighborSet u).ncard = (G.neighborSet (e u)).ncard :=
    ncard_neighborSet_eq_of_iso e u
  refine ⟨fun ⟨hc, hT, hd1, hd2, ⟨z₀, hz₀, hnl, hall⟩, b, hbu, hnab, hb, ⟨f⟩⟩ ↦ ?_,
    fun ⟨hc, hG, hd1, hd2, ⟨z₀, hz₀, hnl, hall⟩, b, hbu, hnab, hb, ⟨f⟩⟩ ↦ ?_⟩
  · refine ⟨hcard ▸ hc, e.isTree_iff.mp hT, hnb ▸ hd1, hcard ▸ hnb ▸ hd2,
      ⟨e z₀, e.map_adj_iff.mpr hz₀, mt (e.isLeaf_iff z₀).mpr hnl, fun z hz hzne ↦ ?_⟩,
      e b, e.injective.ne hbu, mt e.map_adj_iff.mp hnab, (e.isLeaf_iff b).mp hb,
      ⟨e'.symm.trans (f.trans (relocateLeafCongr e u b))⟩⟩
    have hz' : T.Adj u (e.symm z) := e.map_adj_iff.mp (by simpa using hz)
    simpa using (e.isLeaf_iff (e.symm z)).mp
      (hall (e.symm z) hz' fun h ↦ hzne (by rw [← h, e.apply_symm_apply]))
  · refine ⟨hcard.symm ▸ hc, e.isTree_iff.mpr hG, hnb.symm ▸ hd1, hcard.symm ▸ hnb.symm ▸ hd2,
      ⟨e.symm z₀, e.map_adj_iff.mp (by simpa using hz₀),
        fun hl ↦ hnl (by simpa using (e.isLeaf_iff (e.symm z₀)).mp hl), fun z hz hzne ↦ ?_⟩,
      e.symm b, fun h ↦ hbu (by rw [← h, e.apply_symm_apply]),
      fun hadj ↦ hnab (by simpa using e.map_adj_iff.mpr hadj),
      (e.isLeaf_iff (e.symm b)).mpr (by simpa using hb), ⟨e'.trans (f.trans ?_)⟩⟩
    · exact (e.isLeaf_iff z).mpr (hall (e z) (e.map_adj_iff.mpr hz)
        fun h ↦ hzne (by simpa using congrArg e.symm h))
    · exact (relocateLeafCongr e.symm (e u) b).trans (by rw [e.symm_apply_apply])
/-- Graph isomorphisms preserve `IsExpanded`. -/
theorem isExpanded_iff_of_iso {T : SimpleGraph V} {G : SimpleGraph W} {T' : SimpleGraph V'}
    {G' : SimpleGraph W'} (e : T ≃g G) (e' : T' ≃g G') :
    IsExpanded T T' ↔ IsExpanded G G' :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (isExpandedAt_iff_of_iso e e' u).mp hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨e.symm u, (isExpandedAt_iff_of_iso e e' (e.symm u)).mpr (by simpa using hu)⟩⟩

/-- In an Expanding configuration on `T` at `u` with non-leaf neighbor `z₀` and relocated leaf
`b ∉ N[u]`, the `d` vertices `insert b (T.neighborSet u \ {z₀})` are all leaf neighbors of `u` in
`relocateLeaf T u b` and have exact cardinality `(T.neighborSet u).ncard`. -/
theorem subset_leafNeighbors_relocateLeaf_of_expand [Finite V] {T : SimpleGraph V} {u z₀ b : V}
    (hz₀ : T.Adj u z₀) (hall : ∀ z : V, T.Adj u z → z ≠ z₀ → T.IsLeaf z) (hbu : b ≠ u)
    (hnab : ¬ T.Adj u b) :
    insert b (T.neighborSet u \ {z₀}) ⊆ (relocateLeaf T u b).leafNeighbors u ∧
      (insert b (T.neighborSet u \ {z₀})).ncard = (T.neighborSet u).ncard := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rcases Set.mem_insert_iff.mp hz with rfl | ⟨huz, hzz₀⟩
    · exact ⟨(relocateLeaf_adj_right hbu.symm).mpr rfl, isLeaf_relocateLeaf_self T hbu.symm⟩
    · have hzb : z ≠ b := fun h ↦ hnab (h ▸ huz)
      have hlz : T.IsLeaf z := hall z huz hzz₀
      exact ⟨(relocateLeaf_adj_of_ne hbu.symm hzb).mpr huz,
        isLeaf_relocateLeaf_of_ne hlz (T.ne_of_adj huz.symm) hzb
          fun hzb_adj ↦ hbu (hlz.eq_of_adj hzb_adj huz.symm)⟩
  · have hb_not : b ∉ T.neighborSet u \ {z₀} := fun h ↦ hnab h.1
    rw [Set.ncard_insert_of_notMem hb_not (Set.toFinite _)]
    have hins : insert z₀ (T.neighborSet u \ {z₀}) = T.neighborSet u :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hz₀)
    have hc := Set.ncard_insert_of_notMem (a := z₀) (s := T.neighborSet u \ {z₀})
      (by simp) (Set.toFinite _)
    rw [hins] at hc; omega

end StretchAndExpand

/-! ### 4. Tree Surgery Reachability and Property Preservation -/

section Reachability
variable {V W : Type*}

/-- One-step tree surgery relation on `SimpleGraph V`: either Stretching or Expanding. -/
def TreeSurgeryStep (T T' : SimpleGraph V) : Prop := IsStretched T T' ∨ IsExpanded T T'
theorem treeSurgeryStep_def (T T' : SimpleGraph V) :
    TreeSurgeryStep T T' ↔ IsStretched T T' ∨ IsExpanded T T' := Iff.rfl
@[simp, grind =] theorem treeSurgeryStep_iff {T T' : SimpleGraph V} :
    TreeSurgeryStep T T' ↔ IsStretched T T' ∨ IsExpanded T T' := Iff.rfl
/-- Graph isomorphisms preserve `TreeSurgeryStep`. -/
theorem treeSurgeryStep_iff_of_iso {T₁ T₂ : SimpleGraph V} {G₁ G₂ : SimpleGraph W}
    (e₁ : T₁ ≃g G₁) (e₂ : T₂ ≃g G₂) : TreeSurgeryStep T₁ T₂ ↔ TreeSurgeryStep G₁ G₂ :=
  or_congr (isStretched_iff_of_iso e₁ e₂) (isExpanded_iff_of_iso e₁ e₂)

/-- A property `P : SimpleGraph V → Prop` is **Stretching-preserving** if `P T` implies `P T'`
whenever `IsStretched T T'`. -/
def IsStretchingPreserving (P : SimpleGraph V → Prop) : Prop :=
  ∀ ⦃T T' : SimpleGraph V⦄, IsStretched T T' → P T → P T'
theorem isStretchingPreserving_def (P : SimpleGraph V → Prop) :
    IsStretchingPreserving P ↔ ∀ ⦃T T' : SimpleGraph V⦄, IsStretched T T' → P T → P T' := Iff.rfl
@[simp, grind =] theorem isStretchingPreserving_iff {P : SimpleGraph V → Prop} :
    IsStretchingPreserving P ↔ ∀ ⦃T T' : SimpleGraph V⦄, IsStretched T T' → P T → P T' := Iff.rfl

/-- A property `P : SimpleGraph V → Prop` is **Expanding-preserving** if `P T` implies `P T'`
whenever `IsExpanded T T'`. -/
def IsExpandingPreserving (P : SimpleGraph V → Prop) : Prop :=
  ∀ ⦃T T' : SimpleGraph V⦄, IsExpanded T T' → P T → P T'
theorem isExpandingPreserving_def (P : SimpleGraph V → Prop) :
    IsExpandingPreserving P ↔ ∀ ⦃T T' : SimpleGraph V⦄, IsExpanded T T' → P T → P T' := Iff.rfl
@[simp, grind =] theorem isExpandingPreserving_iff {P : SimpleGraph V → Prop} :
    IsExpandingPreserving P ↔ ∀ ⦃T T' : SimpleGraph V⦄, IsExpanded T T' → P T → P T' := Iff.rfl

/-- Any property that is both Stretching-preserving and Expanding-preserving is preserved along
any finite sequence of `TreeSurgeryStep` transitions. -/
theorem TreeSurgeryStep.of_reflTransGen {P : SimpleGraph V → Prop} {T T' : SimpleGraph V}
    (h : Relation.ReflTransGen TreeSurgeryStep T T') (hstretch : IsStretchingPreserving P)
    (hexpand : IsExpandingPreserving P) (hPT : P T) : P T' := by
  induction h with
  | refl => exact hPT
  | tail _ hstep ih => exact hstep.elim (fun hs ↦ hstretch hs ih) fun he ↦ hexpand he ih

/-! #### Base cases `n ≤ 3` -/

private lemma eq_of_isTree_of_card_le_two [Fintype V] {T T' : SimpleGraph V} (hT : T.IsTree)
    (hT' : T'.IsTree) (hcard : Fintype.card V ≤ 2) : T = T' := by
  classical
  ext x y; by_cases hxy : x = y
  · subst hxy; simp
  · suffices ∀ {G : SimpleGraph V}, G.IsTree → G.Adj x y from ⟨fun _ ↦ this hT', fun _ ↦ this hT⟩
    intro G hG; obtain ⟨p⟩ := hG.connected.preconnected x y
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons _ w _ hxw _ =>
      have hle2 : 2 ≤ Fintype.card V := by
        simpa [Finset.card_pair hxy] using Finset.card_le_univ ({x, y} : Finset V)
      have huniv : ({x, y} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ ((Finset.card_pair hxy).trans (le_antisymm hle2 hcard))
      rcases Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ w) with rfl | hwy
      · exact (G.ne_of_adj hxw rfl).elim
      · rwa [Finset.mem_singleton.mp hwy] at hxw

private lemma reflTransGen_of_card_eq_three [Fintype V] {T T' : SimpleGraph V} (hT : T.IsTree)
    (hT' : T'.IsTree) (hcard : Fintype.card V = 3) :
    Relation.ReflTransGen TreeSurgeryStep T T' := by
  classical
  have hncard : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  obtain ⟨c, hc⟩ := hT.connected.exists_isNonLeaf hncard
  obtain ⟨c', hc'⟩ := hT'.connected.exists_isNonLeaf hncard
  have hstar : ∀ {G : SimpleGraph V} {x : V}, G.IsTree → G.IsNonLeaf x → G = starGraph x := by
    intro G x hG ⟨u, hxu, v, hxv, huv⟩
    have huniv : ({x, u, v} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hxu, G.ne_of_adj hxv]),
        Finset.card_pair huv, hcard]
    refine eq_starGraph_of_isUniversal_of_cliqueFree_three (fun w hwx ↦ ?_)
      hG.isAcyclic.cliqueFree_three
    rcases Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ w) with rfl | hwu
    · exact (hwx rfl).elim
    · exact (Finset.mem_insert.mp hwu).elim (fun h ↦ h ▸ hxu)
        fun h ↦ Finset.mem_singleton.mp h ▸ hxv
  have hTeq : T = starGraph c := hstar hT hc
  have hT'eq : T' = starGraph c' := hstar hT' hc'
  by_cases hcc' : c = c'
  · rw [hTeq, hT'eq, hcc']
  · refine Relation.ReflTransGen.single (Or.inl ⟨c', hncard, hT, ?_⟩)
    have hleaf_star : ∀ w : V, w ≠ c → T.IsLeaf w := fun w hwc ↦ by
      rw [hTeq]
      exact ⟨c, starGraph_center_adj' hwc.symm, fun z hz ↦ (starGraph_adj.mp hz).2.resolve_left hwc⟩
    have hlt : ({c, c'} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair hcc', Finset.card_univ, hcard]; omega
    obtain ⟨b, -, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hbc : b ≠ c := fun h ↦ hb_not (Finset.mem_insert.mpr (Or.inl h))
    have hbc' : b ≠ c' := fun h ↦
      hb_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    refine ⟨hleaf_star c' (Ne.symm hcc'), b, hbc', hleaf_star b hbc, ?_⟩
    have huniv : ({c, c', b} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_insert_of_notMem (by simp [hcc', hbc.symm]),
        Finset.card_pair hbc'.symm, hcard]
    have hrel_eq : relocateLeaf T c' b = T' := by
      rw [hTeq, hT'eq]; ext x y
      have hx : x = c ∨ x = c' ∨ x = b := by
        simpa using (huniv.symm ▸ Finset.mem_univ x : x ∈ ({c, c', b} : Finset V))
      have hy : y = c ∨ y = c' ∨ y = b := by
        simpa using (huniv.symm ▸ Finset.mem_univ y : y ∈ ({c, c', b} : Finset V))
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [relocateLeaf_adj, starGraph_adj, ne_eq] <;> tauto
    exact ⟨hrel_eq ▸ Iso.refl⟩

/-! #### Stage 1 (`n ≥ 3`): Any tree reaches a path graph via Stretching -/

private def liftWalkRelocateLeaf {G : SimpleGraph V} {a b : V} :
    ∀ {x y : V} (p : G.Walk x y), b ∉ p.support → (relocateLeaf G a b).Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons hxy q, hnot =>
    have hxb : _ ≠ b := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hyb : _ ≠ b := fun h ↦ hnot (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    .cons ((relocateLeaf_adj_of_ne hxb hyb).mpr hxy)
      (liftWalkRelocateLeaf q fun h ↦ hnot (List.mem_cons_of_mem _ h))

private lemma support_liftWalkRelocateLeaf {G : SimpleGraph V} {a b x y : V} (p : G.Walk x y)
    (hnot : b ∉ p.support) : (liftWalkRelocateLeaf (a := a) p hnot).support = p.support := by
  induction p with | nil => rfl | cons _ _ ih => simp [liftWalkRelocateLeaf, ih]

private lemma length_liftWalkRelocateLeaf {G : SimpleGraph V} {a b x y : V} (p : G.Walk x y)
    (hnot : b ∉ p.support) : (liftWalkRelocateLeaf (a := a) p hnot).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [liftWalkRelocateLeaf, ih]

private lemma exists_stretch_longer_path_or_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {v w : V} {p : T.Walk v w} (hp : p.IsPath)
    (hmax : ∀ (x y : V) (q : T.Walk x y), q.IsPath → q.length ≤ p.length) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) ∨
      ∃ T₁ : SimpleGraph V, IsStretched T T₁ ∧
        ∃ (v' w' : V) (q : T₁.Walk v' w'), q.IsPath ∧ p.length + 1 ≤ q.length := by
  classical
  by_cases hall : ∀ x : V, x ∈ p.support
  · left
    have hcard_p : p.length + 1 = Fintype.card V := by
      rw [← p.length_support, (hp.isHamiltonian_of_mem hall).length_support]
    have heq : p.edges.toFinset = T.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
      · rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup),
          Walk.length_edges]
        have := hT.card_edgeFinset; omega
    have htop : p.toSubgraph = ⊤ := by
      ext a b
      · simpa using hall a
      · rw [Subgraph.top_adj]
        refine ⟨fun h ↦ h.adj_sub, fun h ↦ Walk.adj_toSubgraph_iff_mem_edges.mpr ?_⟩
        rw [← List.mem_toFinset, heq]; exact mem_edgeFinset.mpr h
    have hiso : p.toSubgraph.coe ≃g T := by rw [htop]; exact Subgraph.topIso
    rw [← hcard_p]; exact ⟨(hp.pathGraphIsoToSubgraph.trans hiso).symm⟩
  · right
    push Not at hall; obtain ⟨x₀, hx₀⟩ := hall
    have hp_pos : 1 ≤ p.length := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne v; obtain ⟨q, hq⟩ := hT.connected.exists_isPath v y
      exact (Nat.succ_le_of_lt (Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hy.symm))).trans
        (hmax v y q hq)
    have hp_ne : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hv_leaf : T.IsLeaf v := by
      refine ⟨p.snd, p.adj_snd hp_ne, fun z hvz ↦ ?_⟩
      have hz_supp : z ∈ p.support := by
        by_contra hz
        have hle := hmax z w (Walk.cons hvz.symm p)
          ((Walk.cons_isPath_iff hvz.symm p).mpr ⟨hp, hz⟩)
        simp at hle
      have h1 : p.takeUntil z hz_supp = Walk.cons hvz Walk.nil :=
        (hT.uniquePath_eq_of_isPath (hp.takeUntil hz_supp)).trans
          (hT.uniquePath_eq_of_isPath
            ((Walk.cons_isPath_iff hvz Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hvz.ne]⟩)).symm
      have happ := Walk.take_spec p hz_supp
      rw [h1, Walk.cons_append] at happ
      simpa using congrArg Walk.snd happ
    let S : Finset V := Finset.univ.filter fun u ↦ u ∉ p.support
    have hS : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
    obtain ⟨b, hbS, hb_max⟩ := Finset.exists_max_image S (fun u ↦ T.dist v u) hS
    have hb_not : b ∉ p.support := (Finset.mem_filter.mp hbS).2
    have hbv : b ≠ v := fun h ↦ hb_not (h ▸ p.start_mem_support)
    have hb_leaf : T.IsLeaf b := by
      refine ⟨hT.treeParent v b, (hT.adj_treeParent hbv).symm, fun y hby ↦ ?_⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hby with hchild | hpar
      · exfalso
        have hy_not : y ∉ p.support := fun hy_supp ↦ by
          have hup : hT.uniquePath v y = p.takeUntil y hy_supp :=
            (hT.uniquePath_eq_of_isPath (hp.takeUntil hy_supp)).symm
          exact hb_not (Walk.support_takeUntil_subset_support p hy_supp (hup ▸ hchild.isAncestor))
        have hle := hb_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_not⟩)
        have hdist := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2; omega
      · exact ((hT.isChild_treeParent hbv).unique_parent hpar).symm
    let T₁ := relocateLeaf T v b
    have hstretch : IsStretched T T₁ :=
      ⟨v, by rw [Nat.card_eq_fintype_card]; exact hcard, hT, hv_leaf, b, hbv, hb_leaf, ⟨Iso.refl⟩⟩
    let p₁ : T₁.Walk v w := liftWalkRelocateLeaf p hb_not
    have hp₁_supp : p₁.support = p.support := support_liftWalkRelocateLeaf p hb_not
    have hp₁_path : p₁.IsPath := Walk.IsPath.mk' (hp₁_supp ▸ hp.support_nodup)
    have hbv_adj : T₁.Adj b v := (relocateLeaf_adj_left hbv.symm).mpr rfl
    let q : T₁.Walk b w := Walk.cons hbv_adj p₁
    have hq_path : q.IsPath :=
      (Walk.cons_isPath_iff hbv_adj p₁).mpr ⟨hp₁_path, hp₁_supp.symm ▸ hb_not⟩
    have hq_len : q.length = p.length + 1 := by simp [q, p₁, length_liftWalkRelocateLeaf]
    exact ⟨T₁, hstretch, b, w, q, hq_path, hq_len.ge⟩

private lemma exists_reflTransGen_iso_pathGraph [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ P : SimpleGraph V,
      Relation.ReflTransGen TreeSurgeryStep T P ∧ Nonempty (P ≃g pathGraph (Fintype.card V)) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  suffices ∀ (k : ℕ) (G : SimpleGraph V), G.IsTree →
      (∀ (x y : V) (p : G.Walk x y), p.IsPath → Fintype.card V - (p.length + 1) ≤ k →
        ∃ P : SimpleGraph V, Relation.ReflTransGen TreeSurgeryStep G P ∧
          Nonempty (P ≃g pathGraph (Fintype.card V))) by
    obtain ⟨v, w, p, hp, _⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
    exact this (Fintype.card V - (p.length + 1)) T hT v w p hp le_rfl
  intro k; induction k with
  | zero =>
    intro G hG x y p hp hk
    obtain ⟨_, _, pmax, hpmax, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
    have hge : p.length ≤ pmax.length := hmax x y p hp
    rcases exists_stretch_longer_path_or_iso_pathGraph hG hcard hpmax hmax with
      hiso | ⟨_, _, _, _, q, hq, hqlen⟩
    · exact ⟨G, .refl, hiso⟩
    · have hq_le : q.length + 1 ≤ Fintype.card V := by
        rw [← q.length_support]; exact hq.support_nodup.length_le_card
      omega
  | succ k ih =>
    intro G hG x y p hp hk
    obtain ⟨_, _, pmax, hpmax, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
    have hge : p.length ≤ pmax.length := hmax x y p hp
    rcases exists_stretch_longer_path_or_iso_pathGraph hG hcard hpmax hmax with
      hiso | ⟨G₁, hs, v', w', q, hq, hqlen⟩
    · exact ⟨G, .refl, hiso⟩
    · obtain ⟨P, hrel, hiso⟩ := ih G₁ hs.isTree_right v' w' q hq (by omega)
      exact ⟨P, Relation.ReflTransGen.head (Or.inl hs) hrel, hiso⟩

/-! #### Stage 2 (`n ≥ 4`): Path reaches any star via Expanding across brooms -/

private def broomGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y :=
    (x.1 ≤ n - k ∧ y.1 ≤ n - k ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
      (x ≠ y ∧ ((x.1 = 1 ∧ n - k < y.1) ∨ (y.1 = 1 ∧ n - k < x.1)))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy, hs⟩ ↦ Or.inl ⟨hy, hx, hs.symm⟩)
    (fun ⟨hne, hs⟩ ↦ Or.inr ⟨hne.symm, hs.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, hs⟩ ↦ by omega) (fun ⟨hne, _⟩ ↦ hne rfl)⟩

private lemma broomGraph_adj {n k : ℕ} {x y : Fin n} :
    (broomGraph n k).Adj x y ↔
      (x.1 ≤ n - k ∧ y.1 ≤ n - k ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨
        (x ≠ y ∧ ((x.1 = 1 ∧ n - k < y.1) ∨ (y.1 = 1 ∧ n - k < x.1))) := Iff.rfl

private lemma broomGraph_one_eq_pathGraph (n : ℕ) : broomGraph n 1 = pathGraph n := by
  ext ⟨xv, hxv⟩ ⟨yv, hyv⟩; simp only [broomGraph_adj, pathGraph_adj, ne_eq, Fin.ext_iff]; omega

private lemma broomGraph_sub_two_eq_starGraph {n : ℕ} (hn : 4 ≤ n) :
    broomGraph n (n - 2) = starGraph ⟨1, by omega⟩ := by
  ext ⟨xv, hxv⟩ ⟨yv, hyv⟩; simp only [broomGraph_adj, starGraph_adj, ne_eq, Fin.ext_iff]; omega

private lemma relocateLeaf_broomGraph_eq {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3) :
    relocateLeaf (broomGraph n k) ⟨1, by omega⟩ ⟨n - k, by omega⟩ = broomGraph n (k + 1) := by
  ext ⟨xv, hxv⟩ ⟨yv, hyv⟩; simp only [relocateLeaf_adj, broomGraph_adj, ne_eq, Fin.ext_iff]; omega

private lemma isExpanded_broomGraph_succ {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3)
    (htree : (broomGraph n k).IsTree) :
    IsExpanded (broomGraph n k) (broomGraph n (k + 1)) := by
  have h0lt : 0 < n := by omega
  have h1lt : 1 < n := by omega
  have h2lt : 2 < n := by omega
  have hblt : n - k < n := by omega
  have hncard_u : ((broomGraph n k).neighborSet ⟨1, h1lt⟩).ncard = k + 1 := by
    have hnb : (broomGraph n k).neighborSet ⟨1, h1lt⟩ =
        insert ⟨0, h0lt⟩ (insert ⟨2, h2lt⟩ {y : Fin n | n - k < y.1}) := by
      ext ⟨yv, hyv⟩
      simp only [mem_neighborSet, broomGraph_adj, Nat.reduceAdd, Nat.add_eq_right, ne_eq,
        Fin.ext_iff, true_and, Order.lt_one_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
      omega
    have hgt : ({y : Fin n | n - k < y.1}).ncard = k - 1 := by
      have himg : (fun i : Fin (k - 1) ↦ (⟨n - k + 1 + i.1, by omega⟩ : Fin n)) '' Set.univ =
          {y : Fin n | n - k < y.1} := by
        ext ⟨yv, hyv⟩
        simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, Fin.ext_iff]
        exact ⟨fun ⟨⟨iv, hiv⟩, hi⟩ ↦ by dsimp only at hi; omega,
          fun hy ↦ ⟨⟨yv - (n - k + 1), by omega⟩, by dsimp only; omega⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ (fun i j h ↦ by
        have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hn0 : (⟨0, h0lt⟩ : Fin n) ∉ insert (⟨2, h2lt⟩ : Fin n) {y : Fin n | n - k < y.1} := by
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Fin.ext_iff]; omega
    have hn2 : (⟨2, h2lt⟩ : Fin n) ∉ {y : Fin n | n - k < y.1} := by
      simp only [Set.mem_ofPred_eq]; omega
    rw [hnb, Set.ncard_insert_of_notMem hn0 (Set.toFinite _),
      Set.ncard_insert_of_notMem hn2 (Set.toFinite _), hgt]; omega
  refine ⟨⟨1, h1lt⟩, ?_, htree, ?_, ?_, ⟨⟨2, h2lt⟩, ?_, ?_, ?_⟩,
    ⟨n - k, hblt⟩, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn
  · rw [hncard_u]; omega
  · rw [hncard_u, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, Or.inl rfl⟩
  · intro hl
    have h1 : (broomGraph n k).Adj ⟨2, h2lt⟩ ⟨1, h1lt⟩ :=
      Or.inl ⟨by dsimp only; omega, by dsimp only; omega, Or.inr rfl⟩
    have h2 : (broomGraph n k).Adj ⟨2, h2lt⟩ ⟨3, by omega⟩ :=
      Or.inl ⟨by dsimp only; omega, by dsimp only; omega, Or.inl rfl⟩
    have heq := congrArg Fin.val (hl.eq_of_adj h1 h2); simp at heq
  · rintro ⟨zv, hzv⟩ huz hzz₀
    refine ⟨⟨1, h1lt⟩, huz.symm, fun ⟨wv, hwv⟩ hzw ↦ Fin.ext ?_⟩
    have hne2 : zv ≠ 2 := fun h ↦ hzz₀ (Fin.ext h)
    simp only [broomGraph_adj, ne_eq, Fin.ext_iff] at huz hzw; dsimp only at huz hzw ⊢; omega
  · simp only [ne_eq, Fin.ext_iff]; omega
  · simp only [broomGraph_adj, ne_eq, Fin.ext_iff]; omega
  · refine ⟨⟨n - k - 1, by omega⟩, ?_, fun ⟨wv, hwv⟩ hbw ↦ Fin.ext ?_⟩
    · simp only [broomGraph_adj, ne_eq, Fin.ext_iff]; omega
    · simp only [broomGraph_adj, ne_eq, Fin.ext_iff] at hbw; dsimp only at hbw ⊢; omega
  · rw [relocateLeaf_broomGraph_eq hn hk1 hk2]; exact ⟨Iso.refl⟩

private lemma transGen_broomGraph {n : ℕ} (hn : 4 ≤ n) :
    Relation.TransGen TreeSurgeryStep (pathGraph n) (starGraph ⟨1, by omega⟩) := by
  suffices ∀ j : ℕ, j ≤ n - 3 →
      (broomGraph n (j + 1)).IsTree ∧
        (j = 0 ∨ Relation.TransGen TreeSurgeryStep (pathGraph n) (broomGraph n (j + 1))) by
    obtain ⟨_, htr⟩ := this (n - 3) le_rfl
    have heq : n - 3 + 1 = n - 2 := by omega
    rw [heq, broomGraph_sub_two_eq_starGraph hn] at htr
    exact htr.resolve_left (by omega)
  intro j; induction j with
  | zero =>
    intro _; rw [broomGraph_one_eq_pathGraph]
    exact ⟨(isCaterpillar_pathGraph (by omega)).isTree, Or.inl rfl⟩
  | succ j ih =>
    intro hj; obtain ⟨htree, hprev⟩ := ih (by omega)
    have hexp := isExpanded_broomGraph_succ hn (by omega) (by omega) htree
    refine ⟨hexp.isTree_right, Or.inr ?_⟩
    rcases hprev with rfl | htr
    · rw [← broomGraph_one_eq_pathGraph]; exact .single (Or.inr hexp)
    · exact .tail htr (Or.inr hexp)

private lemma transGen_iso_transfer (eV : W ≃ V) {G₁ G₂ : SimpleGraph W}
    (h : Relation.TransGen TreeSurgeryStep G₁ G₂) :
    ∀ {T₁ T₂ : SimpleGraph V}, Nonempty (T₁ ≃g G₁) → Nonempty (T₂ ≃g G₂) →
      Relation.TransGen TreeSurgeryStep T₁ T₂ := by
  induction h with
  | single hstep =>
    intro T₁ T₂ ⟨e₁⟩ ⟨e₂⟩; exact .single ((treeSurgeryStep_iff_of_iso e₁ e₂).mpr hstep)
  | @tail Gmid Gend _ hlast ih =>
    intro T₁ T₃ ⟨e₁⟩ ⟨e₃⟩
    let T₂ : SimpleGraph V := Gmid.comap eV.symm
    have e₂ : T₂ ≃g Gmid := { toEquiv := eV.symm, map_rel_iff' := Iff.rfl }
    exact .tail (ih ⟨e₁⟩ ⟨e₂⟩) ((treeSurgeryStep_iff_of_iso e₂ e₃).mpr hlast)

private lemma starGraph_nonempty_iso [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (r : V) (c : W) :
    Nonempty (starGraph r ≃g starGraph c) := by
  classical
  have hsub : Fintype.card {x : V // x ≠ r} = Fintype.card {y : W // y ≠ c} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq, hcard]
  let es := Fintype.equivOfCardEq hsub
  let e : V ≃ W :=
    { toFun := fun x ↦ if hx : x = r then c else (es ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y = c then r else (es.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by by_cases hx : x = r <;> simp [hx, (es _).2]
      right_inv := fun y ↦ by by_cases hy : y = c <;> simp [hy, (es.symm _).2] }
  have hr : ∀ x : V, e x = c ↔ x = r := fun x ↦ by
    dsimp [e]; split_ifs with hx <;> simp [hx, (es _).2]
  have hmap : ∀ {x y : V}, (starGraph c).Adj (e x) (e y) ↔ (starGraph r).Adj x y := fun {x y} ↦ by
    rw [starGraph_adj, starGraph_adj, e.injective.ne_iff, hr, hr]
  exact ⟨{ toEquiv := e, map_rel_iff' := hmap }⟩

private lemma reflTransGen_path_to_starGraph [Fintype V] (hcard : 4 ≤ Fintype.card V)
    {P : SimpleGraph V} (hP : Nonempty (P ≃g pathGraph (Fintype.card V))) (r : V) :
    Relation.ReflTransGen TreeSurgeryStep P (starGraph r) := by
  let n := Fintype.card V
  have hstar : Nonempty (starGraph r ≃g starGraph (⟨1, by omega⟩ : Fin n)) :=
    starGraph_nonempty_iso (Fintype.card_fin n).symm r ⟨1, by omega⟩
  exact (transGen_iso_transfer (Fintype.equivFin V).symm (transGen_broomGraph hcard) hP
    hstar).to_reflTransGen

/-! #### Stage 3 (`n ≥ 4`): Star graph reaches any tree `T'` via hybrid rooted subtrees -/

private def hybridTree (T : SimpleGraph V) (r : V) (S : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ∈ S ∧ y ∈ S ∧ T.Adj x y) ∨ (x = r ∧ y ∉ S) ∨ (y = r ∧ x ∉ S))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hx, hy, hadj⟩ ↦ Or.inl ⟨hy, hx, hadj.symm⟩)
    fun h' ↦ h'.elim (fun ⟨hx, hy⟩ ↦ Or.inr (Or.inr ⟨hx, hy⟩))
      fun ⟨hy, hx⟩ ↦ Or.inr (Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma hybridTree_univ (T : SimpleGraph V) (r : V) : hybridTree T r Set.univ = T := by
  ext x y; simp only [hybridTree, Set.mem_univ, not_true_eq_false, and_false, or_false, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

private lemma hybridTree_root_ball {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    hybridTree T r (insert r (T.neighborSet r)) = starGraph r := by
  classical
  ext x y; simp only [hybridTree, starGraph_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with ⟨hx, hy, hxy⟩ | ⟨hxr, _⟩ | ⟨hyr, _⟩
    · by_contra hnr; push Not at hnr
      exact hT.isAcyclic.cliqueFree_three ({r, x, y} : Finset V)
        (is3Clique_triple_iff.mpr ⟨hx.resolve_left hnr.1, hy.resolve_left hnr.2, hxy⟩)
    · exact Or.inl hxr
    · exact Or.inr hyr
  · rcases h with hxr | hyr
    · subst hxr
      by_cases hy : y ∈ insert x (T.neighborSet x)
      · exact Or.inl ⟨Set.mem_insert x _, hy, hy.resolve_left hne.symm⟩
      · exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · subst hyr
      by_cases hx : x ∈ insert y (T.neighborSet y)
      · exact Or.inl ⟨hx, Set.mem_insert y _, (hx.resolve_left hne).symm⟩
      · exact Or.inr (Or.inr ⟨rfl, hx⟩)

private lemma relocateLeaf_hybridTree_eq {T : SimpleGraph V} (hT : T.IsTree) {r v w : V}
    {S : Set V} (hrS : r ∈ S) (hvS : v ∈ S) (hw_not : w ∉ S)
    (hpar : ∀ z ∈ S, z ≠ r → hT.treeParent r z ∈ S) (hchild : hT.IsChild r v w) :
    relocateLeaf (hybridTree T r S) v w = hybridTree T r (insert w S) := by
  have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hvS)
  have hwr : w ≠ r := fun h ↦ hw_not (h ▸ hrS)
  have huniq_S : ∀ z ∈ S, T.Adj z w ↔ z = v := fun z hzS ↦ by
    refine ⟨fun hzw ↦ ?_, fun hzv ↦ hzv ▸ hchild.adj⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hzw with hc | hp
    · exact hc.unique_parent hchild
    · exact (hw_not (hT.isAncestor_treeParent_of_isChild hp ▸ hpar z hzS hp.ne_root)).elim
  ext x y; by_cases hxw : x = w <;> by_cases hyw : y = w
  · rw [hxw, hyw]; simp [hybridTree]
  · rw [hxw, relocateLeaf_adj_left hvw]
    refine ⟨fun hy ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
    · rw [hy]; exact ⟨hvw.symm, Or.inl ⟨Set.mem_insert w S, Set.mem_insert_of_mem w hvS,
        hchild.adj.symm⟩⟩
    · rcases h with ⟨_, hy, hwy⟩ | ⟨hwr', _⟩ | ⟨_, hw_not'⟩
      · exact (huniq_S y (hy.resolve_left hyw)).mp hwy.symm
      · exact (hwr hwr').elim
      · exact (hw_not' (Set.mem_insert w S)).elim
  · rw [hyw, relocateLeaf_adj_right hvw]
    refine ⟨fun hx ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
    · rw [hx]; exact ⟨hvw, Or.inl ⟨Set.mem_insert_of_mem w hvS, Set.mem_insert w S, hchild.adj⟩⟩
    · rcases h with ⟨hx, _, hxw'⟩ | ⟨_, hw_not'⟩ | ⟨hwr', _⟩
      · exact (huniq_S x (hx.resolve_left hxw)).mp hxw'
      · exact (hw_not' (Set.mem_insert w S)).elim
      · exact (hwr hwr').elim
  · rw [relocateLeaf_adj_of_ne hxw hyw]; simp [hybridTree, hxw, hyw]

private lemma isLeaf_hybridTree_of_notMem {T : SimpleGraph V} {r w : V} {S : Set V} (hrS : r ∈ S)
    (hw : w ∉ S) : (hybridTree T r S).IsLeaf w := by
  have hwr : w ≠ r := fun h ↦ hw (h ▸ hrS)
  refine ⟨r, ⟨hwr, Or.inr (Or.inr ⟨rfl, hw⟩)⟩, fun y hwy ↦ ?_⟩
  rcases hwy.2 with ⟨hwS, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (hw hwS).elim
  · exact (hwr rfl).elim
  · rfl

private lemma not_isLeaf_parent_in_hybridTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} {U : Set V} (hball : insert r (T.neighborSet r) ⊆ U)
    (hpar : ∀ z ∈ U, z ≠ r → hT.treeParent r z ∈ U) (hr_deg : 2 ≤ (T.neighborSet r).ncard)
    (hvU : v ∈ U) (hvr : v ≠ r) :
    ¬ (hybridTree T r U).IsLeaf (hT.treeParent r v) := by
  let p := hT.treeParent r v
  intro hleaf; by_cases hpr : hT.treeParent r v = r
  · obtain ⟨y₁, y₂, hy₁, hy₂, hy12⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < (T.neighborSet r).ncard)
    have ha1 : (hybridTree T r U).Adj r y₁ :=
      ⟨hy₁.ne, Or.inl ⟨hball (Set.mem_insert r _), hball (Set.mem_insert_of_mem r hy₁), hy₁⟩⟩
    have ha2 : (hybridTree T r U).Adj r y₂ :=
      ⟨hy₂.ne, Or.inl ⟨hball (Set.mem_insert r _), hball (Set.mem_insert_of_mem r hy₂), hy₂⟩⟩
    rw [hpr] at hleaf; exact hy12 (hleaf.eq_of_adj ha1 ha2)
  · have hpU : p ∈ U := hpar v hvU hvr
    let gp := hT.treeParent r p
    have hgpU : gp ∈ U := hpar p hpU hpr
    have ha_v : (hybridTree T r U).Adj p v :=
      ⟨(hT.adj_treeParent hvr).ne, Or.inl ⟨hpU, hvU, hT.adj_treeParent hvr⟩⟩
    have ha_gp : (hybridTree T r U).Adj p gp :=
      ⟨(hT.adj_treeParent hpr).symm.ne, Or.inl ⟨hpU, hgpU, (hT.adj_treeParent hpr).symm⟩⟩
    have hne : v ≠ gp := fun heq ↦ by
      have hd1 : T.vertexLength r p + 1 = T.vertexLength r v :=
        hT.vertexLength_treeParent_add_one hvr
      have hd2 : T.vertexLength r gp + 1 = T.vertexLength r p :=
        hT.vertexLength_treeParent_add_one hpr
      rw [heq] at hd1; omega
    exact hne (hleaf.eq_of_adj ha_v ha_gp)

private lemma reflTransGen_attach_children [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 4 ≤ Fintype.card V) {r v : V} {S : Set V}
    (hball : insert r (T.neighborSet r) ⊆ S) (hpar : ∀ z ∈ S, z ≠ r → hT.treeParent r z ∈ S)
    (hr_deg : 2 ≤ (T.neighborSet r).ncard) (hvS : v ∈ S) (hvr : v ≠ r)
    (hdisj : Disjoint (hT.children r v) S) (htreeS : (hybridTree T r S).IsTree) :
    (hybridTree T r (S ∪ hT.children r v)).IsTree ∧
      Relation.ReflTransGen TreeSurgeryStep (hybridTree T r S)
        (hybridTree T r (S ∪ hT.children r v)) := by
  classical
  have hrS : r ∈ S := hball (Set.mem_insert r _)
  let C : Finset V := hT.childrenFinset r v
  suffices ∀ (k : ℕ) (A : Finset V), A ⊆ C → A.card = k →
      (hybridTree T r (S ∪ (A : Set V))).IsTree ∧
        Relation.ReflTransGen TreeSurgeryStep (hybridTree T r S)
          (hybridTree T r (S ∪ (A : Set V))) by
    obtain ⟨ht, hr⟩ := this C.card C Finset.Subset.rfl rfl
    rw [hT.coe_childrenFinset r v] at ht hr; exact ⟨ht, hr⟩
  intro k; induction k with
  | zero =>
    intro A _ hA0; rw [Finset.card_eq_zero.mp hA0, Finset.coe_empty, Set.union_empty]
    exact ⟨htreeS, .refl⟩
  | succ k ih =>
    intro A hAC hAcard
    obtain ⟨w, hwA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let A₀ := A.erase w
    have hA₀_sub : A₀ ⊆ C := (Finset.erase_subset w A).trans hAC
    have hA₀_card : A₀.card = k := by rw [Finset.card_erase_of_mem hwA]; omega
    obtain ⟨htree₀, hrel₀⟩ := ih A₀ hA₀_sub hA₀_card
    let U := S ∪ (A₀ : Set V)
    have hwC : hT.IsChild r v w := hT.mem_childrenFinset_iff.mp (hAC hwA)
    have hw_notS : w ∉ S := Set.disjoint_left.mp hdisj hwC
    have hw_notU : w ∉ U := by simp [U, A₀, hw_notS]
    have hU_eq : insert w U = S ∪ (A : Set V) := by
      ext z; simp only [U, A₀, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_erase]
      by_cases hzw : z = w <;> simp [hzw, hwA]
    have hparU : ∀ z ∈ U, z ≠ r → hT.treeParent r z ∈ U := fun z hz hzr ↦
      hz.elim (fun hzS ↦ Or.inl (hpar z hzS hzr)) fun hzA ↦ by
        rw [hT.isAncestor_treeParent_of_isChild (hT.mem_childrenFinset_iff.mp (hA₀_sub hzA))]
        exact Or.inl hvS
    have hreloc : relocateLeaf (hybridTree T r U) v w = hybridTree T r (S ∪ (A : Set V)) :=
      (relocateLeaf_hybridTree_eq hT (Or.inl hrS) (Or.inl hvS) hw_notU hparU hwC).trans
        (congrArg (hybridTree T r) hU_eq)
    have hw_leaf : (hybridTree T r U).IsLeaf w := isLeaf_hybridTree_of_notMem (Or.inl hrS) hw_notU
    have hvw : v ≠ w := fun h ↦ hw_notU (h ▸ Or.inl hvS)
    have htree₁ : (hybridTree T r (S ∪ (A : Set V))).IsTree :=
      hreloc ▸ isTree_relocateLeaf htree₀ hvw hw_leaf
    have hnb_v : (hybridTree T r U).neighborSet v = insert (hT.treeParent r v) (A₀ : Set V) := by
      ext z; simp only [mem_neighborSet, hybridTree, Set.mem_insert_iff, Finset.mem_coe]
      have hvU : v ∈ U := Or.inl hvS
      refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases hz with ⟨_, hzU, hvz_adj⟩ | ⟨hvr', _⟩ | ⟨_, hv_not⟩
        · rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvz_adj with hc | hp
          · exact Or.inr (hzU.resolve_left fun hzS ↦ Set.disjoint_left.mp hdisj hc hzS)
          · exact Or.inl (hT.isAncestor_treeParent_of_isChild hp).symm
        · exact (hvr hvr').elim
        · exact (hv_not hvU).elim
      · rcases hz with rfl | hzA
        · exact ⟨(hT.adj_treeParent hvr).symm.ne,
            Or.inl ⟨hvU, Or.inl (hpar v hvS hvr), (hT.adj_treeParent hvr).symm⟩⟩
        · have hzC : hT.IsChild r v z := hT.mem_childrenFinset_iff.mp (hA₀_sub hzA)
          exact ⟨hzC.ne, Or.inl ⟨hvU, Or.inr hzA, hzC.adj⟩⟩
    have hp_not_A₀ : hT.treeParent r v ∉ (A₀ : Set V) := fun hpA ↦ by
      have hpC : hT.IsChild r v (hT.treeParent r v) := hT.mem_childrenFinset_iff.mp (hA₀_sub hpA)
      have hd1 := hT.vertexLength_treeParent_add_one hvr
      have hd2 := hpC.vertexLength_eq; omega
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hA₀_emp : (A₀ : Set V) = ∅ := Finset.coe_eq_empty.mpr (Finset.card_eq_zero.mp hA₀_card)
      have hv_leaf : (hybridTree T r U).IsLeaf v :=
        isLeaf_iff_exists_neighborSet_eq_singleton.mpr
          ⟨hT.treeParent r v, by rw [hnb_v, hA₀_emp]; simp⟩
      have hstep : IsStretched (hybridTree T r U) (hybridTree T r (S ∪ (A : Set V))) :=
        ⟨v, by rw [Nat.card_eq_fintype_card]; omega, htree₀, hv_leaf, w, hvw.symm, hw_leaf,
          ⟨hreloc ▸ Iso.refl⟩⟩
      exact ⟨htree₁, .tail hrel₀ (Or.inl hstep)⟩
    · have hcard_nb : ((hybridTree T r U).neighborSet v).ncard = k + 1 := by
        rw [hnb_v, Set.ncard_insert_of_notMem hp_not_A₀ (Set.toFinite _), Set.ncard_coe_finset,
          hA₀_card]
      have hnb_sub_U : (hybridTree T r U).neighborSet v ⊆ U := by
        rw [hnb_v]; exact Set.insert_subset (Or.inl (hpar v hvS hvr)) Set.subset_union_right
      have hcard_nb_ub : ((hybridTree T r U).neighborSet v).ncard ≤ Nat.card V - 2 := by
        have hv_not_nb : v ∉ (hybridTree T r U).neighborSet v := fun h ↦
          (hybridTree T r U).ne_of_adj h rfl
        have hw_not_ins : w ∉ insert v ((hybridTree T r U).neighborSet v) := by
          simp only [Set.mem_insert_iff, not_or]
          exact ⟨hvw.symm, fun h ↦ hw_notU (hnb_sub_U h)⟩
        have hle := Set.ncard_le_ncard
          (Set.subset_univ (insert w (insert v ((hybridTree T r U).neighborSet v))))
          (Set.toFinite _)
        rw [Set.ncard_univ, Set.ncard_insert_of_notMem hw_not_ins (Set.toFinite _),
          Set.ncard_insert_of_notMem hv_not_nb (Set.toFinite _)] at hle; omega
      have hp_adj : (hybridTree T r U).Adj v (hT.treeParent r v) := by
        rw [← mem_neighborSet, hnb_v]; exact Set.mem_insert _ _
      have hp_not_leaf : ¬ (hybridTree T r U).IsLeaf (hT.treeParent r v) :=
        not_isLeaf_parent_in_hybridTree hT (hball.trans Set.subset_union_left) hparU hr_deg
          (Or.inl hvS) hvr
      have hall_leaves : ∀ z : V, (hybridTree T r U).Adj v z → z ≠ hT.treeParent r v →
          (hybridTree T r U).IsLeaf z := by
        intro z hvz hzp
        have hz_mem : z ∈ (hybridTree T r U).neighborSet v := hvz
        rw [hnb_v] at hz_mem
        have hzA₀ : z ∈ A₀ := hz_mem.resolve_left hzp
        have hzC : hT.IsChild r v z := hT.mem_childrenFinset_iff.mp (hA₀_sub hzA₀)
        have hz_notS : z ∉ S := Set.disjoint_left.mp hdisj hzC
        refine ⟨v, hvz.symm, fun y hzy ↦ ?_⟩
        rcases hzy.2 with ⟨_, hyU, hzy_adj⟩ | ⟨hzr, _⟩ | ⟨_, hz_notU⟩
        · rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hzy_adj with hc_yz | hp_yz
          · exfalso; rcases hyU with hyS | hyA₀
            · exact hz_notS (hT.isAncestor_treeParent_of_isChild hc_yz ▸ hpar y hyS hc_yz.ne_root)
            · exact hzC.ne ((hT.mem_childrenFinset_iff.mp (hA₀_sub hyA₀)).unique_parent hc_yz)
          · exact hp_yz.unique_parent hzC
        · exact (hzC.ne_root hzr).elim
        · exact (hz_notU (Or.inr hzA₀)).elim
      have hstep : IsExpanded (hybridTree T r U) (hybridTree T r (S ∪ (A : Set V))) :=
        ⟨v, by rw [Nat.card_eq_fintype_card]; omega, htree₀, by omega, hcard_nb_ub,
          ⟨hT.treeParent r v, hp_adj, hp_not_leaf, hall_leaves⟩,
          w, hvw.symm, fun h ↦ hw_notU (hnb_sub_U h), hw_leaf, ⟨hreloc ▸ Iso.refl⟩⟩
      exact ⟨htree₁, .tail hrel₀ (Or.inr hstep)⟩

private lemma reflTransGen_starGraph_to_tree [Fintype V] {T' : SimpleGraph V} (hT' : T'.IsTree)
    (hcard : 4 ≤ Fintype.card V) {r : V} (hr_deg : 2 ≤ (T'.neighborSet r).ncard) :
    Relation.ReflTransGen TreeSurgeryStep (starGraph r) T' := by
  classical
  suffices ∀ (m : ℕ) (S : Set V),
      insert r (T'.neighborSet r) ⊆ S →
      (∀ z ∈ S, z ≠ r → hT'.treeParent r z ∈ S) →
      (∀ z ∈ S, z ≠ r → hT'.children r z ⊆ S ∨ Disjoint (hT'.children r z) S) →
      (hybridTree T' r S).IsTree →
      Fintype.card V - S.ncard ≤ m →
      Relation.ReflTransGen TreeSurgeryStep (hybridTree T' r S) T' by
    let S₀ : Set V := insert r (T'.neighborSet r)
    have hpar₀ : ∀ z ∈ S₀, z ≠ r → hT'.treeParent r z ∈ S₀ := fun z hz hzr ↦ by
      have hc : hT'.IsChild r r z := ⟨hz.resolve_left hzr, hT'.isAncestor_root r z⟩
      rw [hT'.isAncestor_treeParent_of_isChild hc]; exact Set.mem_insert r _
    have hch₀ : ∀ z ∈ S₀, z ≠ r → hT'.children r z ⊆ S₀ ∨ Disjoint (hT'.children r z) S₀ := by
      intro z hz hzr; right; rw [Set.disjoint_left]; intro y hy hyS₀
      have hdz : T'.dist r z = 1 := dist_eq_one_iff_adj.mpr (hz.resolve_left hzr)
      have hdy : T'.dist r y = 2 := by have := (hT'.isChild_iff_adj_and_dist_eq.mp hy).2; omega
      rcases hyS₀ with rfl | hy_nb
      · simp at hdy
      · have := dist_eq_one_iff_adj.mpr hy_nb; omega
    have htree₀ : (hybridTree T' r S₀).IsTree := by
      rw [hybridTree_root_ball hT' r]; exact isTree_starGraph r
    have h := this (Fintype.card V - S₀.ncard) S₀ Set.Subset.rfl hpar₀ hch₀ htree₀ le_rfl
    rwa [hybridTree_root_ball hT' r] at h
  intro m; induction m with
  | zero =>
    intro S _ _ _ _ hm
    have hle : S.ncard ≤ Fintype.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
    have heq : S = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ S) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    rw [heq, hybridTree_univ]
  | succ m ih =>
    intro S hball hpar hch htreeS hm
    by_cases hSuniv : S = Set.univ
    · rw [hSuniv, hybridTree_univ]
    · have hex_out : (Finset.univ.filter fun x ↦ x ∉ S).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hSuniv (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
        by_contra hx
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      obtain ⟨x, hx_mem, hx_min⟩ :=
        Finset.exists_min_image (Finset.univ.filter fun u ↦ u ∉ S) (fun u ↦ T'.dist r u) hex_out
      have hx_notS : x ∉ S := (Finset.mem_filter.mp hx_mem).2
      have hxr : x ≠ r := fun h ↦ hx_notS (h ▸ hball (Set.mem_insert r _))
      let v := hT'.treeParent r x
      have hvx_child : hT'.IsChild r v x := hT'.isChild_treeParent hxr
      have hdv : T'.dist r v + 1 = T'.dist r x := hvx_child.vertexLength_eq.symm
      have hvS : v ∈ S := by
        by_contra hv_notS
        have hle := hx_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_notS⟩); omega
      have hvr : v ≠ r := fun hvr_eq ↦
        hx_notS (hball (Set.mem_insert_of_mem r (hvr_eq ▸ hvx_child.adj)))
      have hdisj_v : Disjoint (hT'.children r v) S :=
        (hch v hvS hvr).resolve_left fun hsub ↦ hx_notS (hsub hvx_child)
      obtain ⟨htree', hstep_v⟩ := reflTransGen_attach_children hT' hcard hball hpar hr_deg hvS hvr
        hdisj_v htreeS
      let S' := S ∪ hT'.children r v
      have hball' : insert r (T'.neighborSet r) ⊆ S' := hball.trans Set.subset_union_left
      have hpar' : ∀ z ∈ S', z ≠ r → hT'.treeParent r z ∈ S' := fun z hz hzr ↦
        hz.elim (fun hzS ↦ Or.inl (hpar z hzS hzr)) fun hzC ↦
          hT'.isAncestor_treeParent_of_isChild hzC ▸ Or.inl hvS
      have hch' : ∀ z ∈ S', z ≠ r → hT'.children r z ⊆ S' ∨ Disjoint (hT'.children r z) S' := by
        intro z hz hzr; by_cases hzv : z = v
        · subst hzv; exact Or.inl Set.subset_union_right
        · rcases hz with hzS | hzC
          · rcases hch z hzS hzr with hsub | hd
            · exact Or.inl (hsub.trans Set.subset_union_left)
            · exact Or.inr (Set.disjoint_union_right.mpr
                ⟨hd, Set.disjoint_left.mpr fun _ hyz hyv ↦ hzv (hyz.unique_parent hyv)⟩)
          · have hz_notS : z ∉ S := Set.disjoint_left.mp hdisj_v hzC
            exact Or.inr (Set.disjoint_union_right.mpr
              ⟨Set.disjoint_left.mpr fun y hyz hyS ↦
                hz_notS (hT'.isAncestor_treeParent_of_isChild hyz ▸ hpar y hyS hyz.ne_root),
                Set.disjoint_left.mpr fun _ hyz hyv ↦ hzv (hyz.unique_parent hyv)⟩)
      have hlt_ncard : S.ncard < S'.ncard :=
        Set.ncard_lt_ncard ⟨Set.subset_union_left, fun hsub ↦ hx_notS (hsub (Or.inr hvx_child))⟩
          (Set.toFinite _)
      exact hstep_v.trans (ih S' hball' hpar' hch' htree' (by omega))

/-- On any finite vertex type `V`, any tree `T` can be transformed into any tree `T'` by a finite
sequence of Stretching and Expanding steps. -/
theorem reflTransGen_treeSurgeryStep_of_isTree [Finite V] {T T' : SimpleGraph V} (hT : T.IsTree)
    (hT' : T'.IsTree) : Relation.ReflTransGen TreeSurgeryStep T T' := by
  cases nonempty_fintype V
  by_cases h3 : 3 ≤ Nat.card V
  · rcases eq_or_lt_of_le h3 with hcard3 | h4
    · rw [Nat.card_eq_fintype_card] at hcard3
      exact reflTransGen_of_card_eq_three hT hT' hcard3.symm
    · have hcard4 : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨P, hTP, hPiso⟩ := exists_reflTransGen_iso_pathGraph hT (by omega)
      obtain ⟨r, a, ha, b, hb, hab⟩ := hT'.connected.exists_isNonLeaf (by omega)
      have hr_deg : 2 ≤ (T'.neighborSet r).ncard := by
        have hle := Set.ncard_le_ncard (s := {a, b})
          (fun z hz ↦ (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ ha)
            fun h ↦ Set.mem_singleton_iff.mp h ▸ hb) (Set.toFinite _)
        rwa [Set.ncard_pair hab] at hle
      exact hTP.trans ((reflTransGen_path_to_starGraph hcard4 hPiso r).trans
        (reflTransGen_starGraph_to_tree hT' hcard4 hr_deg))
  · rw [Nat.card_eq_fintype_card] at h3
    rw [eq_of_isTree_of_card_le_two hT hT' (by omega)]

/-- Given any two finite trees `T : SimpleGraph V` and `T' : SimpleGraph V'` of equal order
`Nat.card V = Nat.card V'`, `T` reaches an isomorphic copy of `T'` on `V` via `TreeSurgeryStep`. -/
theorem exists_reflTransGen_treeSurgeryStep_iso_of_isTree {V' : Type*} [Finite V] [Finite V']
    {T : SimpleGraph V} {T' : SimpleGraph V'} (hT : T.IsTree) (hT' : T'.IsTree)
    (hcard : Nat.card V = Nat.card V') :
    ∃ T₁ : SimpleGraph V, Relation.ReflTransGen TreeSurgeryStep T T₁ ∧ Nonempty (T₁ ≃g T') := by
  cases nonempty_fintype V; cases nonempty_fintype V'
  have hfc : Fintype.card V = Fintype.card V' := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : V ≃ V' := Fintype.equivOfCardEq hfc
  let T₁ : SimpleGraph V := T'.comap e
  have e_iso : T₁ ≃g T' := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨T₁, reflTransGen_treeSurgeryStep_of_isTree hT (e_iso.isTree_iff.mpr hT'), ⟨e_iso⟩⟩

/-- On a finite vertex type `V`, if a tree `T` satisfies a property `P` that is both
Stretching-preserving and Expanding-preserving, then every tree `T'` on `V` satisfies `P`. -/
theorem of_isStretchingPreserving_of_isExpandingPreserving [Finite V]
    {P : SimpleGraph V → Prop} {T T' : SimpleGraph V} (hT : T.IsTree) (hT' : T'.IsTree)
    (hstretch : IsStretchingPreserving P) (hexpand : IsExpandingPreserving P) (hPT : P T) :
    P T' :=
  TreeSurgeryStep.of_reflTransGen
    (reflTransGen_treeSurgeryStep_of_isTree hT hT') hstretch hexpand hPT

/-- Cross-carrier propagation of an isomorphism-invariant property `P` that is Stretching-preserving
and Expanding-preserving across all finite trees of equal order `Nat.card V₁ = Nat.card V₂`. -/
theorem of_isStretchingPreserving_of_isExpandingPreserving_iso.{u} {V₁ V₂ : Type u}
    [Finite V₁] [Finite V₂] {P : ∀ {U : Type u}, SimpleGraph U → Prop}
    {T : SimpleGraph V₁} {T' : SimpleGraph V₂} (hT : T.IsTree) (hT' : T'.IsTree)
    (hcard : Nat.card V₁ = Nat.card V₂) (hstretch : IsStretchingPreserving (P (U := V₁)))
    (hexpand : IsExpandingPreserving (P (U := V₁)))
    (hiso : ∀ ⦃G₁ : SimpleGraph V₁⦄ ⦃G₂ : SimpleGraph V₂⦄, Nonempty (G₁ ≃g G₂) → P G₁ → P G₂)
    (hPT : P T) : P T' := by
  obtain ⟨T₁, hrel, he⟩ := exists_reflTransGen_treeSurgeryStep_iso_of_isTree hT hT' hcard
  exact hiso he (TreeSurgeryStep.of_reflTransGen hrel hstretch hexpand hPT)

end Reachability

/-! ### 5. Concrete Benchmark Witnesses on `P_4` and `K_{1,3}` -/

section Witnesses

/-- Expanding `pathGraph 4` at internal vertex `1` yields `clawGraph 3`. -/
theorem isExpanded_pathGraph_four_clawGraph_three :
    IsExpanded (pathGraph 4) (clawGraph 3) := by
  have hexp := isExpanded_broomGraph_succ (n := 4) (k := 1) (by decide) (by decide) (by decide)
    (by rw [broomGraph_one_eq_pathGraph]; exact (isCaterpillar_pathGraph (by decide)).isTree)
  rw [broomGraph_one_eq_pathGraph 4,
    show (1 + 1 : ℕ) = 4 - 2 from rfl, broomGraph_sub_two_eq_starGraph (by decide)] at hexp
  obtain ⟨e⟩ := starGraph_nonempty_iso (V := Fin 4) (W := Option (Fin 3)) (by decide) 1 none
  exact (isExpanded_iff_of_iso Iso.refl e).mp hexp

/-- `clawGraph 3` cannot be obtained from `pathGraph 4` in a single `IsStretched` step (since
Stretching any path graph yields a path graph). -/
theorem not_isStretched_pathGraph_four_clawGraph_three :
    ¬ IsStretched (pathGraph 4) (clawGraph 3) := by
  intro hs; obtain ⟨e⟩ := hs.nonempty_iso_pathGraph ⟨Iso.refl⟩
  have hdeg := e.degree_eq none; rw [degree_clawGraph_none] at hdeg
  have hbd : ∀ i : Fin 4, (pathGraph 4).degree i ≤ 2 := by decide
  have hle := hbd (e none); omega

/-- Stretching `clawGraph 3` at leaf `some 0` (relocating `some 2`) yields `pathGraph 4`. -/
theorem isStretched_clawGraph_three_pathGraph_four :
    IsStretched (clawGraph 3) (pathGraph 4) := by
  have hleaf : ∀ i : Fin 3, (clawGraph 3).IsLeaf (some i) := fun i ↦
    ⟨none, clawGraph_adj.mpr ⟨by simp, Or.inr rfl⟩, fun w hw ↦
      (clawGraph_adj.mp hw).2.resolve_left (by simp)⟩
  refine ⟨some 0, by rw [Nat.card_eq_fintype_card]; decide, isTree_clawGraph 3, hleaf 0,
    some 2, by decide, hleaf 2, ?_⟩
  exact ⟨{ toFun := fun | 0 => some 1 | 1 => none | 2 => some 0 | 3 => some 2
           invFun := fun | none => 1 | some 0 => 2 | some 1 => 0 | some 2 => 3
           left_inv := fun i ↦ by fin_cases i <;> rfl
           right_inv := fun | none => rfl | some j => by fin_cases j <;> rfl
           map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }⟩

/-- `clawGraph 3` admits no `IsExpanded` step to any graph, because its center has no non-leaf
neighbor and its leaves have degree `1 < 2`. -/
theorem not_isExpanded_clawGraph_three {W : Type*} (G : SimpleGraph W) :
    ¬ IsExpanded (clawGraph 3) G := by
  rintro ⟨u, _, _, hd2, _, ⟨z₀, huz₀, hnl, _⟩, _⟩
  cases u with
  | none =>
    cases z₀ with
    | none => exact (clawGraph 3).ne_of_adj huz₀ rfl
    | some j =>
      exact hnl ⟨none, clawGraph_adj.mpr ⟨by simp, Or.inr rfl⟩, fun w hw ↦
        (clawGraph_adj.mp hw).2.resolve_left (by simp)⟩
  | some i =>
    have h1 : ((clawGraph 3).neighborSet (some i)).ncard = 1 := by
      rw [ncard_neighborSet, degree_clawGraph_some]
    omega

end Witnesses

end Papers.arxiv_2201_04884
