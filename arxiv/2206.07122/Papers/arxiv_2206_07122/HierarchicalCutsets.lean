module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Order.Partition.Coarsening
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases

/-!
# Hierarchical Structure via Minimal Root-to-Leaf Cutsets

Formalization of hierarchical partition constructions on finite rooted trees from Section 4.1 of
Brian Lucena, *"Loss Functions for Classification using Structured
Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `isAncestor_or_isAncestor_of_isAncestor`, `treeLeaves`, `treeLeaves_def`, `mem_treeLeaves_iff`,
  `exists_leaf_mem_sector`, `treeLeaves_nonempty`, `leafSector`, `leafSector_def`,
  `mem_leafSector_iff`, `leafSector_subset_treeLeaves`, `leafSector_nonempty`, `leafSector_root`,
  `leafSector_subset_of_isAncestor`, `leafSector_of_mem_treeLeaves`.
- `IsLeafCutset`, `isLeafCutset_def`, `IsMinimalLeafCutset`, `isMinimalLeafCutset_def`,
  `isMinimalLeafCutset_iff_isAntichain`, `cutsetPartition`, `parts_cutsetPartition`,
  `card_parts_cutsetPartition`, `cutsetPartition_singleton_root`, `cutsetPartition_leaves`,
  `isMinimalLeafCutset_singleton_root`, `isMinimalLeafCutset_treeLeaves`.
- Concrete 5-vertex branching tree witness: `branchTreeFive`, `isTree_branchTreeFive`,
  `treeLeaves_branchTreeFive_zero`, `exists_cutsetPartition_strict_between`.

## Source correspondence

Corresponds to Section 4.1 of `arXiv:2206.07122v1`:
- Minimal root-to-leaf separating cutsets inducing leaf partitions: `treeLeaves`, `leafSector`,
  `IsLeafCutset`, `IsMinimalLeafCutset`, `isMinimalLeafCutset_iff_isAntichain`, `cutsetPartition`,
  `card_parts_cutsetPartition`, `cutsetPartition_singleton_root`, `cutsetPartition_leaves`.
- Non-degenerate intermediate partition witness: `branchTreeFive`,
  `exists_cutsetPartition_strict_between`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07122

section HierarchicalStructure

noncomputable section

section AncestorDichotomy

variable {V : Type*} {G : SimpleGraph V}

/-- Any two ancestors `u` and `v` of a common vertex `w` in a rooted tree are comparable under
the ancestor relation. -/
theorem isAncestor_or_isAncestor_of_isAncestor (hG : G.IsTree) {o u v w : V}
    (hu : hG.IsAncestor o u w) (hv : hG.IsAncestor o v w) :
    hG.IsAncestor o u v ∨ hG.IsAncestor o v u := by
  have hsupp : u ∈ ((hG.uniquePath o v).append (hG.uniquePath v w)).support := by
    rw [hG.uniquePath_append_of_mem_support hv]
    exact hu
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hsupp with huv | hvw
  · exact Or.inl huv
  · refine Or.inr (hG.isAncestor_iff_dist_add_dist_eq.mpr ?_)
    have hdu := hG.isAncestor_iff_dist_add_dist_eq.mp hu
    have hdv := hG.isAncestor_iff_dist_add_dist_eq.mp hv
    have hdvw := hG.dist_add_dist_eq_of_mem_uniquePath_support hvw
    omega

end AncestorDichotomy

section TreeLeavesAndCutsets

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The finite set of leaves of a finite rooted tree `(G, o)`, consisting of all vertices having
no children relative to the root `o`. -/
def treeLeaves (hG : G.IsTree) (o : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ hG.children o v = ∅

/-- Definitional unfolding of `treeLeaves`. -/
lemma treeLeaves_def (hG : G.IsTree) (o : V) :
    treeLeaves hG o =
      @Finset.filter V (fun v ↦ hG.children o v = ∅) (Classical.decPred _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `treeLeaves`: `v ∈ treeLeaves hG o` if and only if `v` has
no children relative to `o`. -/
@[grind =]
theorem mem_treeLeaves_iff {hG : G.IsTree} {o v : V} :
    v ∈ treeLeaves hG o ↔ hG.children o v = ∅ := by
  classical
  simp [treeLeaves]

/-- Every vertex `u` in a finite rooted tree `(G, o)` has at least one leaf in its sector
`hG.sector o u`. -/
theorem exists_leaf_mem_sector (hG : G.IsTree) (o u : V) :
    ∃ ℓ ∈ treeLeaves hG o, ℓ ∈ hG.sector o u := by
  classical
  let S : Finset V := Finset.univ.filter (· ∈ hG.sector o u)
  have hS_ne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hG.self_mem_sector o u⟩⟩
  obtain ⟨ℓ, hℓS, hmax⟩ := Finset.exists_max_image S (G.vertexLength o) hS_ne
  have hℓ_sec : ℓ ∈ hG.sector o u := (Finset.mem_filter.mp hℓS).2
  refine ⟨ℓ, mem_treeLeaves_iff.mpr ?_, hℓ_sec⟩
  by_contra hne
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hc_child : hG.IsChild o ℓ c := (hG.mem_children_iff).mp hc
  have hc_sec : c ∈ hG.sector o u :=
    hG.mem_sector_iff.mpr (hG.isAncestor_trans (hG.mem_sector_iff.mp hℓ_sec) hc_child.isAncestor)
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_sec⟩
  have hle : G.vertexLength o c ≤ G.vertexLength o ℓ := hmax c hcS
  have hlen : G.vertexLength o c = G.vertexLength o ℓ + 1 := hc_child.vertexLength_eq
  omega

/-- Every finite rooted tree has at least one leaf. -/
theorem treeLeaves_nonempty (hG : G.IsTree) (o : V) : (treeLeaves hG o).Nonempty := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_leaf_mem_sector hG o o
  exact ⟨ℓ, hℓ⟩

/-- The finite set of all leaves reachable from `u` in the finite rooted tree `(G, o)`. -/
def leafSector (hG : G.IsTree) (o u : V) : Finset V := by
  classical
  exact (treeLeaves hG o).filter (hG.IsAncestor o u)

/-- Definitional unfolding of `leafSector`. -/
lemma leafSector_def (hG : G.IsTree) (o u : V) :
    leafSector hG o u =
      @Finset.filter V (hG.IsAncestor o u) (Classical.decPred _) (treeLeaves hG o) := by
  classical
  rfl

/-- Membership characterization for `leafSector`. -/
@[grind =]
theorem mem_leafSector_iff {hG : G.IsTree} {o u ℓ : V} :
    ℓ ∈ leafSector hG o u ↔ ℓ ∈ treeLeaves hG o ∧ hG.IsAncestor o u ℓ := by
  classical
  simp [leafSector]

/-- Every leaf sector `leafSector hG o u` is contained in `treeLeaves hG o`. -/
theorem leafSector_subset_treeLeaves (hG : G.IsTree) (o u : V) :
    leafSector hG o u ⊆ treeLeaves hG o := by
  classical
  exact Finset.filter_subset _ _

/-- Every vertex `u` in a finite rooted tree `(G, o)` has a nonempty leaf sector. -/
theorem leafSector_nonempty (hG : G.IsTree) (o u : V) : (leafSector hG o u).Nonempty := by
  obtain ⟨ℓ, hℓ, hsec⟩ := exists_leaf_mem_sector hG o u
  exact ⟨ℓ, mem_leafSector_iff.mpr ⟨hℓ, hG.mem_sector_iff.mp hsec⟩⟩

/-- The leaf sector of the root `o` consists of all leaves of the tree. -/
@[simp]
theorem leafSector_root (hG : G.IsTree) (o : V) : leafSector hG o o = treeLeaves hG o := by
  ext ℓ
  simp [mem_leafSector_iff]

/-- If `u` is an ancestor of `v`, then every leaf reachable from `v` is reachable from `u`. -/
theorem leafSector_subset_of_isAncestor (hG : G.IsTree) {o u v : V}
    (huv : hG.IsAncestor o u v) : leafSector hG o v ⊆ leafSector hG o u := by
  intro ℓ hℓ
  rw [mem_leafSector_iff] at hℓ ⊢
  exact ⟨hℓ.1, hG.isAncestor_trans huv hℓ.2⟩

/-- A leaf has only itself in its sector, so its leaf sector is the singleton `{ℓ}`. -/
theorem leafSector_of_mem_treeLeaves {hG : G.IsTree} {o ℓ : V} (hℓ : ℓ ∈ treeLeaves hG o) :
    leafSector hG o ℓ = {ℓ} := by
  ext x
  rw [mem_leafSector_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hanc⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne
    have hsec : x ∈ hG.sector o ℓ ∧ x ≠ ℓ := ⟨hG.mem_sector_iff.mpr hanc, hne⟩
    obtain ⟨c, ⟨hc, -⟩, -⟩ := (hG.mem_sector_ne_iff_existsUnique_child).mp hsec
    have hchild : c ∈ hG.children o ℓ := (hG.mem_children_iff).mp hc
    rw [mem_treeLeaves_iff.mp hℓ] at hchild
    exact Set.notMem_empty c hchild
  · subst hx
    exact ⟨hℓ, hG.isAncestor_refl o x⟩

/-- A subset `C : Finset V` is a *leaf cutset* of `(G, o)` if every leaf of the tree has an
ancestor in `C`. -/
def IsLeafCutset (hG : G.IsTree) (o : V) (C : Finset V) : Prop :=
  ∀ ℓ ∈ treeLeaves hG o, ∃ u ∈ C, hG.IsAncestor o u ℓ

/-- Definitional unfolding of `IsLeafCutset`. -/
lemma isLeafCutset_def (hG : G.IsTree) (o : V) (C : Finset V) :
    IsLeafCutset hG o C ↔ ∀ ℓ ∈ treeLeaves hG o, ∃ u ∈ C, hG.IsAncestor o u ℓ :=
  Iff.rfl

/-- A subset `C : Finset V` is a *minimal leaf cutset* of `(G, o)` if it is a leaf cutset and no
proper subset of `C` is a leaf cutset. -/
def IsMinimalLeafCutset (hG : G.IsTree) (o : V) (C : Finset V) : Prop :=
  IsLeafCutset hG o C ∧ ∀ C' ⊂ C, ¬IsLeafCutset hG o C'

/-- Definitional unfolding of `IsMinimalLeafCutset`. -/
lemma isMinimalLeafCutset_def (hG : G.IsTree) (o : V) (C : Finset V) :
    IsMinimalLeafCutset hG o C ↔ IsLeafCutset hG o C ∧ ∀ C' ⊂ C, ¬IsLeafCutset hG o C' :=
  Iff.rfl

/-- A leaf cutset is minimal if and only if no distinct pair of its elements stands in the
ancestor relation (that is, `C` is an antichain under `hG.IsAncestor o`). -/
theorem isMinimalLeafCutset_iff_isAntichain (hG : G.IsTree) (o : V) (C : Finset V) :
    IsMinimalLeafCutset hG o C ↔
      IsLeafCutset hG o C ∧ ∀ u ∈ C, ∀ v ∈ C, hG.IsAncestor o u v → u = v := by
  classical
  constructor
  · rintro ⟨hleaf, hmin⟩
    refine ⟨hleaf, fun u hu v hv huv ↦ ?_⟩
    by_contra hne
    refine hmin (C.erase v) (Finset.erase_ssubset hv) fun ℓ hℓ ↦ ?_
    obtain ⟨w, hwC, hwℓ⟩ := hleaf ℓ hℓ
    by_cases hwv : w = v
    · subst hwv
      exact ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩, hG.isAncestor_trans huv hwℓ⟩
    · exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hwC⟩, hwℓ⟩
  · rintro ⟨hleaf, hanti⟩
    refine ⟨hleaf, fun C' hC' hleaf' ↦ ?_⟩
    obtain ⟨v, hvC, hvC'⟩ := Finset.exists_of_ssubset hC'
    obtain ⟨ℓ, hℓ_mem⟩ := leafSector_nonempty hG o v
    obtain ⟨hℓ_leaf, hvℓ⟩ := mem_leafSector_iff.mp hℓ_mem
    obtain ⟨u, huC', huℓ⟩ := hleaf' ℓ hℓ_leaf
    have huC : u ∈ C := hC'.subset huC'
    rcases isAncestor_or_isAncestor_of_isAncestor hG huℓ hvℓ with huv | hvu
    · exact hvC' ((hanti u huC v hvC huv) ▸ huC')
    · exact hvC' ((hanti v hvC u huC hvu).symm ▸ huC')

private lemma isLeafCutset_of_isMinimal {hG : G.IsTree} {o : V} {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) : IsLeafCutset hG o C :=
  hC.1

private lemma eq_of_mem_isMinimalLeafCutset_of_isAncestor {hG : G.IsTree} {o : V} {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) {u v : V} (hu : u ∈ C) (hv : v ∈ C)
    (huv : hG.IsAncestor o u v) : u = v :=
  ((isMinimalLeafCutset_iff_isAntichain hG o C).mp hC).2 u hu v hv huv

private lemma injOn_leafSector_of_isMinimal {hG : G.IsTree} {o : V} {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) : Set.InjOn (leafSector hG o) (C : Set V) := by
  intro u hu v hv heq
  obtain ⟨ℓ, hℓu⟩ := leafSector_nonempty hG o u
  have hℓv : ℓ ∈ leafSector hG o v := heq ▸ hℓu
  have huℓ := (mem_leafSector_iff.mp hℓu).2
  have hvℓ := (mem_leafSector_iff.mp hℓv).2
  rcases isAncestor_or_isAncestor_of_isAncestor hG huℓ hvℓ with huv | hvu
  · exact eq_of_mem_isMinimalLeafCutset_of_isAncestor hC hu hv huv
  · exact (eq_of_mem_isMinimalLeafCutset_of_isAncestor hC hv hu hvu).symm

end TreeLeavesAndCutsets

section CutsetPartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The partition of `treeLeaves hG o` induced by a minimal leaf cutset `C`, whose blocks are the
leaf sectors `leafSector hG o u` for `u ∈ C`. -/
def cutsetPartition (hG : G.IsTree) (o : V) {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) : Finpartition (treeLeaves hG o) :=
  Finpartition.ofExistsUnique (C.image (leafSector hG o))
    (by
      intro B hB
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
      exact leafSector_subset_treeLeaves hG o u)
    (by
      intro ℓ hℓ
      obtain ⟨u, huC, huℓ⟩ := isLeafCutset_of_isMinimal hC ℓ hℓ
      refine ⟨leafSector hG o u,
        ⟨Finset.mem_image_of_mem _ huC, mem_leafSector_iff.mpr ⟨hℓ, huℓ⟩⟩, ?_⟩
      rintro B ⟨hB_mem, hℓB⟩
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hB_mem
      have hvℓ := (mem_leafSector_iff.mp hℓB).2
      rcases isAncestor_or_isAncestor_of_isAncestor hG hvℓ huℓ with hvu | huv
      · rw [eq_of_mem_isMinimalLeafCutset_of_isAncestor hC hvC huC hvu]
      · rw [eq_of_mem_isMinimalLeafCutset_of_isAncestor hC huC hvC huv])
    (by
      intro hbot
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hbot
      exact (leafSector_nonempty hG o u).ne_empty hu)

/-- Definitional unfolding of the parts of `cutsetPartition`. -/
@[simp, grind =]
theorem parts_cutsetPartition (hG : G.IsTree) (o : V) {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) :
    (cutsetPartition hG o hC).parts = C.image (leafSector hG o) := by
  rfl

/-- The number of blocks in `cutsetPartition hG o hC` equals `C.card`. -/
theorem card_parts_cutsetPartition (hG : G.IsTree) (o : V) {C : Finset V}
    (hC : IsMinimalLeafCutset hG o C) :
    (cutsetPartition hG o hC).parts.card = C.card := by
  rw [parts_cutsetPartition, Finset.card_image_of_injOn (injOn_leafSector_of_isMinimal hC)]

/-- The cutset partition associated with the root cutset `{o}` is the indiscrete partition `⊤`
of `treeLeaves hG o`. -/
theorem cutsetPartition_singleton_root (hG : G.IsTree) (o : V)
    (ho : IsMinimalLeafCutset hG o {o}) :
    cutsetPartition hG o ho = ⊤ := by
  refine Finpartition.eq_top_of_mem_parts ?_
  rw [parts_cutsetPartition, Finset.image_singleton, leafSector_root]
  exact Finset.mem_singleton_self _

/-- The cutset partition associated with the leaf cutset `treeLeaves hG o` is the discrete
singleton partition `⊥` of `treeLeaves hG o`. -/
theorem cutsetPartition_leaves (hG : G.IsTree) (o : V)
    (hL : IsMinimalLeafCutset hG o (treeLeaves hG o)) :
    cutsetPartition hG o hL = ⊥ := by
  ext B
  rw [parts_cutsetPartition, Finpartition.mem_bot_iff, Finset.mem_image]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨ℓ, hℓ, (leafSector_of_mem_treeLeaves hℓ).symm⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨ℓ, hℓ, leafSector_of_mem_treeLeaves hℓ⟩

end CutsetPartition

section ExtremeCutsets

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The singleton root set `{o}` is a minimal leaf cutset of `(G, o)`. -/
theorem isMinimalLeafCutset_singleton_root (hG : G.IsTree) (o : V) :
    IsMinimalLeafCutset hG o {o} := by
  rw [isMinimalLeafCutset_iff_isAntichain]
  refine ⟨fun ℓ _ ↦ ⟨o, Finset.mem_singleton_self o, hG.isAncestor_root o ℓ⟩, ?_⟩
  intro u hu v hv _
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

/-- The full leaf set `treeLeaves hG o` is a minimal leaf cutset of `(G, o)`. -/
theorem isMinimalLeafCutset_treeLeaves (hG : G.IsTree) (o : V) :
    IsMinimalLeafCutset hG o (treeLeaves hG o) := by
  rw [isMinimalLeafCutset_iff_isAntichain]
  refine ⟨fun ℓ hℓ ↦ ⟨ℓ, hℓ, hG.isAncestor_refl o ℓ⟩, ?_⟩
  intro u hu v hv huv
  have hv_sec : v ∈ leafSector hG o u := mem_leafSector_iff.mpr ⟨hv, huv⟩
  rw [leafSector_of_mem_treeLeaves hu, Finset.mem_singleton] at hv_sec
  exact hv_sec.symm

end ExtremeCutsets

end

/-! ### Concrete Branching Tree Witness -/

/-- Five-vertex rooted branching tree on `Fin 5` with root `0`, internal vertex `1`, edges
`0–1`, `0–2`, `1–3`, `1–4`, and leaves `2, 3, 4`. -/
def branchTreeFive : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    ((u = 1 ∨ u = 2) ∧ v = 0) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    ((u = 3 ∨ u = 4) ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ <;>
      rcases h with h | h <;> exact absurd h (by decide)⟩

/-- Adjacency characterization for `branchTreeFive`. -/
@[simp]
lemma branchTreeFive_adj (u v : Fin 5) :
    branchTreeFive.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      ((u = 1 ∨ u = 2) ∧ v = 0) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
      ((u = 3 ∨ u = 4) ∧ v = 1) :=
  Iff.rfl

/-- Decidable adjacency instance for `branchTreeFive`. -/
instance instDecidableRelBranchTreeFiveAdj : DecidableRel branchTreeFive.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    ((u = 1 ∨ u = 2) ∧ v = 0) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    ((u = 3 ∨ u = 4) ∧ v = 1)))

/-- `branchTreeFive` is a tree on `Fin 5`. -/
theorem isTree_branchTreeFive : branchTreeFive.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by decide : branchTreeFive.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : branchTreeFive.Adj 0 2)
    · exact (by decide : branchTreeFive.Adj 0 1).reachable.trans
        (by decide : branchTreeFive.Adj 1 3).reachable
    · exact (by decide : branchTreeFive.Adj 0 1).reachable.trans
        (by decide : branchTreeFive.Adj 1 4).reachable
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    have hcard : branchTreeFive.edgeFinset.card = 4 := by decide
    omega

private lemma uniquePath_branchTreeFive_zero (v : Fin 5) :
    isTree_branchTreeFive.uniquePath 0 v =
      match v with
      | 0 => .nil
      | 1 => .cons (by decide : branchTreeFive.Adj 0 1) .nil
      | 2 => .cons (by decide : branchTreeFive.Adj 0 2) .nil
      | 3 => .cons (by decide : branchTreeFive.Adj 0 1)
          (.cons (by decide : branchTreeFive.Adj 1 3) .nil)
      | 4 => .cons (by decide : branchTreeFive.Adj 0 1)
          (.cons (by decide : branchTreeFive.Adj 1 4) .nil) := by
  fin_cases v
  · exact (isTree_branchTreeFive.uniquePath_eq_of_isPath .nil).symm
  · refine (isTree_branchTreeFive.uniquePath_eq_of_isPath ?_).symm
    exact SimpleGraph.Walk.IsPath.cons .nil (by decide)
  · refine (isTree_branchTreeFive.uniquePath_eq_of_isPath ?_).symm
    exact SimpleGraph.Walk.IsPath.cons .nil (by decide)
  · refine (isTree_branchTreeFive.uniquePath_eq_of_isPath ?_).symm
    exact SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (by decide)) (by decide)
  · refine (isTree_branchTreeFive.uniquePath_eq_of_isPath ?_).symm
    exact SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (by decide)) (by decide)

private lemma isAncestor_branchTreeFive_zero_iff (u v : Fin 5) :
    isTree_branchTreeFive.IsAncestor 0 u v ↔
      u = 0 ∨ u = v ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) := by
  rw [SimpleGraph.IsTree.isAncestor_def]
  fin_cases v <;> rw [uniquePath_branchTreeFive_zero] <;> fin_cases u <;> decide

private lemma children_branchTreeFive_zero (v : Fin 5) :
    isTree_branchTreeFive.children 0 v =
      match v with
      | 0 => {1, 2}
      | 1 => {3, 4}
      | 2 => ∅
      | 3 => ∅
      | 4 => ∅ := by
  ext w
  rw [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.IsTree.isChild_def,
    isAncestor_branchTreeFive_zero_iff]
  fin_cases v <;> fin_cases w <;> decide

/-- The leaf set of `branchTreeFive` rooted at `0` is `{2, 3, 4}`. -/
@[simp]
theorem treeLeaves_branchTreeFive_zero :
    treeLeaves isTree_branchTreeFive 0 = ({2, 3, 4} : Finset (Fin 5)) := by
  ext v
  rw [mem_treeLeaves_iff, children_branchTreeFive_zero]
  fin_cases v <;> simp [(Set.insert_nonempty _ _).ne_empty]

/-- Concrete branching-tree witness exhibiting a minimal leaf cutset `{1, 2}` of
`branchTreeFive` whose induced partition `P` lies strictly between `⊥` and `⊤`. -/
theorem exists_cutsetPartition_strict_between :
    ∃ (C : Finset (Fin 5)) (hC : IsMinimalLeafCutset isTree_branchTreeFive 0 C),
      ⊥ < cutsetPartition isTree_branchTreeFive 0 hC ∧
        cutsetPartition isTree_branchTreeFive 0 hC < ⊤ := by
  let C : Finset (Fin 5) := {1, 2}
  have hC : IsMinimalLeafCutset isTree_branchTreeFive 0 C := by
    rw [isMinimalLeafCutset_iff_isAntichain]
    refine ⟨fun ℓ hℓ ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rw [treeLeaves_branchTreeFive_zero] at hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl
      · exact ⟨2, by decide, (isAncestor_branchTreeFive_zero_iff 2 2).mpr (by decide)⟩
      · exact ⟨1, by decide, (isAncestor_branchTreeFive_zero_iff 1 3).mpr (by decide)⟩
      · exact ⟨1, by decide, (isAncestor_branchTreeFive_zero_iff 1 4).mpr (by decide)⟩
    · rw [isAncestor_branchTreeFive_zero_iff] at huv
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv ⊢
  refine ⟨C, hC, ?_, ?_⟩
  · refine Finpartition.bot_lt_of_card_parts_lt _ ?_
    rw [card_parts_cutsetPartition, treeLeaves_branchTreeFive_zero]
    decide
  · refine Finpartition.lt_top_of_two_le_card_parts _ ?_
    rw [card_parts_cutsetPartition]
    decide

end HierarchicalStructure

end Papers.arxiv_2206_07122
