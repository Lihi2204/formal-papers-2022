module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, Vinayak Gupta, "Moore-Penrose
   inverse of distance Laplacians of trees are Z matrices", arXiv:2207.12402,
   https://arxiv.org/abs/2207.12402. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2207_12402.Preliminaries
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Tree Partitions and Block-Triangular Determinant Factorizations

This module formalizes the hierarchical vertex partitions of a weighted tree relative to two
distinct vertices `v₁` and `v₂`, the block-triangular and block-diagonal orthogonal similarity
canonical forms of the reformulation matrix `R` and its principal submatrices, the resulting
determinant product factorizations, and the connected-component characterizations of all leaf
sub-blocks, under standard Lean axioms.

## Main declarations

- **Root-deletion blocks (`V_1', V_1, …, V_m`)**: `firstStepVertex`, `rootNeighborCard`,
  `rootNeighborEquiv`, `compV1Prime`, `blockV`, `setV1`, `blockLowerTriangular_reformulationMatrix`,
  `det_reformulationMatrix_eq_prod_blockV`, `exists_connectedComponent_blockV_of_pos`.
- **Bipartition `V₁ = V_A ⊔ V_B`**: `setVA`, `setVB`, `mem_treePath_of_mem_setVB_of_mem_setVA`,
  `blockUpperTriangular_reformulationSubmatrix_setV1`, `det_reformulationSubmatrix_setV1`.
- **Internal geodesic vertices `u₁, …, u_q` and blocks `U₁, …, U_q`**: `internalPathCount`,
  `internalPathVertex`, `setU`, `internalPathVertex_mem_treePath_left_and_right`,
  `internalPathVertex_mem_treePath_other`, `pairwise_disjoint_setU`, `biUnion_setU_eq_setVA`,
  `support_treePath_eq_union_of_mem_setU`, `weightedDist_eq_add_three_of_mem_setU`,
  `isTree_induce_setU`, `det_reformulationSubmatrix_setVA`.
- **Sub-components `Q_{i1}, …, Q_{ip_i}` of `[U_i] \ {u_i}`**: `compQCount`, `setQ`,
  `blockDiagonal_reformulationSubmatrix_setU`, `det_reformulationSubmatrix_setU`,
  `exists_connectedComponent_setQ`.
- **Components `W₁, …, W_s` of `[V_B]`**: `compWCount`, `setW`, `mem_treePath_of_mem_setW_ne`,
  `exists_connectedComponent_setW`, `blockDiagonal_reformulationSubmatrix_setVB`,
  `det_reformulationSubmatrix_setVB`.

## Source correspondence

Corresponds to `arXiv:2207.12402` (`main.tex`, lines 650–1163):
- Sections 3.3–3.4 (Lemma , Corollary ): `RootDeletion`.
- Section 3.5 (Lemmas , , Cor. ): `BipartitionV1`.
- Sections 3.6–3.7 (Lemmas , , Corollary ):
  `PartitionVA`.
- Section 3.8 (Lemma (i)–(ii)): `PartitionUi`.
- Section 3.9 (Lemma , line 1098 lemma, Lemma (i)): `PartitionVB`.

## Formalization Notes

None.
-/

@[expose] public section

open Function
open scoped BigOperators Matrix Sym2

namespace Papers.arxiv_2207_12402

/-! ### 0. Tree Geodesic, Cut, Submatrix-Block, and Component Helpers -/

section TreeHelpers
/-- The starting vertex `u` belongs to the support of `treePath hT u v`. -/
theorem left_mem_treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    u ∈ (treePath hT u v).support := SimpleGraph.Walk.start_mem_support _
/-- The ending vertex `v` belongs to the support of `treePath hT u v`. -/
theorem right_mem_treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    v ∈ (treePath hT u v).support := SimpleGraph.Walk.end_mem_support _
private lemma remVertex_ne_v1 {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ : V}
    (z : RemVertices v₁ v₂) : z.1 ≠ v₁ := by
  have hz := z.2
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hz.1
private lemma remVertex_ne_v2 {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ : V}
    (z : RemVertices v₁ v₂) : z.1 ≠ v₂ := by
  have hz := z.2
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hz.2
private lemma treePath_adj_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (hadj : T.Adj a b) : (treePath hT a b).support = [a, b] := by
  rw [treePath_eq_of_isPath hT hadj.isPath_toWalk]; rfl
private lemma treePath_eq_append_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hb : b ∈ (treePath hT a c).support) :
    treePath hT a c = (treePath hT a b).append (treePath hT b c) := by
  classical
  have hp := isPath_treePath hT a c; have hspec := (treePath hT a c).take_spec hb
  rw [← treePath_eq_of_isPath hT (hp.takeUntil hb),
    ← treePath_eq_of_isPath hT (hp.dropUntil hb)] at hspec
  exact hspec.symm
private lemma support_treePath_subset_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c x : V} (hb : b ∈ (treePath hT a c).support)
    (hx : x ∈ (treePath hT a b).support) : x ∈ (treePath hT a c).support := by
  rw [treePath_eq_append_of_mem hT hb, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hx
private lemma support_treePath_subset_append {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (a b c : V) : ∀ x ∈ (treePath hT a c).support,
      x ∈ (treePath hT a b).support ∨ x ∈ (treePath hT b c).support := by
  classical
  intro x hx; let q := (treePath hT a b).append (treePath hT b c)
  rw [treePath_eq_of_isPath hT q.bypass_isPath] at hx
  have hsub := q.support_bypass_subset_support hx
  rwa [SimpleGraph.Walk.mem_support_append_iff] at hsub
private lemma isPath_append_iff_inter_singleton {V : Type*} {T : SimpleGraph V} {a b c : V}
    {p₁ : T.Walk a b} {p₂ : T.Walk b c} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    (p₁.append p₂).IsPath ↔ ∀ x, x ∈ p₁.support → x ∈ p₂.support → x = b := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  have h1 := hp₁.support_nodup; have h2 := hp₂.support_nodup
  have hcons : p₂.support = b :: p₂.support.tail := by cases p₂ <;> rfl
  rw [hcons, List.nodup_cons] at h2
  refine ⟨fun ⟨_, _, hdisj⟩ x hx1 hx2 ↦ ?_, fun hinter ↦ ⟨h1, h2.2, fun x hx1 y hxtail hxy ↦ ?_⟩⟩
  · rw [hcons, List.mem_cons] at hx2
    rcases hx2 with rfl | hxtail <;> [rfl; exact False.elim (hdisj x hx1 x hxtail rfl)]
  · subst y; have hxb := hinter x hx1 (by rw [hcons]; exact List.mem_cons_of_mem _ hxtail)
    exact h2.1 (hxb ▸ hxtail)
private lemma isPath_of_append_right {V : Type*} {T : SimpleGraph V} {a b c : V}
    {p₁ : T.Walk a b} {p₂ : T.Walk b c} (hp : (p₁.append p₂).IsPath) : p₂.IsPath := by
  rw [SimpleGraph.Walk.isPath_def] at hp ⊢
  rw [SimpleGraph.Walk.support_append, List.nodup_append] at hp
  have hcons : p₂.support = b :: p₂.support.tail := by cases p₂ <;> rfl
  rw [hcons, List.nodup_cons]
  exact ⟨fun hb_tail ↦ hp.2.2 b (SimpleGraph.Walk.end_mem_support p₁) b hb_tail rfl, hp.2.1⟩
private lemma mem_treePath_of_mem_left {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c x : V} (hb : b ∈ (treePath hT a c).support) (hx : x ∈ (treePath hT a b).support) :
    b ∈ (treePath hT x c).support := by
  have h1 := treePath_eq_append_of_mem hT hb
  rw [treePath_eq_append_of_mem hT hx, ← SimpleGraph.Walk.append_assoc] at h1
  have hpath := isPath_of_append_right (h1 ▸ isPath_treePath hT a c)
  rw [treePath_eq_of_isPath hT hpath, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (SimpleGraph.Walk.end_mem_support _)
private lemma mem_support_of_mem_edges {V : Type*} {T : SimpleGraph V} {a b u v : V}
    {p : T.Walk a b} (he : s(u, v) ∈ p.edges) : u ∈ p.support ∧ v ∈ p.support := by
  have hnil : ¬p.Nil := fun h ↦ by simp [SimpleGraph.Walk.edges_eq_nil.mpr h] at he
  exact ⟨(SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mpr
      ⟨s(u, v), he, Sym2.mem_mk_left u v⟩,
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mpr
      ⟨s(u, v), he, Sym2.mem_mk_right u v⟩⟩
private lemma mem_treePath_of_mem_edgeSide_of_notMem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v s t : V} (hs : s ∈ T.edgeSide u v) (ht : t ∉ T.edgeSide u v) :
    u ∈ (treePath hT s t).support ∧ v ∈ (treePath hT s t).support :=
  mem_support_of_mem_edges
    (((isPath_treePath hT s t).mem_edges_iff_notMem_edgeSide hT.isAcyclic hs).mpr ht)
private lemma edgeSide_tree_convex {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v a b x : V} (ha : a ∈ T.edgeSide u v) (hb : b ∈ T.edgeSide u v)
    (hx : x ∈ (treePath hT a b).support) : x ∈ T.edgeSide u v := by
  obtain ⟨q⟩ := T.reachable_deleteEdges_of_mem_edgeSide ha hb
  induction q with
  | nil => rw [treePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ha
  | @cons y₁ y₂ _ hadj _ ih =>
    obtain ⟨hadjT, hne⟩ := SimpleGraph.deleteEdges_adj.mp hadj
    have hy₂ : y₂ ∈ T.edgeSide u v := (hadjT.mem_edgeSide_iff hne).mp ha
    rcases support_treePath_subset_append hT y₁ y₂ _ x hx with hx1 | hx2
    · rw [treePath_adj_support hT hadjT, List.mem_cons, List.mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;> assumption
    · exact ih hy₂ hb hx2
private lemma connected_induce_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} : (T.induce (T.edgeSide u v : Set V)).Connected :=
  @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
    ⟨(treePath hT a b).induce (T.edgeSide u v : Set V) fun _ hx ↦ edgeSide_tree_convex hT ha hb hx⟩)
    ⟨⟨u, T.self_mem_edgeSide u v⟩⟩
/-- Restriction of a `Fin N`-indexed `Finset` partition of `S` to `Finset ↥S`. -/
def submatrixBlocks {I : Type*} [DecidableEq I] (S : Finset I) {N : ℕ}
    (L : Fin N → Finset I) : Fin N → Finset ↥S := fun k ↦ S.attach.filter fun x ↦ x.1 ∈ L k
theorem submatrixBlocks_def {I : Type*} [DecidableEq I] (S : Finset I) {N : ℕ}
    (L : Fin N → Finset I) : submatrixBlocks S L = fun k ↦ S.attach.filter fun x ↦ x.1 ∈ L k := rfl
theorem pairwise_disjoint_submatrixBlocks {I : Type*} [DecidableEq I] {S : Finset I} {N : ℕ}
    {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L)) :
    Pairwise (Disjoint on submatrixBlocks S L) :=
  fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
    Finset.disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
theorem biUnion_submatrixBlocks_eq_univ {I : Type*} [DecidableEq I] {S : Finset I} {N : ℕ}
    {L : Fin N → Finset I} (hcov : Finset.univ.biUnion L = S) :
    Finset.univ.biUnion (submatrixBlocks S L) = Finset.univ := by
  ext ⟨y, hy⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, submatrixBlocks,
    Finset.mem_filter, Finset.mem_attach]
  rw [← hcov] at hy; obtain ⟨k, _, hyk⟩ := Finset.mem_biUnion.mp hy; exact ⟨k, hyk⟩

section RemComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_connectedComponent_of_ergonomic {T : SimpleGraph V} {v₁ v₂ α : V}
    {E : Finset (RemVertices v₁ v₂)} (hne : ∀ z ∈ E, z.1 ≠ α)
    (hconn : (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ E}).Connected)
    (hclosed : ∀ z ∈ E, ∀ y : V, y ≠ α → T.Adj z.1 y → ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E) :
    ∃ C : (T.induce {x : V | x ≠ α}).ConnectedComponent,
      ∀ x : {x : V | x ≠ α}, x ∈ C.supp ↔ ∃ hx, (⟨x.1, hx⟩ : RemVertices v₁ v₂) ∈ E := by
  obtain ⟨⟨x₀, hx₀, hx₀E⟩⟩ := hconn.nonempty
  let H := T.induce {x : V | x ≠ α}
  refine ⟨H.connectedComponentMk ⟨x₀, hne ⟨x₀, hx₀⟩ hx₀E⟩, fun ⟨x, hxα⟩ ↦ ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hreach ↦ ?_, fun ⟨hx, hxE⟩ ↦ ?_⟩
  · have hwalk : ∀ {a b : {x : V | x ≠ α}} (q : H.Walk a b),
        (∃ hb, (⟨b.1, hb⟩ : RemVertices v₁ v₂) ∈ E) →
        ∃ ha, (⟨a.1, ha⟩ : RemVertices v₁ v₂) ∈ E := by
      intro a b q hbE; induction q with
      | nil => exact hbE
      | @cons a₁ a₂ _ hadj _ ih =>
        obtain ⟨ha₂, ha₂E⟩ := ih hbE; exact hclosed ⟨a₂.1, ha₂⟩ ha₂E a₁.1 a₁.2 hadj.symm
    exact hwalk hreach.some ⟨hx₀, hx₀E⟩
  · obtain ⟨q⟩ := hconn ⟨x, hx, hxE⟩ ⟨x₀, hx₀, hx₀E⟩
    let f : T.induce {y : V | ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E} →g H :=
      { toFun := fun y ↦ ⟨y.1, by rcases y.2 with ⟨hy, hyE⟩; exact hne ⟨y.1, hy⟩ hyE⟩
        map_rel' := fun h ↦ h }
    exact ⟨q.map f⟩
private lemma exists_adj_of_ergonomic {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ α : V}
    {E : Finset (RemVertices v₁ v₂)} (hnonemp : E.Nonempty) (hne : ∀ z ∈ E, z.1 ≠ α)
    (hclosed : ∀ z ∈ E, ∀ y : V, y ≠ α → T.Adj z.1 y → ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E) :
    ∃ u ∈ E, T.Adj α u.1 := by
  obtain ⟨z₀, hz₀⟩ := hnonemp; have hαz₀ : α ≠ z₀.1 := (hne z₀ hz₀).symm
  generalize hp_eq : treePath hT α z₀.1 = p
  have hp : p.IsPath := hp_eq ▸ isPath_treePath hT α z₀.1
  cases p with
  | nil => exact absurd rfl hαz₀
  | @cons _ w _ hadj q =>
    have hα_not : α ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp |>.2
    have hwalk : ∀ {a b : V} (r : T.Walk a b), α ∉ r.support →
        (∃ hb, (⟨b, hb⟩ : RemVertices v₁ v₂) ∈ E) →
        ∃ ha, (⟨a, ha⟩ : RemVertices v₁ v₂) ∈ E := by
      intro a b r hno hbE; induction r with
      | nil => exact hbE
      | @cons a₁ a₂ _ hadj_r _ ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hno
        obtain ⟨ha₂, ha₂E⟩ := ih hno.2 hbE
        exact hclosed ⟨a₂, ha₂⟩ ha₂E a₁ (Ne.symm hno.1) hadj_r.symm
    obtain ⟨hw, hwE⟩ := hwalk q hα_not ⟨z₀.2, hz₀⟩; exact ⟨⟨w, hw⟩, hwE, hadj⟩
/-- Induced subgraph on a subset `S : Finset (RemVertices v₁ v₂)`. -/
def remSubgraph (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂)) :
    SimpleGraph ↥S := T.comap fun z ↦ z.1.1
theorem remSubgraph_def (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂)) :
    remSubgraph T S = T.comap fun z ↦ z.1.1 := rfl
/-- Number of connected components of `remSubgraph T S`. -/
noncomputable def remCompCount (T : SimpleGraph V) {v₁ v₂ : V}
    (S : Finset (RemVertices v₁ v₂)) : ℕ :=
  (Set.toFinite (Set.univ : Set (remSubgraph T S).ConnectedComponent)).toFinset.card
theorem remCompCount_def (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂)) :
    remCompCount T S =
      (Set.toFinite (Set.univ : Set (remSubgraph T S).ConnectedComponent)).toFinset.card := rfl
/-- Enumeration of the connected components of `remSubgraph T S`. -/
noncomputable def remCompEquiv (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂)) :
    Fin (remCompCount T S) ≃ (remSubgraph T S).ConnectedComponent :=
  let s := (Set.toFinite (Set.univ : Set (remSubgraph T S).ConnectedComponent)).toFinset
  s.equivFin.symm.trans
    { toFun := fun x : ↥s ↦ x.1
      invFun := fun c ↦ ⟨c, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ c)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
theorem remCompEquiv_def (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂)) :
    remCompEquiv T S =
      let s := (Set.toFinite (Set.univ : Set (remSubgraph T S).ConnectedComponent)).toFinset
      s.equivFin.symm.trans
        { toFun := fun x : ↥s ↦ x.1
          invFun := fun c ↦ ⟨c, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ c)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl
/-- The `k`-th connected component vertex set of `remSubgraph T S` in `RemVertices v₁ v₂`. -/
noncomputable def remCompBlock (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂))
    (k : Fin (remCompCount T S)) : Finset (RemVertices v₁ v₂) :=
  (Finset.univ.filter fun z : ↥S ↦
    (remCompEquiv T S).symm ((remSubgraph T S).connectedComponentMk z) = k).map
    ⟨Subtype.val, Subtype.val_injective⟩
theorem remCompBlock_def (T : SimpleGraph V) {v₁ v₂ : V} (S : Finset (RemVertices v₁ v₂))
    (k : Fin (remCompCount T S)) : remCompBlock T S k =
      (Finset.univ.filter fun z : ↥S ↦
        (remCompEquiv T S).symm ((remSubgraph T S).connectedComponentMk z) = k).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl
private lemma mem_remCompBlock {T : SimpleGraph V} {v₁ v₂ : V} {S : Finset (RemVertices v₁ v₂)}
    {k : Fin (remCompCount T S)} {z : RemVertices v₁ v₂} :
    z ∈ remCompBlock T S k ↔
      ∃ hz : z ∈ S, (remSubgraph T S).connectedComponentMk ⟨z, hz⟩ = remCompEquiv T S k := by
  rw [remCompBlock_def, Finset.mem_map]
  refine ⟨fun ⟨⟨w, hw⟩, hm, hzw⟩ ↦ ?_, fun ⟨hz, hc⟩ ↦ ?_⟩
  · change w = z at hzw; subst w
    exact ⟨hw, (Equiv.symm_apply_eq _).mp (Finset.mem_filter.mp hm).2⟩
  · exact ⟨⟨z, hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.symm_apply_eq _).mpr hc⟩, rfl⟩
private lemma remCompBlock_subset {T : SimpleGraph V} {v₁ v₂ : V} {S : Finset (RemVertices v₁ v₂)}
    (k : Fin (remCompCount T S)) : remCompBlock T S k ⊆ S := fun _ hz ↦ (mem_remCompBlock.mp hz).1
private lemma remCompBlock_nonempty {T : SimpleGraph V} {v₁ v₂ : V}
    {S : Finset (RemVertices v₁ v₂)} (k : Fin (remCompCount T S)) :
    (remCompBlock T S k).Nonempty := by
  obtain ⟨⟨z, hz⟩, hc⟩ := (remCompEquiv T S k).nonempty_supp
  exact ⟨z, mem_remCompBlock.mpr ⟨hz, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hc⟩⟩
private lemma pairwise_disjoint_remCompBlock {T : SimpleGraph V} {v₁ v₂ : V}
    (S : Finset (RemVertices v₁ v₂)) : Pairwise (Disjoint on remCompBlock T S) :=
  fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hzi hzj ↦
    hij ((remCompEquiv T S).injective ((mem_remCompBlock.mp hzi).2.symm.trans
      (mem_remCompBlock.mp hzj).2))
private lemma biUnion_remCompBlock {T : SimpleGraph V} {v₁ v₂ : V}
    (S : Finset (RemVertices v₁ v₂)) : Finset.univ.biUnion (remCompBlock T S) = S := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_remCompBlock]
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
    ⟨(remCompEquiv T S).symm ((remSubgraph T S).connectedComponentMk ⟨z, hz⟩), hz,
      ((remCompEquiv T S).apply_symm_apply _).symm⟩⟩
private lemma connected_induce_remCompBlock {T : SimpleGraph V} {v₁ v₂ : V}
    {S : Finset (RemVertices v₁ v₂)} (k : Fin (remCompCount T S)) :
    (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ remCompBlock T S k}).Connected := by
  obtain ⟨z₀, hz₀⟩ := remCompBlock_nonempty (T := T) (S := S) k
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha, haB⟩ ⟨b, hb, hbB⟩ ↦ ?_) ⟨⟨z₀.1, z₀.2, hz₀⟩⟩
  obtain ⟨haS, hca⟩ := mem_remCompBlock.mp haB; obtain ⟨hbS, hcb⟩ := mem_remCompBlock.mp hbB
  obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hca.trans hcb.symm)
  have hwalk : ∀ {u v : ↥S} (r : (remSubgraph T S).Walk u v)
      (hcu : (remSubgraph T S).connectedComponentMk u = remCompEquiv T S k),
      (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ remCompBlock T S k}).Reachable
        ⟨u.1.1, u.1.2, mem_remCompBlock.mpr ⟨u.2, hcu⟩⟩
        ⟨v.1.1, v.1.2, mem_remCompBlock.mpr
          ⟨v.2, (SimpleGraph.ConnectedComponent.sound r.reachable).symm.trans hcu⟩⟩ := by
    intro u v r hcu; induction r with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ _ hadj _ ih =>
      have hcu₂ := (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hcu
      have hadj' : (T.induce
          {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ remCompBlock T S k}).Adj
          ⟨u₁.1.1, u₁.1.2, mem_remCompBlock.mpr ⟨u₁.2, hcu⟩⟩
          ⟨u₂.1.1, u₂.1.2, mem_remCompBlock.mpr ⟨u₂.2, hcu₂⟩⟩ := hadj
      exact hadj'.reachable.trans (ih hcu₂)
  exact hwalk q hca
private lemma not_forall_mem_of_mem_remCompBlock_ne {T : SimpleGraph V} {v₁ v₂ : V}
    {S : Finset (RemVertices v₁ v₂)} {i j : Fin (remCompCount T S)} (hij : i ≠ j)
    {a b : RemVertices v₁ v₂} (ha : a ∈ remCompBlock T S i) (hb : b ∈ remCompBlock T S j)
    (p : T.Walk a.1 b.1) : ¬∀ x ∈ p.support, ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ S := by
  intro hall
  obtain ⟨haS, hca⟩ := mem_remCompBlock.mp ha; obtain ⟨hbS, hcb⟩ := mem_remCompBlock.mp hb
  have hlift : ∀ {u v : V} (q : T.Walk u v) (hu : ∃ h, (⟨u, h⟩ : RemVertices v₁ v₂) ∈ S)
      (hv : ∃ h, (⟨v, h⟩ : RemVertices v₁ v₂) ∈ S),
      (∀ x ∈ q.support, ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ S) →
      (remSubgraph T S).Reachable ⟨⟨u, hu.choose⟩, hu.choose_spec⟩
        ⟨⟨v, hv.choose⟩, hv.choose_spec⟩ := by
    intro u v q hu hv hq; induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ _ hadj _ ih =>
      have hu₂ := hq u₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      have hadj' : (remSubgraph T S).Adj ⟨⟨u₁, hu.choose⟩, hu.choose_spec⟩
          ⟨⟨u₂, hu₂.choose⟩, hu₂.choose_spec⟩ := hadj
      exact hadj'.reachable.trans (ih hu₂ hv fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))
  have heq := SimpleGraph.ConnectedComponent.sound (hlift p ⟨a.2, haS⟩ ⟨b.2, hbS⟩ hall)
  exact hij ((remCompEquiv T S).injective (hca.symm.trans (heq.trans hcb)))
private lemma mem_remCompBlock_of_adj {T : SimpleGraph V} {v₁ v₂ : V}
    {S : Finset (RemVertices v₁ v₂)} {k : Fin (remCompCount T S)} {z y : RemVertices v₁ v₂}
    (hz : z ∈ remCompBlock T S k) (hyS : y ∈ S) (hadj : T.Adj z.1 y.1) :
    y ∈ remCompBlock T S k := by
  obtain ⟨hzS, hcz⟩ := mem_remCompBlock.mp hz
  have hadj' : (remSubgraph T S).Adj ⟨z, hzS⟩ ⟨y, hyS⟩ := hadj
  exact mem_remCompBlock.mpr
    ⟨hyS, (SimpleGraph.ConnectedComponent.sound hadj'.symm.reachable).trans hcz⟩
private lemma det_reformulationSubmatrix_singleton {T : SimpleGraph V} {w : V → V → ℝ}
    {v₁ v₂ : V} (u : RemVertices v₁ v₂) :
    (reformulationSubmatrix T w v₁ v₂ {u}).det = reformulationMatrix T w v₁ v₂ u u := by
  let e : Fin 1 ≃ ↥({u} : Finset (RemVertices v₁ v₂)) :=
    { toFun := fun _ ↦ ⟨u, Finset.mem_singleton_self u⟩, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm }
  exact ((Matrix.det_submatrix_equiv_self e _).symm).trans
    ((Matrix.det_fin_one _).trans (reformulationSubmatrix_apply T w v₁ v₂ {u} (e 0) (e 0)))
end RemComponents
end TreeHelpers

/-! ### 1. Root-Deletion Components and Block-Lower-Triangular Canonical Form of `R` -/

section RootDeletion

/-- The first step vertex after `v₁` along the unique geodesic `treePath hT v₁ v₂`. -/
noncomputable def firstStepVertex {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V}
    (_hv₁₂ : v₁ ≠ v₂) : V := (treePath hT v₁ v₂).snd
theorem firstStepVertex_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V}
    (hv₁₂ : v₁ ≠ v₂) : firstStepVertex hT hv₁₂ = (treePath hT v₁ v₂).snd := rfl
/-- `firstStepVertex hT hv₁₂` is adjacent to `v₁`. -/
theorem adj_firstStepVertex {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V}
    (hv₁₂ : v₁ ≠ v₂) : T.Adj v₁ (firstStepVertex hT hv₁₂) :=
  (treePath hT v₁ v₂).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv₁₂)
/-- `firstStepVertex hT hv₁₂` lies on `treePath hT v₁ v₂`. -/
theorem firstStepVertex_mem_treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V}
    (hv₁₂ : v₁ ≠ v₂) : firstStepVertex hT hv₁₂ ∈ (treePath hT v₁ v₂).support :=
  SimpleGraph.Walk.getVert_mem_support _ 1
/-- Number of neighbors of `v₁` in `T` (classical degree of `v₁`). -/
noncomputable def rootNeighborCard {V : Type*} [Fintype V] (T : SimpleGraph V) (v₁ : V) : ℕ :=
  (Set.toFinite (T.neighborSet v₁)).toFinset.card
theorem rootNeighborCard_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₁ : V) :
    rootNeighborCard T v₁ = (Set.toFinite (T.neighborSet v₁)).toFinset.card := rfl
/-- When `T.Adj` is decidable, `rootNeighborCard T v₁` coincides with `T.degree v₁`. -/
theorem rootNeighborCard_eq_degree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₁ : V) : rootNeighborCard T v₁ = T.degree v₁ := by
  rw [rootNeighborCard_def, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext x; simp
/-- When `T` has at least two distinct vertices `v₁ ≠ v₂`, `v₁` has positive degree. -/
theorem rootNeighborCard_pos {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) : 0 < rootNeighborCard T v₁ := by
  rw [rootNeighborCard_def, Finset.card_pos]
  exact ⟨firstStepVertex hT hv₁₂, (Set.Finite.mem_toFinset _).mpr (adj_firstStepVertex hT hv₁₂)⟩
/-- Unrooted `Fin`-enumeration of `T.neighborSet c`. -/
noncomputable def neighborSetFinEquiv {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) :
    Fin (rootNeighborCard T c) ≃ ↥(T.neighborSet c) :=
  let s := (Set.toFinite (T.neighborSet c)).toFinset
  s.equivFin.symm.trans
    { toFun := fun x : ↥s ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
      invFun := fun x : ↥(T.neighborSet c) ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
theorem neighborSetFinEquiv_def {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) :
    neighborSetFinEquiv T c =
      let s := (Set.toFinite (T.neighborSet c)).toFinset
      s.equivFin.symm.trans
        { toFun := fun x : ↥s ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
          invFun := fun x : ↥(T.neighborSet c) ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl
/-- Enumeration of the neighbors of `v₁` sending `0` to `firstStepVertex hT hv₁₂`. -/
noncomputable def rootNeighborEquiv {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    Fin (rootNeighborCard T v₁) ≃ ↥(T.neighborSet v₁) :=
  (Equiv.swap ⟨0, rootNeighborCard_pos hT hv₁₂⟩
    ((neighborSetFinEquiv T v₁).symm ⟨firstStepVertex hT hv₁₂, adj_firstStepVertex hT hv₁₂⟩)).trans
    (neighborSetFinEquiv T v₁)
theorem rootNeighborEquiv_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) : rootNeighborEquiv hT hv₁₂ =
      (Equiv.swap ⟨0, rootNeighborCard_pos hT hv₁₂⟩
        ((neighborSetFinEquiv T v₁).symm
          ⟨firstStepVertex hT hv₁₂, adj_firstStepVertex hT hv₁₂⟩)).trans
        (neighborSetFinEquiv T v₁) := rfl
@[simp, grind =] theorem rootNeighborEquiv_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (rootNeighborEquiv hT hv₁₂ ⟨0, rootNeighborCard_pos hT hv₁₂⟩).1 =
      firstStepVertex hT hv₁₂ := by simp [rootNeighborEquiv]
/-- The vertex set `V₁'` of the connected component of `T \ {v₁}` containing `v₂`. -/
noncomputable def compV1Prime {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) : Finset V := T.edgeSide (firstStepVertex hT hv₁₂) v₁
theorem compV1Prime_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    compV1Prime hT hv₁₂ = T.edgeSide (firstStepVertex hT hv₁₂) v₁ := rfl
/-- `v₂` belongs to `compV1Prime hT hv₁₂`, while `v₁` does not. -/
theorem right_mem_compV1Prime {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) : v₂ ∈ compV1Prime hT hv₁₂ := by
  rw [compV1Prime_def]; generalize hp_eq : treePath hT v₁ v₂ = p
  have hp : p.IsPath := hp_eq ▸ isPath_treePath hT v₁ v₂
  cases p with
  | nil => exact absurd rfl hv₁₂
  | @cons _ u _ hadj q =>
    have hu : firstStepVertex hT hv₁₂ = u := by
      rw [firstStepVertex_def, hp_eq, SimpleGraph.Walk.snd_cons]
    rw [hu]
    have hv₁_not : v₁ ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp |>.2
    by_contra hnot
    exact hv₁_not (mem_support_of_mem_edges ((hp.of_cons.mem_edges_iff_notMem_edgeSide
      hT.isAcyclic (T.self_mem_edgeSide u v₁)).mpr hnot)).2
theorem left_notMem_compV1Prime {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) : v₁ ∉ compV1Prime hT hv₁₂ := by
  rw [compV1Prime_def]
  exact ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
    (adj_firstStepVertex hT hv₁₂).symm).notMem_edgeSide
private lemma disjoint_edgeSide_neighbors {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {c : V} {u₁ u₂ : ↥(T.neighborSet c)} (hne : u₁ ≠ u₂) :
    Disjoint (T.edgeSide u₁.1 c) (T.edgeSide u₂.1 c) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) u₁.2.symm
  have hu₂_not := hbr.notMem_edgeSide_of_adj u₂.2 (fun h ↦ hne (Subtype.ext h.symm))
  have hc_in := (mem_treePath_of_mem_edgeSide_of_notMem hT hx1 hu₂_not).2
  exact ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
    u₂.2.symm).notMem_edgeSide (edgeSide_tree_convex hT hx2 (T.self_mem_edgeSide u₂.1 c) hc_in)

section WithRem

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {v₁ v₂ : V}

/-- The root-deletion partition `V₁, V₂, …, V_m` of `RemVertices v₁ v₂`. -/
noncomputable def blockV (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (i : Fin (rootNeighborCard T v₁)) :
    Finset (RemVertices v₁ v₂) :=
  Finset.univ.filter fun z ↦ z.1 ∈ T.edgeSide (rootNeighborEquiv hT hv₁₂ i).1 v₁
theorem blockV_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (i : Fin (rootNeighborCard T v₁)) :
    blockV hT hv₁₂ i =
      Finset.univ.filter fun z ↦ z.1 ∈ T.edgeSide (rootNeighborEquiv hT hv₁₂ i).1 v₁ := rfl
@[simp, grind =] theorem mem_blockV (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (rootNeighborCard T v₁)) (z : RemVertices v₁ v₂) :
    z ∈ blockV hT hv₁₂ i ↔ z.1 ∈ T.edgeSide (rootNeighborEquiv hT hv₁₂ i).1 v₁ := by
  simp [blockV_def]
/-- The distinguished first block `V₁ = V₁' \ {v₂}` inside `RemVertices v₁ v₂`. -/
noncomputable def setV1 (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) : Finset (RemVertices v₁ v₂) :=
  blockV hT hv₁₂ ⟨0, rootNeighborCard_pos hT hv₁₂⟩
theorem setV1_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    setV1 hT hv₁₂ = blockV hT hv₁₂ ⟨0, rootNeighborCard_pos hT hv₁₂⟩ := rfl
@[simp, grind =] theorem mem_setV1 (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (z : RemVertices v₁ v₂) :
    z ∈ setV1 hT hv₁₂ ↔ z.1 ∈ compV1Prime hT hv₁₂ := by
  rw [setV1_def, mem_blockV, rootNeighborEquiv_zero, compV1Prime_def]
/-- Underlying vertex set identity `V₁ = V₁' \ {v₂}`. -/
theorem map_setV1_eq_erase_compV1Prime (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    (setV1 hT hv₁₂).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (compV1Prime hT hv₁₂).erase v₂ := by
  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_setV1, Finset.mem_erase]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx]; exact ⟨remVertex_ne_v2 z, hz⟩, fun ⟨hne2, hx⟩ ↦ ?_⟩
  have hne1 : x ≠ v₁ := fun h ↦ left_notMem_compV1Prime hT hv₁₂ (by rw [h] at hx; exact hx)
  exact ⟨⟨x, by simp [hne1, hne2]⟩, hx, rfl⟩
/-- The blocks `blockV hT hv₁₂` are pairwise disjoint. -/
theorem pairwise_disjoint_blockV (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Pairwise (Disjoint on blockV hT hv₁₂) :=
  fun i j hij ↦ Finset.disjoint_left.mpr fun z hzi hzj ↦ Finset.disjoint_left.mp
    (disjoint_edgeSide_neighbors hT ((rootNeighborEquiv hT hv₁₂).injective.ne hij))
    ((mem_blockV hT hv₁₂ i z).mp hzi) ((mem_blockV hT hv₁₂ j z).mp hzj)
/-- The blocks `blockV hT hv₁₂` cover `RemVertices v₁ v₂`. -/
theorem biUnion_blockV_eq_univ (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Finset.univ.biUnion (blockV hT hv₁₂) = Finset.univ := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_blockV]
  obtain ⟨u, hadj, hmem⟩ := (hT.connected v₁ z.1).exists_adj_mem_edgeSide (remVertex_ne_v1 z)
  exact ⟨(rootNeighborEquiv hT hv₁₂).symm ⟨u, hadj⟩, by simpa using hmem⟩
/-- Above-diagonal block vanishing: if `i < j`, `x ∈ V_i`, and `y ∈ V_j`, then `R_{x, y} = 0`. -/
theorem reformulationMatrix_apply_eq_zero_of_lt_blockV {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (rootNeighborCard T v₁)} (hij : i < j)
    {x y : RemVertices v₁ v₂} (hx : x ∈ blockV hT hv₁₂ i) (hy : y ∈ blockV hT hv₁₂ j) :
    reformulationMatrix T w v₁ v₂ x y = 0 := by
  have hne_ij : i ≠ j := ne_of_lt hij
  have hxy : x ≠ y := fun h ↦
    Finset.disjoint_left.mp (pairwise_disjoint_blockV hT hv₁₂ hne_ij) hx (h ▸ hy)
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hxy]
  have hy_not_i : y.1 ∉ T.edgeSide (rootNeighborEquiv hT hv₁₂ i).1 v₁ := fun hyi ↦
    Finset.disjoint_left.mp
      (disjoint_edgeSide_neighbors hT ((rootNeighborEquiv hT hv₁₂).injective.ne hne_ij))
      hyi ((mem_blockV hT hv₁₂ j y).mp hy)
  have hv₁_xy := (mem_treePath_of_mem_edgeSide_of_notMem hT
    ((mem_blockV hT hv₁₂ i x).mp hx) hy_not_i).2
  let z₀ : Fin (rootNeighborCard T v₁) := ⟨0, rootNeighborCard_pos hT hv₁₂⟩
  have hj_ne_zero : z₀ ≠ j := fun h ↦ by
    have hj0 : 0 = j.val := congrArg Fin.val h; have hij' : i.val < j.val := hij; omega
  have hy_not_0 : y.1 ∉ compV1Prime hT hv₁₂ := fun hy0 ↦ by
    rw [compV1Prime_def, ← rootNeighborEquiv_zero hT hv₁₂] at hy0
    exact Finset.disjoint_left.mp
      (disjoint_edgeSide_neighbors hT ((rootNeighborEquiv hT hv₁₂).injective.ne hj_ne_zero))
      hy0 ((mem_blockV hT hv₁₂ j y).mp hy)
  have hv₁_2y := (mem_treePath_of_mem_edgeSide_of_notMem hT
    (right_mem_compV1Prime hT hv₁₂) hy_not_0).2
  linarith [weightedDist_eq_add_of_mem_treePath hT hw hv₁_xy,
    weightedDist_eq_add_of_mem_treePath hT hw hv₁_2y]
/-- Orthogonal conjugation by `partPermMatrix` makes `R` block lower triangular on `V₁, …, V_m`. -/
theorem blockLowerTriangular_reformulationMatrix {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    ((partPermMatrix (R := ℝ) (pairwise_disjoint_blockV hT hv₁₂)
        (biUnion_blockV_eq_univ hT hv₁₂))ᵀ * reformulationMatrix T w v₁ v₂ *
      partPermMatrix (R := ℝ) (pairwise_disjoint_blockV hT hv₁₂)
        (biUnion_blockV_eq_univ hT hv₁₂)).BlockTriangular (OrderDual.toDual ∘ Sigma.fst) := by
  rw [transpose_partPermMatrix_mul_mul]; exact blockTriangular_submatrix_partSigmaEquiv_lower _ _
    fun _ _ hij _ hx _ hy ↦ reformulationMatrix_apply_eq_zero_of_lt_blockV hT hw hv₁₂ hij hx hy
/-- Determinant factorization of `R` across `V₁, …, V_m`: `det(R) = ∏ i, det(R[V_i, V_i])`. -/
theorem det_reformulationMatrix_eq_prod_blockV {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    (reformulationMatrix T w v₁ v₂).det = ∏ i : Fin (rootNeighborCard T v₁),
      (reformulationSubmatrix T w v₁ v₂ (blockV hT hv₁₂ i)).det :=
  det_eq_prod_of_blockLowerTriangular
    (pairwise_disjoint_blockV hT hv₁₂) (biUnion_blockV_eq_univ hT hv₁₂)
    fun _ _ hij _ hx _ hy ↦ reformulationMatrix_apply_eq_zero_of_lt_blockV hT hw hv₁₂ hij hx hy
/-- Every vertex in `blockV hT hv₁₂ j` is distinct from `v₁`. -/
theorem ne_left_of_mem_blockV (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (j : Fin (rootNeighborCard T v₁))
    {z : RemVertices v₁ v₂} (_hz : z ∈ blockV hT hv₁₂ j) : z.1 ≠ v₁ := remVertex_ne_v1 z
private lemma map_blockV_eq_edgeSide_of_pos (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) :
    (blockV hT hv₁₂ j).map ⟨Subtype.val, Subtype.val_injective⟩ =
      T.edgeSide (rootNeighborEquiv hT hv₁₂ j).1 v₁ := by
  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_blockV]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx]; exact hz, fun hx ↦ ?_⟩
  let u_j := rootNeighborEquiv hT hv₁₂ j
  have hx1 : x ≠ v₁ := fun h ↦
    ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) u_j.2.symm).notMem_edgeSide
      (by rw [h] at hx; exact hx)
  let z₀ : Fin (rootNeighborCard T v₁) := ⟨0, rootNeighborCard_pos hT hv₁₂⟩
  have hj0 : z₀ ≠ j := fun h ↦ ne_of_lt hj (congrArg Fin.val h)
  have hx2 : x ≠ v₂ := fun h ↦ by
    have hv₂0 := right_mem_compV1Prime hT hv₁₂
    rw [compV1Prime_def, ← rootNeighborEquiv_zero hT hv₁₂] at hv₂0
    exact Finset.disjoint_left.mp
      (disjoint_edgeSide_neighbors hT ((rootNeighborEquiv hT hv₁₂).injective.ne hj0))
      hv₂0 (by rw [h] at hx; exact hx)
  exact ⟨⟨x, by simp [hx1, hx2]⟩, hx, rfl⟩
/-- For `0 < j.val`, the subgraph induced on `blockV hT hv₁₂ j` is connected. -/
theorem connected_induce_blockV_of_pos (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) :
    (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ blockV hT hv₁₂ j}).Connected := by
  have hset : {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ blockV hT hv₁₂ j} =
      (T.edgeSide (rootNeighborEquiv hT hv₁₂ j).1 v₁ : Set V) := by
    ext x; rw [← map_blockV_eq_edgeSide_of_pos hT hv₁₂ hj, Finset.mem_coe, Finset.mem_map]
    simp only [Set.mem_ofPred_eq, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hx, hmem⟩ ↦ ⟨⟨x, hx⟩, hmem, rfl⟩,
      fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx]; exact ⟨z.2, hz⟩⟩
  rw [hset]; exact connected_induce_edgeSide hT
/-- For `0 < j.val`, `blockV hT hv₁₂ j` is closed under adjacency in `T \ {v₁}`. -/
theorem mem_blockV_of_adj_of_pos (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) {z : RemVertices v₁ v₂}
    (hz : z ∈ blockV hT hv₁₂ j) {y : V} (hy₁ : y ≠ v₁) (hadj : T.Adj z.1 y) :
    ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ blockV hT hv₁₂ j := by
  have hy_side : y ∈ T.edgeSide (rootNeighborEquiv hT hv₁₂ j).1 v₁ :=
    (hadj.mem_edgeSide_iff_of_ne (remVertex_ne_v1 z) hy₁).mp ((mem_blockV hT hv₁₂ j z).mp hz)
  rw [← map_blockV_eq_edgeSide_of_pos hT hv₁₂ hj, Finset.mem_map] at hy_side
  obtain ⟨w, hw, hwy⟩ := hy_side; rw [← hwy]; exact ⟨w.2, hw⟩
/-- For `0 < j.val`, `blockV hT hv₁₂ j` contains a neighbor of `v₁` in `T`. -/
theorem exists_adj_of_pos_blockV (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) : ∃ u ∈ blockV hT hv₁₂ j, T.Adj v₁ u.1 := by
  let u_j := rootNeighborEquiv hT hv₁₂ j
  have hmem : u_j.1 ∈ (blockV hT hv₁₂ j).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    rw [map_blockV_eq_edgeSide_of_pos hT hv₁₂ hj]; exact T.self_mem_edgeSide u_j.1 v₁
  obtain ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp hmem
  exact ⟨u, hu, by change u.1 = u_j.1 at hu_eq; rw [hu_eq]; exact u_j.2⟩
/-- For `0 < j.val`, `blockV hT hv₁₂ j` is a connected component of `T.induce {x : V | x ≠ v₁}`. -/
theorem exists_connectedComponent_blockV_of_pos (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) :
    ∃ C : (T.induce {x : V | x ≠ v₁}).ConnectedComponent, ∀ x : {x : V | x ≠ v₁},
      x ∈ C.supp ↔ ∃ hx, (⟨x.1, hx⟩ : RemVertices v₁ v₂) ∈ blockV hT hv₁₂ j :=
  exists_connectedComponent_of_ergonomic (fun _ hz ↦ ne_left_of_mem_blockV hT hv₁₂ j hz)
    (connected_induce_blockV_of_pos hT hv₁₂ hj)
    (fun _ hz _ hy₁ hadj ↦ mem_blockV_of_adj_of_pos hT hv₁₂ hj hz hy₁ hadj)

end WithRem

end RootDeletion

/-! ### 2. Bipartition `V₁ = V_A ⊔ V_B` and Block-Upper-Triangular Form of `R[V₁, V₁]` -/

section BipartitionV1

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {v₁ v₂ : V}

/-- Vertices `y ∈ V₁` whose geodesic from `v₁` avoids `v₂`. -/
noncomputable def setVA (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) : Finset (RemVertices v₁ v₂) :=
  (setV1 hT hv₁₂).filter fun y ↦ v₂ ∉ (treePath hT v₁ y.1).support
theorem setVA_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    setVA hT hv₁₂ = (setV1 hT hv₁₂).filter fun y ↦ v₂ ∉ (treePath hT v₁ y.1).support := rfl
@[simp, grind =] theorem mem_setVA (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (y : RemVertices v₁ v₂) :
    y ∈ setVA hT hv₁₂ ↔ y ∈ setV1 hT hv₁₂ ∧ v₂ ∉ (treePath hT v₁ y.1).support := Finset.mem_filter
/-- Vertices `y ∈ V₁` whose geodesic from `v₁` passes through `v₂`. -/
noncomputable def setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) : Finset (RemVertices v₁ v₂) :=
  (setV1 hT hv₁₂).filter fun y ↦ v₂ ∈ (treePath hT v₁ y.1).support
theorem setVB_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    setVB hT hv₁₂ = (setV1 hT hv₁₂).filter fun y ↦ v₂ ∈ (treePath hT v₁ y.1).support := rfl
@[simp, grind =] theorem mem_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (y : RemVertices v₁ v₂) :
    y ∈ setVB hT hv₁₂ ↔ y ∈ setV1 hT hv₁₂ ∧ v₂ ∈ (treePath hT v₁ y.1).support := Finset.mem_filter
/-- `setVA hT hv₁₂` and `setVB hT hv₁₂` are disjoint. -/
theorem disjoint_setVA_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Disjoint (setVA hT hv₁₂) (setVB hT hv₁₂) :=
  Finset.disjoint_filter.mpr fun _ _ hnot hin ↦ hnot hin
/-- `setVA hT hv₁₂` and `setVB hT hv₁₂` cover `setV1 hT hv₁₂`. -/
theorem setVA_union_setVB_eq_setV1 (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    setVA hT hv₁₂ ∪ setVB hT hv₁₂ = setV1 hT hv₁₂ := by
  ext y; simp only [Finset.mem_union, mem_setVA, mem_setVB]
  by_cases h : v₂ ∈ (treePath hT v₁ y.1).support <;> simp [h]
/-- For `x ∈ V_B` and `y ∈ V_A`, the unique path between `x` and `y` passes through `v₂`. -/
theorem mem_treePath_of_mem_setVB_of_mem_setVA (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {x y : RemVertices v₁ v₂} (hx : x ∈ setVB hT hv₁₂) (hy : y ∈ setVA hT hv₁₂) :
    v₂ ∈ (treePath hT x.1 y.1).support := by
  rcases support_treePath_subset_append hT v₁ y.1 x.1 v₂ ((mem_setVB hT hv₁₂ x).mp hx).2 with
    h1 | h2
  · exact absurd h1 ((mem_setVA hT hv₁₂ y).mp hy).2
  · exact (mem_support_treePath_comm hT y.1 x.1 v₂).mp h2
/-- Below-diagonal block vanishing on `V₁`: for `x ∈ V_B` and `y ∈ V_A`, `R_{x, y} = 0`. -/
theorem reformulationMatrix_apply_eq_zero_of_mem_setVB_of_mem_setVA {w : V → V → ℝ}
    (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂)
    {x y : RemVertices v₁ v₂} (hx : x ∈ setVB hT hv₁₂) (hy : y ∈ setVA hT hv₁₂) :
    reformulationMatrix T w v₁ v₂ x y = 0 := by
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp (disjoint_setVA_setVB hT hv₁₂) hy (h ▸ hx)
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hxy]
  linarith [weightedDist_eq_add_of_mem_treePath hT hw
      (mem_treePath_of_mem_setVB_of_mem_setVA hT hv₁₂ hx hy),
    weightedDist_eq_add_of_mem_treePath hT hw ((mem_setVB hT hv₁₂ x).mp hx).2,
    T.weightedDist_symm hw.symm v₁ v₂, T.weightedDist_symm hw.symm v₁ x.1,
    T.weightedDist_symm hw.symm v₂ x.1]
theorem pairwise_disjoint_two_setVA_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Pairwise (Disjoint on ![setVA hT hv₁₂, setVB hT hv₁₂]) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_setVA_setVB hT hv₁₂
  · exact (disjoint_setVA_setVB hT hv₁₂).symm
  · exact absurd rfl hij
theorem biUnion_two_setVA_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Finset.univ.biUnion ![setVA hT hv₁₂, setVB hT hv₁₂] = setV1 hT hv₁₂ := by
  ext z; rw [← setVA_union_setVB_eq_setV1 hT hv₁₂, Finset.mem_union]; simp [Fin.exists_fin_two]
/-- `R[V₁, V₁]` is orthogonally similar to a block-upper-triangular matrix on `V_A` and `V_B`. -/
theorem blockUpperTriangular_reformulationSubmatrix_setV1 {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    ((partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_two_setVA_setVB hT hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_two_setVA_setVB hT hv₁₂)))ᵀ *
      reformulationSubmatrix T w v₁ v₂ (setV1 hT hv₁₂) *
      partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_two_setVA_setVB hT hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_two_setVA_setVB hT hv₁₂))).BlockTriangular
      Sigma.fst := by
  rw [transpose_partPermMatrix_mul_mul]
  refine blockTriangular_submatrix_partSigmaEquiv_upper _ _ fun i j hji x hx y hy ↦ ?_
  fin_cases i <;> fin_cases j
  · exact absurd hji (lt_irrefl _)
  · exact absurd hji (by decide)
  · exact reformulationMatrix_apply_eq_zero_of_mem_setVB_of_mem_setVA hT hw hv₁₂
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · exact absurd hji (lt_irrefl _)
/-- Determinant factorization `det(R[V₁, V₁]) = det(R[V_A, V_A]) * det(R[V_B, V_B])`. -/
theorem det_reformulationSubmatrix_setV1 {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    (reformulationSubmatrix T w v₁ v₂ (setV1 hT hv₁₂)).det =
      (reformulationSubmatrix T w v₁ v₂ (setVA hT hv₁₂)).det *
        (reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂)).det := by
  rw [reformulationSubmatrix_def, det_submatrix_eq_prod_of_blockUpperTriangular
    (pairwise_disjoint_two_setVA_setVB hT hv₁₂) (biUnion_two_setVA_setVB hT hv₁₂)
    (fun i j hji x hx y hy ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · exact reformulationMatrix_apply_eq_zero_of_mem_setVB_of_mem_setVA hT hw hv₁₂ hx hy
      · exact absurd hji (lt_irrefl _)), Fin.prod_univ_two]; rfl
end BipartitionV1

/-! ### 3. Internal Geodesic Vertices `u₁, …, u_q` and Partition `U₁, …, U_q` of `V_A` -/

section PartitionVA
/-- Number `q` of internal vertices strictly between `v₁` and `v₂` along `treePath hT v₁ v₂`. -/
noncomputable def internalPathCount {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v₁ v₂ : V) : ℕ := (treePath hT v₁ v₂).length - 1
theorem internalPathCount_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₁ v₂ : V) :
    internalPathCount hT v₁ v₂ = (treePath hT v₁ v₂).length - 1 := rfl
private lemma getVert_inj_of_isPath {V : Type*} {T : SimpleGraph V} {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length) :
    p.getVert a = p.getVert b ↔ a = b := by
  rw [p.getVert_eq_support_getElem ha, p.getVert_eq_support_getElem hb,
    hp.support_nodup.getElem_inj_iff]
private lemma getVert_mem_treePath_of_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ p.length) : p.getVert b ∈ (treePath hT (p.getVert a) (p.getVert c)).support := by
  induction p generalizing a b c with
  | nil =>
    have ha0 : a = 0 := by simp at hc; omega
    have hb0 : b = 0 := by simp at hc; omega
    have hc0 : c = 0 := by simp at hc; omega
    subst ha0 hb0 hc0; simp
  | @cons u₁ u₂ _ hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu₁_not : u₁ ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp |>.2
    cases a with
    | zero =>
      cases c with
      | zero =>
        have hb0 : b = 0 := by omega
        subst hb0; change u₁ ∈ (treePath hT u₁ u₁).support; simp
      | succ c' =>
        have hc' : c' ≤ q.length := by simp at hc; omega
        let z := q.getVert c'; have hz : z ∈ q.support := q.getVert_mem_support c'
        classical
        let r := q.takeUntil z hz
        have hr_path : (SimpleGraph.Walk.cons hadj r).IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff hadj r).mpr
            ⟨hq.takeUntil hz, fun h ↦ hu₁_not ((q.isSubwalk_takeUntil hz).support_subset h)⟩
        have htp : treePath hT u₁ z = SimpleGraph.Walk.cons hadj r :=
          treePath_eq_of_isPath hT hr_path
        have hr_eq : r = treePath hT u₂ z := (treePath_eq_of_isPath hT (hq.takeUntil hz)).symm
        change (SimpleGraph.Walk.cons hadj q).getVert b ∈ (treePath hT u₁ z).support
        rw [htp, hr_eq, SimpleGraph.Walk.support_cons, List.mem_cons]
        cases b with
        | zero => exact Or.inl rfl
        | succ b' =>
          have hih := ih hq (Nat.zero_le b') (by omega) hc'
          rw [SimpleGraph.Walk.getVert_zero] at hih; exact Or.inr hih
    | succ _ =>
      cases b with
      | zero => omega
      | succ _ =>
        cases c with
        | zero => omega
        | succ _ =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          exact ih hq (by omega) (by omega) (by simp at hc; omega)

section WithRem

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {v₁ v₂ : V}

/-- The `i`-th internal vertex `u_{i+1}` strictly between `v₁` and `v₂` on `treePath hT v₁ v₂`. -/
noncomputable def internalPathVertex (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : RemVertices v₁ v₂ :=
  have hi_lt : i.1 + 1 < (treePath hT v₁ v₂).length := by
    have hlen : 0 < (treePath hT v₁ v₂).length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hv₁₂)
    have hi := i.2; dsimp only [internalPathCount] at hi; omega
  have hne1 : (treePath hT v₁ v₂).getVert (i.1 + 1) ≠ v₁ := fun h ↦ by
    have h0 := h.trans (treePath hT v₁ v₂).getVert_zero.symm
    rw [getVert_inj_of_isPath (isPath_treePath hT v₁ v₂) hi_lt.le (Nat.zero_le _)] at h0; omega
  have hne2 : (treePath hT v₁ v₂).getVert (i.1 + 1) ≠ v₂ := fun h ↦ by
    have hl := h.trans (treePath hT v₁ v₂).getVert_length.symm
    rw [getVert_inj_of_isPath (isPath_treePath hT v₁ v₂) hi_lt.le le_rfl] at hl; omega
  ⟨(treePath hT v₁ v₂).getVert (i.1 + 1), by simp [hne1, hne2]⟩
theorem internalPathVertex_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    (internalPathVertex hT hv₁₂ i).1 = (treePath hT v₁ v₂).getVert (i.1 + 1) := rfl
@[simp, grind =] theorem internalPathVertex_val (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    (internalPathVertex hT hv₁₂ i).1 = (treePath hT v₁ v₂).getVert (i.1 + 1) := rfl
/-- Every internal geodesic vertex `internalPathVertex hT hv₁₂ i` lies on `treePath hT v₁ v₂`. -/
theorem internalPathVertex_mem_treePath (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    (internalPathVertex hT hv₁₂ i).1 ∈ (treePath hT v₁ v₂).support :=
  SimpleGraph.Walk.getVert_mem_support _ (i.1 + 1)
theorem internalPathVertex_injective (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Function.Injective (internalPathVertex hT hv₁₂) := by
  intro i j hij
  have hval : (treePath hT v₁ v₂).getVert (i.1 + 1) = (treePath hT v₁ v₂).getVert (j.1 + 1) :=
    congrArg Subtype.val hij
  have hi := i.2; have hj := j.2; dsimp only [internalPathCount] at hi hj
  rw [getVert_inj_of_isPath (isPath_treePath hT v₁ v₂) (by omega) (by omega)] at hval
  exact Fin.ext (by omega)
/-- Voronoi-like block `U_i` of `setVA` of vertices closest to `u_i` among `u_1, …, u_q`. -/
noncomputable def setU (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : Finset (RemVertices v₁ v₂) :=
  (setVA hT hv₁₂).filter fun y ↦ ∀ j : Fin (internalPathCount hT v₁ v₂), j ≠ i →
    T.weightedDist w (internalPathVertex hT hv₁₂ i).1 y.1 ≤
      T.weightedDist w (internalPathVertex hT hv₁₂ j).1 y.1
theorem setU_def (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : setU hT w hv₁₂ i = (setVA hT hv₁₂).filter fun y ↦
      ∀ j : Fin (internalPathCount hT v₁ v₂), j ≠ i →
        T.weightedDist w (internalPathVertex hT hv₁₂ i).1 y.1 ≤
          T.weightedDist w (internalPathVertex hT hv₁₂ j).1 y.1 := rfl
@[simp, grind =] theorem mem_setU (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (y : RemVertices v₁ v₂) :
    y ∈ setU hT w hv₁₂ i ↔ y ∈ setVA hT hv₁₂ ∧ ∀ j : Fin (internalPathCount hT v₁ v₂), j ≠ i →
      T.weightedDist w (internalPathVertex hT hv₁₂ i).1 y.1 ≤
        T.weightedDist w (internalPathVertex hT hv₁₂ j).1 y.1 := Finset.mem_filter
theorem internalPathVertex_mem_setVA (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : internalPathVertex hT hv₁₂ i ∈ setVA hT hv₁₂ := by
  have hi := i.2; dsimp only [internalPathCount] at hi
  rw [mem_setVA, mem_setV1, compV1Prime_def]; refine ⟨?_, fun hv₂_in ↦ ?_⟩
  · have h := getVert_mem_treePath_of_le hT (isPath_treePath hT v₁ v₂) (a := 1) (b := i.1 + 1)
      (c := (treePath hT v₁ v₂).length) (by omega) (by omega) le_rfl
    rw [SimpleGraph.Walk.getVert_length] at h
    exact edgeSide_tree_convex hT (T.self_mem_edgeSide _ _) (right_mem_compV1Prime hT hv₁₂) h
  · have hu_in := internalPathVertex_mem_treePath hT hv₁₂ i
    have hinter := (isPath_append_iff_inter_singleton
      (isPath_treePath hT v₁ (internalPathVertex hT hv₁₂ i).1)
      (isPath_treePath hT (internalPathVertex hT hv₁₂ i).1 v₂)).mp
      (treePath_eq_append_of_mem hT hu_in ▸ isPath_treePath hT v₁ v₂)
    exact remVertex_ne_v2 (internalPathVertex hT hv₁₂ i)
      (hinter v₂ hv₂_in (right_mem_treePath hT _ _)).symm
/-- Each internal path vertex `u_i` belongs to its own block `U_i`. -/
theorem internalPathVertex_mem_setU {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) :
    internalPathVertex hT hv₁₂ i ∈ setU hT w hv₁₂ i := by
  rw [mem_setU]; refine ⟨internalPathVertex_mem_setVA hT hv₁₂ i, fun _ _ ↦ ?_⟩
  rw [T.weightedDist_self (fun _ _ h ↦ hw.nonneg h)]
  exact T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) _ _
private lemma exists_proj_internalPathVertex (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {y : RemVertices v₁ v₂} (hy : y ∈ setVA hT hv₁₂) :
    ∃ i₀ : Fin (internalPathCount hT v₁ v₂), ∀ k ≤ (treePath hT v₁ v₂).length,
      (internalPathVertex hT hv₁₂ i₀).1 ∈
        (treePath hT y.1 ((treePath hT v₁ v₂).getVert k)).support := by
  have hlen_pos : 0 < (treePath hT v₁ v₂).length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hv₁₂)
  have hy_v1 := (mem_setV1 hT hv₁₂ y).mp ((mem_setVA hT hv₁₂ y).mp hy).1
  have hy_not_v2 := ((mem_setVA hT hv₁₂ y).mp hy).2
  have h1_mem : (treePath hT v₁ v₂).getVert 1 ∈ (treePath hT v₁ y.1).support :=
    (mem_support_treePath_comm hT y.1 v₁ _).mp
      (mem_treePath_of_mem_edgeSide_of_notMem hT hy_v1 (left_notMem_compV1Prime hT hv₁₂)).1
  let S : Finset ℕ := (Finset.range ((treePath hT v₁ v₂).length + 1)).filter
    fun k ↦ (treePath hT v₁ v₂).getVert k ∈ (treePath hT v₁ y.1).support
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1_mem⟩
  let k₀ : ℕ := S.max' ⟨1, h1S⟩; have hk₀_mem : k₀ ∈ S := S.max'_mem ⟨1, h1S⟩
  have hk₀_ge : 1 ≤ k₀ := Finset.le_max' S 1 h1S
  have hk₀_le : k₀ ≤ (treePath hT v₁ v₂).length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
  have hk₀_in := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_lt : k₀ < (treePath hT v₁ v₂).length := lt_of_le_of_ne hk₀_le fun heq ↦
    hy_not_v2 (by rw [heq, SimpleGraph.Walk.getVert_length] at hk₀_in; exact hk₀_in)
  let i₀ : Fin (internalPathCount hT v₁ v₂) := ⟨k₀ - 1, by dsimp [internalPathCount]; omega⟩
  have hi₀_idx : i₀.1 + 1 = k₀ := by dsimp [i₀]; omega
  refine ⟨i₀, fun k hk ↦ ?_⟩; rw [internalPathVertex_val, hi₀_idx]
  by_cases hle : k ≤ k₀
  · have hpk := getVert_mem_treePath_of_le hT (isPath_treePath hT v₁ v₂) (Nat.zero_le k) hle hk₀_le
    rw [SimpleGraph.Walk.getVert_zero] at hpk
    exact (mem_support_treePath_comm hT _ y.1 _).mp (mem_treePath_of_mem_left hT hk₀_in hpk)
  · have hk_ge : k₀ + 1 ≤ k := by omega
    let u₀ := (treePath hT v₁ v₂).getVert k₀; let w₁ := (treePath hT v₁ v₂).getVert (k₀ + 1)
    have hadj : T.Adj u₀ w₁ := (treePath hT v₁ v₂).adj_getVert_succ hk₀_lt
    have hw₁_not_1y : w₁ ∉ (treePath hT v₁ y.1).support := fun hw₁ ↦ by
      have := Finset.le_max' S (k₀ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw₁⟩); omega
    have hw₁_not_u₀y : w₁ ∉ (treePath hT u₀ y.1).support := fun hw₁ ↦ hw₁_not_1y <| by
      rw [treePath_eq_append_of_mem hT hk₀_in, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hw₁
    have hy_side : y.1 ∈ T.edgeSide u₀ w₁ := by
      by_contra hnot; exact hw₁_not_u₀y (mem_support_of_mem_edges
        (((isPath_treePath hT u₀ y.1).mem_edges_iff_notMem_edgeSide hT.isAcyclic
          (T.self_mem_edgeSide u₀ w₁)).mpr hnot)).2
    have hu₀_not_w₁k : u₀ ∉ (treePath hT w₁ ((treePath hT v₁ v₂).getVert k)).support := fun hu₀ ↦ by
      have hw₁_in := getVert_mem_treePath_of_le hT (isPath_treePath hT v₁ v₂)
        (Nat.le_succ k₀) hk_ge hk
      have hinter := (isPath_append_iff_inter_singleton
        (isPath_treePath hT u₀ w₁) (isPath_treePath hT w₁ ((treePath hT v₁ v₂).getVert k))).mp
        (treePath_eq_append_of_mem hT hw₁_in ▸
          isPath_treePath hT u₀ ((treePath hT v₁ v₂).getVert k))
      exact hadj.ne (hinter u₀ (left_mem_treePath hT u₀ w₁) hu₀)
    have hk_side_opp : (treePath hT v₁ v₂).getVert k ∈ T.edgeSide w₁ u₀ := by
      by_contra hnot; exact hu₀_not_w₁k (mem_support_of_mem_edges
        (((isPath_treePath hT w₁ ((treePath hT v₁ v₂).getVert k)).mem_edges_iff_notMem_edgeSide
          hT.isAcyclic (T.self_mem_edgeSide w₁ u₀)).mpr hnot)).2
    have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hadj
    exact (mem_treePath_of_mem_edgeSide_of_notMem hT hy_side
      fun h ↦ Finset.disjoint_left.mp hbr.disjoint_edgeSide h hk_side_opp).1
private lemma mem_setU_iff_eq_proj {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) {y : RemVertices v₁ v₂} {i₀ : Fin (internalPathCount hT v₁ v₂)}
    (hy : y ∈ setVA hT hv₁₂) (hproj : ∀ k ≤ (treePath hT v₁ v₂).length,
      (internalPathVertex hT hv₁₂ i₀).1 ∈
        (treePath hT y.1 ((treePath hT v₁ v₂).getVert k)).support)
    (i : Fin (internalPathCount hT v₁ v₂)) : y ∈ setU hT w hv₁₂ i ↔ i = i₀ := by
  rw [mem_setU]; refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hle := hmin i₀ (Ne.symm hne); have hi := i.2; dsimp only [internalPathCount] at hi
    have hadd := weightedDist_eq_add_of_mem_treePath hT hw (hproj (i.1 + 1) (by omega))
    rw [← internalPathVertex_val hT hv₁₂ i] at hadd
    have hpos := weightedDist_pos_of_ne hT hw fun h ↦ hne (internalPathVertex_injective hT hv₁₂
      (Subtype.ext h.symm))
    linarith [T.weightedDist_symm hw.symm y.1 (internalPathVertex hT hv₁₂ i).1,
      T.weightedDist_symm hw.symm y.1 (internalPathVertex hT hv₁₂ i₀).1]
  · subst i; refine ⟨hy, fun j _ ↦ ?_⟩; have hj := j.2; dsimp only [internalPathCount] at hj
    have hadd := weightedDist_eq_add_of_mem_treePath hT hw (hproj (j.1 + 1) (by omega))
    rw [← internalPathVertex_val hT hv₁₂ j] at hadd
    linarith [T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h)
        (internalPathVertex hT hv₁₂ i₀).1 (internalPathVertex hT hv₁₂ j).1,
      T.weightedDist_symm hw.symm y.1 (internalPathVertex hT hv₁₂ j).1,
      T.weightedDist_symm hw.symm y.1 (internalPathVertex hT hv₁₂ i₀).1]
/-- For `y ∈ U_i`, `u_i` lies on both `treePath hT y.1 v₂` and `treePath hT y.1 v₁`. -/
theorem internalPathVertex_mem_treePath_left_and_right {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {y : RemVertices v₁ v₂} (hy : y ∈ setU hT w hv₁₂ i) :
    (internalPathVertex hT hv₁₂ i).1 ∈ (treePath hT y.1 v₂).support ∧
      (internalPathVertex hT hv₁₂ i).1 ∈ (treePath hT y.1 v₁).support := by
  have hyVA := ((mem_setU hT w hv₁₂ i y).mp hy).1
  obtain ⟨i₀, hproj⟩ := exists_proj_internalPathVertex hT hv₁₂ hyVA
  have hi_eq := (mem_setU_iff_eq_proj hT hw hv₁₂ hyVA hproj i).mp hy; subst i
  have hL := hproj (treePath hT v₁ v₂).length le_rfl; rw [SimpleGraph.Walk.getVert_length] at hL
  have hR := hproj 0 (Nat.zero_le _); rw [SimpleGraph.Walk.getVert_zero] at hR; exact ⟨hL, hR⟩
/-- For `y ∈ U_i` and `j ≠ i`, `u_i` lies on `treePath hT y.1 u_j.1`. -/
theorem internalPathVertex_mem_treePath_other {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (internalPathCount hT v₁ v₂)}
    (_hij : j ≠ i) {y : RemVertices v₁ v₂} (hy : y ∈ setU hT w hv₁₂ i) :
    (internalPathVertex hT hv₁₂ i).1 ∈
      (treePath hT y.1 (internalPathVertex hT hv₁₂ j).1).support := by
  have hyVA := ((mem_setU hT w hv₁₂ i y).mp hy).1
  obtain ⟨i₀, hproj⟩ := exists_proj_internalPathVertex hT hv₁₂ hyVA
  have hi_eq := (mem_setU_iff_eq_proj hT hw hv₁₂ hyVA hproj i).mp hy; subst i
  have hj := j.2; dsimp only [internalPathCount] at hj; exact hproj (j.1 + 1) (by omega)
/-- The blocks `U₁, …, U_q` are pairwise disjoint. -/
theorem pairwise_disjoint_setU {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) : Pairwise (Disjoint on setU hT w hv₁₂) := by
  intro i j hij; refine Finset.disjoint_left.mpr fun y hyi hyj ↦ ?_
  have hyVA := ((mem_setU hT w hv₁₂ i y).mp hyi).1
  obtain ⟨i₀, hproj⟩ := exists_proj_internalPathVertex hT hv₁₂ hyVA
  exact hij (((mem_setU_iff_eq_proj hT hw hv₁₂ hyVA hproj i).mp hyi).trans
    ((mem_setU_iff_eq_proj hT hw hv₁₂ hyVA hproj j).mp hyj).symm)
/-- The blocks `U₁, …, U_q` cover `setVA hT hv₁₂` (even when `q = 0`, where `setVA = ∅`). -/
theorem biUnion_setU_eq_setVA {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) : Finset.univ.biUnion (setU hT w hv₁₂) = setVA hT hv₁₂ := by
  ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hy⟩ ↦ ((mem_setU hT w hv₁₂ i y).mp hy).1, fun hyVA ↦ ?_⟩
  obtain ⟨i₀, hproj⟩ := exists_proj_internalPathVertex hT hv₁₂ hyVA
  exact ⟨i₀, (mem_setU_iff_eq_proj hT hw hv₁₂ hyVA hproj i₀).mpr rfl⟩
/-- Geodesic decomposition between distinct blocks `y ∈ U_i` and `z ∈ U_j` (`i ≠ j`). -/
theorem treePath_eq_append_three_of_mem_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (internalPathCount hT v₁ v₂)}
    (hij : i ≠ j) {y z : RemVertices v₁ v₂} (hy : y ∈ setU hT w hv₁₂ i)
    (hz : z ∈ setU hT w hv₁₂ j) : treePath hT y.1 z.1 =
      (treePath hT y.1 (internalPathVertex hT hv₁₂ i).1).append
        ((treePath hT (internalPathVertex hT hv₁₂ i).1 (internalPathVertex hT hv₁₂ j).1).append
          (treePath hT (internalPathVertex hT hv₁₂ j).1 z.1)) := by
  let ui := (internalPathVertex hT hv₁₂ i).1; let uj := (internalPathVertex hT hv₁₂ j).1
  have hui_yj := internalPathVertex_mem_treePath_other hT hw hv₁₂ hij.symm hy
  have huj_iz := (mem_support_treePath_comm hT z.1 ui uj).mp
    (internalPathVertex_mem_treePath_other hT hw hv₁₂ hij hz)
  rw [← treePath_eq_append_of_mem hT huj_iz]
  refine treePath_eq_of_isPath hT ((isPath_append_iff_inter_singleton
    (isPath_treePath hT y.1 ui) (isPath_treePath hT ui z.1)).mpr fun x hx1 hx2 ↦ ?_)
  rw [treePath_eq_append_of_mem hT huj_iz, SimpleGraph.Walk.mem_support_append_iff] at hx2
  rcases hx2 with hx_ij | hx_jz
  · exact (isPath_append_iff_inter_singleton (isPath_treePath hT y.1 ui)
      (isPath_treePath hT ui uj)).mp
      (treePath_eq_append_of_mem hT hui_yj ▸ isPath_treePath hT y.1 uj) x hx1 hx_ij
  · exfalso; have hui_xj := mem_treePath_of_mem_left hT hui_yj hx1
    have huj_xi := mem_treePath_of_mem_left hT
      (internalPathVertex_mem_treePath_other hT hw hv₁₂ hij hz)
      ((mem_support_treePath_comm hT uj z.1 x).mp hx_jz)
    have hpos : 0 < T.weightedDist w ui uj := weightedDist_pos_of_ne hT hw
      fun h ↦ hij (internalPathVertex_injective hT hv₁₂ (Subtype.ext h))
    linarith [weightedDist_eq_add_of_mem_treePath hT hw hui_xj,
      weightedDist_eq_add_of_mem_treePath hT hw huj_xi, T.weightedDist_symm hw.symm ui uj]
/-- Support union decomposition for `y ∈ U_i`, `z ∈ U_j`, `i ≠ j`. -/
theorem support_treePath_eq_union_of_mem_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (internalPathCount hT v₁ v₂)}
    (hij : i ≠ j) {y z : RemVertices v₁ v₂} (hy : y ∈ setU hT w hv₁₂ i)
    (hz : z ∈ setU hT w hv₁₂ j) : (treePath hT y.1 z.1).support.toFinset =
      (treePath hT y.1 (internalPathVertex hT hv₁₂ i).1).support.toFinset ∪
        (treePath hT (internalPathVertex hT hv₁₂ i).1
          (internalPathVertex hT hv₁₂ j).1).support.toFinset ∪
        (treePath hT (internalPathVertex hT hv₁₂ j).1 z.1).support.toFinset := by
  ext x; simp only [List.mem_toFinset, Finset.mem_union,
    treePath_eq_append_three_of_mem_setU hT hw hv₁₂ hij hy hz,
    SimpleGraph.Walk.mem_support_append_iff, or_assoc]
/-- Three-segment weighted distance additivity for `y ∈ U_i`, `z ∈ U_j`, `i ≠ j`. -/
theorem weightedDist_eq_add_three_of_mem_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (internalPathCount hT v₁ v₂)}
    (hij : i ≠ j) {y z : RemVertices v₁ v₂} (hy : y ∈ setU hT w hv₁₂ i)
    (hz : z ∈ setU hT w hv₁₂ j) : T.weightedDist w y.1 z.1 =
      T.weightedDist w y.1 (internalPathVertex hT hv₁₂ i).1 +
        T.weightedDist w (internalPathVertex hT hv₁₂ i).1 (internalPathVertex hT hv₁₂ j).1 +
        T.weightedDist w (internalPathVertex hT hv₁₂ j).1 z.1 := by
  simp only [weightedDist_eq_treePath_weight hT hw]
  rw [treePath_eq_append_three_of_mem_setU hT hw hv₁₂ hij hy hz,
    SimpleGraph.Walk.weight_append, SimpleGraph.Walk.weight_append, add_assoc]
private lemma setU_tree_convex {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)} {y : RemVertices v₁ v₂}
    (hy : y ∈ setU hT w hv₁₂ i) {x : V}
    (hx : x ∈ (treePath hT y.1 (internalPathVertex hT hv₁₂ i).1).support) :
    ∃ hx', (⟨x, hx'⟩ : RemVertices v₁ v₂) ∈ setU hT w hv₁₂ i := by
  let ui := internalPathVertex hT hv₁₂ i
  have hy_v1 := (mem_setV1 hT hv₁₂ y).mp
    ((mem_setVA hT hv₁₂ y).mp ((mem_setU hT w hv₁₂ i y).mp hy).1).1
  have hui_v1 := (mem_setV1 hT hv₁₂ ui).mp
    ((mem_setVA hT hv₁₂ ui).mp (internalPathVertex_mem_setVA hT hv₁₂ i)).1
  have hx_v1 := edgeSide_tree_convex hT hy_v1 hui_v1 hx
  have hx_ne1 : x ≠ v₁ := fun h ↦ left_notMem_compV1Prime hT hv₁₂ (h ▸ hx_v1)
  have hui_y2 := (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hy).1
  have hx_ne2 : x ≠ v₂ := fun h ↦ by
    subst x; have hinter := (isPath_append_iff_inter_singleton
      (isPath_treePath hT y.1 ui.1) (isPath_treePath hT ui.1 v₂)).mp
      (treePath_eq_append_of_mem hT hui_y2 ▸ isPath_treePath hT y.1 v₂)
    exact remVertex_ne_v2 ui (hinter v₂ hx (right_mem_treePath hT ui.1 v₂)).symm
  have hx_rem : x ∈ ({v₁, v₂} : Finset V)ᶜ := by simp [hx_ne1, hx_ne2]
  refine ⟨hx_rem, ?_⟩; let x' : RemVertices v₁ v₂ := ⟨x, hx_rem⟩
  have hx_V1 : x' ∈ setV1 hT hv₁₂ := (mem_setV1 hT hv₁₂ x').mpr hx_v1
  have hx_VA : x' ∈ setVA hT hv₁₂ := by
    rw [mem_setVA]; refine ⟨hx_V1, fun hv₂_1x ↦ ?_⟩
    have hv₂_xy := mem_treePath_of_mem_setVB_of_mem_setVA hT hv₁₂
      ((mem_setVB hT hv₁₂ x').mpr ⟨hx_V1, hv₂_1x⟩) ((mem_setU hT w hv₁₂ i y).mp hy).1
    have hv₂_yui := support_treePath_subset_of_mem hT hx
      ((mem_support_treePath_comm hT x y.1 v₂).mp hv₂_xy)
    have hinter := (isPath_append_iff_inter_singleton
      (isPath_treePath hT y.1 ui.1) (isPath_treePath hT ui.1 v₂)).mp
      (treePath_eq_append_of_mem hT hui_y2 ▸ isPath_treePath hT y.1 v₂)
    exact remVertex_ne_v2 ui (hinter v₂ hv₂_yui (right_mem_treePath hT ui.1 v₂)).symm
  rw [mem_setU]; refine ⟨hx_VA, fun j hji ↦ ?_⟩
  linarith [weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_other hT hw hv₁₂ hji hy),
    weightedDist_eq_add_of_mem_treePath hT hw hx,
    weightedDist_triangle hT hw y.1 x (internalPathVertex hT hv₁₂ j).1,
    T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) ui.1 (internalPathVertex hT hv₁₂ j).1,
    T.weightedDist_symm hw.symm x ui.1,
    T.weightedDist_symm hw.symm x (internalPathVertex hT hv₁₂ j).1]
/-- Each induced subgraph `[U_i]` is a tree. -/
theorem isTree_induce_setU {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) :
    (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ setU hT w hv₁₂ i}).IsTree := by
  let ui := internalPathVertex hT hv₁₂ i; have hui_mem := internalPathVertex_mem_setU hT hw hv₁₂ i
  have hreach_ui : ∀ a : {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ setU hT w hv₁₂ i},
      (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ setU hT w hv₁₂ i}).Reachable
        a ⟨ui.1, ui.2, hui_mem⟩ := fun ⟨a, _, haU⟩ ↦
    ⟨(treePath hT a ui.1).induce _ fun _ hx ↦ setU_tree_convex hT hw hv₁₂ haU hx⟩
  exact ⟨@SimpleGraph.Connected.mk _ _
      (fun a b ↦ (hreach_ui a).trans (hreach_ui b).symm) ⟨⟨ui.1, ui.2, hui_mem⟩⟩,
    hT.isAcyclic.induce _⟩
/-- Below-diagonal block vanishing on `V_A`: for `j < i`, `r ∈ U_i`, `s ∈ U_j`, `R_{r, s} = 0`. -/
theorem reformulationMatrix_apply_eq_zero_of_lt_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (internalPathCount hT v₁ v₂)}
    (hji : j < i) {r s : RemVertices v₁ v₂} (hr : r ∈ setU hT w hv₁₂ i)
    (hs : s ∈ setU hT w hv₁₂ j) : reformulationMatrix T w v₁ v₂ r s = 0 := by
  have hij : i ≠ j := ne_of_gt hji
  have hrs : r ≠ s := fun h ↦
    Finset.disjoint_left.mp (pairwise_disjoint_setU hT hw hv₁₂ hij) hr (h ▸ hs)
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hrs]
  let ui := (internalPathVertex hT hv₁₂ i).1; let uj := (internalPathVertex hT hv₁₂ j).1
  have hi_bound := i.2; dsimp only [internalPathCount] at hi_bound; have hji_val : j.1 < i.1 := hji
  have hui_j2 : ui ∈ (treePath hT uj v₂).support := by
    have h := getVert_mem_treePath_of_le hT (isPath_treePath hT v₁ v₂)
      (a := j.1 + 1) (b := i.1 + 1) (c := (treePath hT v₁ v₂).length) (by omega) (by omega) le_rfl
    rwa [SimpleGraph.Walk.getVert_length] at h
  linarith [weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hr).2,
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hs).1,
    weightedDist_eq_add_three_of_mem_setU hT hw hv₁₂ hij hr hs,
    weightedDist_eq_add_of_mem_treePath hT hw (internalPathVertex_mem_treePath hT hv₁₂ i),
    weightedDist_eq_add_of_mem_treePath hT hw hui_j2, T.weightedDist_symm hw.symm v₁ v₂,
    T.weightedDist_symm hw.symm v₁ ui, T.weightedDist_symm hw.symm v₂ s.1,
    T.weightedDist_symm hw.symm uj s.1, T.weightedDist_symm hw.symm ui uj]
/-- `R[V_A, V_A]` is orthogonally similar to a block-upper-triangular matrix on `U_1, …, U_q`. -/
theorem blockUpperTriangular_reformulationSubmatrix_setVA {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    ((partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_setU hT hw hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_setU_eq_setVA hT hw hv₁₂)))ᵀ *
      reformulationSubmatrix T w v₁ v₂ (setVA hT hv₁₂) *
      partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_setU hT hw hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_setU_eq_setVA hT hw hv₁₂))).BlockTriangular
      Sigma.fst := by
  rw [transpose_partPermMatrix_mul_mul]; exact blockTriangular_submatrix_partSigmaEquiv_upper _ _
    fun _ _ hji _ hx _ hy ↦ reformulationMatrix_apply_eq_zero_of_lt_setU hT hw hv₁₂ hji
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
/-- Determinant factorization `det(R[V_A, V_A]) = ∏ i, det(R[U_i, U_i])`. -/
theorem det_reformulationSubmatrix_setVA {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    (reformulationSubmatrix T w v₁ v₂ (setVA hT hv₁₂)).det = ∏ i : Fin (internalPathCount hT v₁ v₂),
      (reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i)).det :=
  det_submatrix_eq_prod_of_blockUpperTriangular
    (pairwise_disjoint_setU hT hw hv₁₂) (biUnion_setU_eq_setVA hT hw hv₁₂)
    fun _ _ hji _ hr _ hs ↦ reformulationMatrix_apply_eq_zero_of_lt_setU hT hw hv₁₂ hji hr hs
end WithRem
end PartitionVA

/-! ### 4. Sub-Components `Q_{i1}, …, Q_{ip_i}` of `[U_i] \ {u_i}` and `det(R[U_i, U_i])` -/

section PartitionUi
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {v₁ v₂ : V}
/-- Number `p_i` of connected components of `[U_i] \ {u_i}`. -/
noncomputable def compQCount (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : ℕ :=
  remCompCount T ((setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i))
theorem compQCount_def (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : compQCount hT w hv₁₂ i =
      remCompCount T ((setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i)) := rfl
/-- Vertex sets `Q_{i1}, …, Q_{ip_i}` of the connected components of `[U_i] \ {u_i}`. -/
noncomputable def setQ (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    Finset (RemVertices v₁ v₂) :=
  remCompBlock T ((setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i)) k
theorem setQ_def (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) : setQ hT w hv₁₂ i k =
      remCompBlock T ((setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i)) k := rfl
theorem setQ_nonempty (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    (setQ hT w hv₁₂ i k).Nonempty := remCompBlock_nonempty k
theorem pairwise_disjoint_setQ (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : Pairwise (Disjoint on setQ hT w hv₁₂ i) :=
  pairwise_disjoint_remCompBlock _
theorem biUnion_setQ_eq_erase (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : Finset.univ.biUnion (setQ hT w hv₁₂ i) =
      (setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i) := biUnion_remCompBlock _
theorem setQ_subset_erase (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    setQ hT w hv₁₂ i k ⊆ (setU hT w hv₁₂ i).erase (internalPathVertex hT hv₁₂ i) :=
  remCompBlock_subset k
private lemma setU_tree_convex_pair {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)} {a b : RemVertices v₁ v₂}
    (ha : a ∈ setU hT w hv₁₂ i) (hb : b ∈ setU hT w hv₁₂ i) {x : V}
    (hx : x ∈ (treePath hT a.1 b.1).support) :
    ∃ hx', (⟨x, hx'⟩ : RemVertices v₁ v₂) ∈ setU hT w hv₁₂ i := by
  rcases support_treePath_subset_append hT a.1 (internalPathVertex hT hv₁₂ i).1 b.1 x hx with
    h1 | h2
  · exact setU_tree_convex hT hw hv₁₂ ha h1
  · exact setU_tree_convex hT hw hv₁₂ hb ((mem_support_treePath_comm hT _ b.1 x).mp h2)
/-- Vertices in distinct components `Q_{ir}` and `Q_{is}` (`r ≠ s`) are separated by `u_i`. -/
theorem internalPathVertex_mem_treePath_of_mem_setQ_ne {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {r s : Fin (compQCount hT w hv₁₂ i)} (hrs : r ≠ s) {a b : RemVertices v₁ v₂}
    (ha : a ∈ setQ hT w hv₁₂ i r) (hb : b ∈ setQ hT w hv₁₂ i s) :
    (internalPathVertex hT hv₁₂ i).1 ∈ (treePath hT a.1 b.1).support := by
  by_contra hnot
  apply not_forall_mem_of_mem_remCompBlock_ne hrs ha hb (treePath hT a.1 b.1); intro x hx
  have haU := Finset.mem_of_mem_erase (setQ_subset_erase hT w hv₁₂ i r ha)
  have hbU := Finset.mem_of_mem_erase (setQ_subset_erase hT w hv₁₂ i s hb)
  obtain ⟨hx', hxU⟩ := setU_tree_convex_pair hT hw hv₁₂ haU hbU hx
  exact ⟨hx', Finset.mem_erase.mpr ⟨fun heq ↦ hnot (congrArg Subtype.val heq ▸ hx), hxU⟩⟩
/-- Off-diagonal block vanishing `R_{a, b} = 0` for `a ∈ Q_{ir}`, `b ∈ Q_{is}`, `r ≠ s`. -/
theorem reformulationMatrix_apply_eq_zero_of_mem_setQ_ne {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {r s : Fin (compQCount hT w hv₁₂ i)} (hrs : r ≠ s) {a b : RemVertices v₁ v₂}
    (ha : a ∈ setQ hT w hv₁₂ i r) (hb : b ∈ setQ hT w hv₁₂ i s) :
    reformulationMatrix T w v₁ v₂ a b = 0 := by
  have hab : a ≠ b := fun h ↦
    Finset.disjoint_left.mp (pairwise_disjoint_setQ hT w hv₁₂ i hrs) ha (h ▸ hb)
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hab]
  have haU := Finset.mem_of_mem_erase (setQ_subset_erase hT w hv₁₂ i r ha)
  have hbU := Finset.mem_of_mem_erase (setQ_subset_erase hT w hv₁₂ i s hb)
  linarith [weightedDist_eq_add_of_mem_treePath hT hw (internalPathVertex_mem_treePath hT hv₁₂ i),
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ haU).2,
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hbU).1,
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_of_mem_setQ_ne hT hw hv₁₂ hrs ha hb),
    T.weightedDist_symm hw.symm v₁ v₂, T.weightedDist_symm hw.symm b.1 v₂,
    T.weightedDist_symm hw.symm v₁ (internalPathVertex hT hv₁₂ i).1,
    T.weightedDist_symm hw.symm b.1 (internalPathVertex hT hv₁₂ i).1]
/-- Vanishing `R_{u_i, x} = 0` for `x ∈ Q_{is}`. -/
theorem reformulationMatrix_internalPathVertex_setQ_eq_zero {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {s : Fin (compQCount hT w hv₁₂ i)} {x : RemVertices v₁ v₂} (hx : x ∈ setQ hT w hv₁₂ i s) :
    reformulationMatrix T w v₁ v₂ (internalPathVertex hT hv₁₂ i) x = 0 := by
  have hx_er := setQ_subset_erase hT w hv₁₂ i s hx
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ (Finset.ne_of_mem_erase hx_er).symm]
  linarith [weightedDist_eq_add_of_mem_treePath hT hw (internalPathVertex_mem_treePath hT hv₁₂ i),
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ (Finset.mem_of_mem_erase hx_er)).1,
    T.weightedDist_symm hw.symm v₁ v₂, T.weightedDist_symm hw.symm x.1 v₂,
    T.weightedDist_symm hw.symm v₁ (internalPathVertex hT hv₁₂ i).1,
    T.weightedDist_symm hw.symm x.1 (internalPathVertex hT hv₁₂ i).1]
/-- Vanishing `R_{x, u_i} = 0` for `x ∈ Q_{is}`. -/
theorem reformulationMatrix_setQ_internalPathVertex_eq_zero {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {s : Fin (compQCount hT w hv₁₂ i)} {x : RemVertices v₁ v₂} (hx : x ∈ setQ hT w hv₁₂ i s) :
    reformulationMatrix T w v₁ v₂ x (internalPathVertex hT hv₁₂ i) = 0 := by
  have hx_er := setQ_subset_erase hT w hv₁₂ i s hx
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ (Finset.ne_of_mem_erase hx_er)]
  linarith [weightedDist_eq_add_of_mem_treePath hT hw (internalPathVertex_mem_treePath hT hv₁₂ i),
    weightedDist_eq_add_of_mem_treePath hT hw
      (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ (Finset.mem_of_mem_erase hx_er)).2,
    T.weightedDist_symm hw.symm v₁ v₂,
    T.weightedDist_symm hw.symm v₁ (internalPathVertex hT hv₁₂ i).1,
    T.weightedDist_symm hw.symm v₂ (internalPathVertex hT hv₁₂ i).1]
/-- Combined partition `{u_i}, Q_{i1}, …, Q_{ip_i}` of `U_i`. -/
noncomputable def blockUi (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    Fin (compQCount hT w hv₁₂ i + 1) → Finset (RemVertices v₁ v₂) :=
  Fin.cases {internalPathVertex hT hv₁₂ i} (setQ hT w hv₁₂ i)
theorem blockUi_def (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    blockUi hT w hv₁₂ i = Fin.cases {internalPathVertex hT hv₁₂ i} (setQ hT w hv₁₂ i) := rfl
@[simp, grind =] theorem blockUi_zero (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    blockUi hT w hv₁₂ i 0 = {internalPathVertex hT hv₁₂ i} := rfl
@[simp, grind =] theorem blockUi_succ (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    blockUi hT w hv₁₂ i k.succ = setQ hT w hv₁₂ i k := rfl
theorem pairwise_disjoint_blockUi (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) : Pairwise (Disjoint on blockUi hT w hv₁₂ i) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨r, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨s, rfl⟩
  · exact absurd rfl hab
  · change Disjoint {internalPathVertex hT hv₁₂ i} (setQ hT w hv₁₂ i s)
    exact Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_erase.mp (setQ_subset_erase hT w hv₁₂ i s h)).1 rfl
  · change Disjoint (setQ hT w hv₁₂ i r) {internalPathVertex hT hv₁₂ i}
    exact Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_erase.mp (setQ_subset_erase hT w hv₁₂ i r h)).1 rfl
  · exact pairwise_disjoint_setQ hT w hv₁₂ i fun h ↦ hab (congrArg Fin.succ h)
theorem biUnion_blockUi_eq_setU {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) :
    Finset.univ.biUnion (blockUi hT w hv₁₂ i) = setU hT w hv₁₂ i := by
  ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    blockUi_zero, blockUi_succ, Finset.mem_singleton]
  have hcov := Finset.ext_iff.mp (biUnion_setQ_eq_erase hT w hv₁₂ i) z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase] at hcov; rw [hcov]
  by_cases hz : z = internalPathVertex hT hv₁₂ i
  · subst z; simp [internalPathVertex_mem_setU hT hw hv₁₂ i]
  · simp [hz]
private lemma offDiag_blockUi_eq_zero {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) {i : Fin (internalPathCount hT v₁ v₂)}
    {a b : Fin (compQCount hT w hv₁₂ i + 1)} (hab : a ≠ b) {x y : RemVertices v₁ v₂}
    (hx : x ∈ blockUi hT w hv₁₂ i a) (hy : y ∈ blockUi hT w hv₁₂ i b) :
    reformulationMatrix T w v₁ v₂ x y = 0 := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨r, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨s, rfl⟩
  · exact absurd rfl hab
  · rw [blockUi_zero, Finset.mem_singleton] at hx; rw [blockUi_succ] at hy
    subst x; exact reformulationMatrix_internalPathVertex_setQ_eq_zero hT hw hv₁₂ hy
  · rw [blockUi_succ] at hx; rw [blockUi_zero, Finset.mem_singleton] at hy
    subst y; exact reformulationMatrix_setQ_internalPathVertex_eq_zero hT hw hv₁₂ hx
  · rw [blockUi_succ] at hx hy
    exact reformulationMatrix_apply_eq_zero_of_mem_setQ_ne hT hw hv₁₂
      (fun h ↦ hab (congrArg Fin.succ h)) hx hy
/-- `R[U_i, U_i]` is orthogonally similar to a block-diagonal matrix on `{u_i}, Q_{i1}, …`. -/
theorem blockDiagonal_reformulationSubmatrix_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) :
    (partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_blockUi hT w hv₁₂ i))
        (biUnion_submatrixBlocks_eq_univ (biUnion_blockUi_eq_setU hT hw hv₁₂ i)))ᵀ *
      reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i) *
      partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_blockUi hT w hv₁₂ i))
        (biUnion_submatrixBlocks_eq_univ (biUnion_blockUi_eq_setU hT hw hv₁₂ i)) =
      Matrix.blockDiagonal' fun a : Fin (compQCount hT w hv₁₂ i + 1) ↦
        (reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i)).submatrix
          (Subtype.val : ↥(submatrixBlocks (setU hT w hv₁₂ i) (blockUi hT w hv₁₂ i) a) →
            ↥(setU hT w hv₁₂ i)) Subtype.val := by
  rw [transpose_partPermMatrix_mul_mul]; exact submatrix_partSigmaEquiv_eq_blockDiagonal _ _
    fun _ _ hab _ hx _ hy ↦ offDiag_blockUi_eq_zero hT hw hv₁₂ hab
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
/-- Determinant factorization `det(R[U_i, U_i]) = R_{u_i, u_i} * ∏ k, det(R[Q_{ik}, Q_{ik}])`. -/
theorem det_reformulationSubmatrix_setU {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) :
    (reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i)).det =
      reformulationMatrix T w v₁ v₂ (internalPathVertex hT hv₁₂ i) (internalPathVertex hT hv₁₂ i) *
        ∏ k : Fin (compQCount hT w hv₁₂ i),
          (reformulationSubmatrix T w v₁ v₂ (setQ hT w hv₁₂ i k)).det := by
  rw [reformulationSubmatrix_def, det_submatrix_eq_prod_of_blockDiagonal
    (pairwise_disjoint_blockUi hT w hv₁₂ i) (biUnion_blockUi_eq_setU hT hw hv₁₂ i)
    (fun _ _ hab _ hx _ hy ↦ offDiag_blockUi_eq_zero hT hw hv₁₂ hab hx hy), Fin.prod_univ_succ]
  exact congrArg₂ (· * ·) (det_reformulationSubmatrix_singleton (internalPathVertex hT hv₁₂ i))
    (Finset.prod_congr rfl fun _ _ ↦ rfl)
/-- Every vertex in `setQ hT w hv₁₂ i k` is distinct from `u_i`. -/
theorem ne_internalPathVertex_of_mem_setQ (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i))
    {z : RemVertices v₁ v₂} (hz : z ∈ setQ hT w hv₁₂ i k) :
    z.1 ≠ (internalPathVertex hT hv₁₂ i).1 :=
  fun h ↦ Finset.ne_of_mem_erase (setQ_subset_erase hT w hv₁₂ i k hz) (Subtype.ext h)
/-- Each `setQ hT w hv₁₂ i k` induces a connected subgraph of `T`. -/
theorem connected_induce_setQ (hT : T.IsTree) (w : V → V → ℝ) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ setQ hT w hv₁₂ i k}).Connected :=
  connected_induce_remCompBlock k
/-- Each `setQ hT w hv₁₂ i k` is closed under adjacency in `T \ {u_i.1}`. -/
theorem mem_setQ_of_adj {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i))
    {z : RemVertices v₁ v₂} (hz : z ∈ setQ hT w hv₁₂ i k) {y : V}
    (hy_ne : y ≠ (internalPathVertex hT hv₁₂ i).1) (hadj : T.Adj z.1 y) :
    ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ setQ hT w hv₁₂ i k := by
  let ui := internalPathVertex hT hv₁₂ i
  have hz_ne_ui := ne_internalPathVertex_of_mem_setQ hT w hv₁₂ i k hz
  have hzU := Finset.mem_of_mem_erase (setQ_subset_erase hT w hv₁₂ i k hz)
  have hzVA := ((mem_setU hT w hv₁₂ i z).mp hzU).1; have hzV1 := ((mem_setVA hT hv₁₂ z).mp hzVA).1
  have hp_zy := treePath_adj_support hT hadj
  have hy_ne1 : y ≠ v₁ := fun h ↦ by
    subst y; have hui_in := (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hzU).2
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hui_in
    rcases hui_in with heq | heq <;> [exact hz_ne_ui heq.symm; exact remVertex_ne_v1 ui heq]
  have hy_ne2 : y ≠ v₂ := fun h ↦ by
    subst y; have hui_in := (internalPathVertex_mem_treePath_left_and_right hT hw hv₁₂ hzU).1
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hui_in
    rcases hui_in with heq | heq <;> [exact hz_ne_ui heq.symm; exact remVertex_ne_v2 ui heq]
  have hy_rem : y ∈ ({v₁, v₂} : Finset V)ᶜ := by simp [hy_ne1, hy_ne2]
  let y' : RemVertices v₁ v₂ := ⟨y, hy_rem⟩
  have hyV1 : y' ∈ setV1 hT hv₁₂ := (mem_setV1 hT hv₁₂ y').mpr
    ((hadj.mem_edgeSide_iff_of_ne (remVertex_ne_v1 z) hy_ne1).mp ((mem_setV1 hT hv₁₂ z).mp hzV1))
  have hyVA : y' ∈ setVA hT hv₁₂ := by
    rw [mem_setVA]; refine ⟨hyV1, fun hv₂_1y ↦ ?_⟩
    have hv₂_zy := (mem_support_treePath_comm hT y z.1 v₂).mp
      (mem_treePath_of_mem_setVB_of_mem_setVA hT hv₁₂
        ((mem_setVB hT hv₁₂ y').mpr ⟨hyV1, hv₂_1y⟩) hzVA)
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hv₂_zy
    rcases hv₂_zy with heq | heq <;> [exact remVertex_ne_v2 z heq.symm; exact hy_ne2 heq.symm]
  obtain ⟨j, -, hyU_j⟩ := Finset.mem_biUnion.mp ((biUnion_setU_eq_setVA hT hw hv₁₂).symm ▸ hyVA)
  have hji : i = j := by
    by_contra hne
    have hui_zy : ui.1 ∈ (treePath hT z.1 y).support := by
      rw [treePath_eq_append_three_of_mem_setU hT hw hv₁₂ hne hzU hyU_j,
        SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hui_zy
    rcases hui_zy with heq | heq <;> [exact hz_ne_ui heq.symm; exact hy_ne heq.symm]
  subst j; exact ⟨hy_rem, mem_remCompBlock_of_adj hz
    (Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (congrArg Subtype.val h), hyU_j⟩) hadj⟩
/-- Each `setQ hT w hv₁₂ i k` contains a neighbor of `u_i` in `T`. -/
theorem exists_adj_setQ {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    ∃ u ∈ setQ hT w hv₁₂ i k, T.Adj (internalPathVertex hT hv₁₂ i).1 u.1 :=
  exists_adj_of_ergonomic hT (setQ_nonempty hT w hv₁₂ i k)
    (fun _ hz ↦ ne_internalPathVertex_of_mem_setQ hT w hv₁₂ i k hz)
    (fun _ hz _ hy hadj ↦ mem_setQ_of_adj hT hw hv₁₂ i k hz hy hadj)
/-- Each `setQ hT w hv₁₂ i k` is a connected component of `T.induce {x | x ≠ u_i.1}`. -/
theorem exists_connectedComponent_setQ {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (hv₁₂ : v₁ ≠ v₂) (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    ∃ C : (T.induce {x : V | x ≠ (internalPathVertex hT hv₁₂ i).1}).ConnectedComponent,
      ∀ x : {x : V | x ≠ (internalPathVertex hT hv₁₂ i).1},
        x ∈ C.supp ↔ ∃ hx, (⟨x.1, hx⟩ : RemVertices v₁ v₂) ∈ setQ hT w hv₁₂ i k :=
  exists_connectedComponent_of_ergonomic
    (fun _ hz ↦ ne_internalPathVertex_of_mem_setQ hT w hv₁₂ i k hz)
    (connected_induce_setQ hT w hv₁₂ i k)
    (fun _ hz _ hy hadj ↦ mem_setQ_of_adj hT hw hv₁₂ i k hz hy hadj)
end PartitionUi

/-! ### 5. Components `W₁, …, W_s` of `[V_B]` and Factorization of `det(R[V_B, V_B])` -/

section PartitionVB
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {v₁ v₂ : V}
/-- Number `s` of connected components of `[V_B]`. -/
noncomputable def compWCount (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) : ℕ := remCompCount T (setVB hT hv₁₂)
theorem compWCount_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    compWCount hT hv₁₂ = remCompCount T (setVB hT hv₁₂) := rfl
/-- Vertex sets `W₁, …, W_s` of the connected components of `[V_B]`. -/
noncomputable def setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (ν : Fin (compWCount hT hv₁₂)) :
    Finset (RemVertices v₁ v₂) := remCompBlock T (setVB hT hv₁₂) ν
theorem setW_def (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (ν : Fin (compWCount hT hv₁₂)) :
    setW hT hv₁₂ ν = remCompBlock T (setVB hT hv₁₂) ν := rfl
theorem setW_nonempty (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (ν : Fin (compWCount hT hv₁₂)) :
    (setW hT hv₁₂ ν).Nonempty := remCompBlock_nonempty ν
theorem pairwise_disjoint_setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Pairwise (Disjoint on setW hT hv₁₂) := pairwise_disjoint_remCompBlock _
theorem biUnion_setW_eq_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) :
    Finset.univ.biUnion (setW hT hv₁₂) = setVB hT hv₁₂ := biUnion_remCompBlock _
theorem setW_subset_setVB (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (ν : Fin (compWCount hT hv₁₂)) :
    setW hT hv₁₂ ν ⊆ setVB hT hv₁₂ := remCompBlock_subset ν
/-- For `i ≠ j`, `z_i ∈ W_i`, `z_j ∈ W_j`, the geodesic between `z_i` and `z_j` visits `v₂`. -/
theorem mem_treePath_of_mem_setW_ne (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    {i j : Fin (compWCount hT hv₁₂)} (hij : i ≠ j) {z₁ z₂ : RemVertices v₁ v₂}
    (hz₁ : z₁ ∈ setW hT hv₁₂ i) (hz₂ : z₂ ∈ setW hT hv₁₂ j) :
    v₂ ∈ (treePath hT z₁.1 z₂.1).support := by
  have hz₁B := setW_subset_setVB hT hv₁₂ i hz₁; have hz₂B := setW_subset_setVB hT hv₁₂ j hz₂
  have hz₁_v1 := (mem_setV1 hT hv₁₂ z₁).mp ((mem_setVB hT hv₁₂ z₁).mp hz₁B).1
  have hz₂_v1 := (mem_setV1 hT hv₁₂ z₂).mp ((mem_setVB hT hv₁₂ z₂).mp hz₂B).1
  have hnot_all := not_forall_mem_of_mem_remCompBlock_ne hij hz₁ hz₂ (treePath hT z₁.1 z₂.1)
  push Not at hnot_all; obtain ⟨x, hx_supp, hx_notB⟩ := hnot_all
  by_cases hx2 : x = v₂
  · exact hx2 ▸ hx_supp
  · have hx_v1 := edgeSide_tree_convex hT hz₁_v1 hz₂_v1 hx_supp
    have hx1 : x ≠ v₁ := fun h ↦ left_notMem_compV1Prime hT hv₁₂ (h ▸ hx_v1)
    have hx_rem : x ∈ ({v₁, v₂} : Finset V)ᶜ := by simp [hx1, hx2]
    have hxV1 : (⟨x, hx_rem⟩ : RemVertices v₁ v₂) ∈ setV1 hT hv₁₂ := (mem_setV1 hT hv₁₂ _).mpr hx_v1
    rw [← setVA_union_setVB_eq_setV1 hT hv₁₂, Finset.mem_union] at hxV1
    exact support_treePath_subset_of_mem hT hx_supp
      (mem_treePath_of_mem_setVB_of_mem_setVA hT hv₁₂ hz₁B (hxV1.resolve_right (hx_notB hx_rem)))
/-- Every vertex in `setW hT hv₁₂ k` is distinct from `v₂`. -/
theorem ne_right_of_mem_setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (k : Fin (compWCount hT hv₁₂))
    {z : RemVertices v₁ v₂} (_hz : z ∈ setW hT hv₁₂ k) : z.1 ≠ v₂ := remVertex_ne_v2 z
/-- Each `setW hT hv₁₂ k` induces a connected subgraph of `T`. -/
theorem connected_induce_setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (k : Fin (compWCount hT hv₁₂)) :
    (T.induce {x : V | ∃ hx, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ setW hT hv₁₂ k}).Connected :=
  connected_induce_remCompBlock k
/-- Each `setW hT hv₁₂ k` is closed under adjacency in `T \ {v₂}`. -/
theorem mem_setW_of_adj (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (k : Fin (compWCount hT hv₁₂))
    {z : RemVertices v₁ v₂} (hz : z ∈ setW hT hv₁₂ k) {y : V} (hy₂ : y ≠ v₂) (hadj : T.Adj z.1 y) :
    ∃ hy, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ setW hT hv₁₂ k := by
  have hzB := setW_subset_setVB hT hv₁₂ k hz; have hzV1 := ((mem_setVB hT hv₁₂ z).mp hzB).1
  have hp_zy := treePath_adj_support hT hadj
  have hy₁ : y ≠ v₁ := fun h ↦ by
    subst y
    have hv₂_in := (mem_support_treePath_comm hT v₁ z.1 v₂).mp ((mem_setVB hT hv₁₂ z).mp hzB).2
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hv₂_in
    rcases hv₂_in with heq | heq <;> [exact remVertex_ne_v2 z heq.symm; exact hy₂ heq.symm]
  have hy_rem : y ∈ ({v₁, v₂} : Finset V)ᶜ := by simp [hy₁, hy₂]
  let y' : RemVertices v₁ v₂ := ⟨y, hy_rem⟩
  have hyV1 : y' ∈ setV1 hT hv₁₂ := (mem_setV1 hT hv₁₂ y').mpr
    ((hadj.mem_edgeSide_iff_of_ne (remVertex_ne_v1 z) hy₁).mp ((mem_setV1 hT hv₁₂ z).mp hzV1))
  have hyB : y' ∈ setVB hT hv₁₂ := by
    rw [← setVA_union_setVB_eq_setV1 hT hv₁₂, Finset.mem_union] at hyV1
    refine hyV1.resolve_left fun hyVA ↦ ?_
    have hv₂_zy := mem_treePath_of_mem_setVB_of_mem_setVA hT hv₁₂ hzB hyVA
    rw [hp_zy, List.mem_cons, List.mem_singleton] at hv₂_zy
    rcases hv₂_zy with heq | heq <;> [exact remVertex_ne_v2 z heq.symm; exact hy₂ heq.symm]
  exact ⟨hy_rem, mem_remCompBlock_of_adj hz hyB hadj⟩
/-- Each `setW hT hv₁₂ k` contains a neighbor of `v₂` in `T`. -/
theorem exists_adj_setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂) (k : Fin (compWCount hT hv₁₂)) :
    ∃ u ∈ setW hT hv₁₂ k, T.Adj v₂ u.1 :=
  exists_adj_of_ergonomic hT (setW_nonempty hT hv₁₂ k)
    (fun _ hz ↦ ne_right_of_mem_setW hT hv₁₂ k hz)
    (fun _ hz _ hy₂ hadj ↦ mem_setW_of_adj hT hv₁₂ k hz hy₂ hadj)
/-- Each `setW hT hv₁₂ k` is a connected component of `T.induce {x : V | x ≠ v₂}`. -/
theorem exists_connectedComponent_setW (hT : T.IsTree) (hv₁₂ : v₁ ≠ v₂)
    (k : Fin (compWCount hT hv₁₂)) :
    ∃ C : (T.induce {x : V | x ≠ v₂}).ConnectedComponent, ∀ x : {x : V | x ≠ v₂},
      x ∈ C.supp ↔ ∃ hx, (⟨x.1, hx⟩ : RemVertices v₁ v₂) ∈ setW hT hv₁₂ k :=
  exists_connectedComponent_of_ergonomic
    (fun _ hz ↦ ne_right_of_mem_setW hT hv₁₂ k hz) (connected_induce_setW hT hv₁₂ k)
    (fun _ hz _ hy₂ hadj ↦ mem_setW_of_adj hT hv₁₂ k hz hy₂ hadj)
/-- Off-diagonal block vanishing `R_{a, b} = 0` for `a ∈ W_i`, `b ∈ W_j`, `i ≠ j`. -/
theorem reformulationMatrix_apply_eq_zero_of_mem_setW_ne {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) {i j : Fin (compWCount hT hv₁₂)} (hij : i ≠ j)
    {a b : RemVertices v₁ v₂} (ha : a ∈ setW hT hv₁₂ i) (hb : b ∈ setW hT hv₁₂ j) :
    reformulationMatrix T w v₁ v₂ a b = 0 := by
  have hab : a ≠ b := fun h ↦
    Finset.disjoint_left.mp (pairwise_disjoint_setW hT hv₁₂ hij) ha (h ▸ hb)
  rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hab]
  linarith [weightedDist_eq_add_of_mem_treePath hT hw
      (mem_treePath_of_mem_setW_ne hT hv₁₂ hij ha hb),
    weightedDist_eq_add_of_mem_treePath hT hw
      ((mem_setVB hT hv₁₂ a).mp (setW_subset_setVB hT hv₁₂ i ha)).2,
    T.weightedDist_symm hw.symm v₁ v₂, T.weightedDist_symm hw.symm v₁ a.1,
    T.weightedDist_symm hw.symm v₂ a.1]
/-- `R[V_B, V_B]` is orthogonally similar to a block-diagonal matrix on `W_1, …, W_s`. -/
theorem blockDiagonal_reformulationSubmatrix_setVB {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    (partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_setW hT hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_setW_eq_setVB hT hv₁₂)))ᵀ *
      reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂) *
      partPermMatrix (R := ℝ)
        (pairwise_disjoint_submatrixBlocks (pairwise_disjoint_setW hT hv₁₂))
        (biUnion_submatrixBlocks_eq_univ (biUnion_setW_eq_setVB hT hv₁₂)) =
      Matrix.blockDiagonal' fun ν : Fin (compWCount hT hv₁₂) ↦
        (reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂)).submatrix
          (Subtype.val : ↥(submatrixBlocks (setVB hT hv₁₂) (setW hT hv₁₂) ν) →
            ↥(setVB hT hv₁₂)) Subtype.val := by
  rw [transpose_partPermMatrix_mul_mul]; exact submatrix_partSigmaEquiv_eq_blockDiagonal _ _
    fun _ _ hij _ ha _ hb ↦ reformulationMatrix_apply_eq_zero_of_mem_setW_ne hT hw hv₁₂ hij
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
/-- Determinant factorization `det(R[V_B, V_B]) = ∏ ν, det(R[W_ν, W_ν])`. -/
theorem det_reformulationSubmatrix_setVB {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (hv₁₂ : v₁ ≠ v₂) :
    (reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂)).det =
      ∏ ν : Fin (compWCount hT hv₁₂),
        (reformulationSubmatrix T w v₁ v₂ (setW hT hv₁₂ ν)).det :=
  det_submatrix_eq_prod_of_blockDiagonal
    (pairwise_disjoint_setW hT hv₁₂) (biUnion_setW_eq_setVB hT hv₁₂)
    fun _ _ hij _ ha _ hb ↦ reformulationMatrix_apply_eq_zero_of_mem_setW_ne hT hw hv₁₂ hij ha hb
end PartitionVB

end Papers.arxiv_2207_12402

end
