module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
public import Papers.arxiv_2202_13844.IntegerWeights
import Papers.arxiv_2202_13844.BinaryTreeRealization
import Mathlib.Tactic.Ring

/-!
# Full Binary Witness Trees for Multi-Interval PCGs

This module formalizes Lemma 1 (, `13664-ARX.tex:223-231, 240, 255-258`)
of `arXiv:2202.13844v4` under standard Lean axioms, proving via rooted-tree sector decomposition
and `joinBinaryRoot` that every finite edge-weighted tree `(T, w)` can be transformed into an
edge-weighted full binary tree `(T*, w*)` preserving all pairwise leaf distances
(`Calamoneri2013`), and deducing that every $k$-interval-PCG (and every $2$-interval-PCG)
admits a full binary witness tree with natural-number weights and interval endpoints.

## Main declarations

- `Papers.arxiv_2202_13844.exists_isFullBinaryTree_preserving_treeDist`
  (`13664-ARX.tex:223-224`)
- `Papers.arxiv_2202_13844.exists_isFullBinaryTree_of_isMultiIntervalPCG`
- `Papers.arxiv_2202_13844.le_full_binary` (Lemma 1, ,
  `13664-ARX.tex:228-231`)
- `Papers.arxiv_2202_13844.exists_isFullBinaryTree_nat_weights_of_isMultiIntervalPCG`
  (`13664-ARX.tex:240, 255-258`)
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

section FullBinaryTree

/-! ### 1. Rooted Tree Sector Distance Identities -/

private lemma mem_sector_of_mem_uniquePath_support {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r₀ w v z : W}
    (hv : v ∈ hT.sector r₀ w) (hz : z ∈ (hT.uniquePath w v).support) :
    z ∈ hT.sector r₀ w := by
  have hz_rv : z ∈ (hT.uniquePath r₀ v).support := by
    rw [← hT.uniquePath_append_of_mem_support hv, Walk.mem_support_append_iff]
    exact Or.inr hz
  rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq] at hv ⊢
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_rv
  omega

private lemma child_mem_uniquePath_support_of_mem_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r₀ u c v : W}
    (hc : hT.IsChild r₀ u c) (hv : v ∈ hT.sector r₀ c) :
    c ∈ (hT.uniquePath u v).support := by
  rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]
  have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hc.isAncestor
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hv
  have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hc.isAncestor hv)
  omega

private lemma treeDist_eq_add_of_isChild_of_mem_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (w : Sym2 W → ℝ) {r₀ u c v : W}
    (hc : hT.IsChild r₀ u c) (hv : v ∈ hT.sector r₀ c) :
    treeDist hT w v u = treeDist hT w v c + w s(u, c) := by
  have hc_mem := child_mem_uniquePath_support_of_mem_sector hT hc hv
  rw [treeDist_comm hT w v u, ← treeDist_add_of_mem_support hT w hc_mem,
    treeDist_of_adj hT w hc.adj, treeDist_comm hT w c v, add_comm]

private lemma eq_or_mem_sector_of_mem_uniquePath_support {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r₀ u c v z : W}
    (hc : hT.IsChild r₀ u c) (hv : v ∈ hT.sector r₀ c)
    (hz : z ∈ (hT.uniquePath u v).support) :
    z = u ∨ z ∈ hT.sector r₀ c := by
  have hc_mem := child_mem_uniquePath_support_of_mem_sector hT hc hv
  rw [← hT.uniquePath_append_of_mem_support hc_mem, Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    have huc : T.dist u c = 1 := dist_eq_one_iff_adj.mpr hc.adj
    have h0 : T.dist u z = 0 ∨ T.dist z c = 0 := by omega
    rcases h0 with h0 | h0
    · exact Or.inl ((hT.connected.dist_eq_zero_iff.mp h0).symm)
    · rw [hT.connected.dist_eq_zero_iff.mp h0]
      exact Or.inr (hT.self_mem_sector r₀ c)
  · exact Or.inr (mem_sector_of_mem_uniquePath_support hT hv hz)

private lemma treeDist_eq_add_of_isChild_ne_of_mem_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (w : Sym2 W → ℝ) {r₀ u c₁ c₂ v₁ v₂ : W}
    (hc₁ : hT.IsChild r₀ u c₁) (hc₂ : hT.IsChild r₀ u c₂) (hne : c₁ ≠ c₂)
    (hv₁ : v₁ ∈ hT.sector r₀ c₁) (hv₂ : v₂ ∈ hT.sector r₀ c₂) :
    treeDist hT w v₁ v₂ = treeDist hT w v₁ u + treeDist hT w v₂ u := by
  have hp : ((hT.uniquePath v₁ u).append (hT.uniquePath u v₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath v₁ u).support_nodup,
      (hT.uniquePath_isPath u v₂).support_nodup.tail, ?_⟩
    intro x hx₁ y hx₂ hxy
    subst hxy
    rw [← hT.uniquePath_reverse u v₁, Walk.support_reverse, List.mem_reverse] at hx₁
    have hx₂_mem : x ∈ (hT.uniquePath u v₂).support := List.mem_of_mem_tail hx₂
    have hx_ne_u : x ≠ u := by
      intro hxu
      subst hxu
      have hnodup := (hT.uniquePath_isPath x v₂).support_nodup
      rw [← Walk.cons_tail_support (hT.uniquePath x v₂), List.nodup_cons] at hnodup
      exact hnodup.1 hx₂
    rcases eq_or_mem_sector_of_mem_uniquePath_support hT hc₁ hv₁ hx₁ with rfl | hx_c₁
    · exact hx_ne_u rfl
    · rcases eq_or_mem_sector_of_mem_uniquePath_support hT hc₂ hv₂ hx₂_mem with rfl | hx_c₂
      · exact hx_ne_u rfl
      · exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hx_c₁ hx_c₂
  rw [treeDist_eq_add_of_append_isPath hT w hp, treeDist_comm hT w u v₂]

private lemma exists_isLeaf_of_nontrivial {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ r₀ : W, T.IsLeaf r₀ := by
  classical
  cases nonempty_fintype W
  rcases exists_pair_ne W with ⟨x₀, y₀, hxy⟩
  rcases Finset.exists_max_image Finset.univ (T.vertexLength x₀) Finset.univ_nonempty with
    ⟨r₀, _, hmax⟩
  have hr₀_pos : 0 < T.vertexLength x₀ r₀ :=
    (hT.vertexLength_pos_of_ne hxy.symm).trans_le (hmax y₀ (Finset.mem_univ y₀))
  have hr₀_ne : r₀ ≠ x₀ := by
    rintro rfl
    simp at hr₀_pos
  refine ⟨r₀, isLeaf_iff.mpr ⟨hT.treeParent x₀ r₀, (hT.adj_treeParent hr₀_ne).symm, ?_⟩⟩
  intro z hz
  rcases (hT.adj_iff_isChild_or_isChild (o := x₀)).mp hz with hchild | hchild
  · have hlen := hchild.vertexLength_eq
    have hle := hmax z (Finset.mem_univ z)
    omega
  · exact (hT.isAncestor_treeParent_of_isChild hchild).symm

private lemma childrenFinset_eq_empty_iff_of_isLeaf {W : Type*}
    {T : SimpleGraph W} [T.LocallyFinite] (hT : T.IsTree) {r₀ : W} (hr₀ : T.IsLeaf r₀) (v : W) :
    hT.childrenFinset r₀ v = ∅ ↔ v ≠ r₀ ∧ T.IsLeaf v := by
  rcases isLeaf_iff.mp hr₀ with ⟨p₀, hadj₀, _⟩
  have hp₀_child : hT.IsChild r₀ r₀ p₀ := by
    rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp hadj₀ with h | h
    · exact h
    · exact (h.ne_root rfl).elim
  constructor
  · intro hemp
    have hvr₀ : v ≠ r₀ := by
      intro h
      subst h
      have : p₀ ∈ hT.childrenFinset v v := (hT.mem_childrenFinset_iff).mpr hp₀_child
      rw [hemp] at this
      exact Finset.notMem_empty p₀ this
    refine ⟨hvr₀, isLeaf_iff.mpr ⟨hT.treeParent r₀ v, (hT.adj_treeParent hvr₀).symm, ?_⟩⟩
    intro z hz
    rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp hz with hchild | hchild
    · have : z ∈ hT.childrenFinset r₀ v := (hT.mem_childrenFinset_iff).mpr hchild
      rw [hemp] at this
      exact (Finset.notMem_empty z this).elim
    · exact (hT.isAncestor_treeParent_of_isChild hchild).symm
  · rintro ⟨hvr₀, hleaf⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [hT.mem_childrenFinset_iff] at hc
    rcases isLeaf_iff.mp hleaf with ⟨w₀, _, huniq⟩
    have hp_eq : hT.treeParent r₀ v = w₀ := huniq _ (hT.adj_treeParent hvr₀).symm
    have hc_eq : c = w₀ := huniq _ hc.adj
    have hp_child : hT.IsChild r₀ c v := by
      rw [hc_eq, ← hp_eq]
      exact hT.isChild_treeParent hvr₀
    have h1 := hc.vertexLength_eq
    have h2 := hp_child.vertexLength_eq
    omega

/-! ### 2. Inductive Sector Realization via `joinBinaryRoot` -/

private def IsSectorRealized {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (w : Sym2 W → ℝ) (u : W) (S : Set W)
    {W' : Type} (T' : SimpleGraph W') (hT' : T'.IsTree) (r' : W')
    (w' : Sym2 W' → ℝ) (s : ℝ)
    (f : S ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v}) : Prop :=
  IsBinaryBranch T' r' ∧
  (∀ e : Sym2 W', 0 ≤ w' e) ∧
  0 ≤ s ∧
  (∀ x : S, treeDist hT' w' (f x).1 r' + s = treeDist hT w x.1 u) ∧
  (∀ x y : S, treeDist hT' w' (f x).1 (f y).1 = treeDist hT w x.1 y.1)

private lemma exists_isSectorRealized_singleton {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (w : Sym2 W → ℝ) (u : W) :
    ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
      (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
      (f : ({u} : Set W) ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
      IsSectorRealized hT w u {u} T' hT' r' w' s f := by
  let f : ({u} : Set W) ≃ {v : Unit | Subsingleton Unit ∨ (⊥ : SimpleGraph Unit).IsLeaf v} :=
    { toFun := fun _ ↦ ⟨(), Or.inl inferInstance⟩
      invFun := fun _ ↦ ⟨u, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [Set.mem_singleton_iff] at hx; exact hx.symm)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by cases y; rfl) }
  refine ⟨Unit, inferInstance, ⊥, isTree_bot_unit, (), fun _ ↦ 0, 0, f,
    isBinaryBranch_bot_unit, fun _ ↦ le_rfl, le_rfl, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [f]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp [f]

private lemma isSectorRealized_shift_child {W : Type*} {T : SimpleGraph W}
    {hT : T.IsTree} {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) {r₀ u c : W}
    (hc : hT.IsChild r₀ u c) {S : Set W} (hS : S ⊆ hT.sector r₀ c)
    {W' : Type} {T' : SimpleGraph W'} {hT' : T'.IsTree} {r' : W'}
    {w' : Sym2 W' → ℝ} {s : ℝ}
    {f : S ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v}}
    (hB : IsSectorRealized hT w c S T' hT' r' w' s f) :
    IsSectorRealized hT w u S T' hT' r' w' (s + w s(u, c)) f := by
  rcases hB with ⟨hbr, hw', hs, hroot, hpair⟩
  refine ⟨hbr, hw', add_nonneg hs (hw _), fun x ↦ ?_, hpair⟩
  have hmem : x.1 ∈ hT.sector r₀ c := hS x.2
  rw [← add_assoc, hroot x, treeDist_eq_add_of_isChild_of_mem_sector hT w hc hmem]

private noncomputable def setUnionSumEquiv {α : Type*} {S₁ S₂ : Set α} (hdisj : Disjoint S₁ S₂) :
    (S₁ ∪ S₂ : Set α) ≃ S₁ ⊕ S₂ := by
  classical
  exact
    { toFun := fun x ↦ if h : x.1 ∈ S₁ then .inl ⟨x.1, h⟩ else .inr ⟨x.1, x.2.resolve_left h⟩
      invFun := fun
        | .inl x => ⟨x.1, Or.inl x.2⟩
        | .inr y => ⟨y.1, Or.inr y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by by_cases h : x ∈ S₁ <;> simp [h]
      right_inv := fun
        | .inl ⟨x, hx⟩ => by simp [hx]
        | .inr ⟨y, hy⟩ => by
            have hny : y ∉ S₁ := Set.disjoint_right.mp hdisj hy
            simp [hny] }

private def setEqEquiv {α : Type*} {S₁ S₂ : Set α} (h : S₁ = S₂) : S₁ ≃ S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isSectorRealized_congr {W : Type*} {T : SimpleGraph W} {hT : T.IsTree}
    {w : Sym2 W → ℝ} {u : W} {S₁ S₂ : Set W} (h : S₁ = S₂)
    {W' : Type} {T' : SimpleGraph W'} {hT' : T'.IsTree} {r' : W'}
    {w' : Sym2 W' → ℝ} {s : ℝ}
    {f : S₂ ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v}}
    (hB : IsSectorRealized hT w u S₂ T' hT' r' w' s f) :
    IsSectorRealized hT w u S₁ T' hT' r' w' s ((setEqEquiv h).trans f) := by
  subst h
  rcases hB with ⟨hbr, hw', hs, hroot, hpair⟩
  exact ⟨hbr, hw', hs, fun x ↦ hroot x, fun x y ↦ hpair x y⟩

private theorem exists_isSectorRealized_combine {W : Type*} {T : SimpleGraph W}
    {hT : T.IsTree} {w : Sym2 W → ℝ} {u : W} {S₁ S₂ : Set W}
    (hdisj : Disjoint S₁ S₂)
    (hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, treeDist hT w x y = treeDist hT w x u + treeDist hT w y u)
    {W₁ : Type} [Finite W₁] {T₁ : SimpleGraph W₁} {hT₁ : T₁.IsTree} {r₁ : W₁}
    {w₁ : Sym2 W₁ → ℝ} {s₁ : ℝ}
    {f₁ : S₁ ≃ {v : W₁ | Subsingleton W₁ ∨ T₁.IsLeaf v}}
    (h₁ : IsSectorRealized hT w u S₁ T₁ hT₁ r₁ w₁ s₁ f₁)
    {W₂ : Type} [Finite W₂] {T₂ : SimpleGraph W₂} {hT₂ : T₂.IsTree} {r₂ : W₂}
    {w₂ : Sym2 W₂ → ℝ} {s₂ : ℝ}
    {f₂ : S₂ ≃ {v : W₂ | Subsingleton W₂ ∨ T₂.IsLeaf v}}
    (h₂ : IsSectorRealized hT w u S₂ T₂ hT₂ r₂ w₂ s₂ f₂) :
    ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
      (r' : W') (w' : Sym2 W' → ℝ)
      (f' : (S₁ ∪ S₂ : Set W) ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
      Nontrivial W' ∧
      IsFullBinaryTreeWithRoot T' r' ∧
      (∀ x : (S₁ ∪ S₂ : Set W), (f' x).1 ≠ r') ∧
      IsSectorRealized hT w u (S₁ ∪ S₂) T' hT' r' w' 0 f' := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  rcases h₁ with ⟨hbr₁, hw₁, hs₁, hroot₁, hpair₁⟩
  rcases h₂ with ⟨hbr₂, hw₂, hs₂, hroot₂, hpair₂⟩
  let W' := (Unit ⊕ W₁) ⊕ W₂
  let T' := joinBinaryRoot T₁ T₂ r₁ r₂
  let hT' : T'.IsTree := isTree_joinBinaryRoot hT₁ hT₂ r₁ r₂
  let r' : W' := .inl (.inl ())
  let w' : Sym2 W' → ℝ := joinBinaryWeight w₁ w₂ s₁ s₂
  have hfull' : IsFullBinaryTreeWithRoot T' r' :=
    isFullBinaryTreeWithRoot_joinBinaryRoot hbr₁ hbr₂
  have hnt' : Nontrivial W' :=
    ⟨.inl (.inl ()), .inl (.inr r₁), fun h ↦ Sum.inr_ne_inl (Sum.inl.inj h).symm⟩
  let hleaf_eq : T'.leafSet ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v} :=
    { toFun := fun v ↦ ⟨v.1, Or.inr (mem_leafSet_iff.mp v.2)⟩
      invFun := fun v ↦ ⟨v.1, mem_leafSet_iff.mpr (v.2.resolve_left (not_subsingleton _))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let f' : (S₁ ∪ S₂ : Set W) ≃ {v : W' | Subsingleton W' ∨ T'.IsLeaf v} :=
    (setUnionSumEquiv hdisj).trans
      ((f₁.sumCongr f₂).trans ((joinBinaryLeafEquiv hbr₁ hbr₂).trans hleaf_eq))
  have hf'_spec : ∀ x : (S₁ ∪ S₂ : Set W),
      (∃ x₁ : S₁, x.1 = x₁.1 ∧ (f' x).1 = .inl (.inr (f₁ x₁).1)) ∨
      (∃ x₂ : S₂, x.1 = x₂.1 ∧ (f' x).1 = .inr (f₂ x₂).1) := by
    intro x
    classical
    by_cases hx₁ : x.1 ∈ S₁
    · refine Or.inl ⟨⟨x.1, hx₁⟩, rfl, ?_⟩
      dsimp [f', hleaf_eq, setUnionSumEquiv]
      simp [hx₁]
    · refine Or.inr ⟨⟨x.1, x.2.resolve_left hx₁⟩, rfl, ?_⟩
      dsimp [f', hleaf_eq, setUnionSumEquiv]
      simp [hx₁]
  refine ⟨W', inferInstance, T', hT', r', w', f', hnt', hfull', ?_,
    isBinaryBranch_joinBinaryRoot hbr₁ hbr₂, joinBinaryWeight_nonneg hw₁ hw₂ hs₁ hs₂, le_rfl,
    ?_, ?_⟩
  · intro x
    rcases hf'_spec x with ⟨x₁, _, hx⟩ | ⟨x₂, _, hx⟩ <;> rw [hx]
    · exact fun h ↦ Sum.inr_ne_inl (Sum.inl.inj h)
    · exact Sum.inr_ne_inl
  · intro x
    rcases hf'_spec x with ⟨x₁, hx_eq, hx⟩ | ⟨x₂, hx_eq, hx⟩
    · rw [hx, add_zero, treeDist_joinBinaryRoot_inl_root hT₁ hT₂, hroot₁ x₁, hx_eq]
    · rw [hx, add_zero, treeDist_joinBinaryRoot_inr_root hT₁ hT₂, hroot₂ x₂, hx_eq]
  · intro x y
    rcases hf'_spec x with ⟨x₁, hx_eq, hx⟩ | ⟨x₂, hx_eq, hx⟩ <;>
      rcases hf'_spec y with ⟨y₁, hy_eq, hy⟩ | ⟨y₂, hy_eq, hy⟩
    · rw [hx, hy, treeDist_joinBinaryRoot_inl_inl hT₁ hT₂, hpair₁ x₁ y₁, hx_eq, hy_eq]
    · rw [hx, hy, treeDist_joinBinaryRoot_inl_inr hT₁ hT₂, hroot₁ x₁, hroot₂ y₂,
        ← hcross x₁.1 x₁.2 y₂.1 y₂.2, hx_eq, hy_eq]
    · rw [hx, hy, treeDist_joinBinaryRoot_inr_inl hT₁ hT₂, hroot₂ x₂, hroot₁ y₁,
        add_comm, ← hcross y₁.1 y₁.2 x₂.1 x₂.2, treeDist_comm, hx_eq, hy_eq]
    · rw [hx, hy, treeDist_joinBinaryRoot_inr_inr hT₁ hT₂, hpair₂ x₂ y₂, hx_eq, hy_eq]

private lemma exists_isSectorRealized_of_children_list {W : Type*}
    {T : SimpleGraph W} [T.LocallyFinite] (hT : T.IsTree) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e)
    (r₀ u : W) (cs : List W) (hcs_ne : cs ≠ []) (hcs_nodup : cs.Nodup)
    (hcs_child : ∀ c ∈ cs, hT.IsChild r₀ u c)
    (hcs_ih : ∀ c ∈ cs, ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W')
      (hT' : T'.IsTree) (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
      (f : {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} ≃
        {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
      IsSectorRealized hT w c
        {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} T' hT' r' w' s f) :
    ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
      (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
      (f : {v : W | (∃ c ∈ cs, v ∈ hT.sector r₀ c) ∧ hT.childrenFinset r₀ v = ∅} ≃
        {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
      IsSectorRealized hT w u
        {v : W | (∃ c ∈ cs, v ∈ hT.sector r₀ c) ∧ hT.childrenFinset r₀ v = ∅} T' hT' r' w' s f := by
  induction cs with
  | nil => exact (hcs_ne rfl).elim
  | cons c rest ih =>
    have hc : hT.IsChild r₀ u c := hcs_child c List.mem_cons_self
    rcases hcs_ih c List.mem_cons_self with ⟨W₁, hFW₁, T₁, hT₁, r₁, w₁, s₁, f₁, hB₁⟩
    have hsub :
        {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} ⊆ hT.sector r₀ c :=
      fun _ h ↦ h.1
    have hB₁_u := isSectorRealized_shift_child hw hc hsub hB₁
    cases rest with
    | nil =>
      have hset :
          {v : W | (∃ d ∈ ([c] : List W), v ∈ hT.sector r₀ d) ∧ hT.childrenFinset r₀ v = ∅} =
            {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} := by
        ext v; simp
      exact ⟨W₁, hFW₁, T₁, hT₁, r₁, w₁, s₁ + w s(u, c),
        (setEqEquiv hset).trans f₁, isSectorRealized_congr hset hB₁_u⟩
    | cons c' rest' =>
      rw [List.nodup_cons] at hcs_nodup
      rcases ih (List.cons_ne_nil c' rest') hcs_nodup.2
        (fun d hd ↦ hcs_child d (List.mem_cons_of_mem c hd))
        (fun d hd ↦ hcs_ih d (List.mem_cons_of_mem c hd)) with
        ⟨W₂, hFW₂, T₂, hT₂, r₂, w₂, s₂, f₂, hB₂⟩
      have hdisj :
          Disjoint {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅}
            {v : W | (∃ d ∈ c' :: rest', v ∈ hT.sector r₀ d) ∧ hT.childrenFinset r₀ v = ∅} := by
        rw [Set.disjoint_left]
        rintro v ⟨hvc, _⟩ ⟨⟨d, hd, hvd⟩, _⟩
        have hcd : c ≠ d := fun h ↦ hcs_nodup.1 (h ▸ hd)
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne hc (hcs_child d (List.mem_cons_of_mem c hd)) hcd)
          hvc hvd
      have hcross :
          ∀ x ∈ {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅},
          ∀ y ∈ {v : W | (∃ d ∈ c' :: rest', v ∈ hT.sector r₀ d) ∧ hT.childrenFinset r₀ v = ∅},
            treeDist hT w x y = treeDist hT w x u + treeDist hT w y u := by
        rintro x ⟨hxc, _⟩ y ⟨⟨d, hd, hyd⟩, _⟩
        have hcd : c ≠ d := fun h ↦ hcs_nodup.1 (h ▸ hd)
        exact treeDist_eq_add_of_isChild_ne_of_mem_sector hT w hc
          (hcs_child d (List.mem_cons_of_mem c hd)) hcd hxc hyd
      let _ : Fintype W₁ := hFW₁
      let _ : Fintype W₂ := hFW₂
      rcases exists_isSectorRealized_combine hdisj hcross hB₁_u hB₂ with
        ⟨W', hFW', T', hT', r', w', f', _, _, _, hcomb⟩
      have hset :
          {v : W | (∃ d ∈ c :: c' :: rest', v ∈ hT.sector r₀ d) ∧ hT.childrenFinset r₀ v = ∅} =
            {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} ∪
              {v : W | (∃ d ∈ c' :: rest', v ∈ hT.sector r₀ d) ∧
                hT.childrenFinset r₀ v = ∅} := by
        ext v
        simp only [Set.mem_union, Set.mem_ofPred, List.mem_cons, exists_eq_or_imp]
        tauto
      exact ⟨W', hFW', T', hT', r', w', 0, (setEqEquiv hset).trans f',
        isSectorRealized_congr hset hcomb⟩

private lemma exists_isSectorRealized {W : Type*} [Finite W]
    {T : SimpleGraph W} [T.LocallyFinite] (hT : T.IsTree) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e)
    (r₀ u : W) :
    ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
      (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
      (f : {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} ≃
        {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
      IsSectorRealized hT w u
        {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} T' hT' r' w' s f := by
  classical
  cases nonempty_fintype W
  suffices ∀ n : ℕ, ∀ u : W, Fintype.card W - T.vertexLength r₀ u = n →
      ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
        (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
        (f : {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} ≃
          {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
        IsSectorRealized hT w u
          {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} T' hT' r' w' s f by
    exact this _ u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn
    by_cases hemp : hT.childrenFinset r₀ u = ∅
    · have hchildren_emp : hT.children r₀ u = ∅ := by
        rw [← hT.coe_childrenFinset, hemp, Finset.coe_empty]
      have hsec : hT.sector r₀ u = {u} := by
        rw [hT.sector_eq_insert_biUnion_children, hchildren_emp]
        simp
      have hset : {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} = {u} := by
        ext v
        simp only [Set.mem_ofPred, hsec, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hemp⟩⟩
      rcases exists_isSectorRealized_singleton hT w u with
        ⟨W', hFW', T', hT', r', w', s, f, hreal⟩
      exact ⟨W', hFW', T', hT', r', w', s, (setEqEquiv hset).trans f,
        isSectorRealized_congr hset hreal⟩
    · have hne_list : (hT.childrenFinset r₀ u).toList ≠ [] :=
        fun hnil ↦ hemp (Finset.toList_eq_nil.mp hnil)
      have hchild : ∀ c ∈ (hT.childrenFinset r₀ u).toList, hT.IsChild r₀ u c := by
        intro c hc
        rw [Finset.mem_toList, hT.mem_childrenFinset_iff] at hc
        exact hc
      have h_ih : ∀ c ∈ (hT.childrenFinset r₀ u).toList,
          ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
            (r' : W') (w' : Sym2 W' → ℝ) (s : ℝ)
            (f : {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} ≃
              {v : W' | Subsingleton W' ∨ T'.IsLeaf v}),
            IsSectorRealized hT w c
              {v : W | v ∈ hT.sector r₀ c ∧ hT.childrenFinset r₀ v = ∅} T' hT' r' w' s f := by
        intro c hc
        have huc : hT.IsChild r₀ u c := hchild c hc
        have hlen_c : T.vertexLength r₀ c = T.vertexLength r₀ u + 1 := huc.vertexLength_eq
        have hcard_anc : T.vertexLength r₀ c + 1 ≤ Fintype.card W := by
          rw [← hT.card_ancestorFinset r₀ c]
          exact Finset.card_le_univ _
        have hlt : Fintype.card W - T.vertexLength r₀ c < n := by omega
        exact ih _ hlt c rfl
      rcases exists_isSectorRealized_of_children_list hT hw r₀ u
        (hT.childrenFinset r₀ u).toList hne_list (Finset.nodup_toList _) hchild h_ih with
        ⟨W', hFW', T', hT', r', w', s, f, hreal⟩
      have hset :
          {v : W | v ∈ hT.sector r₀ u ∧ hT.childrenFinset r₀ v = ∅} =
          {v : W | (∃ c ∈ (hT.childrenFinset r₀ u).toList, v ∈ hT.sector r₀ c) ∧
            hT.childrenFinset r₀ v = ∅} := by
        ext v
        simp only [Set.mem_ofPred, Finset.mem_toList, hT.mem_childrenFinset_iff]
        rw [hT.sector_eq_insert_biUnion_children]
        simp only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff]
        constructor
        · rintro ⟨rfl | ⟨c, huc, hvc⟩, hv_emp⟩
          · exact (hemp hv_emp).elim
          · exact ⟨⟨c, huc, hvc⟩, hv_emp⟩
        · rintro ⟨⟨c, huc, hvc⟩, hv_emp⟩
          exact ⟨Or.inr ⟨c, huc, hvc⟩, hv_emp⟩
      exact ⟨W', hFW', T', hT', r', w', s, (setEqEquiv hset).trans f,
        isSectorRealized_congr hset hreal⟩

/-! ### 3. Full Binary Tree Preservation and Lemma 1 -/

/-- Given any finite edge-weighted tree `(T, w)` on a nontrivial vertex type `W`, there exists an
edge-weighted full binary tree `(T*, w*)` on a finite vertex type `W*` together with a leaf
bijection `τ : T.leafSet ≃ T*.leafSet` preserving all pairwise leaf distances
(`13664-ARX.tex:223-224`, [Calamoneri2013]). -/
theorem exists_isFullBinaryTree_preserving_treeDist {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∃ (W' : Type) (_ : Fintype W') (T' : SimpleGraph W') (hT' : T'.IsTree)
      (w' : Sym2 W' → ℝ) (τ : T.leafSet ≃ T'.leafSet),
      Nontrivial W' ∧
      IsFullBinaryTree T' ∧
      (∀ e : Sym2 W', 0 ≤ w' e) ∧
      ∀ x y : T.leafSet,
        treeDist hT' w' (τ x).1 (τ y).1 = treeDist hT w x.1 y.1 := by
  classical
  cases nonempty_fintype W
  rcases exists_isLeaf_of_nontrivial hT with ⟨r₀, hr₀⟩
  rcases exists_isSectorRealized hT hw r₀ r₀ with
    ⟨W₀, hFW₀, T₀, hT₀, r'₀, w₀, s₀, f₀, hB₀⟩
  rcases exists_isSectorRealized_singleton hT w r₀ with
    ⟨Wu, hFWu, Tu, hTu, ru, wu, su, fu, hBu⟩
  have hdisj :
      Disjoint ({r₀} : Set W)
        {v : W | v ∈ hT.sector r₀ r₀ ∧ hT.childrenFinset r₀ v = ∅} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred,
      childrenFinset_eq_empty_iff_of_isLeaf hT hr₀]
    rintro ⟨_, hne, _⟩
    exact hne rfl
  have hcross :
      ∀ x ∈ ({r₀} : Set W),
      ∀ y ∈ {v : W | v ∈ hT.sector r₀ r₀ ∧ hT.childrenFinset r₀ v = ∅},
        treeDist hT w x y = treeDist hT w x r₀ + treeDist hT w y r₀ := by
    rintro x rfl y _
    rw [treeDist_self, zero_add, treeDist_comm]
  let _ : Fintype Wu := hFWu
  let _ : Fintype W₀ := hFW₀
  rcases exists_isSectorRealized_combine hdisj hcross hBu hB₀ with
    ⟨W', hFW', T', hT', r', w', f', hnt', hfull_r', _, _, hw', _, _, hpair⟩
  have hset :
      ({r₀} : Set W) ∪ {v : W | v ∈ hT.sector r₀ r₀ ∧ hT.childrenFinset r₀ v = ∅} =
        T.leafSet := by
    ext v
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred, hT.sector_root,
      Set.mem_univ, true_and, childrenFinset_eq_empty_iff_of_isLeaf hT hr₀, mem_leafSet_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hr₀) (fun h2 ↦ h2.2),
      fun h ↦ by by_cases hv : v = r₀ <;> [exact Or.inl hv; exact Or.inr ⟨hv, h⟩]⟩
  let hleaf_equiv : {v : W' | Subsingleton W' ∨ T'.IsLeaf v} ≃ T'.leafSet :=
    { toFun := fun v ↦ ⟨v.1, mem_leafSet_iff.mpr (v.2.resolve_left (not_subsingleton W'))⟩
      invFun := fun v ↦ ⟨v.1, Or.inr (mem_leafSet_iff.mp v.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let τ : T.leafSet ≃ T'.leafSet := ((setEqEquiv hset.symm).trans f').trans hleaf_equiv
  refine ⟨W', hFW', T', hT', w', τ, hnt',
    isFullBinaryTree_iff.mpr ⟨r', hfull_r'⟩, hw', fun x y ↦ ?_⟩
  exact hpair (setEqEquiv hset.symm x) (setEqEquiv hset.symm y)

/-- **Lemma 1 (general $k$-interval version, `13664-ARX.tex:228-231`)**:
For any $k$-interval-PCG `G`, there exists an edge-weighted full binary tree `(T*, w*)` witnessing
`IsMultiIntervalPCGOf k G` with the same disjoint intervals `[a i, b i]`. -/
theorem exists_isFullBinaryTree_of_isMultiIntervalPCG {V : Type*} {k : ℕ}
    {G : SimpleGraph V} (hG : IsMultiIntervalPCG k G) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
      (w : Sym2 W → ℝ) (a b : Fin k → ℝ) (σ : V ≃ T.leafSet),
      IsFullBinaryTree T ∧ IsMultiIntervalPCGOf k G hT w a b σ := by
  rw [isMultiIntervalPCG_iff] at hG
  rcases hG with ⟨W₀, hFW₀, T₀, hT₀, w₀, a, b, σ₀, h₀⟩
  rw [isMultiIntervalPCGOf_iff] at h₀
  rcases h₀ with ⟨hnt₀, hw₀, hab, hdisj, hadj₀⟩
  rcases exists_isFullBinaryTree_preserving_treeDist hT₀ hw₀ with
    ⟨W, hFW, T, hT, w, τ, hnt, hfull, hw, hdist⟩
  refine ⟨W, hFW, T, hT, w, a, b, σ₀.trans τ, hfull, ?_⟩
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨hnt, hw, hab, hdisj, fun u v huv ↦ ?_⟩
  simp only [Equiv.trans_apply, hdist (σ₀ u) (σ₀ v), hadj₀ huv]

/-- **Lemma 1 (, `13664-ARX.tex:228-231`)**:
Let `G` be a $2$-interval-PCG; then there exists an edge-weighted full binary tree `T` and two
disjoint intervals `[a 0, b 0]` and `[a 1, b 1]` witnessing `G`. -/
theorem le_full_binary {V : Type*} (G : SimpleGraph V) (hG : IsMultiIntervalPCG 2 G) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
      (w : Sym2 W → ℝ) (a b : Fin 2 → ℝ) (σ : V ≃ T.leafSet),
      IsFullBinaryTree T ∧ IsMultiIntervalPCGOf 2 G hT w a b σ :=
  exists_isFullBinaryTree_of_isMultiIntervalPCG hG

/-- **Combined Lemma 1 and Lemma 2 (`13664-ARX.tex:240, 255-258`)**:
Every $k$-interval-PCG is witnessed by a full binary tree with natural-number edge weights and
disjoint intervals with natural-number endpoints. -/
theorem exists_isFullBinaryTree_nat_weights_of_isMultiIntervalPCG {V : Type*} {k : ℕ}
    {G : SimpleGraph V} (hG : IsMultiIntervalPCG k G) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
      (w_nat : Sym2 W → ℕ) (a_nat b_nat : Fin k → ℕ) (σ : V ≃ T.leafSet),
      IsFullBinaryTree T ∧
      (∀ i : Fin k, a_nat i ≤ b_nat i) ∧
      IsMultiIntervalPCGOf k G hT (fun e ↦ (w_nat e : ℝ))
        (fun i ↦ (a_nat i : ℝ)) (fun i ↦ (b_nat i : ℝ)) σ := by
  rcases exists_isFullBinaryTree_of_isMultiIntervalPCG hG with
    ⟨W, hFW, T, hT, w, a, b, σ, hfull, hpcg⟩
  rcases exists_nat_weights_of_isMultiIntervalPCGOf hpcg with
    ⟨w_nat, a_nat, b_nat, hab, hnat⟩
  exact ⟨W, hFW, T, hT, w_nat, a_nat, b_nat, σ, hfull, hab, hnat⟩

end FullBinaryTree

end Papers.arxiv_2202_13844
