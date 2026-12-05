module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avah Banerjee, "An adjacency labeling
   scheme based on a tree-decomposition", arXiv:2201.04749, https://arxiv.org/abs/2201.04749.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04749.Defs

import Mathlib.Data.Finset.Card

/-!
# Proper Union Trees and Lemma 2 (Counterexample and Repair)

This module formalizes the union-tree machinery from Section 1.1 (`main.tex:178-197`) and
Lemma 2 from Section 3 (`main.tex:408-444`) of Avah Banerjee, *"An adjacency labeling scheme
based on a tree-decomposition"* (`arXiv:2201.04749`, `main.tex`):

## Main results

- **Hereditary closure of clique-width**: `hasCliqueWidth_of_embedding` and
  `isHereditary_hasCliqueWidth` (`main.tex:517`).
- **Proper union tree transformation (`main.tex:196`)**: `UnionTree.hasCliqueWidth`,
  `UnionTree.makeProper`, and `exists_properUnionTree_of_hasCliqueWidth` showing that every
  nonempty graph with `G.HasCliqueWidth k` admits a proper union tree of width `k`.
- **Lemma 2 (`lmm: node encoding`, `main.tex:419-444`)**:
  - `not_node_encoding_from_initial_labels`: disproof of the literal `main.tex:419-422` statement
    on the diamond graph `K₄ - e` (`cw = 2`), where two leaves `v₁, v₂ ∈ T_z` share the same
    initial label `c₀(v₁) = c₀(v₂) = 0` yet differ in adjacency to `u ∈ T_y`.
  - `node_encoding_of_subtree_exit_label`: sharp repair showing that storing a `k`-bit table (or
    the pair `(C_x(u), F_{w → x})`) at `u` determines `Adj u v` for all `v ∈ T_w ⊆ T_z` given
    `v`'s subtree-exit color `(T_w).color v` (specializing to `c₀(v)` when `T_w` is a leaf).
-/

public section

namespace Papers.arxiv_2201_04749

open SimpleGraph

/-! ### 1. Hereditary Closure of Clique-Width -/

section HereditaryCliqueWidth

private theorem exists_filterCwExpr {k : ℕ} :
    ∀ (e : CwExpr k) (p : e.Vertex → Bool),
      ∃ (e' : CwExpr k) (eq : e'.Vertex ≃ {x : e.Vertex // p x = true}),
        (∀ x, e'.label x = e.label (eq x).1) ∧
        (∀ x y, e'.graph.Adj x y ↔ e.graph.Adj (eq x).1 (eq y).1)
  | .empty, _ =>
      ⟨.empty,
        { toFun := fun x ↦ x.elim
          invFun := fun x ↦ x.1.elim
          left_inv := fun x ↦ x.elim
          right_inv := fun x ↦ x.1.elim },
        fun x ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex l, p => by
      cases hp : p () with
      | false =>
          refine ⟨.empty,
            { toFun := fun x ↦ x.elim
              invFun := fun ⟨⟨⟩, h⟩ ↦ False.elim (Bool.false_ne_true (hp ▸ h))
              left_inv := fun x ↦ x.elim
              right_inv := fun ⟨⟨⟩, h⟩ ↦ False.elim (Bool.false_ne_true (hp ▸ h)) },
            fun x ↦ x.elim, fun x _ ↦ x.elim⟩
      | true =>
          refine ⟨.vertex l,
            { toFun := fun _ ↦ ⟨(), hp⟩
              invFun := fun _ ↦ ()
              left_inv := fun ⟨⟩ ↦ rfl
              right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl },
            fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  | .union e₁ e₂, p => by
      obtain ⟨e₁', eq₁, hl₁, ha₁⟩ := exists_filterCwExpr e₁ (fun x ↦ p (.inl x))
      obtain ⟨e₂', eq₂, hl₂, ha₂⟩ := exists_filterCwExpr e₂ (fun y ↦ p (.inr y))
      refine ⟨.union e₁' e₂',
        { toFun := Sum.elim (fun x ↦ ⟨.inl (eq₁ x).1, (eq₁ x).2⟩)
            (fun y ↦ ⟨.inr (eq₂ y).1, (eq₂ y).2⟩)
          invFun := fun ⟨z, hz⟩ ↦ match z, hz with
            | .inl x, hx => .inl (eq₁.symm ⟨x, hx⟩)
            | .inr y, hy => .inr (eq₂.symm ⟨y, hy⟩)
          left_inv := fun z ↦ by
            rcases z with x | y
            · change Sum.inl (eq₁.symm (eq₁ x)) = Sum.inl x
              rw [eq₁.symm_apply_apply]
            · change Sum.inr (eq₂.symm (eq₂ y)) = Sum.inr y
              rw [eq₂.symm_apply_apply]
          right_inv := fun ⟨z, hz⟩ ↦ by
            rcases z with x | y
            · apply Subtype.ext
              exact congrArg Sum.inl (congrArg Subtype.val (eq₁.apply_symm_apply ⟨x, hz⟩))
            · apply Subtype.ext
              exact congrArg Sum.inr (congrArg Subtype.val (eq₂.apply_symm_apply ⟨y, hz⟩)) },
        fun x ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · exact hl₁ x
        · exact hl₂ y
      · rcases x with x | x <;> rcases y with y | y
        · simpa [CwExpr.graph_union] using ha₁ x y
        · simp [CwExpr.graph_union]
        · simp [CwExpr.graph_union]
        · simpa [CwExpr.graph_union] using ha₂ x y
  | .join s d hne e, p => by
      obtain ⟨e', eq, hl, ha⟩ := exists_filterCwExpr e p
      refine ⟨.join s d hne e', eq, hl, fun x y ↦ ?_⟩
      simp only [CwExpr.graph_join_adj, ha x y, hl x, hl y]
  | .relabel s d hne e, p => by
      obtain ⟨e', eq, hl, ha⟩ := exists_filterCwExpr e p
      refine ⟨.relabel s d hne e', eq, fun x ↦ ?_, ha⟩
      simp only [CwExpr.label_relabel, hl x]

/-- Induced subgraphs preserve `HasCliqueWidth k` (`main.tex:517`). -/
theorem hasCliqueWidth_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {k : ℕ} (hG : G.HasCliqueWidth k) : H.HasCliqueWidth k := by
  classical
  obtain ⟨e, ⟨iso⟩⟩ := hG
  let p : e.Vertex → Bool := fun x ↦ decide (iso x ∈ Set.range f)
  obtain ⟨e', eq, _, ha⟩ := exists_filterCwExpr e p
  have hmem : ∀ x : e'.Vertex, iso (eq x).1 ∈ Set.range f := fun x ↦ of_decide_eq_true (eq x).2
  let toH : e'.Vertex → W := fun x ↦ (hmem x).choose
  have htoH : ∀ x, f (toH x) = iso (eq x).1 := fun x ↦ (hmem x).choose_spec
  have hbij : Function.Bijective toH := by
    refine ⟨fun x y hxy ↦ eq.injective (Subtype.ext (iso.injective ?_)), fun w ↦ ?_⟩
    · rw [← htoH x, ← htoH y, hxy]
    · obtain ⟨v, hv⟩ := iso.surjective (f w)
      have hpv : p v = true := decide_eq_true ⟨w, hv.symm⟩
      refine ⟨eq.symm ⟨v, hpv⟩, f.injective ?_⟩
      rw [htoH, eq.apply_symm_apply, hv]
  refine ⟨e', ⟨Equiv.ofBijective toH hbij, fun {x y} ↦ ?_⟩⟩
  have h1 : (Equiv.ofBijective toH hbij) x = toH x := rfl
  have h2 : (Equiv.ofBijective toH hbij) y = toH y := rfl
  rw [h1, h2, ← f.map_adj_iff, htoH x, htoH y, iso.map_adj_iff]
  exact (ha x y).symm

/-- For every `k : ℕ`, having clique-width at most `k` is a hereditary graph property
(`main.tex:517`). -/
theorem isHereditary_hasCliqueWidth.{u} (k : ℕ) :
    IsHereditary (fun {V : Type u} (G : SimpleGraph V) ↦ G.HasCliqueWidth k) := by
  rw [isHereditary_iff]
  intro _ _ _ _ hG ⟨f⟩
  exact hasCliqueWidth_of_embedding f hG

end HereditaryCliqueWidth

/-! ### 2. Equivalence of `CwExpr k` and `UnionTree k`, and Proper Union Trees -/

section ProperUnionTrees

private theorem exists_applyOpsCwExpr {k : ℕ} (ops : List (DecoratorOp k)) (e : CwExpr k) :
    ∃ (e' : CwExpr k) (eq : e'.Vertex ≃ e.Vertex),
      (∀ x, e'.label x = applyOpsColor ops (e.label (eq x))) ∧
      (∀ x y, e'.graph.Adj x y ↔
        e.graph.Adj (eq x) (eq y) ∨ opsJoins ops (e.label (eq x)) (e.label (eq y)) = true) := by
  induction ops generalizing e with
  | nil =>
      refine ⟨e, Equiv.refl _, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  | cons op rest ih =>
      cases op with
      | join s d hne =>
          obtain ⟨e', eq, hl, ha⟩ := ih (.join s d hne e)
          refine ⟨e', eq, fun x ↦ by simpa [applyOpsColor_cons] using hl x, fun x y ↦ ?_⟩
          rw [ha x y, CwExpr.graph_join_adj, CwExpr.label_join, CwExpr.label_join]
          simp only [opsJoins_cons_join, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          tauto
      | relabel s d =>
          by_cases hsd : s = d
          · subst hsd
            obtain ⟨e', eq, hl, ha⟩ := ih e
            refine ⟨e', eq, fun x ↦ ?_, fun x y ↦ ?_⟩
            · rw [hl x, applyOpsColor_cons, DecoratorOp.applyColor_relabel]
              split_ifs with h <;> simp [h]
            · rw [ha x y, opsJoins_cons_relabel]
              split_ifs with h1 h2 h2 <;> simp [h1, h2]
          · obtain ⟨e', eq, hl, ha⟩ := ih (.relabel s d hsd e)
            refine ⟨e', eq, fun x ↦ ?_, fun x y ↦ ?_⟩
            · simpa [applyOpsColor_cons, CwExpr.label_relabel] using hl x
            · simpa [opsJoins_cons_relabel, CwExpr.graph_relabel, CwExpr.label_relabel] using ha x y

private theorem exists_cwExpr_of_unionTree {k : ℕ} (T : UnionTree k) :
    ∃ (e : CwExpr k) (iso : e.graph ≃g T.graph), ∀ x, e.label x = T.color (iso x) := by
  induction T with
  | leaf c =>
      refine ⟨.vertex c, { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ ?_ },
        fun _ ↦ by simp⟩
      cases a; cases b; simp
  | node l r ops ihl ihr =>
      obtain ⟨el, isol, hl⟩ := ihl
      obtain ⟨er, isor, hr⟩ := ihr
      obtain ⟨e', eq, hle, hae⟩ := exists_applyOpsCwExpr ops (.union el er)
      let eSum : (CwExpr.union el er).Vertex ≃ l.Leaf ⊕ r.Leaf :=
        isol.toEquiv.sumCongr isor.toEquiv
      refine ⟨e', { toEquiv := eq.trans eSum, map_rel_iff' := fun {x y} ↦ ?_ }, fun x ↦ ?_⟩
      · change (UnionTree.node l r ops).graph.Adj (eSum (eq x)) (eSum (eq y)) ↔ e'.graph.Adj x y
        rw [hae x y]
        rcases hx : eq x with a | a <;> rcases hy : eq y with b | b
        · simp only [eSum, Equiv.sumCongr_apply, Sum.map_inl, UnionTree.graph_adj_iff,
            UnionTree.adjBool_node_inl_inl, Bool.or_eq_true, CwExpr.graph_union, sum_adj_inl,
            CwExpr.label_union_inl, hl a, hl b]
          have hiso : l.adjBool (isol a) (isol b) = true ↔ el.graph.Adj a b := by
            rw [← UnionTree.graph_adj_iff, isol.map_adj_iff]
          exact or_congr_left hiso
        · simp only [eSum, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, UnionTree.graph_adj_iff,
            UnionTree.adjBool_node_inl_inr, CwExpr.graph_union, CwExpr.label_union_inl,
            CwExpr.label_union_inr, hl a, hr b]
          simp [SimpleGraph.sum_adj]
        · simp only [eSum, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, UnionTree.graph_adj_iff,
            UnionTree.adjBool_node_inr_inl, CwExpr.graph_union, CwExpr.label_union_inr,
            CwExpr.label_union_inl, hr a, hl b]
          simp [SimpleGraph.sum_adj]
        · simp only [eSum, Equiv.sumCongr_apply, Sum.map_inr, UnionTree.graph_adj_iff,
            UnionTree.adjBool_node_inr_inr, Bool.or_eq_true, CwExpr.graph_union, sum_adj_inr,
            CwExpr.label_union_inr, hr a, hr b]
          have hiso : r.adjBool (isor a) (isor b) = true ↔ er.graph.Adj a b := by
            rw [← UnionTree.graph_adj_iff, isor.map_adj_iff]
          exact or_congr_left hiso
      · rw [hle x]
        change applyOpsColor ops ((CwExpr.union el er).label (eq x)) =
          (UnionTree.node l r ops).color (eSum (eq x))
        rcases hx : eq x with a | a
        · simp [eSum, hl a]
        · simp [eSum, hr a]

/-- Every graph represented by a `UnionTree k` has clique-width at most `k`. -/
theorem UnionTree.hasCliqueWidth {k : ℕ} (T : UnionTree k) : T.graph.HasCliqueWidth k := by
  obtain ⟨e, iso, _⟩ := exists_cwExpr_of_unionTree T
  exact ⟨e, ⟨iso⟩⟩

/-- Appends a decorator list `extra` to the root of a `UnionTree k` (absorbing relabels into
the leaf label if `T` is a single leaf). -/
@[expose] def UnionTree.appendDecorator {k : ℕ} (extra : List (DecoratorOp k)) :
    UnionTree k → UnionTree k
  | .leaf c => .leaf (applyOpsColor extra c)
  | .node l r ops => .node l r (ops ++ extra)

/-- Canonical leaf equivalence between `(T.appendDecorator extra).Leaf` and `T.Leaf`. -/
@[expose] def UnionTree.appendDecoratorLeafEquiv {k : ℕ} (extra : List (DecoratorOp k)) :
    (T : UnionTree k) → (T.appendDecorator extra).Leaf ≃ T.Leaf
  | .leaf _ => { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  | .node _ _ _ => { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

theorem UnionTree.appendDecorator_numLeaves {k : ℕ} (extra : List (DecoratorOp k))
    (T : UnionTree k) : (T.appendDecorator extra).numLeaves = T.numLeaves := by
  cases T <;> simp [appendDecorator]

theorem UnionTree.appendDecorator_color {k : ℕ} (extra : List (DecoratorOp k))
    (T : UnionTree k) (u : (T.appendDecorator extra).Leaf) :
    (T.appendDecorator extra).color u =
      applyOpsColor extra (T.color (T.appendDecoratorLeafEquiv extra u)) := by
  cases T with
  | leaf c =>
      cases u
      exact (UnionTree.color_leaf (applyOpsColor extra c) ()).trans
        (congrArg (applyOpsColor extra) (UnionTree.color_leaf c ()).symm)
  | node l r ops =>
      rcases u with a | b
      · change (UnionTree.node l r (ops ++ extra)).color (.inl a) =
          applyOpsColor extra ((UnionTree.node l r ops).color (.inl a))
        simp [applyOpsColor_append]
      · change (UnionTree.node l r (ops ++ extra)).color (.inr b) =
          applyOpsColor extra ((UnionTree.node l r ops).color (.inr b))
        simp [applyOpsColor_append]

theorem UnionTree.appendDecorator_adjBool {k : ℕ} (extra : List (DecoratorOp k))
    (T : UnionTree k) (u v : (T.appendDecorator extra).Leaf) :
    (T.appendDecorator extra).adjBool u v =
      (T.adjBool (T.appendDecoratorLeafEquiv extra u) (T.appendDecoratorLeafEquiv extra v) ||
        opsJoins extra (T.color (T.appendDecoratorLeafEquiv extra u))
          (T.color (T.appendDecoratorLeafEquiv extra v))) := by
  cases T with
  | leaf c =>
      cases u; cases v
      exact (UnionTree.adjBool_leaf (applyOpsColor extra c) () ()).trans
        (by rw [UnionTree.adjBool_leaf, UnionTree.color_leaf, opsJoins_self]; rfl)
  | node l r ops =>
      rcases u with a | a <;> rcases v with b | b
      · change (UnionTree.node l r (ops ++ extra)).adjBool (.inl a) (.inl b) =
          ((UnionTree.node l r ops).adjBool (.inl a) (.inl b) ||
            opsJoins extra ((UnionTree.node l r ops).color (.inl a))
              ((UnionTree.node l r ops).color (.inl b)))
        simp [opsJoins_append, Bool.or_assoc]
      · change (UnionTree.node l r (ops ++ extra)).adjBool (.inl a) (.inr b) =
          ((UnionTree.node l r ops).adjBool (.inl a) (.inr b) ||
            opsJoins extra ((UnionTree.node l r ops).color (.inl a))
              ((UnionTree.node l r ops).color (.inr b)))
        simp [opsJoins_append]
      · change (UnionTree.node l r (ops ++ extra)).adjBool (.inr a) (.inl b) =
          ((UnionTree.node l r ops).adjBool (.inr a) (.inl b) ||
            opsJoins extra ((UnionTree.node l r ops).color (.inr a))
              ((UnionTree.node l r ops).color (.inl b)))
        simp [opsJoins_append]
      · change (UnionTree.node l r (ops ++ extra)).adjBool (.inr a) (.inr b) =
          ((UnionTree.node l r ops).adjBool (.inr a) (.inr b) ||
            opsJoins extra ((UnionTree.node l r ops).color (.inr a))
              ((UnionTree.node l r ops).color (.inr b)))
        simp [opsJoins_append, Bool.or_assoc]

/-- Converts a `CwExpr k` into `Option (UnionTree k)` (`none` iff the expression is empty). -/
def ofCwExprOpt {k : ℕ} : CwExpr k → Option (UnionTree k)
  | .empty => none
  | .vertex l => some (.leaf l)
  | .union e₁ e₂ =>
      match ofCwExprOpt e₁, ofCwExprOpt e₂ with
      | none, o => o
      | o, none => o
      | some t₁, some t₂ => some (.node t₁ t₂ [])
  | .join s d hne e => (ofCwExprOpt e).map (UnionTree.appendDecorator [.join s d hne])
  | .relabel s d _ e => (ofCwExprOpt e).map (UnionTree.appendDecorator [.relabel s d])

private theorem ofCwExprOpt_none_isEmpty {k : ℕ} :
    ∀ (e : CwExpr k), ofCwExprOpt e = none → IsEmpty e.Vertex
  | .empty, _ => inferInstanceAs (IsEmpty Empty)
  | .vertex _, h => by simp [ofCwExprOpt] at h
  | .union e₁ e₂, h => by
      dsimp only [ofCwExprOpt] at h
      cases h₁ : ofCwExprOpt e₁ <;> cases h₂ : ofCwExprOpt e₂
      · have := ofCwExprOpt_none_isEmpty e₁ h₁
        have := ofCwExprOpt_none_isEmpty e₂ h₂
        exact inferInstanceAs (IsEmpty (e₁.Vertex ⊕ e₂.Vertex))
      · rw [h₁, h₂] at h; cases h
      · rw [h₁, h₂] at h; cases h
      · rw [h₁, h₂] at h; cases h
  | .join _ _ _ e, h => by
      dsimp only [ofCwExprOpt] at h
      cases he : ofCwExprOpt e
      · exact ofCwExprOpt_none_isEmpty e he
      · rw [he] at h; cases h
  | .relabel _ _ _ e, h => by
      dsimp only [ofCwExprOpt] at h
      cases he : ofCwExprOpt e
      · exact ofCwExprOpt_none_isEmpty e he
      · rw [he] at h; cases h

private theorem ofCwExprOpt_some_iso {k : ℕ} :
    ∀ (e : CwExpr k) (T : UnionTree k), ofCwExprOpt e = some T →
      ∃ eq : e.Vertex ≃ T.Leaf,
        (∀ x y, e.graph.Adj x y ↔ T.graph.Adj (eq x) (eq y)) ∧
        (∀ x, e.label x = T.color (eq x))
  | .empty, _, h => by cases h
  | .vertex l, T, h => by
      cases Option.some.inj h
      refine ⟨Equiv.refl _, fun x y ↦ ?_, fun _ ↦ by simp⟩
      simp [CwExpr.graph, CwExpr.adjRel]
  | .union e₁ e₂, T, h => by
      dsimp only [ofCwExprOpt] at h
      cases h₁ : ofCwExprOpt e₁ <;> cases h₂ : ofCwExprOpt e₂
      · rw [h₁, h₂] at h; cases h
      · rw [h₁, h₂] at h
        cases Option.some.inj h
        have hE : IsEmpty e₁.Vertex := ofCwExprOpt_none_isEmpty e₁ h₁
        obtain ⟨eq₂, ha₂, hl₂⟩ := ofCwExprOpt_some_iso e₂ _ h₂
        let eq : (e₁.Vertex ⊕ e₂.Vertex) ≃ _ :=
          (Equiv.emptySum e₁.Vertex e₂.Vertex).trans eq₂
        refine ⟨eq, fun x y ↦ ?_, fun x ↦ ?_⟩
        · rcases x with x | x
          · exact hE.elim x
          · rcases y with y | y
            · exact hE.elim y
            · simpa [eq, CwExpr.graph_union] using ha₂ x y
        · rcases x with x | x
          · exact hE.elim x
          · simpa [eq] using hl₂ x
      · rw [h₁, h₂] at h
        cases Option.some.inj h
        have hE : IsEmpty e₂.Vertex := ofCwExprOpt_none_isEmpty e₂ h₂
        obtain ⟨eq₁, ha₁, hl₁⟩ := ofCwExprOpt_some_iso e₁ _ h₁
        let eq : (e₁.Vertex ⊕ e₂.Vertex) ≃ _ :=
          (Equiv.sumEmpty e₁.Vertex e₂.Vertex).trans eq₁
        refine ⟨eq, fun x y ↦ ?_, fun x ↦ ?_⟩
        · rcases x with x | x
          · rcases y with y | y
            · simpa [eq, CwExpr.graph_union] using ha₁ x y
            · exact hE.elim y
          · exact hE.elim x
        · rcases x with x | x
          · simpa [eq] using hl₁ x
          · exact hE.elim x
      · rw [h₁, h₂] at h
        cases Option.some.inj h
        obtain ⟨eq₁, ha₁, hl₁⟩ := ofCwExprOpt_some_iso e₁ _ h₁
        obtain ⟨eq₂, ha₂, hl₂⟩ := ofCwExprOpt_some_iso e₂ _ h₂
        refine ⟨eq₁.sumCongr eq₂, fun x y ↦ ?_, fun x ↦ ?_⟩
        · rcases x with x | x <;> rcases y with y | y
          · simpa [CwExpr.graph_union, UnionTree.graph_adj_iff] using ha₁ x y
          · simp [CwExpr.graph_union, SimpleGraph.sum_adj]
          · simp [CwExpr.graph_union, SimpleGraph.sum_adj]
          · simpa [CwExpr.graph_union, UnionTree.graph_adj_iff] using ha₂ x y
        · rcases x with x | x
          · simp [hl₁ x]
          · simp [hl₂ x]
  | .join s d hne e, T, h => by
      dsimp only [ofCwExprOpt] at h
      cases he : ofCwExprOpt e with
      | none => rw [he] at h; cases h
      | some T₀ =>
          rw [he] at h
          cases Option.some.inj h
          obtain ⟨eq₀, ha₀, hl₀⟩ := ofCwExprOpt_some_iso e T₀ he
          let eApp := T₀.appendDecoratorLeafEquiv [.join s d hne]
          refine ⟨eq₀.trans eApp.symm, fun x y ↦ ?_, fun x ↦ ?_⟩
          · rw [CwExpr.graph_join_adj, UnionTree.graph_adj_iff, UnionTree.appendDecorator_adjBool]
            have hx : T₀.appendDecoratorLeafEquiv [.join s d hne] (eApp.symm (eq₀ x)) = eq₀ x :=
              eApp.apply_symm_apply (eq₀ x)
            have hy : T₀.appendDecoratorLeafEquiv [.join s d hne] (eApp.symm (eq₀ y)) = eq₀ y :=
              eApp.apply_symm_apply (eq₀ y)
            simp only [Equiv.trans_apply, hx, hy, Bool.or_eq_true, opsJoins_cons_join,
              opsJoins_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq, ha₀ x y, hl₀ x, hl₀ y,
              UnionTree.graph_adj_iff]
          · rw [CwExpr.label_join, Equiv.trans_apply, UnionTree.appendDecorator_color]
            have hx : T₀.appendDecoratorLeafEquiv [.join s d hne] (eApp.symm (eq₀ x)) = eq₀ x :=
              eApp.apply_symm_apply (eq₀ x)
            rw [hx]
            simp [hl₀ x]
  | .relabel s d hne e, T, h => by
      dsimp only [ofCwExprOpt] at h
      cases he : ofCwExprOpt e with
      | none => rw [he] at h; cases h
      | some T₀ =>
          rw [he] at h
          cases Option.some.inj h
          obtain ⟨eq₀, ha₀, hl₀⟩ := ofCwExprOpt_some_iso e T₀ he
          let eApp := T₀.appendDecoratorLeafEquiv [.relabel s d]
          refine ⟨eq₀.trans eApp.symm, fun x y ↦ ?_, fun x ↦ ?_⟩
          · rw [CwExpr.graph_relabel, UnionTree.graph_adj_iff, UnionTree.appendDecorator_adjBool]
            have hx : T₀.appendDecoratorLeafEquiv [.relabel s d] (eApp.symm (eq₀ x)) = eq₀ x :=
              eApp.apply_symm_apply (eq₀ x)
            have hy : T₀.appendDecoratorLeafEquiv [.relabel s d] (eApp.symm (eq₀ y)) = eq₀ y :=
              eApp.apply_symm_apply (eq₀ y)
            simp only [Equiv.trans_apply, hx, hy, opsJoins_cons_relabel, opsJoins_nil,
              Bool.or_false, ha₀ x y, UnionTree.graph_adj_iff]
          · rw [CwExpr.label_relabel, Equiv.trans_apply, UnionTree.appendDecorator_color]
            have hx : T₀.appendDecoratorLeafEquiv [.relabel s d] (eApp.symm (eq₀ x)) = eq₀ x :=
              eApp.apply_symm_apply (eq₀ x)
            rw [hx]
            simp [hl₀ x]

/-- Emits one `.join a b` operation for every ordered pair `a ≠ b` satisfying `P a b = true`. -/
private def joinOpsFor {k : ℕ} (P : Fin k → Fin k → Bool) : List (DecoratorOp k) :=
  ((List.finRange k).flatMap fun a ↦ (List.finRange k).map fun b ↦ (a, b)).filterMap fun p ↦
    if h : p.1 ≠ p.2 ∧ P p.1 p.2 = true then some (.join p.1 p.2 h.1) else none

private theorem applyOpsColor_joinOpsFor {k : ℕ} (P : Fin k → Fin k → Bool) (c : Fin k) :
    applyOpsColor (joinOpsFor P) c = c := by
  have hgen : ∀ (ops : List (DecoratorOp k)),
      (∀ op ∈ ops, ∃ a b hne, op = .join a b hne) → ∀ c, applyOpsColor ops c = c := by
    intro ops hjs
    induction ops with
    | nil => intro _; simp
    | cons op rest ih =>
        intro c
        obtain ⟨a, b, hne, rfl⟩ := hjs op List.mem_cons_self
        rw [applyOpsColor_cons, DecoratorOp.applyColor_join]
        exact ih (fun o ho ↦ hjs o (List.mem_cons_of_mem _ ho)) c
  refine hgen (joinOpsFor P) (fun op hop ↦ ?_) c
  rw [joinOpsFor, List.mem_filterMap] at hop
  rcases hop with ⟨⟨a, b⟩, _, hcond⟩
  split_ifs at hcond with h
  exact ⟨a, b, h.1, (Option.some.inj hcond).symm⟩

private theorem opsJoins_joinOpsFor {k : ℕ} (P : Fin k → Fin k → Bool)
    (hsym : ∀ a b, P a b = P b a) (hirr : ∀ a, P a a = false) (c₁ c₂ : Fin k) :
    opsJoins (joinOpsFor P) c₁ c₂ = P c₁ c₂ := by
  have hgen : ∀ (ops : List (DecoratorOp k)),
      (∀ op ∈ ops, ∃ a b hne, op = .join a b hne) →
      ∀ c₁ c₂, opsJoins ops c₁ c₂ = true ↔
        ∃ a b hne, DecoratorOp.join a b hne ∈ ops ∧
          ((c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a)) := by
    intro ops hjs
    induction ops with
    | nil => intro _ _; simp
    | cons op rest ih =>
        intro c₁ c₂
        obtain ⟨a, b, hne, rfl⟩ := hjs op List.mem_cons_self
        rw [opsJoins_cons_join, Bool.or_eq_true, ih (fun o ho ↦ hjs o (List.mem_cons_of_mem _ ho))]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro (h | ⟨a', b', hne', hmem, hpair⟩)
          · exact ⟨a, b, hne, Or.inl rfl, h⟩
          · exact ⟨a', b', hne', Or.inr hmem, hpair⟩
        · rintro ⟨a', b', hne', heq | hmem, hpair⟩
          · cases heq; exact Or.inl hpair
          · exact Or.inr ⟨a', b', hne', hmem, hpair⟩
  apply Bool.eq_iff_iff.mpr
  rw [hgen (joinOpsFor P) ?_ c₁ c₂]
  · constructor
    · rintro ⟨a, b, hne, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [joinOpsFor, List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨a', b'⟩, _, hcond⟩
        split_ifs at hcond with h
        cases Option.some.inj hcond
        exact h.2
      · rw [joinOpsFor, List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨a', b'⟩, _, hcond⟩
        split_ifs at hcond with h
        cases Option.some.inj hcond
        rw [hsym]; exact h.2
    · intro hP
      have hne : c₁ ≠ c₂ := by
        intro heq; subst heq; rw [hirr] at hP; cases hP
      refine ⟨c₁, c₂, hne, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [joinOpsFor, List.mem_filterMap]
      refine ⟨(c₁, c₂), ?_, ?_⟩
      · simp
      · simp [hne, hP]
  · intro op hop
    rw [joinOpsFor, List.mem_filterMap] at hop
    rcases hop with ⟨⟨a, b⟩, _, hcond⟩
    split_ifs at hcond with h
    exact ⟨a, b, h.1, (Option.some.inj hcond).symm⟩

/-- Transforms a `UnionTree k` into a proper union tree by pushing all ancestor join pairs
`future` down into every internal node's decorator (`main.tex:196`). -/
private def makeProperAux {k : ℕ} (future : Fin k → Fin k → Bool) : UnionTree k → UnionTree k
  | .leaf c => .leaf c
  | .node l r ops =>
      let future' : Fin k → Fin k → Bool := fun c₁ c₂ ↦
        opsJoins ops c₁ c₂ || future (applyOpsColor ops c₁) (applyOpsColor ops c₂)
      .node (makeProperAux future' l) (makeProperAux future' r) (ops ++ joinOpsFor future)

private def makeProperAuxEquiv {k : ℕ} (future : Fin k → Fin k → Bool) :
    (T : UnionTree k) → (makeProperAux future T).Leaf ≃ T.Leaf
  | .leaf _ => Equiv.refl _
  | .node l r ops =>
      let future' : Fin k → Fin k → Bool := fun c₁ c₂ ↦
        opsJoins ops c₁ c₂ || future (applyOpsColor ops c₁) (applyOpsColor ops c₂)
      (makeProperAuxEquiv future' l).sumCongr (makeProperAuxEquiv future' r)

private theorem makeProperAux_props {k : ℕ} :
    ∀ (T : UnionTree k) (future : Fin k → Fin k → Bool),
      (∀ a b, future a b = future b a) → (∀ a, future a a = false) →
      (makeProperAux future T).IsProper ∧
      (∀ u, (makeProperAux future T).color u = T.color (makeProperAuxEquiv future T u)) ∧
      (∀ u v, (makeProperAux future T).adjBool u v =
        (T.adjBool (makeProperAuxEquiv future T u) (makeProperAuxEquiv future T v) ||
          future (T.color (makeProperAuxEquiv future T u))
            (T.color (makeProperAuxEquiv future T v))))
  | .leaf c, future, _, hirr => by
      refine ⟨UnionTree.isProper_leaf c, fun _ ↦ rfl, fun u v ↦ ?_⟩
      cases u; cases v
      exact (UnionTree.adjBool_leaf c () ()).trans
        (by rw [UnionTree.adjBool_leaf, UnionTree.color_leaf, hirr]; rfl)
  | .node l r ops, future, hsym, hirr => by
      let future' : Fin k → Fin k → Bool := fun c₁ c₂ ↦
        opsJoins ops c₁ c₂ || future (applyOpsColor ops c₁) (applyOpsColor ops c₂)
      have hsym' : ∀ a b, future' a b = future' b a := fun a b ↦ by
        simp only [future', opsJoins_comm, hsym]
      have hirr' : ∀ a, future' a a = false := fun a ↦ by
        simp only [future', opsJoins_self, hirr, Bool.or_self]
      obtain ⟨hpropL, hcolL, hadjL⟩ := makeProperAux_props l future' hsym' hirr'
      obtain ⟨hpropR, hcolR, hadjR⟩ := makeProperAux_props r future' hsym' hirr'
      have hops_col : ∀ c, applyOpsColor (ops ++ joinOpsFor future) c = applyOpsColor ops c :=
        fun c ↦ by rw [applyOpsColor_append, applyOpsColor_joinOpsFor]
      have hops_join : ∀ a b, opsJoins (ops ++ joinOpsFor future) a b = future' a b :=
        fun a b ↦ by rw [opsJoins_append, opsJoins_joinOpsFor future hsym hirr]
      refine ⟨?_, ?_, ?_⟩
      · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
            (ops ++ joinOpsFor future)).IsProper
        rw [UnionTree.isProper_node_iff]
        refine ⟨hpropL, hpropR, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
        · rw [hops_join, hcolL u, hcolL v] at h
          rw [hadjL u v, h, Bool.or_true]
        · rw [hops_join, hcolR u, hcolR v] at h
          rw [hadjR u v, h, Bool.or_true]
      · rintro (u | v)
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).color (.inl u) =
            (UnionTree.node l r ops).color (.inl (makeProperAuxEquiv future' l u))
          rw [UnionTree.color_node_inl, UnionTree.color_node_inl, hops_col, hcolL u]
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).color (.inr v) =
            (UnionTree.node l r ops).color (.inr (makeProperAuxEquiv future' r v))
          rw [UnionTree.color_node_inr, UnionTree.color_node_inr, hops_col, hcolR v]
      · rintro (u | u) (v | v)
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).adjBool (.inl u) (.inl v) =
            ((UnionTree.node l r ops).adjBool (.inl (makeProperAuxEquiv future' l u))
                (.inl (makeProperAuxEquiv future' l v)) ||
              future ((UnionTree.node l r ops).color (.inl (makeProperAuxEquiv future' l u)))
                ((UnionTree.node l r ops).color (.inl (makeProperAuxEquiv future' l v))))
          rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_node_inl_inl,
            UnionTree.color_node_inl, UnionTree.color_node_inl, hadjL u v, hops_join,
            hcolL u, hcolL v]
          dsimp only [future']
          cases l.adjBool (makeProperAuxEquiv future' l u) (makeProperAuxEquiv future' l v) <;>
            cases opsJoins ops (l.color (makeProperAuxEquiv future' l u))
              (l.color (makeProperAuxEquiv future' l v)) <;>
            cases future (applyOpsColor ops (l.color (makeProperAuxEquiv future' l u)))
              (applyOpsColor ops (l.color (makeProperAuxEquiv future' l v))) <;> rfl
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).adjBool (.inl u) (.inr v) =
            ((UnionTree.node l r ops).adjBool (.inl (makeProperAuxEquiv future' l u))
                (.inr (makeProperAuxEquiv future' r v)) ||
              future ((UnionTree.node l r ops).color (.inl (makeProperAuxEquiv future' l u)))
                ((UnionTree.node l r ops).color (.inr (makeProperAuxEquiv future' r v))))
          rw [UnionTree.adjBool_node_inl_inr, UnionTree.adjBool_node_inl_inr,
            UnionTree.color_node_inl, UnionTree.color_node_inr, hops_join, hcolL u, hcolR v]
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).adjBool (.inr u) (.inl v) =
            ((UnionTree.node l r ops).adjBool (.inr (makeProperAuxEquiv future' r u))
                (.inl (makeProperAuxEquiv future' l v)) ||
              future ((UnionTree.node l r ops).color (.inr (makeProperAuxEquiv future' r u)))
                ((UnionTree.node l r ops).color (.inl (makeProperAuxEquiv future' l v))))
          rw [UnionTree.adjBool_node_inr_inl, UnionTree.adjBool_node_inr_inl,
            UnionTree.color_node_inr, UnionTree.color_node_inl, hops_join, hcolR u, hcolL v]
        · change (UnionTree.node (makeProperAux future' l) (makeProperAux future' r)
              (ops ++ joinOpsFor future)).adjBool (.inr u) (.inr v) =
            ((UnionTree.node l r ops).adjBool (.inr (makeProperAuxEquiv future' r u))
                (.inr (makeProperAuxEquiv future' r v)) ||
              future ((UnionTree.node l r ops).color (.inr (makeProperAuxEquiv future' r u)))
                ((UnionTree.node l r ops).color (.inr (makeProperAuxEquiv future' r v))))
          rw [UnionTree.adjBool_node_inr_inr, UnionTree.adjBool_node_inr_inr,
            UnionTree.color_node_inr, UnionTree.color_node_inr, hadjR u v, hops_join,
            hcolR u, hcolR v]
          dsimp only [future']
          cases r.adjBool (makeProperAuxEquiv future' r u) (makeProperAuxEquiv future' r v) <;>
            cases opsJoins ops (r.color (makeProperAuxEquiv future' r u))
              (r.color (makeProperAuxEquiv future' r v)) <;>
            cases future (applyOpsColor ops (r.color (makeProperAuxEquiv future' r u)))
              (applyOpsColor ops (r.color (makeProperAuxEquiv future' r v))) <;> rfl

/-- Properization of any union tree `T` without increasing width (`main.tex:196`). -/
def UnionTree.makeProper {k : ℕ} (T : UnionTree k) : UnionTree k :=
  makeProperAux (fun _ _ ↦ false) T

/-- `T.makeProper` is a proper union tree. -/
theorem UnionTree.isProper_makeProper {k : ℕ} (T : UnionTree k) : T.makeProper.IsProper :=
  (makeProperAux_props T (fun _ _ ↦ false) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).1

/-- `T.makeProper` evaluates to a graph isomorphic to `T.graph`. -/
def UnionTree.makeProperIso {k : ℕ} (T : UnionTree k) : T.makeProper.graph ≃g T.graph where
  toEquiv := makeProperAuxEquiv (fun _ _ ↦ false) T
  map_rel_iff' {u v} := by
    have h := (makeProperAux_props T (fun _ _ ↦ false) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).2.2 u v
    simp only [Bool.or_false] at h
    rw [UnionTree.graph_adj_iff, UnionTree.graph_adj_iff]
    exact (Bool.eq_iff_iff.mp h).symm

/-- Every nonempty graph of clique-width at most `k` admits a proper union tree of width `k`
(`main.tex:196`). -/
theorem exists_properUnionTree_of_hasCliqueWidth {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.HasCliqueWidth k) :
    ∃ T : UnionTree k, T.IsProper ∧ Nonempty (T.graph ≃g G) := by
  obtain ⟨e, ⟨iso⟩⟩ := hG
  cases hopt : ofCwExprOpt e with
  | none =>
      have hE : IsEmpty e.Vertex := ofCwExprOpt_none_isEmpty e hopt
      exact hE.elim (iso.symm (Classical.arbitrary V))
  | some T =>
      obtain ⟨eq, ha, _⟩ := ofCwExprOpt_some_iso e T hopt
      let isoT : T.graph ≃g e.graph :=
        { toEquiv := eq.symm
          map_rel_iff' := fun {u v} ↦ by
            have := ha (eq.symm u) (eq.symm v)
            simpa using this }
      exact ⟨T.makeProper, T.isProper_makeProper, ⟨(T.makeProperIso.trans isoT).trans iso⟩⟩

end ProperUnionTrees

/-! ### 3. Lemma 2 (`lmm: node encoding`): Counterexample and Sharp Repair -/

section LemmaTwoNodeEncoding

/-- Right child subtree of `diamondUnionTree`. -/
abbrev diamondRightSubtree : UnionTree 2 :=
  let z₁ : UnionTree 2 := .node (.leaf 0) (.leaf 1) [.join 0 1 (by decide), .relabel 0 1]
  .node z₁ (.leaf 0) [.join 0 1 (by decide)]

/-- Proper union tree of width `2` for the diamond graph `K₄ - e`, witnessing that `adj(u, v)`
for `u ∈ T_y` and `v ∈ T_z` cannot in general be recovered from `(x, c₀(u), c₀(v))` plus
arbitrary local information stored at `u` (`main.tex:419-444`). -/
abbrev diamondUnionTree : UnionTree 2 :=
  .node (.leaf 0) diamondRightSubtree [.join 0 1 (by decide)]

private theorem diamondRight_color_inl_inl :
    diamondRightSubtree.color (.inl (.inl ())) = 1 := by
  rw [UnionTree.color_node_inl, UnionTree.color_node_inl, UnionTree.color_leaf]
  simp

private theorem diamondRight_color_inl_inr :
    diamondRightSubtree.color (.inl (.inr ())) = 1 := by
  rw [UnionTree.color_node_inl, UnionTree.color_node_inr, UnionTree.color_leaf]
  simp

private theorem diamondRight_color_inr :
    diamondRightSubtree.color (.inr ()) = 0 := by
  rw [UnionTree.color_node_inr, UnionTree.color_leaf]
  simp

/-- `diamondUnionTree` is a proper union tree of width `2`. -/
theorem isProper_diamondUnionTree : diamondUnionTree.IsProper := by
  rw [UnionTree.isProper_node_iff]
  refine ⟨UnionTree.isProper_leaf 0, ?_, ?_, ?_⟩
  · rw [UnionTree.isProper_node_iff]
    refine ⟨?_, UnionTree.isProper_leaf 0, ?_, ?_⟩
    · rw [UnionTree.isProper_node_iff]
      refine ⟨UnionTree.isProper_leaf 0, UnionTree.isProper_leaf 1, ?_, ?_⟩
      · intro u v h; simp at h
      · intro u v h; simp at h
    · intro u v h
      rcases u with a | a <;> rcases v with b | b
      · rw [UnionTree.color_node_inl, UnionTree.color_leaf] at h; simp at h
      · rw [UnionTree.color_node_inl, UnionTree.color_node_inr, UnionTree.color_leaf,
          UnionTree.color_leaf] at h
        simp at h
      · rw [UnionTree.color_node_inr, UnionTree.color_node_inl, UnionTree.color_leaf,
          UnionTree.color_leaf] at h
        simp at h
      · rw [UnionTree.color_node_inr, UnionTree.color_leaf] at h; simp at h
    · intro u v h; simp at h
  · intro u v h; simp at h
  · intro u v h
    rcases u with (a | a) | a <;> rcases v with (b | b) | b <;> cases a <;> cases b
    · rw [diamondRight_color_inl_inl] at h; simp at h
    · rw [diamondRight_color_inl_inl, diamondRight_color_inl_inr] at h; simp at h
    · rw [UnionTree.adjBool_node_inl_inr, UnionTree.color_node_inl, UnionTree.color_leaf]
      simp
    · rw [diamondRight_color_inl_inr, diamondRight_color_inl_inl] at h; simp at h
    · rw [diamondRight_color_inl_inr] at h; simp at h
    · rw [UnionTree.adjBool_node_inl_inr, UnionTree.color_node_inr, UnionTree.color_leaf]
      simp
    · rw [UnionTree.adjBool_node_inr_inl, UnionTree.color_leaf, UnionTree.color_node_inl]
      simp
    · rw [UnionTree.adjBool_node_inr_inl, UnionTree.color_leaf, UnionTree.color_node_inr]
      simp
    · rw [diamondRight_color_inr] at h; simp at h

/-- Exact clique-width of `diamondUnionTree.graph` is `2`. -/
theorem cliqueWidth_diamondUnionTree : diamondUnionTree.graph.cliqueWidth = 2 := by
  have hle : diamondUnionTree.graph.cliqueWidth ≤ 2 :=
    SimpleGraph.cliqueWidth_le_iff.mpr diamondUnionTree.hasCliqueWidth
  have hge : 2 ≤ diamondUnionTree.graph.cliqueWidth := by
    by_contra hlt
    have h1 : diamondUnionTree.graph.HasCliqueWidth 1 :=
      SimpleGraph.cliqueWidth_le_iff.mp (by omega)
    obtain ⟨e, ⟨iso⟩⟩ := h1
    have hno : ∀ (e : CwExpr 1) (a b : e.Vertex), ¬ e.graph.Adj a b := by
      intro e
      induction e with
      | empty => intro a; exact a.elim
      | vertex _ => intro _ _ h; exact h
      | union e₁ e₂ ih₁ ih₂ =>
          intro a b
          rcases a with a | a <;> rcases b with b | b
          · exact ih₁ a b
          · exact fun h ↦ h
          · exact fun h ↦ h
          · exact ih₂ a b
      | join s d hne _ _ => exact absurd (Subsingleton.elim s d) hne
      | relabel _ _ _ e ih => exact ih
    have hadj : diamondUnionTree.graph.Adj
        (Sum.inl () : diamondUnionTree.Leaf)
        (Sum.inr (Sum.inl (Sum.inl ())) : diamondUnionTree.Leaf) := by
      rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf,
        diamondRight_color_inl_inl]
      simp
    exact hno e (iso.symm (Sum.inl () : diamondUnionTree.Leaf))
      (iso.symm (Sum.inr (Sum.inl (Sum.inl ())) : diamondUnionTree.Leaf))
      (iso.symm.map_adj_iff.mpr hadj)
  omega

/-- **Counterexample to the literal statement of Lemma 2 (`lmm: node encoding`,
`main.tex:419-422, 442`)**: On the proper width-`2` union tree `T = .node y z ops`
(`diamondUnionTree`, with exact clique-width `2`), the root `x` has left child `y = leaf 0`
(containing `u`) and right child `z = diamondRightSubtree` containing two leaves `v₁, v₂` with
identical initial labels `c₀(v₁) = c₀(v₂) = 0`, yet `u` is adjacent to `v₁` and non-adjacent
to `v₂`. Consequently, no decoder receiving only `(info_u, c₀(u), c₀(v))` (for any type `Info`
whatsoever) can decide `Adj u v` for all `v ∈ T_z`. -/
theorem not_node_encoding_from_initial_labels :
    ∃ (y z : UnionTree 2) (ops : List (DecoratorOp 2)),
      (UnionTree.node y z ops).IsProper ∧ (UnionTree.node y z ops).graph.cliqueWidth = 2 ∧
      ∃ (u : y.Leaf) (v₁ v₂ : z.Leaf),
        (UnionTree.node y z ops).initLabel (.inr v₁) =
          (UnionTree.node y z ops).initLabel (.inr v₂) ∧
        (UnionTree.node y z ops).graph.Adj (.inl u) (.inr v₁) ∧
        ¬ (UnionTree.node y z ops).graph.Adj (.inl u) (.inr v₂) ∧
        ∀ (Info : Type) (dec : Info → Fin 2 → Fin 2 → Bool),
          ¬ ∃ infoU : Info, ∀ v : z.Leaf,
            dec infoU ((UnionTree.node y z ops).initLabel (.inl u))
              ((UnionTree.node y z ops).initLabel (.inr v)) = true ↔
              (UnionTree.node y z ops).graph.Adj (.inl u) (.inr v) := by
  have hinit_u : (UnionTree.node (.leaf 0) diamondRightSubtree
      [.join 0 1 (by decide)]).initLabel (.inl ()) = 0 := by
    rw [UnionTree.initLabel_node_inl, UnionTree.initLabel_leaf]
  have hinit_v1 : (UnionTree.node (.leaf 0) diamondRightSubtree
      [.join 0 1 (by decide)]).initLabel (.inr (.inl (.inl ()))) = 0 := by
    rw [UnionTree.initLabel_node_inr, UnionTree.initLabel_node_inl, UnionTree.initLabel_node_inl,
      UnionTree.initLabel_leaf]
  have hinit_v2 : (UnionTree.node (.leaf 0) diamondRightSubtree
      [.join 0 1 (by decide)]).initLabel (.inr (.inr ())) = 0 := by
    rw [UnionTree.initLabel_node_inr, UnionTree.initLabel_node_inr, UnionTree.initLabel_leaf]
  have hadj1 : (UnionTree.node (.leaf 0) diamondRightSubtree
      [.join 0 1 (by decide)]).graph.Adj (.inl ()) (.inr (.inl (.inl ()))) := by
    rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf,
      diamondRight_color_inl_inl]
    simp
  have hnadj2 : ¬ (UnionTree.node (.leaf 0) diamondRightSubtree
      [.join 0 1 (by decide)]).graph.Adj (.inl ()) (.inr (.inr ())) := by
    rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf,
      diamondRight_color_inr]
    simp
  refine ⟨.leaf 0, diamondRightSubtree, [.join 0 1 (by decide)],
    isProper_diamondUnionTree, cliqueWidth_diamondUnionTree,
    (), .inl (.inl ()), .inr (), hinit_v1.trans hinit_v2.symm, hadj1, hnadj2, ?_⟩
  intro Info dec ⟨infoU, hdec⟩
  have h1 : dec infoU 0 0 = true := by
    have := (hdec (.inl (.inl ()))).mpr hadj1
    rwa [hinit_u, hinit_v1] at this
  have h2 : (UnionTree.node (.leaf 0) diamondRightSubtree [.join 0 1 (by decide)]).graph.Adj
      (.inl ()) (.inr (.inr ())) := by
    apply (hdec (.inr ())).mp
    rwa [hinit_u, hinit_v2]
  exact hnadj2 h2

/-- Cumulative relabeling map `F_{w → root} : Fin k → Fin k` along the upward path from
immediately above subtree `T_w` to the root of `T`. -/
def UnionTree.pathRelabel {k : ℕ} : {T : UnionTree k} → T.Node → Fin k → Fin k
  | _, .here, c => c
  | .node _ _ ops, .goLeft x, c => applyOpsColor ops (pathRelabel x c)
  | .node _ _ ops, .goRight x, c => applyOpsColor ops (pathRelabel x c)

/-- Every leaf `v` of `T.subtree w` arrives at the root of `T` with label
`T.pathRelabel w ((T.subtree w).color v)`. -/
theorem UnionTree.color_embedLeaf {k : ℕ} :
    {T : UnionTree k} → (w : T.Node) → (v : (T.subtree w).Leaf) →
      T.color (T.embedLeaf w v) = T.pathRelabel w ((T.subtree w).color v)
  | T, .here, v => by
      have h := T.embedLeaf_here v
      rw [h]; rfl
  | .node l r ops, .goLeft x, v => by
      have h := UnionTree.embedLeaf_goLeft (l := l) (r := r) (ops := ops) x v
      rw [h, UnionTree.color_node_inl, pathRelabel, l.color_embedLeaf x v]
      rfl
  | .node l r ops, .goRight x, v => by
      have h := UnionTree.embedLeaf_goRight (l := l) (r := r) (ops := ops) x v
      rw [h, UnionTree.color_node_inr, pathRelabel, r.color_embedLeaf x v]
      rfl

/-- **Sharp repair of Lemma 2 (`lmm: node encoding`, `main.tex:419-444`)**: Let
`T = .node y z ops` be an internal union node of width `k`, let `u : y.Leaf`, and let
`w : z.Node` be any subtree node inside `z`. Storing the `k`-bit table `S : Cslib.BitString k`
at `u` (equivalently the pair `(C_u, F_w)` of `C_u : Cslib.BitString k` and
`F_w = z.pathRelabel w : Fin k → Fin k`) determines `T.graph.Adj (.inl u) (.inr (z.embedLeaf w v))`
for EVERY leaf `v : (z.subtree w).Leaf` given solely `v`'s subtree-exit label
`(z.subtree w).color v`. When `z.subtree w = .leaf c₀` is a leaf, `(z.subtree w).color v` reduces
to the initial label `c₀ = T.initLabel (.inr (z.embedLeaf w v))`. -/
theorem node_encoding_of_subtree_exit_label {k : ℕ} (y z : UnionTree k)
    (ops : List (DecoratorOp k)) (u : y.Leaf) (w : z.Node) :
    ∃ (C_u : Cslib.BitString k) (F_w : Fin k → Fin k) (S : Cslib.BitString k),
      (∀ c, S c = C_u (F_w c)) ∧
      (∀ v : (z.subtree w).Leaf,
        S ((z.subtree w).color v) = true ↔
          (UnionTree.node y z ops).graph.Adj (.inl u) (.inr (z.embedLeaf w v))) := by
  refine ⟨fun c ↦ opsJoins ops (y.color u) c, z.pathRelabel w,
    fun c ↦ opsJoins ops (y.color u) (z.pathRelabel w c), fun _ ↦ rfl, fun v ↦ ?_⟩
  rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inr, z.color_embedLeaf w v]

end LemmaTwoNodeEncoding

end Papers.arxiv_2201_04749
