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

public import Papers.arxiv_2201_04749.UnionTree

/-!
# Balanced Spine Decomposition and Super-Bush Contraction

This module formalizes the super-bush contraction construction from Section 3 (`main.tex:478-520`)
of Avah Banerjee, *"An adjacency labeling scheme based on a tree-decomposition"*
(`arXiv:2201.04749`, `main.tex`):

## Main definitions

- `SpineStep`, `rebuildSpine`, `heavySpine`: root-to-leaf spine decomposition of a `UnionTree k`
  whose off-spine siblings each have at most `T.numLeaves / 2` leaves.
- `contractPrefix`, `crossTable`: contraction of a contiguous spine prefix into a single proper
  super-bush `UnionTree k` and its `k`-bit cross-block adjacency table.
- `SuperBushSplit`: balanced `≤ 3`-block decomposition of a proper union tree `T` with
  `2 ≤ T.numLeaves` into proper union trees of at most `T.numLeaves / 2` leaves each.

## Main results

- `proper_contractPrefix_and_tail`: contracting a spine prefix of a proper union tree yields
  proper prefix and tail trees with faithful induced adjacency.
- `crossTable_eq_adjBool`: exact `k`-bit cross-block adjacency lookup between `contractPrefix`
  and `tail`.
- `exists_superBushSplit`: every proper union tree with `2 ≤ T.numLeaves` admits a
  `SuperBushSplit`.
-/

public section

namespace Papers.arxiv_2201_04749

open SimpleGraph

/-! ### 1. Spine Representation and Heavy-Child Root-to-Leaf Spine -/

/-- One internal step along a root-to-leaf spine of a `UnionTree k` (`main.tex:478-498`). -/
structure SpineStep (k : ℕ) where
  /-- `false` if the spine continues into the left child (`sib` is right); `true` if right. -/
  goRight : Bool
  /-- The off-spine sibling subtree attached at this node. -/
  sib : UnionTree k
  /-- The decorator `d_z` at this internal node. -/
  ops : List (DecoratorOp k)

/-- Reconstructs a `UnionTree k` from a root-to-bottom spine `steps` and bottom subtree `tail`. -/
@[expose] def rebuildSpine {k : ℕ} : List (SpineStep k) → UnionTree k → UnionTree k
  | [], tail => tail
  | st :: rest, tail =>
      let child := rebuildSpine rest tail
      if st.goRight then .node st.sib child st.ops else .node child st.sib st.ops

/-- Sum of leaf counts of all off-spine sibling subtrees along `steps`. -/
def spineOffLeaves {k : ℕ} : List (SpineStep k) → ℕ
  | [] => 0
  | st :: rest => st.sib.numLeaves + spineOffLeaves rest

@[simp] theorem spineOffLeaves_nil {k : ℕ} : spineOffLeaves ([] : List (SpineStep k)) = 0 := by
  rfl

@[simp] theorem spineOffLeaves_cons {k : ℕ} (st : SpineStep k) (rest : List (SpineStep k)) :
    spineOffLeaves (st :: rest) = st.sib.numLeaves + spineOffLeaves rest := by
  rfl

theorem spineOffLeaves_append {k : ℕ} (s₁ s₂ : List (SpineStep k)) :
    spineOffLeaves (s₁ ++ s₂) = spineOffLeaves s₁ + spineOffLeaves s₂ := by
  induction s₁ with
  | nil => simp
  | cons st rest ih => simp [ih, Nat.add_assoc]

theorem rebuildSpine_append {k : ℕ} (s₁ s₂ : List (SpineStep k)) (tail : UnionTree k) :
    rebuildSpine (s₁ ++ s₂) tail = rebuildSpine s₁ (rebuildSpine s₂ tail) := by
  induction s₁ with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.cons_append, rebuildSpine, ih]

theorem numLeaves_rebuildSpine {k : ℕ} (steps : List (SpineStep k)) (tail : UnionTree k) :
    (rebuildSpine steps tail).numLeaves = spineOffLeaves steps + tail.numLeaves := by
  induction steps with
  | nil => simp [rebuildSpine]
  | cons st rest ih =>
      dsimp only [rebuildSpine]
      cases st.goRight
      · simp [ih]; omega
      · simp [ih]; omega

/-- Cumulative relabeling map along a spine `steps` (from bottom subtree `tail` to top). -/
def spineRelabel {k : ℕ} : List (SpineStep k) → Fin k → Fin k
  | [], c => c
  | st :: rest, c => applyOpsColor st.ops (spineRelabel rest c)

/-- Heavy-child root-to-leaf spine of a `UnionTree k`: at each internal node, descends into a
child with at least half the leaves, so every off-spine sibling has `≤ T.numLeaves / 2` leaves
(matching Lemma 1 `lmm: cater` on binary union trees). -/
def heavySpine {k : ℕ} : UnionTree k → List (SpineStep k) × Fin k
  | .leaf c => ([], c)
  | .node l r ops =>
      if r.numLeaves ≤ l.numLeaves then
        let (rest, c) := heavySpine l
        (⟨false, r, ops⟩ :: rest, c)
      else
        let (rest, c) := heavySpine r
        (⟨true, l, ops⟩ :: rest, c)

theorem rebuildSpine_heavySpine {k : ℕ} (T : UnionTree k) :
    rebuildSpine (heavySpine T).1 (.leaf (heavySpine T).2) = T := by
  induction T with
  | leaf c => rfl
  | node l r ops ihl ihr =>
      dsimp only [heavySpine]
      split_ifs with h
      · simpa [rebuildSpine] using ihl
      · simpa [rebuildSpine] using ihr

theorem heavySpine_sib_le_half {k : ℕ} (T : UnionTree k) :
    ∀ st ∈ (heavySpine T).1, 2 * st.sib.numLeaves ≤ T.numLeaves := by
  induction T with
  | leaf _ => intro _ h; simp [heavySpine] at h
  | node l r ops ihl ihr =>
      dsimp only [heavySpine]
      split_ifs with h
      · intro st hst
        simp only [List.mem_cons] at hst
        rcases hst with rfl | hmem
        · simp only [UnionTree.numLeaves_node]; omega
        · have := ihl st hmem
          simp only [UnionTree.numLeaves_node]; omega
      · intro st hst
        simp only [List.mem_cons] at hst
        rcases hst with rfl | hmem
        · simp only [UnionTree.numLeaves_node]; omega
        · have := ihr st hmem
          simp only [UnionTree.numLeaves_node]; omega

/-! ### 2. Super-Bush Contraction and `k`-Bit Cross-Block Tables -/

/-- Contracts a nonempty spine prefix `steps` into a single super-bush `UnionTree k` by deleting
the bottom subtree and absorbing the last step's decorator into its sibling (`main.tex:486-498`). -/
@[expose] def contractPrefix {k : ℕ} : (s : List (SpineStep k)) → s ≠ [] → UnionTree k
  | [st], _ => st.sib.appendDecorator st.ops
  | st :: st' :: rest, _ =>
      let child := contractPrefix (st' :: rest) (List.cons_ne_nil _ _)
      if st.goRight then .node st.sib child st.ops else .node child st.sib st.ops

theorem numLeaves_contractPrefix {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) →
      (contractPrefix s hs).numLeaves = spineOffLeaves s
  | [st], _ => by simp [contractPrefix, UnionTree.appendDecorator_numLeaves]
  | st :: st' :: rest, _ => by
      dsimp only [contractPrefix]
      have ih := numLeaves_contractPrefix (st' :: rest) (List.cons_ne_nil _ _)
      cases st.goRight
      · simp [ih]; omega
      · simp [ih]

/-- Embedding of leaves of the contracted super-bush `contractPrefix s hs` into
`rebuildSpine s tail`. -/
def embedPrefix {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (contractPrefix s hs).Leaf → (rebuildSpine s tail).Leaf
  | [⟨false, sib, ops⟩], _, _, u => Sum.inr (sib.appendDecoratorLeafEquiv ops u)
  | [⟨true, sib, ops⟩], _, _, u => Sum.inl (sib.appendDecoratorLeafEquiv ops u)
  | ⟨false, _, _⟩ :: st' :: rest, _, tail, .inl a =>
      Sum.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a)
  | ⟨false, _, _⟩ :: _ :: _, _, _, .inr b => Sum.inr b
  | ⟨true, _, _⟩ :: _ :: _, _, _, .inl a => Sum.inl a
  | ⟨true, _, _⟩ :: st' :: rest, _, tail, .inr b =>
      Sum.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b)

/-- Embedding of leaves of the bottom subtree `tail` into `rebuildSpine s tail`. -/
def embedTail {k : ℕ} :
    (s : List (SpineStep k)) → (tail : UnionTree k) → tail.Leaf → (rebuildSpine s tail).Leaf
  | [], _, v => v
  | ⟨false, _, _⟩ :: rest, tail, v => Sum.inl (embedTail rest tail v)
  | ⟨true, _, _⟩ :: rest, tail, v => Sum.inr (embedTail rest tail v)

/-- `embedTail` transforms colors by `spineRelabel`. -/
theorem color_embedTail {k : ℕ} :
    (s : List (SpineStep k)) → (tail : UnionTree k) → (v : tail.Leaf) →
      (rebuildSpine s tail).color (embedTail s tail v) = spineRelabel s (tail.color v)
  | [], _, _ => rfl
  | ⟨false, sib, ops⟩ :: rest, tail, v => by
      change (UnionTree.node (rebuildSpine rest tail) sib ops).color
          (.inl (embedTail rest tail v)) =
        applyOpsColor ops (spineRelabel rest (tail.color v))
      rw [UnionTree.color_node_inl, color_embedTail rest tail v]
  | ⟨true, sib, ops⟩ :: rest, tail, v => by
      change (UnionTree.node sib (rebuildSpine rest tail) ops).color
          (.inr (embedTail rest tail v)) =
        applyOpsColor ops (spineRelabel rest (tail.color v))
      rw [UnionTree.color_node_inr, color_embedTail rest tail v]

/-- `embedPrefix` preserves final colors at the top of `rebuildSpine s tail`. -/
theorem color_embedPrefix {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (u : (contractPrefix s hs).Leaf) →
      (rebuildSpine s tail).color (embedPrefix s hs tail u) = (contractPrefix s hs).color u
  | [⟨false, sib, ops⟩], _, tail, u =>
      (UnionTree.color_node_inr tail sib ops (sib.appendDecoratorLeafEquiv ops u)).trans
        (sib.appendDecorator_color ops u).symm
  | [⟨true, sib, ops⟩], _, tail, u =>
      (UnionTree.color_node_inl sib tail ops (sib.appendDecoratorLeafEquiv ops u)).trans
        (sib.appendDecorator_color ops u).symm
  | ⟨false, sib, ops⟩ :: st' :: rest, _, tail, .inl a => by
      change (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).color
          (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a)) =
        (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib ops).color
          (.inl a)
      rw [UnionTree.color_node_inl, UnionTree.color_node_inl,
        color_embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a]
  | ⟨false, sib, ops⟩ :: st' :: rest, _, tail, .inr b => by
      change (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).color (.inr b) =
        (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib ops).color
          (.inr b)
      rw [UnionTree.color_node_inr, UnionTree.color_node_inr]
  | ⟨true, sib, ops⟩ :: st' :: rest, _, tail, .inl a => by
      change (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).color (.inl a) =
        (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) ops).color
          (.inl a)
      rw [UnionTree.color_node_inl, UnionTree.color_node_inl]
  | ⟨true, sib, ops⟩ :: st' :: rest, _, tail, .inr b => by
      change (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).color
          (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b)) =
        (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) ops).color
          (.inr b)
      rw [UnionTree.color_node_inr, UnionTree.color_node_inr,
        color_embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b]

/-- Every leaf of `rebuildSpine s tail` lies in either `contractPrefix s hs` or `tail`
(disjointly). -/
def rebuildSpineLeafEquiv {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (contractPrefix s hs).Leaf ⊕ tail.Leaf ≃ (rebuildSpine s tail).Leaf
  | [⟨false, sib, ops⟩], _, _ =>
      ((sib.appendDecoratorLeafEquiv ops).sumCongr (Equiv.refl _)).trans (Equiv.sumComm _ _)
  | [⟨true, sib, ops⟩], _, _ =>
      (sib.appendDecoratorLeafEquiv ops).sumCongr (Equiv.refl _)
  | ⟨false, _, _⟩ :: st' :: rest, _, tail =>
      let ih := rebuildSpineLeafEquiv (st' :: rest) (List.cons_ne_nil _ _) tail
      { toFun := fun x ↦ match x with
          | .inl (.inl a) => .inl (ih (.inl a))
          | .inl (.inr b) => .inr b
          | .inr v => .inl (ih (.inr v))
        invFun := fun y ↦ match y with
          | .inl w => match ih.symm w with
              | .inl a => .inl (.inl a)
              | .inr v => .inr v
          | .inr b => .inl (.inr b)
        left_inv := fun x ↦ by
          rcases x with (a | b) | v <;> simp
        right_inv := fun y ↦ by
          rcases y with w | b
          · dsimp only
            rcases h : ih.symm w with a | v
            · exact congrArg Sum.inl (by rw [← h, ih.apply_symm_apply])
            · exact congrArg Sum.inl (by rw [← h, ih.apply_symm_apply])
          · rfl }
  | ⟨true, _, _⟩ :: st' :: rest, _, tail =>
      let ih := rebuildSpineLeafEquiv (st' :: rest) (List.cons_ne_nil _ _) tail
      { toFun := fun x ↦ match x with
          | .inl (.inl a) => .inl a
          | .inl (.inr b) => .inr (ih (.inl b))
          | .inr v => .inr (ih (.inr v))
        invFun := fun y ↦ match y with
          | .inl a => .inl (.inl a)
          | .inr w => match ih.symm w with
              | .inl b => .inl (.inr b)
              | .inr v => .inr v
        left_inv := fun x ↦ by
          rcases x with (a | b) | v <;> simp
        right_inv := fun y ↦ by
          rcases y with a | w
          · rfl
          · dsimp only
            rcases h : ih.symm w with b | v
            · exact congrArg Sum.inr (by rw [← h, ih.apply_symm_apply])
            · exact congrArg Sum.inr (by rw [← h, ih.apply_symm_apply]) }

theorem rebuildSpineLeafEquiv_inl {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (u : (contractPrefix s hs).Leaf) →
      rebuildSpineLeafEquiv s hs tail (.inl u) = embedPrefix s hs tail u
  | [⟨false, _, _⟩], _, _, _ => rfl
  | [⟨true, _, _⟩], _, _, _ => rfl
  | ⟨false, _, _⟩ :: st' :: rest, _, tail, .inl a =>
      congrArg Sum.inl (rebuildSpineLeafEquiv_inl (st' :: rest) (List.cons_ne_nil _ _) tail a)
  | ⟨false, _, _⟩ :: _ :: _, _, _, .inr _ => rfl
  | ⟨true, _, _⟩ :: _ :: _, _, _, .inl _ => rfl
  | ⟨true, _, _⟩ :: st' :: rest, _, tail, .inr b =>
      congrArg Sum.inr (rebuildSpineLeafEquiv_inl (st' :: rest) (List.cons_ne_nil _ _) tail b)

theorem rebuildSpineLeafEquiv_inr {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (v : tail.Leaf) →
      rebuildSpineLeafEquiv s hs tail (.inr v) = embedTail s tail v
  | [⟨false, _, _⟩], _, _, _ => rfl
  | [⟨true, _, _⟩], _, _, _ => rfl
  | ⟨false, _, _⟩ :: st' :: rest, _, tail, v =>
      congrArg Sum.inl (rebuildSpineLeafEquiv_inr (st' :: rest) (List.cons_ne_nil _ _) tail v)
  | ⟨true, _, _⟩ :: st' :: rest, _, tail, v =>
      congrArg Sum.inr (rebuildSpineLeafEquiv_inr (st' :: rest) (List.cons_ne_nil _ _) tail v)

/-- `appendDecorator extra T` preserves properness when `extra` adds no new edges inside `T`. -/
private theorem isProper_appendDecorator {k : ℕ} (T : UnionTree k) (extra : List (DecoratorOp k))
    (hT : T.IsProper)
    (hno : ∀ u v : T.Leaf, opsJoins extra (T.color u) (T.color v) = true → T.adjBool u v = true) :
    (T.appendDecorator extra).IsProper := by
  cases T with
  | leaf c => exact UnionTree.isProper_leaf _
  | node l r ops =>
      obtain ⟨hl, hr, hnoL, hnoR⟩ := UnionTree.isProper_node_iff.mp hT
      change (UnionTree.node l r (ops ++ extra)).IsProper
      rw [UnionTree.isProper_node_iff]
      refine ⟨hl, hr, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
      · rw [opsJoins_append, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact hnoL u v h1
        · rw [← UnionTree.color_node_inl l r ops u, ← UnionTree.color_node_inl l r ops v] at h2
          have hnode : (UnionTree.node l r ops).adjBool (.inl u) (.inl v) = true :=
            hno (.inl u) (.inl v) h2
          rw [UnionTree.adjBool_node_inl_inl, Bool.or_eq_true] at hnode
          exact hnode.elim id (hnoL u v)
      · rw [opsJoins_append, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact hnoR u v h1
        · rw [← UnionTree.color_node_inr l r ops u, ← UnionTree.color_node_inr l r ops v] at h2
          have hnode : (UnionTree.node l r ops).adjBool (.inr u) (.inr v) = true :=
            hno (.inr u) (.inr v) h2
          rw [UnionTree.adjBool_node_inr_inr, Bool.or_eq_true] at hnode
          exact hnode.elim id (hnoR u v)

/-- If `rebuildSpine s tail` is proper, then both `contractPrefix s hs` and `tail` are proper,
and `embedPrefix` / `embedTail` preserve adjacency faithfully. -/
theorem proper_contractPrefix_and_tail {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (rebuildSpine s tail).IsProper →
      (contractPrefix s hs).IsProper ∧ tail.IsProper ∧
      (∀ u v : (contractPrefix s hs).Leaf,
        (contractPrefix s hs).adjBool u v =
          (rebuildSpine s tail).adjBool (embedPrefix s hs tail u) (embedPrefix s hs tail v)) ∧
      (∀ u v : tail.Leaf,
        tail.adjBool u v =
          (rebuildSpine s tail).adjBool (embedTail s tail u) (embedTail s tail v))
  | [⟨false, sib, ops⟩], _, tail, hprop => by
      obtain ⟨htail, hsib, hnoTail, hnoSib⟩ := UnionTree.isProper_node_iff.mp hprop
      refine ⟨isProper_appendDecorator sib ops hsib hnoSib, htail, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · exact (sib.appendDecorator_adjBool ops u v).trans
          (UnionTree.adjBool_node_inr_inr tail sib ops
            (sib.appendDecoratorLeafEquiv ops u) (sib.appendDecoratorLeafEquiv ops v)).symm
      · change tail.adjBool u v = (UnionTree.node tail sib ops).adjBool (.inl u) (.inl v)
        rw [UnionTree.adjBool_node_inl_inl]
        cases h : tail.adjBool u v
        · simp only [Bool.false_or]
          cases hj : opsJoins ops (tail.color u) (tail.color v)
          · rfl
          · have htr : tail.adjBool u v = true := hnoTail u v hj
            rw [h] at htr; cases htr
        · simp
  | [⟨true, sib, ops⟩], _, tail, hprop => by
      obtain ⟨hsib, htail, hnoSib, hnoTail⟩ := UnionTree.isProper_node_iff.mp hprop
      refine ⟨isProper_appendDecorator sib ops hsib hnoSib, htail, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · exact (sib.appendDecorator_adjBool ops u v).trans
          (UnionTree.adjBool_node_inl_inl sib tail ops
            (sib.appendDecoratorLeafEquiv ops u) (sib.appendDecoratorLeafEquiv ops v)).symm
      · change tail.adjBool u v = (UnionTree.node sib tail ops).adjBool (.inr u) (.inr v)
        rw [UnionTree.adjBool_node_inr_inr]
        cases h : tail.adjBool u v
        · simp only [Bool.false_or]
          cases hj : opsJoins ops (tail.color u) (tail.color v)
          · rfl
          · have htr : tail.adjBool u v = true := hnoTail u v hj
            rw [h] at htr; cases htr
        · simp
  | ⟨false, sib, ops⟩ :: st' :: rest, _, tail, hprop => by
      obtain ⟨hchild, hsib, hnoChild, hnoSib⟩ := UnionTree.isProper_node_iff.mp hprop
      obtain ⟨hpropC, hpropT, hadjC, hadjT⟩ :=
        proper_contractPrefix_and_tail (st' :: rest) (List.cons_ne_nil _ _) tail hchild
      have hnoC : ∀ u v : (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).Leaf,
          opsJoins ops ((contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).color u)
            ((contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).color v) = true →
          (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).adjBool u v = true := by
        intro u v hj
        rw [← color_embedPrefix (st' :: rest) _ tail u,
          ← color_embedPrefix (st' :: rest) _ tail v] at hj
        rw [hadjC u v]
        exact hnoChild _ _ hj
      have hpropTop : (contractPrefix (⟨false, sib, ops⟩ :: st' :: rest)
          (List.cons_ne_nil _ _)).IsProper := by
        change (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib
          ops).IsProper
        rw [UnionTree.isProper_node_iff]
        exact ⟨hpropC, hsib, hnoC, hnoSib⟩
      refine ⟨hpropTop, hpropT, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · rcases u with a | a <;> rcases v with b | b
        · change (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib
              ops).adjBool (.inl a) (.inl b) =
            (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
              (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a))
              (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b))
          rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_node_inl_inl,
            hadjC a b, color_embedPrefix, color_embedPrefix]
        · change (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib
              ops).adjBool (.inl a) (.inr b) =
            (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
              (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a)) (.inr b)
          rw [UnionTree.adjBool_node_inl_inr, UnionTree.adjBool_node_inl_inr, color_embedPrefix]
        · change (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib
              ops).adjBool (.inr a) (.inl b) =
            (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
              (.inr a) (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b))
          rw [UnionTree.adjBool_node_inr_inl, UnionTree.adjBool_node_inr_inl, color_embedPrefix]
        · change (UnionTree.node (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)) sib
              ops).adjBool (.inr a) (.inr b) =
            (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool (.inr a) (.inr b)
          rw [UnionTree.adjBool_node_inr_inr, UnionTree.adjBool_node_inr_inr]
      · change tail.adjBool u v =
          (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
            (.inl (embedTail (st' :: rest) tail u)) (.inl (embedTail (st' :: rest) tail v))
        rw [UnionTree.adjBool_node_inl_inl, ← hadjT u v]
        cases h : tail.adjBool u v
        · simp only [Bool.false_or]
          cases hj : opsJoins ops ((rebuildSpine (st' :: rest) tail).color
              (embedTail (st' :: rest) tail u))
              ((rebuildSpine (st' :: rest) tail).color
              (embedTail (st' :: rest) tail v))
          · rfl
          · have := hnoChild _ _ hj
            rw [← hadjT u v, h] at this
            cases this
        · simp
  | ⟨true, sib, ops⟩ :: st' :: rest, _, tail, hprop => by
      obtain ⟨hsib, hchild, hnoSib, hnoChild⟩ := UnionTree.isProper_node_iff.mp hprop
      obtain ⟨hpropC, hpropT, hadjC, hadjT⟩ :=
        proper_contractPrefix_and_tail (st' :: rest) (List.cons_ne_nil _ _) tail hchild
      have hnoC : ∀ u v : (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).Leaf,
          opsJoins ops ((contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).color u)
            ((contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).color v) = true →
          (contractPrefix (st' :: rest) (List.cons_ne_nil _ _)).adjBool u v = true := by
        intro u v hj
        rw [← color_embedPrefix (st' :: rest) _ tail u,
          ← color_embedPrefix (st' :: rest) _ tail v] at hj
        rw [hadjC u v]
        exact hnoChild _ _ hj
      have hpropTop : (contractPrefix (⟨true, sib, ops⟩ :: st' :: rest)
          (List.cons_ne_nil _ _)).IsProper := by
        change (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _))
          ops).IsProper
        rw [UnionTree.isProper_node_iff]
        exact ⟨hsib, hpropC, hnoSib, hnoC⟩
      refine ⟨hpropTop, hpropT, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · rcases u with a | a <;> rcases v with b | b
        · change (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _))
              ops).adjBool (.inl a) (.inl b) =
            (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool (.inl a) (.inl b)
          rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_node_inl_inl]
        · change (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _))
              ops).adjBool (.inl a) (.inr b) =
            (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
              (.inl a) (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b))
          rw [UnionTree.adjBool_node_inl_inr, UnionTree.adjBool_node_inl_inr, color_embedPrefix]
        · change (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _))
              ops).adjBool (.inr a) (.inl b) =
            (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
              (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a)) (.inl b)
          rw [UnionTree.adjBool_node_inr_inl, UnionTree.adjBool_node_inr_inl, color_embedPrefix]
        · change (UnionTree.node sib (contractPrefix (st' :: rest) (List.cons_ne_nil _ _))
              ops).adjBool (.inr a) (.inr b) =
            (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
              (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a))
              (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b))
          rw [UnionTree.adjBool_node_inr_inr, UnionTree.adjBool_node_inr_inr,
            hadjC a b, color_embedPrefix, color_embedPrefix]
      · change tail.adjBool u v =
          (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
            (.inr (embedTail (st' :: rest) tail u)) (.inr (embedTail (st' :: rest) tail v))
        rw [UnionTree.adjBool_node_inr_inr, ← hadjT u v]
        cases h : tail.adjBool u v
        · simp only [Bool.false_or]
          cases hj : opsJoins ops ((rebuildSpine (st' :: rest) tail).color
              (embedTail (st' :: rest) tail u))
              ((rebuildSpine (st' :: rest) tail).color
              (embedTail (st' :: rest) tail v))
          · rfl
          · have := hnoChild _ _ hj
            rw [← hadjT u v, h] at this
            cases this
        · simp

/-- `k`-bit cross-block adjacency table for a leaf `u` of `contractPrefix s hs` against any
vertex exiting the bottom subtree `tail` with color `c : Fin k`. -/
def crossTable {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (contractPrefix s hs).Leaf → Cslib.BitString k
  | [st], _, u, c =>
      opsJoins st.ops (st.sib.color (st.sib.appendDecoratorLeafEquiv st.ops u)) c
  | ⟨false, _, _⟩ :: st' :: rest, _, .inl a, c =>
      crossTable (st' :: rest) (List.cons_ne_nil _ _) a c
  | ⟨false, sib, ops⟩ :: st' :: rest, _, .inr b, c =>
      opsJoins ops (sib.color b) (spineRelabel (st' :: rest) c)
  | ⟨true, sib, ops⟩ :: st' :: rest, _, .inl a, c =>
      opsJoins ops (sib.color a) (spineRelabel (st' :: rest) c)
  | ⟨true, _, _⟩ :: st' :: rest, _, .inr b, c =>
      crossTable (st' :: rest) (List.cons_ne_nil _ _) b c

/-- Correctness of `crossTable` on any proper union tree `rebuildSpine s tail`: adjacency between
`u ∈ contractPrefix s hs` and `v ∈ tail` equals `crossTable s hs u (tail.color v)`. -/
theorem crossTable_eq_adjBool {k : ℕ} :
    (s : List (SpineStep k)) → (hs : s ≠ []) → (tail : UnionTree k) →
      (rebuildSpine s tail).IsProper →
      (u : (contractPrefix s hs).Leaf) → (v : tail.Leaf) →
      crossTable s hs u (tail.color v) =
        (rebuildSpine s tail).adjBool (embedPrefix s hs tail u) (embedTail s tail v)
  | [⟨false, sib, ops⟩], _, tail, _, u, v => by
      change opsJoins ops (sib.color (sib.appendDecoratorLeafEquiv ops u)) (tail.color v) =
        (UnionTree.node tail sib ops).adjBool
          (.inr (sib.appendDecoratorLeafEquiv ops u)) (.inl v)
      rw [UnionTree.adjBool_node_inr_inl, opsJoins_comm]
  | [⟨true, sib, ops⟩], _, tail, _, u, v => by
      change opsJoins ops (sib.color (sib.appendDecoratorLeafEquiv ops u)) (tail.color v) =
        (UnionTree.node sib tail ops).adjBool
          (.inl (sib.appendDecoratorLeafEquiv ops u)) (.inr v)
      rw [UnionTree.adjBool_node_inl_inr]
  | ⟨false, sib, ops⟩ :: st' :: rest, _, tail, hprop, .inl a, v => by
      obtain ⟨hchild, _, hnoChild, _⟩ := UnionTree.isProper_node_iff.mp hprop
      have ih := crossTable_eq_adjBool (st' :: rest) (List.cons_ne_nil _ _) tail hchild a v
      change crossTable (st' :: rest) (List.cons_ne_nil _ _) a (tail.color v) =
        (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
          (.inl (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a))
          (.inl (embedTail (st' :: rest) tail v))
      rw [UnionTree.adjBool_node_inl_inl, ih]
      cases h : (rebuildSpine (st' :: rest) tail).adjBool
          (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail a)
          (embedTail (st' :: rest) tail v)
      · simp only [Bool.false_or]
        cases hj : opsJoins ops _ _
        · rfl
        · have := hnoChild _ _ hj; rw [h] at this; cases this
      · simp
  | ⟨false, sib, ops⟩ :: st' :: rest, _, tail, _, .inr b, v => by
      change opsJoins ops (sib.color b) (spineRelabel (st' :: rest) (tail.color v)) =
        (UnionTree.node (rebuildSpine (st' :: rest) tail) sib ops).adjBool
          (.inr b) (.inl (embedTail (st' :: rest) tail v))
      rw [UnionTree.adjBool_node_inr_inl, color_embedTail, opsJoins_comm]
  | ⟨true, sib, ops⟩ :: st' :: rest, _, tail, _, .inl a, v => by
      change opsJoins ops (sib.color a) (spineRelabel (st' :: rest) (tail.color v)) =
        (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
          (.inl a) (.inr (embedTail (st' :: rest) tail v))
      rw [UnionTree.adjBool_node_inl_inr, color_embedTail]
  | ⟨true, sib, ops⟩ :: st' :: rest, _, tail, hprop, .inr b, v => by
      obtain ⟨_, hchild, _, hnoChild⟩ := UnionTree.isProper_node_iff.mp hprop
      have ih := crossTable_eq_adjBool (st' :: rest) (List.cons_ne_nil _ _) tail hchild b v
      change crossTable (st' :: rest) (List.cons_ne_nil _ _) b (tail.color v) =
        (UnionTree.node sib (rebuildSpine (st' :: rest) tail) ops).adjBool
          (.inr (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b))
          (.inr (embedTail (st' :: rest) tail v))
      rw [UnionTree.adjBool_node_inr_inr, ih]
      cases h : (rebuildSpine (st' :: rest) tail).adjBool
          (embedPrefix (st' :: rest) (List.cons_ne_nil _ _) tail b)
          (embedTail (st' :: rest) tail v)
      · simp only [Bool.false_or]
        cases hj : opsJoins ops _ _
        · rfl
        · have := hnoChild _ _ hj; rw [h] at this; cases this
      · simp

/-! ### 3. Greedy `≤ 3`-Block Super-Bush Split -/

/-- Greedy maximal prefix of `steps` with `spineOffLeaves ≤ cap`. -/
private def takeGreedyPrefix {k : ℕ} (cap : ℕ) :
    List (SpineStep k) → List (SpineStep k) × List (SpineStep k)
  | [] => ([], [])
  | st :: rest =>
      if st.sib.numLeaves ≤ cap then
        let (p, s) := takeGreedyPrefix (cap - st.sib.numLeaves) rest
        (st :: p, s)
      else
        ([], st :: rest)

private theorem takeGreedyPrefix_append {k : ℕ} (cap : ℕ) (steps : List (SpineStep k)) :
    (takeGreedyPrefix cap steps).1 ++ (takeGreedyPrefix cap steps).2 = steps := by
  induction steps generalizing cap with
  | nil => rfl
  | cons st rest ih =>
      dsimp only [takeGreedyPrefix]
      split_ifs with h
      · exact congrArg (st :: ·) (ih (cap - st.sib.numLeaves))
      · rfl

private theorem takeGreedyPrefix_le {k : ℕ} (cap : ℕ) (steps : List (SpineStep k)) :
    spineOffLeaves (takeGreedyPrefix cap steps).1 ≤ cap := by
  induction steps generalizing cap with
  | nil => simp [takeGreedyPrefix]
  | cons st rest ih =>
      dsimp only [takeGreedyPrefix]
      split_ifs with h
      · simp only [spineOffLeaves_cons]
        have := ih (cap - st.sib.numLeaves)
        omega
      · simp

private theorem takeGreedyPrefix_maximal {k : ℕ} (cap : ℕ) (steps : List (SpineStep k))
    (st : SpineStep k) (rest : List (SpineStep k))
    (hsuf : (takeGreedyPrefix cap steps).2 = st :: rest) :
    cap < spineOffLeaves (takeGreedyPrefix cap steps).1 + st.sib.numLeaves := by
  induction steps generalizing cap with
  | nil => simp [takeGreedyPrefix] at hsuf
  | cons st₀ rest₀ ih =>
      dsimp only [takeGreedyPrefix] at hsuf ⊢
      split_ifs at hsuf ⊢ with h
      · simp only [spineOffLeaves_cons]
        have := ih (cap - st₀.sib.numLeaves) hsuf
        omega
      · cases hsuf
        simp only [spineOffLeaves_nil, Nat.zero_add]
        omega

private theorem graph_adj_cast {k : ℕ} {A B : UnionTree k} (h : A = B) (a b : A.Leaf) :
    B.graph.Adj (cast (congrArg UnionTree.Leaf h) a) (cast (congrArg UnionTree.Leaf h) b) ↔
      A.graph.Adj a b := by
  subst h; rfl

private theorem color_cast {k : ℕ} {A B : UnionTree k} (h : A = B) (a : A.Leaf) :
    B.color (cast (congrArg UnionTree.Leaf h) a) = A.color a := by
  subst h; rfl

/-- A balanced `≤ 3`-block super-bush split of a proper union tree `T` with `T.numLeaves ≥ 2`
(`main.tex:480-520`): partitions `T.Leaf` into `3` proper union trees `block 0, block 1, block 2`
each with at most `T.numLeaves / 2` leaves, with cross-block adjacency between block `i` and
block `j` (`i < j`) determined by a `k`-bit table `cross u j` at `u ∈ block i` and the exit
color `(block j).color v`. -/
structure SuperBushSplit {k : ℕ} (T : UnionTree k) where
  /-- The three super-bush trees (for a 2-block split, `block 2` is a dummy single leaf). -/
  block : Fin 3 → UnionTree k
  /-- Each block is a proper union tree. -/
  proper : ∀ i : Fin 3, (block i).IsProper
  /-- Each block has at most `T.numLeaves / 2` leaves. -/
  leaves_le_half : ∀ i : Fin 3, (block i).numLeaves ≤ T.numLeaves / 2
  /-- Block index `l₁(u) ∈ Fin 3` assigned to each leaf `u` of `T`. -/
  part : T.Leaf → Fin 3
  /-- Position of leaf `u` inside its assigned block `block i` (for `part u = i`). -/
  toBlock : (i : Fin 3) → (u : T.Leaf) → part u = i → (block i).Leaf
  /-- Same-block leaves retain exact induced adjacency inside their block tree. -/
  same_block_adj : ∀ (i : Fin 3) (u v : T.Leaf) (hu : part u = i) (hv : part v = i),
    T.graph.Adj u v ↔ (block i).graph.Adj (toBlock i u hu) (toBlock i v hv)
  /-- Cross-block `k`-bit table `S_{j}(u)` for `u` against any higher-index block `j > part u`. -/
  cross : T.Leaf → Fin 3 → Cslib.BitString k
  /-- Cross-block adjacency theorem: for `part u < j` and `part v = j`, `T.graph.Adj u v` is
  decided solely by `cross u j` evaluated at `v`'s exit color in `block j`. -/
  cross_adj : ∀ (u v : T.Leaf) (j : Fin 3) (hv : part v = j), part u < j →
    (cross u j ((block j).color (toBlock j v hv)) = true ↔ T.graph.Adj u v)

private def block2 {k : ℕ} (B₀ B₁ B₂ : UnionTree k) : Fin 3 → UnionTree k
  | ⟨0, _⟩ => B₀
  | ⟨1, _⟩ => B₁
  | ⟨2, _⟩ => B₂

private def part2 {α β : Type*} : α ⊕ β → Fin 3
  | .inl _ => ⟨0, by decide⟩
  | .inr _ => ⟨1, by decide⟩

private def toBlock2 {k : ℕ} {B₀ B₁ B₂ : UnionTree k} :
    (x : B₀.Leaf ⊕ B₁.Leaf) → (i : Fin 3) → part2 x = i → (block2 B₀ B₁ B₂ i).Leaf
  | .inl a, ⟨0, _⟩, _ => a
  | .inr _, ⟨0, _⟩, h => False.elim (by cases h)
  | .inl _, ⟨1, _⟩, h => False.elim (by cases h)
  | .inr b, ⟨1, _⟩, _ => b
  | .inl _, ⟨2, _⟩, h => False.elim (by cases h)
  | .inr _, ⟨2, _⟩, h => False.elim (by cases h)

private def part3 {α β γ : Type*} : α ⊕ (β ⊕ γ) → Fin 3
  | .inl _ => ⟨0, by decide⟩
  | .inr (.inl _) => ⟨1, by decide⟩
  | .inr (.inr _) => ⟨2, by decide⟩

private def toBlock3 {k : ℕ} {B₀ B₁ B₂ : UnionTree k} :
    (x : B₀.Leaf ⊕ (B₁.Leaf ⊕ B₂.Leaf)) → (i : Fin 3) → part3 x = i → (block2 B₀ B₁ B₂ i).Leaf
  | .inl a, ⟨0, _⟩, _ => a
  | .inr (.inl _), ⟨0, _⟩, h => False.elim (by cases h)
  | .inr (.inr _), ⟨0, _⟩, h => False.elim (by cases h)
  | .inl _, ⟨1, _⟩, h => False.elim (by cases h)
  | .inr (.inl b), ⟨1, _⟩, _ => b
  | .inr (.inr _), ⟨1, _⟩, h => False.elim (by cases h)
  | .inl _, ⟨2, _⟩, h => False.elim (by cases h)
  | .inr (.inl _), ⟨2, _⟩, h => False.elim (by cases h)
  | .inr (.inr c), ⟨2, _⟩, _ => c

/-- **Super-bush contraction theorem (`main.tex:480-500`)**: Every proper union tree `T` with at
least `2` leaves admits a `SuperBushSplit T` into at most `3` proper union trees of size at most
`T.numLeaves / 2` each. -/
theorem exists_superBushSplit {k : ℕ} (T : UnionTree k) (hT : T.IsProper)
    (h2 : 2 ≤ T.numLeaves) : Nonempty (SuperBushSplit T) := by
  let cap := T.numLeaves / 2
  have hcap : 1 ≤ cap := by omega
  let steps := (heavySpine T).1
  let tailC := (heavySpine T).2
  have hreb : rebuildSpine steps (.leaf tailC) = T := rebuildSpine_heavySpine T
  have hsib : ∀ st ∈ steps, st.sib.numLeaves ≤ cap := fun st hst ↦ by
    have := heavySpine_sib_le_half T st hst
    omega
  have htot : spineOffLeaves steps + 1 = T.numLeaves := by
    have := numLeaves_rebuildSpine steps (.leaf tailC)
    rw [hreb, UnionTree.numLeaves_leaf] at this
    exact this.symm
  have hsteps_ne : steps ≠ [] := by
    intro h
    rw [h, spineOffLeaves_nil] at htot
    omega
  let s₀ := (takeGreedyPrefix cap steps).1
  let rem₁ := (takeGreedyPrefix cap steps).2
  have hsplit₀ : s₀ ++ rem₁ = steps := takeGreedyPrefix_append cap steps
  have hs₀_le : spineOffLeaves s₀ ≤ cap := takeGreedyPrefix_le cap steps
  have hs₀_ne : s₀ ≠ [] := by
    cases hst : steps with
    | nil => exact False.elim (hsteps_ne hst)
    | cons st₀ rest₀ =>
        dsimp only [s₀]
        rw [hst, takeGreedyPrefix]
        have hle0 : st₀.sib.numLeaves ≤ cap := hsib st₀ (hst ▸ List.mem_cons_self)
        simp [hle0]
  let B₀ := contractPrefix s₀ hs₀_ne
  let T₁ := rebuildSpine rem₁ (.leaf tailC)
  have hT_eq : rebuildSpine s₀ T₁ = T := by
    rw [← rebuildSpine_append, hsplit₀, hreb]
  have hprop_reb₀ : (rebuildSpine s₀ T₁).IsProper := hT_eq ▸ hT
  obtain ⟨hpropB₀, hpropT₁, hadjB₀, hadjT₁⟩ :=
    proper_contractPrefix_and_tail s₀ hs₀_ne T₁ hprop_reb₀
  let eq₀ : B₀.Leaf ⊕ T₁.Leaf ≃ T.Leaf :=
    (rebuildSpineLeafEquiv s₀ hs₀_ne T₁).trans (Equiv.cast (congrArg UnionTree.Leaf hT_eq))
  have heq₀_inl : ∀ u : B₀.Leaf,
      eq₀ (.inl u) = cast (congrArg UnionTree.Leaf hT_eq) (embedPrefix s₀ hs₀_ne T₁ u) :=
    fun u ↦ congrArg (cast _) (rebuildSpineLeafEquiv_inl s₀ hs₀_ne T₁ u)
  have heq₀_inr : ∀ v : T₁.Leaf,
      eq₀ (.inr v) = cast (congrArg UnionTree.Leaf hT_eq) (embedTail s₀ T₁ v) :=
    fun v ↦ congrArg (cast _) (rebuildSpineLeafEquiv_inr s₀ hs₀_ne T₁ v)
  have hT_adj_eq : ∀ a b : (rebuildSpine s₀ T₁).Leaf,
      T.graph.Adj (cast (congrArg UnionTree.Leaf hT_eq) a)
        (cast (congrArg UnionTree.Leaf hT_eq) b) ↔ (rebuildSpine s₀ T₁).graph.Adj a b :=
    graph_adj_cast hT_eq
  by_cases hT₁_le : T₁.numLeaves ≤ cap
  · let cross : T.Leaf → Fin 3 → Cslib.BitString k := fun u j c ↦
      match eq₀.symm u with
      | .inl a => if j = ⟨1, by decide⟩ then crossTable s₀ hs₀_ne a c else false
      | .inr _ => false
    refine ⟨{
      block := block2 B₀ T₁ (.leaf tailC)
      proper := fun i ↦ by
        fin_cases i
        · exact hpropB₀
        · exact hpropT₁
        · exact UnionTree.isProper_leaf tailC
      leaves_le_half := fun i ↦ by
        fin_cases i
        · change B₀.numLeaves ≤ cap; rw [numLeaves_contractPrefix]; exact hs₀_le
        · exact hT₁_le
        · change (UnionTree.leaf tailC).numLeaves ≤ cap; simp [hcap]
      part := fun u ↦ part2 (eq₀.symm u)
      toBlock := fun i u hu ↦ toBlock2 (eq₀.symm u) i hu
      same_block_adj := by
        intro i u v hu hv
        rcases i with ⟨_ | _ | _ | n, hi⟩
        · revert hu hv
          rcases hua : eq₀.symm u with a | a <;> rcases hvb : eq₀.symm v with b | b <;>
            intro hu hv
          · have hu_eq : u = eq₀ (.inl a) := by rw [← hua, eq₀.apply_symm_apply]
            have hv_eq : v = eq₀ (.inl b) := by rw [← hvb, eq₀.apply_symm_apply]
            change T.graph.Adj u v ↔ B₀.graph.Adj a b
            rw [hu_eq, hv_eq, heq₀_inl, heq₀_inl, hT_adj_eq, UnionTree.graph_adj_iff,
              UnionTree.graph_adj_iff]
            exact Eq.to_iff (congrArg (· = true) (hadjB₀ a b).symm)
          · cases hv
          · cases hu
          · cases hu
        · revert hu hv
          rcases hua : eq₀.symm u with a | a <;> rcases hvb : eq₀.symm v with b | b <;>
            intro hu hv
          · cases hu
          · cases hu
          · cases hv
          · have hu_eq : u = eq₀ (.inr a) := by rw [← hua, eq₀.apply_symm_apply]
            have hv_eq : v = eq₀ (.inr b) := by rw [← hvb, eq₀.apply_symm_apply]
            change T.graph.Adj u v ↔ T₁.graph.Adj a b
            rw [hu_eq, hv_eq, heq₀_inr, heq₀_inr, hT_adj_eq]
            simp [UnionTree.graph_adj_iff, hadjT₁ a b]
        · revert hu; rcases eq₀.symm u with _ | _ <;> intro hu <;> cases hu
        · omega
      cross := cross
      cross_adj := by
        intro u v j hv hlt
        rcases j with ⟨_ | _ | _ | n, hj⟩
        · exact absurd hlt (Fin.not_lt_zero _)
        · revert hv
          rcases hvb : eq₀.symm v with b | b <;> intro hv
          · cases hv
          · rcases hua : eq₀.symm u with a | a
            · have hu_eq : u = eq₀ (.inl a) := by rw [← hua, eq₀.apply_symm_apply]
              have hv_eq : v = eq₀ (.inr b) := by rw [← hvb, eq₀.apply_symm_apply]
              have hcr : cross u ⟨1, hj⟩ = crossTable s₀ hs₀_ne a := by
                funext c; simp [cross, hua]
              change cross u ⟨1, hj⟩ (T₁.color b) = true ↔ T.graph.Adj u v
              rw [hcr, hu_eq, hv_eq, heq₀_inl, heq₀_inr, hT_adj_eq, UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true)
                (crossTable_eq_adjBool s₀ hs₀_ne T₁ hprop_reb₀ a b))
            · simp [part2, hua] at hlt
        · revert hv; rcases eq₀.symm v with _ | _ <;> intro hv <;> cases hv
        · omega
    }⟩
  · have hrem₁_ne : rem₁ ≠ [] := by
      intro h
      have : T₁.numLeaves = 1 := by simp [T₁, h, rebuildSpine]
      omega
    have hrem₁_sib : ∀ st ∈ rem₁, st.sib.numLeaves ≤ cap := fun st hst ↦
      hsib st (hsplit₀ ▸ List.mem_append_right s₀ hst)
    let s₁ := (takeGreedyPrefix cap rem₁).1
    let rem₂ := (takeGreedyPrefix cap rem₁).2
    have hsplit₁ : s₁ ++ rem₂ = rem₁ := takeGreedyPrefix_append cap rem₁
    have hs₁_le : spineOffLeaves s₁ ≤ cap := takeGreedyPrefix_le cap rem₁
    have hs₁_ne : s₁ ≠ [] := by
      cases hst : rem₁ with
      | nil => exact False.elim (hrem₁_ne hst)
      | cons st₁ rest₁ =>
          dsimp only [s₁]
          rw [hst, takeGreedyPrefix]
          have hle1 : st₁.sib.numLeaves ≤ cap := hrem₁_sib st₁ (hst ▸ List.mem_cons_self)
          simp [hle1]
    have hsum01_gt : cap < spineOffLeaves s₀ + spineOffLeaves s₁ := by
      cases hst : rem₁ with
      | nil => exact False.elim (hrem₁_ne hst)
      | cons st₁ rest₁ =>
          have hmax : cap < spineOffLeaves s₀ + st₁.sib.numLeaves :=
            takeGreedyPrefix_maximal cap steps st₁ rest₁ hst
          have hle1 : st₁.sib.numLeaves ≤ cap := hrem₁_sib st₁ (hst ▸ List.mem_cons_self)
          have hs₁_head : st₁.sib.numLeaves ≤ spineOffLeaves s₁ := by
            dsimp only [s₁]
            rw [hst, takeGreedyPrefix]
            simp only [hle1, ↓reduceIte, spineOffLeaves_cons]
            omega
          omega
    let B₁ := contractPrefix s₁ hs₁_ne
    let B₂ := rebuildSpine rem₂ (.leaf tailC)
    have hT₁_eq : rebuildSpine s₁ B₂ = T₁ := by
      rw [← rebuildSpine_append, hsplit₁]
    have hB₂_le : B₂.numLeaves ≤ cap := by
      have h1 : T.numLeaves = spineOffLeaves s₀ + T₁.numLeaves := by
        rw [← hT_eq, numLeaves_rebuildSpine]
      have h2 : T₁.numLeaves = spineOffLeaves s₁ + B₂.numLeaves := by
        rw [← hT₁_eq, numLeaves_rebuildSpine]
      omega
    have hprop_reb₁ : (rebuildSpine s₁ B₂).IsProper := hT₁_eq ▸ hpropT₁
    obtain ⟨hpropB₁, hpropB₂, hadjB₁, hadjB₂⟩ :=
      proper_contractPrefix_and_tail s₁ hs₁_ne B₂ hprop_reb₁
    let eq₁ : B₁.Leaf ⊕ B₂.Leaf ≃ T₁.Leaf :=
      (rebuildSpineLeafEquiv s₁ hs₁_ne B₂).trans (Equiv.cast (congrArg UnionTree.Leaf hT₁_eq))
    have heq₁_inl : ∀ u : B₁.Leaf,
        eq₁ (.inl u) = cast (congrArg UnionTree.Leaf hT₁_eq) (embedPrefix s₁ hs₁_ne B₂ u) :=
      fun u ↦ congrArg (cast _) (rebuildSpineLeafEquiv_inl s₁ hs₁_ne B₂ u)
    have heq₁_inr : ∀ v : B₂.Leaf,
        eq₁ (.inr v) = cast (congrArg UnionTree.Leaf hT₁_eq) (embedTail s₁ B₂ v) :=
      fun v ↦ congrArg (cast _) (rebuildSpineLeafEquiv_inr s₁ hs₁_ne B₂ v)
    have hT₁_adj_eq : ∀ a b : (rebuildSpine s₁ B₂).Leaf,
        T₁.graph.Adj (cast (congrArg UnionTree.Leaf hT₁_eq) a)
          (cast (congrArg UnionTree.Leaf hT₁_eq) b) ↔ (rebuildSpine s₁ B₂).graph.Adj a b :=
      graph_adj_cast hT₁_eq
    have hT₁_col_eq : ∀ a : (rebuildSpine s₁ B₂).Leaf,
        T₁.color (cast (congrArg UnionTree.Leaf hT₁_eq) a) = (rebuildSpine s₁ B₂).color a :=
      color_cast hT₁_eq
    let eqAll : B₀.Leaf ⊕ (B₁.Leaf ⊕ B₂.Leaf) ≃ T.Leaf :=
      ((Equiv.refl _).sumCongr eq₁).trans eq₀
    let cross : T.Leaf → Fin 3 → Cslib.BitString k := fun u j c ↦
      match eqAll.symm u with
      | .inl a =>
          if j = ⟨1, by decide⟩ then crossTable s₀ hs₀_ne a c
          else if j = ⟨2, by decide⟩ then crossTable s₀ hs₀_ne a (spineRelabel s₁ c)
          else false
      | .inr (.inl a) =>
          if j = ⟨2, by decide⟩ then crossTable s₁ hs₁_ne a c else false
      | .inr (.inr _) => false
    refine ⟨{
      block := block2 B₀ B₁ B₂
      proper := fun i ↦ by
        fin_cases i
        · exact hpropB₀
        · exact hpropB₁
        · exact hpropB₂
      leaves_le_half := fun i ↦ by
        fin_cases i
        · change B₀.numLeaves ≤ cap; rw [numLeaves_contractPrefix]; exact hs₀_le
        · change B₁.numLeaves ≤ cap; rw [numLeaves_contractPrefix]; exact hs₁_le
        · exact hB₂_le
      part := fun u ↦ part3 (eqAll.symm u)
      toBlock := fun i u hu ↦ toBlock3 (eqAll.symm u) i hu
      same_block_adj := by
        intro i u v hu hv
        rcases i with ⟨_ | _ | _ | n, hi⟩
        · revert hu hv
          rcases hua : eqAll.symm u with a | (_ | _)
          · rcases hvb : eqAll.symm v with b | (_ | _)
            · intro hu hv
              have hu_eq : u = eq₀ (.inl a) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inl b) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              change T.graph.Adj u v ↔ B₀.graph.Adj a b
              rw [hu_eq, hv_eq, heq₀_inl, heq₀_inl, hT_adj_eq, UnionTree.graph_adj_iff,
                UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true) (hadjB₀ a b).symm)
            · intro _ hv; cases hv
            · intro _ hv; cases hv
          · intro hu _; cases hu
          · intro hu _; cases hu
        · revert hu hv
          rcases hua : eqAll.symm u with _ | (a | _)
          · intro hu _; cases hu
          · rcases hvb : eqAll.symm v with _ | (b | _)
            · intro _ hv; cases hv
            · intro hu hv
              have hu_eq : u = eq₀ (.inr (eq₁ (.inl a))) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inr (eq₁ (.inl b))) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              change T.graph.Adj u v ↔ B₁.graph.Adj a b
              rw [hu_eq, hv_eq, heq₀_inr, heq₀_inr, hT_adj_eq, UnionTree.graph_adj_iff,
                ← hadjT₁, ← UnionTree.graph_adj_iff, heq₁_inl, heq₁_inl, hT₁_adj_eq,
                UnionTree.graph_adj_iff, UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true) (hadjB₁ a b).symm)
            · intro _ hv; cases hv
          · intro hu _; cases hu
        · revert hu hv
          rcases hua : eqAll.symm u with _ | (_ | a)
          · intro hu _; cases hu
          · intro hu _; cases hu
          · rcases hvb : eqAll.symm v with _ | (_ | b)
            · intro _ hv; cases hv
            · intro _ hv; cases hv
            · intro hu hv
              have hu_eq : u = eq₀ (.inr (eq₁ (.inr a))) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inr (eq₁ (.inr b))) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              change T.graph.Adj u v ↔ B₂.graph.Adj a b
              rw [hu_eq, hv_eq, heq₀_inr, heq₀_inr, hT_adj_eq, UnionTree.graph_adj_iff,
                ← hadjT₁, ← UnionTree.graph_adj_iff, heq₁_inr, heq₁_inr, hT₁_adj_eq]
              simp [UnionTree.graph_adj_iff, hadjB₂ a b]
        · omega
      cross := cross
      cross_adj := by
        intro u v j hv hlt
        rcases j with ⟨_ | _ | _ | n, hj⟩
        · exact absurd hlt (Fin.not_lt_zero _)
        · revert hv
          rcases hvb : eqAll.symm v with _ | (b | _)
          · intro hv; cases hv
          · intro hv
            rcases hua : eqAll.symm u with a | (_ | _)
            · have hu_eq : u = eq₀ (.inl a) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inr (eq₁ (.inl b))) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              have hcr : cross u ⟨1, hj⟩ = crossTable s₀ hs₀_ne a := by
                funext c; simp [cross, hua]
              have hT₁col : T₁.color (eq₁ (.inl b)) = B₁.color b := by
                rw [heq₁_inl, hT₁_col_eq, color_embedPrefix]
              change cross u ⟨1, hj⟩ (B₁.color b) = true ↔ T.graph.Adj u v
              rw [hcr, ← hT₁col, hu_eq, hv_eq, heq₀_inl, heq₀_inr, hT_adj_eq,
                UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true)
                (crossTable_eq_adjBool s₀ hs₀_ne T₁ hprop_reb₀ a _))
            · simp [part3, hua] at hlt
            · simp [part3, hua] at hlt
          · intro hv; cases hv
        · revert hv
          rcases hvb : eqAll.symm v with _ | (_ | b)
          · intro hv; cases hv
          · intro hv; cases hv
          · intro hv
            rcases hua : eqAll.symm u with a | (a | _)
            · have hu_eq : u = eq₀ (.inl a) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inr (eq₁ (.inr b))) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              have hcr : cross u ⟨2, hj⟩ =
                  fun c ↦ crossTable s₀ hs₀_ne a (spineRelabel s₁ c) := by
                funext c; simp [cross, hua]
              have hT₁col : T₁.color (eq₁ (.inr b)) = spineRelabel s₁ (B₂.color b) := by
                rw [heq₁_inr, hT₁_col_eq, color_embedTail]
              change cross u ⟨2, hj⟩ (B₂.color b) = true ↔ T.graph.Adj u v
              rw [hcr]
              dsimp only
              rw [← hT₁col, hu_eq, hv_eq, heq₀_inl, heq₀_inr, hT_adj_eq, UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true)
                (crossTable_eq_adjBool s₀ hs₀_ne T₁ hprop_reb₀ a _))
            · have hu_eq : u = eq₀ (.inr (eq₁ (.inl a))) := by
                have := eqAll.apply_symm_apply u; rw [hua] at this; exact this.symm
              have hv_eq : v = eq₀ (.inr (eq₁ (.inr b))) := by
                have := eqAll.apply_symm_apply v; rw [hvb] at this; exact this.symm
              have hcr : cross u ⟨2, hj⟩ = crossTable s₁ hs₁_ne a := by
                funext c; simp [cross, hua]
              change cross u ⟨2, hj⟩ (B₂.color b) = true ↔ T.graph.Adj u v
              rw [hcr, hu_eq, hv_eq, heq₀_inr, heq₀_inr, hT_adj_eq, UnionTree.graph_adj_iff,
                ← hadjT₁, ← UnionTree.graph_adj_iff, heq₁_inl, heq₁_inr, hT₁_adj_eq,
                UnionTree.graph_adj_iff]
              exact Eq.to_iff (congrArg (· = true)
                (crossTable_eq_adjBool s₁ hs₁_ne B₂ hprop_reb₁ a b))
            · simp [part3, hua] at hlt
        · omega
    }⟩

end Papers.arxiv_2201_04749
