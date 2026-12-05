module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Directed Trails, Rooted In-Trees, Depth, and Tree Level Sets

This module formalizes the graph, path, rooted-tree, vertex-depth, and level-set notions from
Section 4 of J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio,
*The complexity of a numerical semigroup* (`main.tex`,
arXiv:2202.00920), on `Digraph V`.

It connects the paper's edge-distinct directed trails (`IsTrailFromTo`) and rooted in-trees
(`IsRootedInTree`, requiring unique trails to the root `r` and `D.IsSink r` so cycles through `r`
are excluded) to `Digraph.IsRootedTree` and `Digraph.IsOutForest`, and proves the recursive level
characterization `N(D, 0) = {r}` and `N(D, n + 1) = {u | ∃ v ∈ N(D, n), D.Adj u v}`.

## Main declarations

- `IsTrailFromTo`, `isTrailFromTo_def`, `isTrailFromTo_iff`, `isTrailFromTo_singleton`,
  `isTrailFromTo_of_nodup`, `nodup_of_isTrailFromTo`.
- `IsRootedInTree`, `isRootedInTree_def`, `isRootedInTree_iff`, `IsRootedInTree.isLoopless`,
  `IsRootedInTree.isSink`, `IsRootedInTree.existsUnique_trail`, `IsRootedInTree.eq_of_adj_left`,
  `IsRootedInTree.isAcyclic`, `IsRootedInTree.nodup_of_isTrailFromTo`,
  `IsRootedInTree.reverse_isRootedTree`, `isRootedInTree_of_reverse_isRootedTree`.
- `treeDepth`, `treeDepth_def`, `treeDepth_self`, `IsRootedInTree.treeDepth_eq_of_isTrailFromTo`,
  `IsRootedInTree.isTrailFromTo_cons`, `IsRootedInTree.treeDepth_eq_succ_of_adj`, `treeLevel`,
  `treeLevel_def`, `mem_treeLevel_iff`, `proposition34_treeLevel_zero`,
  `proposition34_treeLevel_succ`.

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920, lines 564–572, 635–657).

- Lines 564–572: `IsTrailFromTo`, `IsRootedInTree`, `isRootedInTree_of_reverse_isRootedTree`.
- Lines 635–650: `treeDepth`, `treeLevel`.
- : `proposition34_treeLevel_zero`, `proposition34_treeLevel_succ`.

## Formalization Notes

- Lines 569–571 define a tree using unique paths only from vertices $v \ne r$, which permits a
  directed cycle containing $r$ and contradicts ; `IsRootedInTree` includes
  `D.IsSink r` (equivalently, unique trails for all vertices including `r`).
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open Digraph Relation

section RootedInTrees

variable {V : Type*}

/-- A vertex list `L : List V` is a directed trail from `u` to `v` in `D` if it is nonempty,
begins at `u`, ends at `v`, is chained by `D.Adj`, and traverses no directed edge twice. -/
def IsTrailFromTo (D : Digraph V) (L : List V) (u v : V) : Prop :=
  L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain D.Adj ∧ (L.zip L.tail).Nodup

/-- Definitional unfolding of `IsTrailFromTo`. -/
theorem isTrailFromTo_def (D : Digraph V) (L : List V) (u v : V) :
    IsTrailFromTo D L u v ↔
      L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain D.Adj ∧ (L.zip L.tail).Nodup :=
  Iff.rfl

/-- Characterization of `IsTrailFromTo`. -/
@[simp, grind =]
theorem isTrailFromTo_iff {D : Digraph V} {L : List V} {u v : V} :
    IsTrailFromTo D L u v ↔
      L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain D.Adj ∧ (L.zip L.tail).Nodup :=
  Iff.rfl

/-- Any vertex `r` admits the trivial length-`0` trail `[r]` to itself. -/
theorem isTrailFromTo_singleton (D : Digraph V) (r : V) : IsTrailFromTo D [r] r r :=
  ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton r, List.nodup_nil⟩

private lemma nodup_zip_tail_of_nodup {L : List V} (hnd : L.Nodup) : (L.zip L.tail).Nodup := by
  have hsub : List.Sublist ((L.zip L.tail).map Prod.fst) L := by
    cases L with
    | nil => exact List.Sublist.slnil
    | cons a t =>
      have hdrop : ((a :: t).zip t).map Prod.fst = (a :: t).dropLast := by
        clear hnd
        induction t generalizing a with
        | nil => rfl
        | cons b ts ih =>
          rw [List.zip_cons_cons, List.map_cons, ih,
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      rw [List.tail_cons, hdrop]
      exact List.dropLast_sublist (a :: t)
  exact (hnd.sublist hsub).of_map Prod.fst

/-- A vertex-duplicate-free chain from `u` to `v` is a directed trail. -/
theorem isTrailFromTo_of_nodup {D : Digraph V} {L : List V} {u v : V}
    (hne : L ≠ []) (hh : L.head? = some u) (hl : L.getLast? = some v) (hc : L.IsChain D.Adj)
    (hnd : L.Nodup) : IsTrailFromTo D L u v :=
  ⟨hne, hh, hl, hc, nodup_zip_tail_of_nodup hnd⟩

private lemma isTrailFromTo_reflTransGen {D : Digraph V} {L : List V} {u v : V}
    (hL : IsTrailFromTo D L u v) : ReflTransGen D.Adj u v := by
  have hq : TauCeti.ArrowWalk D.AdjHom u v :=
    (arrowWalkEquiv D u v).symm ⟨L, hL.2.2.2.1, hL.2.1, hL.2.2.1⟩
  exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨hq⟩

private lemma mem_chain_transGen_of_getLast {D : Digraph V} {a b : V} {L : List V}
    (hc : (a :: L).IsChain D.Adj) (hl : (a :: L).getLast? = some b) (hne : L ≠ []) :
    TransGen D.Adj a b := by
  induction L generalizing a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hc' := List.isChain_cons_cons.mp hc
    cases xs with
    | nil =>
      have hxb : x = b := Option.some.inj (by simpa using hl)
      exact hxb ▸ .single hc'.1
    | cons y ys =>
      have hl' : (x :: y :: ys).getLast? = some b := by simpa using hl
      exact TransGen.head hc'.1 (ih hc'.2 hl' (List.cons_ne_nil _ _))

private lemma nodup_of_isChain_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) {L : List V}
    (hc : L.IsChain D.Adj) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih hc.of_cons⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    have hpref_hc : (a :: xs.take (i + 1)).IsChain D.Adj := by
      have htake := hc.take (i + 2)
      simpa [List.take_succ_cons] using htake
    have htake_ne : xs.take (i + 1) ≠ [] := by
      intro hnil
      rw [List.take_eq_nil_iff] at hnil
      rcases hnil with h0 | rfl
      · omega
      · exact absurd hi (by simp)
    have htake_last : (xs.take (i + 1)).getLast htake_ne = a := by
      rw [List.getLast_take, Nat.add_sub_cancel, List.getElem?_eq_getElem hi,
        Option.getD_some, hget]
    have hpref_last : (a :: xs.take (i + 1)).getLast? = some a := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast_cons htake_ne, htake_last]
    exact hD a (mem_chain_transGen_of_getLast hpref_hc hpref_last htake_ne)

/-- In an acyclic digraph, every directed trail has no repeated vertices. -/
theorem nodup_of_isTrailFromTo {D : Digraph V} (hD : D.IsAcyclic) {L : List V} {u v : V}
    (hL : IsTrailFromTo D L u v) : L.Nodup :=
  nodup_of_isChain_of_isAcyclic hD hL.2.2.2.1

/-- A loopless digraph `D` is a rooted in-tree with root `r` if `r` has no outgoing edges and
every vertex `v : V` admits a unique directed trail from `v` to `r`. -/
def IsRootedInTree (D : Digraph V) (r : V) : Prop :=
  D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! L : List V, IsTrailFromTo D L v r

/-- Definitional unfolding of `IsRootedInTree`. -/
theorem isRootedInTree_def (D : Digraph V) (r : V) :
    IsRootedInTree D r ↔
      D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! L : List V, IsTrailFromTo D L v r :=
  Iff.rfl

/-- Characterization of `IsRootedInTree`. -/
@[simp, grind =]
theorem isRootedInTree_iff {D : Digraph V} {r : V} :
    IsRootedInTree D r ↔
      D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! L : List V, IsTrailFromTo D L v r :=
  Iff.rfl

/-- Any rooted in-tree is loopless. -/
theorem IsRootedInTree.isLoopless {D : Digraph V} {r : V} (h : IsRootedInTree D r) :
    D.IsLoopless :=
  h.1

/-- The root of a rooted in-tree is a sink. -/
theorem IsRootedInTree.isSink {D : Digraph V} {r : V} (h : IsRootedInTree D r) : D.IsSink r :=
  h.2.1

/-- Every vertex in a rooted in-tree admits a unique directed trail to the root. -/
theorem IsRootedInTree.existsUnique_trail {D : Digraph V} {r : V} (h : IsRootedInTree D r)
    (v : V) : ∃! L : List V, IsTrailFromTo D L v r :=
  h.2.2 v

private lemma zip_drop_eq (k : ℕ) (L₁ L₂ : List V) :
    (L₁.drop k).zip (L₂.drop k) = (L₁.zip L₂).drop k := by
  induction k generalizing L₁ L₂ with
  | zero => simp
  | succ k ih => cases L₁ <;> cases L₂ <;> simp [ih]

private lemma exists_trail_head_snd_of_adj {D : Digraph V} {r v u : V} (hvu : D.Adj v u)
    {L : List V} (hL : IsTrailFromTo D L u r) :
    ∃ L' : List V, IsTrailFromTo D L' v r ∧ L'.tail.head? = some u := by
  by_cases hmem : (v, u) ∈ L.zip L.tail
  · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have hlt_len : k + 1 < L.length := by
      have hlen : (L.zip L.tail).length = min L.length L.tail.length := List.length_zip
      have : L.tail.length = L.length - 1 := List.length_tail
      omega
    have hpair : (L.zip L.tail)[k] = (L[k]'(by omega), L.tail[k]'(by
        rw [List.length_tail]; omega)) := List.getElem_zip
    have hLk : L[k]'(by omega) = v := by
      have := congrArg Prod.fst (hpair.symm.trans hget)
      simpa using this
    have hLk1 : L[k + 1]'hlt_len = u := by
      have ht : L.tail[k]'(by rw [List.length_tail]; omega) = L[k + 1]'hlt_len :=
        List.getElem_tail (by rw [List.length_tail]; omega)
      have := congrArg Prod.snd (hpair.symm.trans hget)
      exact ht.symm.trans this
    let L' : List V := L.drop k
    have hL'_ne : L' ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; omega
    have hL'_head : L'.head? = some v := by
      rw [List.head?_drop, List.getElem?_eq_getElem (by omega), hLk]
    have hL'_last : L'.getLast? = some r := by
      rw [List.getLast?_eq_some_getLast hL'_ne,
        List.getLast_drop (by rw [ne_eq, List.drop_eq_nil_iff]; omega),
        ← List.getLast?_eq_some_getLast hL.1]
      exact hL.2.2.1
    have hL'_chain : L'.IsChain D.Adj := hL.2.2.2.1.drop k
    have htail : L'.tail = L.tail.drop k := by
      simp only [L']
      cases k with
      | zero => simp
      | succ k' =>
        rcases L with _ | ⟨a, xs⟩
        · exact absurd rfl hL.1
        · simp [List.drop_succ_cons, List.tail_drop]
    have hL'_nodup : (L'.zip L'.tail).Nodup := by
      have hsub : List.Sublist (L'.zip L'.tail) (L.zip L.tail) := by
        rw [htail, zip_drop_eq]
        exact List.drop_sublist k _
      exact hL.2.2.2.2.sublist hsub
    have hL'_tail_head : L'.tail.head? = some u := by
      rw [htail, List.head?_drop, List.getElem?_eq_getElem (by rw [List.length_tail]; omega),
        List.getElem_tail (by rw [List.length_tail]; omega), hLk1]
    exact ⟨L', ⟨hL'_ne, hL'_head, hL'_last, hL'_chain, hL'_nodup⟩, hL'_tail_head⟩
  · rcases L with _ | ⟨a, xs⟩
    · exact absurd rfl hL.1
    · have hau : a = u := Option.some.inj hL.2.1
      subst hau
      simp only [List.tail_cons] at hmem
      refine ⟨v :: a :: xs, ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩, rfl⟩
      · simpa using hL.2.2.1
      · exact hL.2.2.2.1.cons fun y hy ↦ (Option.some.inj (by simpa using hy)) ▸ hvu
      · simp only [List.tail_cons]
        rw [List.zip_cons_cons, List.nodup_cons]
        exact ⟨hmem, hL.2.2.2.2⟩

/-- In a rooted in-tree, every vertex has at most one out-neighbor. -/
theorem IsRootedInTree.eq_of_adj_left {D : Digraph V} {r : V} (h : IsRootedInTree D r)
    {v u₁ u₂ : V} (h₁ : D.Adj v u₁) (h₂ : D.Adj v u₂) : u₁ = u₂ := by
  obtain ⟨L₁, hL₁, -⟩ := h.existsUnique_trail u₁
  obtain ⟨L₂, hL₂, -⟩ := h.existsUnique_trail u₂
  obtain ⟨L₁', hL₁', ht₁⟩ := exists_trail_head_snd_of_adj h₁ hL₁
  obtain ⟨L₂', hL₂', ht₂⟩ := exists_trail_head_snd_of_adj h₂ hL₂
  have heq : L₁' = L₂' := (h.existsUnique_trail v).unique hL₁' hL₂'
  rw [heq] at ht₁
  exact Option.some.inj (ht₁.symm.trans ht₂)

/-- Every rooted in-tree is directed-acyclic. -/
theorem IsRootedInTree.isAcyclic {D : Digraph V} {r : V} (h : IsRootedInTree D r) :
    D.IsAcyclic := by
  intro v hvv
  have hstep : ∀ {w : V}, ReflTransGen D.Adj v w → ∃ z : V, D.Adj w z ∧ ReflTransGen D.Adj z v := by
    intro w hvw
    induction hvw with
    | refl =>
      obtain ⟨z, hvz, hzv⟩ := TransGen.head'_iff.mp hvv
      exact ⟨z, hvz, hzv⟩
    | @tail x y hvx hxy ih =>
      obtain ⟨z, hxz, hzv⟩ := ih
      have hyz : y = z := h.eq_of_adj_left hxy hxz
      subst hyz
      rcases reflTransGen_iff_eq_or_transGen.mp hzv with rfl | hyv
      · obtain ⟨u, hvu, huv⟩ := TransGen.head'_iff.mp hvv
        exact ⟨u, hvu, huv⟩
      · obtain ⟨u, hyu, huv⟩ := TransGen.head'_iff.mp hyv
        exact ⟨u, hyu, huv⟩
  obtain ⟨L, hL, -⟩ := h.existsUnique_trail v
  obtain ⟨z, hrz, -⟩ := hstep (isTrailFromTo_reflTransGen hL)
  exact h.isSink z hrz

/-- In a rooted in-tree `D`, the unique trail from any vertex has no repeated vertices. -/
theorem IsRootedInTree.nodup_of_isTrailFromTo {D : Digraph V} {r : V} (h : IsRootedInTree D r)
    {L : List V} {u v : V} (hL : IsTrailFromTo D L u v) : L.Nodup :=
  nodup_of_isChain_of_isAcyclic h.isAcyclic hL.2.2.2.1

/-- The arc-reversed digraph `D.reverse` of any rooted in-tree `D` is a rooted tree
(`Digraph.IsRootedTree`). -/
theorem IsRootedInTree.reverse_isRootedTree {D : Digraph V} {r : V} (h : IsRootedInTree D r) :
    D.reverse.IsRootedTree := by
  have hF : D.reverse.IsOutForest :=
    ⟨h.isAcyclic.reverse, fun u₁ u₂ v h₁ h₂ ↦ h.eq_of_adj_left h₁ h₂⟩
  have hreach_adj : ∀ {x y : V}, ReflTransGen D.Adj x y →
      D.reverse.toSimpleGraphInclusive.Reachable x y := by
    intro x y hxy
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl x
    | @tail w z _ hwz ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (by
        rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨h.isLoopless.ne_of_adj hwz, .inr hwz⟩))
  have hpre : D.reverse.toSimpleGraphInclusive.Preconnected := fun u v ↦ by
    obtain ⟨Lu, hLu, -⟩ := h.existsUnique_trail u
    obtain ⟨Lv, hLv, -⟩ := h.existsUnique_trail v
    exact (hreach_adj (isTrailFromTo_reflTransGen hLu)).trans
      (hreach_adj (isTrailFromTo_reflTransGen hLv)).symm
  have hconn : D.reverse.toSimpleGraphInclusive.Connected :=
    { preconnected := hpre, nonempty := ⟨r⟩ }
  exact ⟨⟨h.isAcyclic.reverse.isOriented, ⟨hconn, hF.isAcyclic_toSimpleGraphInclusive⟩⟩,
    fun v _ h₁ _ h₂ ↦ h.eq_of_adj_left h₁ h₂⟩

/-- Equivalence between `D.reverse.IsRootedTree` (with root `r` reachable from all vertices) and
`IsRootedInTree D r`. -/
theorem isRootedInTree_of_reverse_isRootedTree {D : Digraph V} {r : V}
    (hT : D.reverse.IsRootedTree) (hr : D.IsSink r)
    (hreach : ∀ v : V, ReflTransGen D.Adj v r) : IsRootedInTree D r := by
  have hF : D.reverse.IsOutForest := ⟨hT.isAcyclic, fun u₁ u₂ v h₁ h₂ ↦ hT.2 v h₁ h₂⟩
  have hD_acyc : D.IsAcyclic := isAcyclic_reverse_iff.mp hT.isAcyclic
  refine ⟨hD_acyc.isLoopless, hr, fun v ↦ ?_⟩
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hreach v)
  have hp_nodup : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp (hD_acyc.isPath_arrowWalk p)
  have hp_ne : p.vertices ≠ [] := by
    intro hnil
    have hm : r ∈ p.vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ v r p
    rw [hnil] at hm
    exact List.not_mem_nil hm
  have hp_head : p.vertices.head? = some v := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v r p
  have hp_last : p.vertices.getLast? = some r := TauCeti.ArrowWalk.vertices_getLast? p
  have hp_chain : p.vertices.IsChain D.Adj := isChain_vertices p
  refine ⟨p.vertices, isTrailFromTo_of_nodup hp_ne hp_head hp_last hp_chain hp_nodup, fun L hL ↦ ?_⟩
  let pr : TauCeti.ArrowWalk D.reverse.AdjHom r v :=
    (arrowWalkEquiv D.reverse r v).symm ⟨p.vertices.reverse, ?_, ?_, ?_⟩
  · let qr : TauCeti.ArrowWalk D.reverse.AdjHom r v :=
      (arrowWalkEquiv D.reverse r v).symm ⟨L.reverse, ?_, ?_, ?_⟩
    · have hrev_eq : pr = qr := hF.eq_of_arrowWalk pr qr
      have hverts : pr.vertices = qr.vertices := congrArg TauCeti.ArrowWalk.vertices hrev_eq
      rw [vertices_arrowWalkEquiv_symm_apply, vertices_arrowWalkEquiv_symm_apply] at hverts
      exact (List.reverse_inj.mp hverts).symm
    · rw [List.isChain_reverse]
      exact hL.2.2.2.1.imp fun _ _ h ↦ h
    · simpa [List.head?_reverse] using hL.2.2.1
    · simpa [List.getLast?_reverse] using hL.2.1
  · rw [List.isChain_reverse]
    exact hp_chain.imp fun _ _ h ↦ h
  · simp [List.head?_reverse, hp_last]
  · simp [List.getLast?_reverse, hp_head]

/-- The depth `d(v)` of a vertex `v` in a rooted in-tree `(D, r)`, defined as the edge length
`L.length - 1` of the directed trail from `v` to `r`. -/
noncomputable def treeDepth (D : Digraph V) (r v : V) : ℕ :=
  sInf {n : ℕ | ∃ L : List V, IsTrailFromTo D L v r ∧ L.length - 1 = n}

/-- Definitional unfolding of `treeDepth`. -/
theorem treeDepth_def (D : Digraph V) (r v : V) :
    treeDepth D r v = sInf {n : ℕ | ∃ L : List V, IsTrailFromTo D L v r ∧ L.length - 1 = n} :=
  rfl

/-- The depth of the root vertex `r` is `0`. -/
@[simp]
theorem treeDepth_self (D : Digraph V) (r : V) : treeDepth D r r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[r], isTrailFromTo_singleton D r, rfl⟩)

/-- In a rooted in-tree `(D, r)`, any directed trail `L` from `v` to `r` has edge length
`L.length - 1 = treeDepth D r v`. -/
theorem IsRootedInTree.treeDepth_eq_of_isTrailFromTo {D : Digraph V} {r v : V}
    (h : IsRootedInTree D r) {L : List V} (hL : IsTrailFromTo D L v r) :
    treeDepth D r v = L.length - 1 := by
  have hset : {n : ℕ | ∃ L' : List V, IsTrailFromTo D L' v r ∧ L'.length - 1 = n} =
      {L.length - 1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hn ↦ ⟨L, hL, hn.symm⟩⟩
    rintro ⟨L', hL', rfl⟩
    rw [(h.existsUnique_trail v).unique hL' hL]
  rw [treeDepth_def, hset, csInf_singleton]

private lemma notMem_tail_of_isTrailFromTo_of_adj {D : Digraph V} {r u v : V}
    (h : IsRootedInTree D r) (huv : D.Adj u v) {L : List V} (hL : IsTrailFromTo D L v r) :
    u ∉ L := by
  intro huL
  have hvu : ReflTransGen D.Adj v u := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem huL
    have hpref := nodup_of_isTrailFromTo h.isAcyclic hL
    have htake_ne : L.take (i + 1) ≠ [] := by
      intro hnil
      rw [List.take_eq_nil_iff] at hnil
      rcases hnil with h0 | rfl
      · omega
      · exact absurd hi (by simp)
    have htake_head : (L.take (i + 1)).head? = some v := by
      cases L with
      | nil => exact absurd rfl hL.1
      | cons a xs => simpa [List.take_succ_cons] using hL.2.1
    have htake_last : (L.take (i + 1)).getLast? = some u := by
      rw [List.getLast?_eq_some_getLast htake_ne, List.getLast_take, Nat.add_sub_cancel,
        List.getElem?_eq_getElem hi, Option.getD_some, hget]
    exact isTrailFromTo_reflTransGen (isTrailFromTo_of_nodup htake_ne htake_head htake_last
      (hL.2.2.2.1.take (i + 1)) (hpref.sublist (List.take_sublist _ _)))
  exact h.isAcyclic u (TransGen.head' huv hvu)

/-- Prepending a child `u` of `v` onto a trail `L` from `v` to `r` yields a trail `u :: L` from
`u` to `r`. -/
theorem IsRootedInTree.isTrailFromTo_cons {D : Digraph V} {r u v : V} (h : IsRootedInTree D r)
    (huv : D.Adj u v) {L : List V} (hL : IsTrailFromTo D L v r) :
    IsTrailFromTo D (u :: L) u r := by
  have huL := notMem_tail_of_isTrailFromTo_of_adj h huv hL
  have hnd : (u :: L).Nodup := List.nodup_cons.mpr ⟨huL, h.nodup_of_isTrailFromTo hL⟩
  refine isTrailFromTo_of_nodup (List.cons_ne_nil _ _) rfl ?_ ?_ hnd
  · cases L with
    | nil => exact absurd rfl hL.1
    | cons _ _ => simpa using hL.2.2.1
  · exact hL.2.2.2.1.cons fun y hy ↦ (Option.some.inj (hL.2.1.symm.trans hy)) ▸ huv

/-- Along any edge `(u, v)` in a rooted in-tree `(D, r)`, `d(u) = d(v) + 1`. -/
theorem IsRootedInTree.treeDepth_eq_succ_of_adj {D : Digraph V} {r u v : V}
    (h : IsRootedInTree D r) (huv : D.Adj u v) :
    treeDepth D r u = treeDepth D r v + 1 := by
  obtain ⟨L, hL, -⟩ := h.existsUnique_trail v
  have hL_cons := h.isTrailFromTo_cons huv hL
  rw [h.treeDepth_eq_of_isTrailFromTo hL_cons, h.treeDepth_eq_of_isTrailFromTo hL]
  have hlen := List.length_pos_of_ne_nil hL.1
  simp only [List.length_cons]
  omega

/-- The `n`-th level set `N(D, n) = {v | treeDepth D r v = n}` of a rooted in-tree `(D, r)`. -/
def treeLevel (D : Digraph V) (r : V) (n : ℕ) : Set V :=
  {v : V | treeDepth D r v = n}

/-- Definitional unfolding of `treeLevel`. -/
theorem treeLevel_def (D : Digraph V) (r : V) (n : ℕ) :
    treeLevel D r n = {v : V | treeDepth D r v = n} :=
  rfl

/-- Membership characterization of `treeLevel`. -/
@[simp, grind =]
theorem mem_treeLevel_iff {D : Digraph V} {r : V} {n : ℕ} {v : V} :
    v ∈ treeLevel D r n ↔ treeDepth D r v = n :=
  Iff.rfl

/-- Base level `N(D, 0) = {r}` of a rooted in-tree `(D, r)`. -/
theorem proposition34_treeLevel_zero {D : Digraph V} {r : V} (h : IsRootedInTree D r) :
    treeLevel D r 0 = {r} := by
  ext v
  simp only [mem_treeLevel_iff, Set.mem_singleton_iff]
  refine ⟨fun hv0 ↦ ?_, fun hvr ↦ hvr ▸ treeDepth_self D r⟩
  obtain ⟨L, hL, -⟩ := h.existsUnique_trail v
  rw [h.treeDepth_eq_of_isTrailFromTo hL] at hv0
  have hlen : L.length = 1 := by
    have := List.length_pos_of_ne_nil hL.1
    omega
  rcases L with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · exact absurd rfl hL.1
  · have ha : a = v := Option.some.inj hL.2.1
    have har : a = r := Option.some.inj hL.2.2.1
    exact ha.symm.trans har
  · simp at hlen

/-- Inductive level characterization `N(D, n + 1) = {u | ∃ v ∈ N(D, n), D.Adj u v}` for any
rooted in-tree `(D, r)`. -/
theorem proposition34_treeLevel_succ {D : Digraph V} {r : V} (h : IsRootedInTree D r) (n : ℕ) :
    treeLevel D r (n + 1) = {u : V | ∃ v ∈ treeLevel D r n, D.Adj u v} := by
  ext u
  simp only [mem_treeLevel_iff, Set.mem_ofPred_eq]
  constructor
  · intro hu
    obtain ⟨L, hL, -⟩ := h.existsUnique_trail u
    rw [h.treeDepth_eq_of_isTrailFromTo hL] at hu
    rcases L with _ | ⟨a, _ | ⟨v, xs⟩⟩
    · exact absurd rfl hL.1
    · simp at hu
    · have hau : a = u := Option.some.inj hL.2.1
      subst hau
      have hchain := List.isChain_cons_cons.mp hL.2.2.2.1
      have huv : D.Adj a v := hchain.1
      have htail : IsTrailFromTo D (v :: xs) v r := by
        refine ⟨List.cons_ne_nil _ _, rfl, ?_, hchain.2, ?_⟩
        · simpa using hL.2.2.1
        · have := hL.2.2.2.2
          simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons] at this
          exact this.2
      have hdv : treeDepth D r v = n := by
        rw [h.treeDepth_eq_of_isTrailFromTo htail]
        simp only [List.length_cons] at hu ⊢
        omega
      exact ⟨v, hdv, huv⟩
  · rintro ⟨v, hdv, huv⟩
    rw [h.treeDepth_eq_succ_of_adj huv, hdv]

end RootedInTrees

end Papers.arxiv_2202_00920
