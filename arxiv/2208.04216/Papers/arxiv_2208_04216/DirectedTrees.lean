module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.BasicGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Deterministic Learning of Height-`h` Directed Rooted Trees and Separator-Query Reduction

This module formalizes Section 3.1 (height-`h` directed rooted trees, Algorithm 1
`alg:learn-short-tree`, Theorem at `main.tex:439-441`) and Appendix B (separator queries on
undirected trees, Algorithm 8 `alg:alg_reduction`, and the height-`h` part of Theorem
`thm:alg_reduction` at `main.tex:459-461, 1008-1014`).

## Main definitions

- `findRootStep`, `findRootProg`: deterministic linear-scan root finder in `Cslib.FreeM`.
- `learnShortTreeAux`, `learnShortTreeProg`: Algorithm 1 (`learn-short-tree`).
- `orientTree`: canonical orientation of an undirected tree away from a chosen root `r`.
- `learnUndirectedTreeOfDirected`: Algorithm 8 reduction from separator queries to path queries.

## Main results

- `eval_findRootProg`, `countQueries_findRootProg`: linear-scan root finding in at most `n - 1`
  path queries on any finite DAG.
- `learn_short_directed_tree`: deterministic exact learning of any degree-`≤ d`, height-`≤ h`
  directed rooted tree in at most `(2 * d + 1) * n * h` path queries (Theorem at
  `main.tex:439-441`).
- `sepQuery_eq_pathQuery_orientTree`: `sep(r, u, v) = path(u, v)` on the oriented tree.
- `learn_undirected_tree_short`: deterministic exact learning of an undirected degree-`≤ d` tree
  of height `≤ h` using at most `4 * d * n * h` separator queries (height-`h` half of Theorem
  `thm:alg_reduction`).
-/

public section

namespace Papers.arxiv_2208_04216

section FindRootAndFilter

/-- Deterministic linear scan over `vs` starting at `cur`, updating `cur ← v` whenever
`path(v, cur) = 1`. Finds a minimal element (root / child of root) in `vs.length` queries. -/
def findRootStep {V : Type} : V → List V → Cslib.FreeM (PathQuery V) V
  | cur, [] => pure cur
  | cur, v :: vs => do
      let b ← askPath v cur
      findRootStep (if b then v else cur) vs

/-- Exact query count of `findRootStep`. -/
theorem countQueries_findRootStep {V : Type} (G : Digraph V) (cur : V) (vs : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (findRootStep cur vs) = vs.length := by
  induction vs generalizing cur with
  | nil => simp [findRootStep]
  | cons v vs ih =>
    simp [findRootStep, ih]
    omega

private theorem transGen_of_transGen_reflTransGen {V : Type*} {r : V → V → Prop} {a b c : V}
    (hab : Relation.TransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hbc with rfl | hbc'
  · exact hab
  · exact hab.trans hbc'

private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] <;> omega

/-- In any DAG, `findRootStep cur vs` returns an ancestor `r` of `cur` lying in `cur :: vs` that
has no strict ancestor in `vs`. -/
theorem eval_findRootStep {V : Type} {G : Digraph V} (hG : IsDAG G) (cur : V) (vs : List V) :
    let r := Cslib.FreeM.eval (pathOracle G) (findRootStep cur vs)
    r ∈ cur :: vs ∧ Relation.ReflTransGen G.Adj r cur ∧
      ∀ v ∈ vs, ¬Relation.TransGen G.Adj v r := by
  induction vs generalizing cur with
  | nil =>
    exact ⟨List.mem_cons_self, .refl, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons v vs ih =>
    simp only [findRootStep, Cslib.FreeM.eval_bind, eval_askPath]
    set cur' : V := if pathQuery G v cur then v else cur
    have hcur'_mem : cur' ∈ cur :: v :: vs := by
      by_cases hb : pathQuery G v cur = true
      · simp [cur', hb]
      · simp [cur', hb]
    have hcur'_reach : Relation.ReflTransGen G.Adj cur' cur := by
      by_cases hb : pathQuery G v cur = true
      · simp only [cur', hb, ↓reduceIte]
        exact pathQuery_eq_true.mp hb
      · simp only [cur', hb]
        exact .refl
    obtain ⟨hmem, hreach, hmin⟩ := ih cur'
    refine ⟨?_, hreach.trans hcur'_reach, ?_⟩
    · rcases List.mem_cons.mp hmem with hEq | hmem'
      · exact hEq ▸ hcur'_mem
      · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem v hmem')
    · intro w hw hwr
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hvc : Relation.ReflTransGen G.Adj w cur :=
          hwr.to_reflTransGen.trans (hreach.trans hcur'_reach)
        have htrue : pathQuery G w cur = true := pathQuery_eq_true.mpr hvc
        have hcur'_eq : cur' = w := by simp [cur', htrue]
        have hreach' : Relation.ReflTransGen G.Adj
            (Cslib.FreeM.eval (pathOracle G) (findRootStep cur' vs)) w := by
          rw [← hcur'_eq]
          exact hreach
        exact hG.irrefl w (transGen_of_transGen_reflTransGen hwr hreach')
      · exact hmin w hw' hwr

/-- Find a root of a nonempty finite DAG on `V` in at most `|V| - 1` path queries. -/
noncomputable def findRootProg {V : Type} [Fintype V] [Nonempty V] :
    Cslib.FreeM (PathQuery V) V :=
  match (Finset.univ : Finset V).toList with
  | [] => pure (Classical.arbitrary V)
  | v :: rest => findRootStep v rest

/-- `findRootProg` uses exactly `|V| - 1` path queries. -/
theorem countQueries_findRootProg {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) :
    Cslib.FreeM.countQueries (pathOracle G) (findRootProg (V := V)) = Fintype.card V - 1 := by
  unfold findRootProg
  have hlen : (Finset.univ : Finset V).toList.length = Fintype.card V := by
    rw [Finset.length_toList, Finset.card_univ]
  cases h : (Finset.univ : Finset V).toList with
  | nil =>
    simp [h] at hlen
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  | cons v rest =>
    rw [h, List.length_cons] at hlen
    rw [countQueries_findRootStep]
    omega

/-- In any finite DAG `G`, `findRootProg` returns a root (`IsRoot G r`). -/
theorem eval_findRootProg {V : Type} [Fintype V] [Nonempty V] {G : Digraph V} (hG : IsDAG G) :
    IsRoot G (Cslib.FreeM.eval (pathOracle G) (findRootProg (V := V))) := by
  unfold findRootProg
  have hmem_all : ∀ x : V, x ∈ (Finset.univ : Finset V).toList := fun x =>
    Finset.mem_toList.mpr (Finset.mem_univ x)
  cases h : (Finset.univ : Finset V).toList with
  | nil =>
    have := hmem_all (Classical.arbitrary V)
    rw [h] at this
    simp at this
  | cons v rest =>
    obtain ⟨-, hreach, hmin⟩ := eval_findRootStep hG v rest
    intro u hur
    have hum : u ∈ v :: rest := h ▸ hmem_all u
    rcases List.mem_cons.mp hum with rfl | hu_rest
    · exact hG.irrefl u (Relation.TransGen.head'_iff.mpr ⟨_, hur, hreach⟩)
    · exact hmin u hu_rest (.single hur)

/-- In a finite rooted DAG `G` with root `r`, `findRootProg` returns `r`. -/
theorem eval_findRootProg_rooted {V : Type} [Fintype V] [Nonempty V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) :
    Cslib.FreeM.eval (pathOracle G) (findRootProg (V := V)) = r :=
  (hG.root_unique _).mp (eval_findRootProg hG.isDAG)

/-- Partition a list `vs` into `(descendants of r, non-descendants of r)` using `vs.length` path
queries. -/
def filterDescProg {V : Type} (r : V) : List V → Cslib.FreeM (PathQuery V) (List V × List V)
  | [] => pure ([], [])
  | v :: vs => do
      let b ← askPath r v
      let p ← filterDescProg r vs
      pure (if b then (v :: p.1, p.2) else (p.1, v :: p.2))

/-- Exact query count of `filterDescProg`. -/
theorem countQueries_filterDescProg {V : Type} (G : Digraph V) (r : V) (vs : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (filterDescProg r vs) = vs.length := by
  induction vs with
  | nil => simp [filterDescProg]
  | cons v vs ih =>
    simp [filterDescProg, ih]
    omega

/-- `filterDescProg` partitions `vs` exactly by `pathQuery G r ·`. -/
theorem eval_filterDescProg {V : Type} (G : Digraph V) (r : V) (vs : List V) :
    Cslib.FreeM.eval (pathOracle G) (filterDescProg r vs) =
      (vs.filter fun v => pathQuery G r v, vs.filter fun v => !pathQuery G r v) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [filterDescProg, Cslib.FreeM.eval_bind, eval_askPath, ih, Cslib.FreeM.eval_pure,
      List.filter_cons]
    cases pathQuery G r v <;> simp

end FindRootAndFilter

/-! ## Algorithm 1: `learn-short-tree` (`main.tex:387-441`) -/

section LearnShortTree

/-- Convert a list of directed edges into a `Digraph V`. -/
@[expose] def digraphOfEdgeList {V : Type*} (edges : List (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ edges

@[simp] theorem digraphOfEdgeList_adj {V : Type*} (edges : List (V × V)) (u v : V) :
    (digraphOfEdgeList edges).Adj u v ↔ (u, v) ∈ edges := Iff.rfl

/-- Recursive core of Algorithm 1 (`learn-short-tree`, `main.tex:387-429`): given a root `r` and
the duplicate-free list `ws` of vertices in its remaining child subtrees, iteratively finds each
child `c` of `r`, partitions out `D(c)`, records `(r, c)`, and recurses on `D(c) \ {c}` and
`ws \ D(c)`. -/
def learnShortTreeAux {V : Type} [DecidableEq V] :
    ℕ → V → List V → Cslib.FreeM (PathQuery V) (List (V × V))
  | 0, _, _ => pure []
  | _ + 1, _, [] => pure []
  | fuel + 1, r, v :: vs => do
      let c ← findRootStep v vs
      let p ← filterDescProg c (v :: vs)
      let e1 ← learnShortTreeAux fuel c (p.1.erase c)
      let e2 ← learnShortTreeAux fuel r p.2
      pure ((r, c) :: (e1 ++ e2))

/-- Invariant describing a union of child-subtrees of `r` in an arborescence `G` (for the
induction proof of Algorithm 1). -/
private def IsChildSubtreeUnion {V : Type} [Fintype V] (G : Digraph V) (r : V)
    (C : Finset V) (ws : List V) : Prop :=
  ws.Nodup ∧ C ⊆ children G r ∧
    ∀ x : V, x ∈ ws ↔ ∃ c ∈ C, Relation.ReflTransGen G.Adj c x

private theorem learnShortTreeAux_spec {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {root : V} (hG : IsArborescence G root) {d : ℕ} (hdeg : MaxDegreeLe G d) :
    ∀ (m : ℕ) (fuel : ℕ) (r : V) (C : Finset V) (ws : List V) (h' : ℕ),
      ws.length = m → m ≤ fuel →
      IsChildSubtreeUnion G r C ws →
      (∀ c ∈ C, HeightLe (inducedDigraph G (descendants G c)) h') →
      (∀ u v : V, (u, v) ∈ Cslib.FreeM.eval (pathOracle G) (learnShortTreeAux fuel r ws) ↔
        (u = r ∧ v ∈ C) ∨ (u ∈ ws ∧ v ∈ ws ∧ G.Adj u v)) ∧
      Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeAux fuel r ws) ≤
        2 * C.card * ws.length + 2 * d * ws.length * h' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro fuel r C ws h' hlen hfuel hinv hh'
    cases ws with
    | nil =>
      have hCempty : C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have : c ∈ ([] : List V) := (hinv.2.2 c).mpr ⟨c, hc, .refl⟩
        simp at this
      subst hCempty
      cases fuel with
      | zero => simp [learnShortTreeAux]
      | succ fuel => simp [learnShortTreeAux]
    | cons v vs =>
      cases fuel with
      | zero => simp at hlen; omega
      | succ fuel =>
        simp only [learnShortTreeAux, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
          Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero]
        set c := Cslib.FreeM.eval (pathOracle G) (findRootStep v vs)
        obtain ⟨hc_mem, -, hc_min⟩ := eval_findRootStep hG.isDAG v vs
        -- `c` must belong to `C`
        obtain ⟨c0, hc0C, hc0c⟩ := (hinv.2.2 c).mp hc_mem
        have hc_eq_c0 : c = c0 := by
          by_contra hne
          have htr : Relation.TransGen G.Adj c0 c :=
            (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hc0c, Ne.symm hne⟩
          have hc0_mem : c0 ∈ v :: vs := (hinv.2.2 c0).mpr ⟨c0, hc0C, .refl⟩
          rcases List.mem_cons.mp hc0_mem with rfl | hc0_vs
          · have hcv : Relation.ReflTransGen G.Adj c c0 :=
              (eval_findRootStep hG.isDAG c0 vs).2.1
            exact hG.isDAG.irrefl c0 (transGen_of_transGen_reflTransGen htr hcv)
          · exact hc_min c0 hc0_vs htr
        subst hc_eq_c0
        have hrc : G.Adj r c := mem_children.mp (hinv.2.1 hc0C)
        -- Evaluate `filterDescProg c (v :: vs)`
        rw [eval_filterDescProg, countQueries_findRootStep, countQueries_filterDescProg]
        set sub := (v :: vs).filter fun x => pathQuery G c x
        set rest := (v :: vs).filter fun x => !pathQuery G c x
        have hsub_mem : ∀ x : V, x ∈ sub ↔ Relation.ReflTransGen G.Adj c x := by
          intro x
          simp only [sub, List.mem_filter, pathQuery_eq_true]
          exact ⟨fun h => h.2, fun h => ⟨(hinv.2.2 x).mpr ⟨c, hc0C, h⟩, h⟩⟩
        have hrest_mem :
            ∀ x : V, x ∈ rest ↔ ∃ c' ∈ C.erase c, Relation.ReflTransGen G.Adj c' x := by
          intro x
          simp only [rest, List.mem_filter, Bool.not_eq_true', pathQuery_eq_false, hinv.2.2,
            Finset.mem_erase]
          constructor
          · rintro ⟨⟨c', hc'C, hc'x⟩, hnotcx⟩
            exact ⟨c', ⟨fun h => hnotcx (h ▸ hc'x), hc'C⟩, hc'x⟩
          · rintro ⟨c', ⟨hne, hc'C⟩, hc'x⟩
            refine ⟨⟨c', hc'C, hc'x⟩, fun hcx => ?_⟩
            have hdisj := hG.disjoint_descendants_children (mem_children.mp (hinv.2.1 hc0C))
              (mem_children.mp (hinv.2.1 hc'C)) (Ne.symm hne)
            exact Finset.disjoint_left.mp hdisj (mem_descendants.mpr hcx) (mem_descendants.mpr hc'x)
        have hlen_part : sub.length + rest.length = (v :: vs).length :=
          length_filter_add_not (fun x => pathQuery G c x) (v :: vs)
        have hc_in_sub : c ∈ sub := (hsub_mem c).mpr .refl
        have hsub_pos : 1 ≤ sub.length := List.length_pos_of_mem hc_in_sub
        have hsub_erase_len : (sub.erase c).length = sub.length - 1 :=
          List.length_erase_of_mem hc_in_sub
        have hsub_lt : (sub.erase c).length < m := by omega
        have hrest_lt : rest.length < m := by omega
        have hsub_nodup : sub.Nodup := hinv.1.filter _
        have hrest_nodup : rest.Nodup := hinv.1.filter _
        -- Child-subtree union invariant for `(c, children G c, sub.erase c)`
        have hinv1 : IsChildSubtreeUnion G c (children G c) (sub.erase c) := by
          refine ⟨hsub_nodup.erase c, Finset.Subset.refl _, fun x => ?_⟩
          rw [hsub_nodup.mem_erase_iff, hsub_mem]
          constructor
          · rintro ⟨hxc, hcx⟩
            rcases Relation.ReflTransGen.cases_head hcx with rfl | ⟨c', hcc', hc'x⟩
            · exact absurd rfl hxc
            · exact ⟨c', mem_children.mpr hcc', hc'x⟩
          · rintro ⟨c', hc', hc'x⟩
            have hcc' : G.Adj c c' := mem_children.mp hc'
            exact ⟨fun h => hG.isDAG.irrefl c (Relation.TransGen.head'_iff.mpr
                ⟨c', hcc', h ▸ hc'x⟩),
              .head hcc' hc'x⟩
        -- Child-subtree union invariant for `(r, C.erase c, rest)`
        have hinv2 : IsChildSubtreeUnion G r (C.erase c) rest :=
          ⟨hrest_nodup, (Finset.erase_subset c C).trans hinv.2.1, hrest_mem⟩
        -- Recursive call 2 on `(r, C.erase c, rest)` with height `h'`
        obtain ⟨he2, hq2⟩ := ih rest.length hrest_lt fuel r (C.erase c) rest h' rfl (by omega)
          hinv2 (fun c' hc' => hh' c' (Finset.mem_of_mem_erase hc'))
        -- Recursive call 1 on `(c, children G c, sub.erase c)`: case split on `h'`
        have hcard_children : (children G c).card ≤ d := by
          have := hdeg c
          rw [outDegree_eq_card_children] at this
          omega
        have hrec1 : (∀ u w : V, (u, w) ∈ Cslib.FreeM.eval (pathOracle G)
              (learnShortTreeAux fuel c (sub.erase c)) ↔
            (u = c ∧ w ∈ children G c) ∨ (u ∈ sub.erase c ∧ w ∈ sub.erase c ∧ G.Adj u w)) ∧
            Cslib.FreeM.countQueries (pathOracle G)
              (learnShortTreeAux fuel c (sub.erase c)) ≤ 2 * d * sub.length * h' := by
          cases h' with
          | zero =>
            -- Height 0 means `sub.erase c = []`
            have hnil : sub.erase c = [] := by
              cases hse : sub.erase c with
              | nil => rfl
              | cons z zs =>
                have hz : z ∈ sub.erase c := hse ▸ List.mem_cons_self
                obtain ⟨c', hc', hc'z⟩ := (hinv1.2.2 z).mp hz
                have hcc' : G.Adj c c' := mem_children.mp hc'
                have hdip : (inducedDigraph G (descendants G c)).IsDipath
                    ⟨c, mem_descendants.mpr .refl⟩ ⟨c', mem_descendants.mpr (.single hcc')⟩
                    [⟨c, mem_descendants.mpr .refl⟩, ⟨c', mem_descendants.mpr (.single hcc')⟩] :=
                  (hG.isDAG.induced _).isDipath_pair hcc'
                have hle := hh' c hc0C _ _ _ hdip
                simp at hle
            have hch_empty : children G c = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro c' hc'
              have : c' ∈ sub.erase c := (hinv1.2.2 c').mpr ⟨c', hc', .refl⟩
              rw [hnil] at this
              simp at this
            rw [hnil, hch_empty]
            cases fuel with
            | zero => simp [learnShortTreeAux]
            | succ fuel => simp [learnShortTreeAux]
          | succ h'' =>
            have hh1 : ∀ c' ∈ children G c, HeightLe (inducedDigraph G (descendants G c')) h'' := by
              intro c' hc' x y p hp
              have hcc' : G.Adj c c' := mem_children.mp hc'
              have hy_c : y.1 ∈ descendants G c :=
                mem_descendants.mpr (.head hcc' (mem_descendants.mp y.2))
              have hmap : G.IsDipath x.1 y.1 (p.map Subtype.val) := isDipath_induced_map hp
              obtain ⟨pr, hpr⟩ :=
                hG.isDAG.reflTransGen_iff_exists_dipath.mp (mem_descendants.mp x.2)
              have hfull : G.IsDipath c y.1 (c :: (pr ++ (p.map Subtype.val).tail)) :=
                hG.isDAG.isDipath_cons hcc' (hG.isDAG.isDipath_append hpr hmap)
              have hmem_all : ∀ z ∈ c :: (pr ++ (p.map Subtype.val).tail), z ∈ descendants G c :=
                fun z hz => mem_descendants.mpr (mem_isDipath_reach hfull hz).1
              let p' : List (descendants G c) :=
                (c :: (pr ++ (p.map Subtype.val).tail)).pmap (fun z hz => ⟨z, hz⟩) hmem_all
              have hmap_p' : p'.map Subtype.val = c :: (pr ++ (p.map Subtype.val).tail) := by
                simp [p', List.map_pmap]
              have hp' : (inducedDigraph G (descendants G c)).IsDipath
                  ⟨c, mem_descendants.mpr .refl⟩ ⟨y.1, hy_c⟩ p' := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · exact List.Nodup.of_map Subtype.val (hmap_p'.symm ▸ hfull.1)
                · simp [p']
                · have hne_l : c :: (pr ++ (p.map Subtype.val).tail) ≠ [] := List.cons_ne_nil _ _
                  have hne_p' : p' ≠ [] := by simp [p']
                  rw [List.getLast?_eq_some_getLast hne_p']
                  congr 1
                  apply Subtype.ext
                  have hlst := hfull.2.2.1
                  rw [List.getLast?_eq_some_getLast hne_l, Option.some.injEq] at hlst
                  have hne_mp : p'.map Subtype.val ≠ [] := by simp [hmap_p']
                  have hget : (p'.map Subtype.val).getLast hne_mp = (p'.getLast hne_p').1 :=
                    List.getLast_map hne_mp
                  rw [← hget]
                  simpa [hmap_p'] using hlst
                · rw [Digraph.isChain_iff_forall_mem_zip_tail]
                  intro e he
                  have hzip : (e.1.1, e.2.1) ∈
                      (p'.map Subtype.val).zip (p'.map Subtype.val).tail := by
                    rw [← List.map_tail, List.zip_map]
                    exact List.mem_map.mpr ⟨e, he, rfl⟩
                  rw [hmap_p'] at hzip
                  exact (Digraph.isChain_iff_forall_mem_zip_tail.mp hfull.2.2.2) _ hzip
              have hlen_p' := hh' c hc0C _ _ p' hp'
              have hp'_len : p'.length = 1 + pr.length + (p.length - 1) := by
                simp [p']
                omega
              have hpr_pos : 1 ≤ pr.length := by
                cases pr with
                | nil => simp [Digraph.IsDipath] at hpr
                | cons _ _ => simp
              have hp_pos : 1 ≤ p.length := by
                cases p with
                | nil => simp [Digraph.IsDipath] at hp
                | cons _ _ => simp
              omega
            obtain ⟨he1, hq1⟩ := ih (sub.erase c).length hsub_lt fuel c (children G c)
              (sub.erase c) h'' rfl (by omega) hinv1 hh1
            refine ⟨he1, ?_⟩
            calc Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeAux fuel c (sub.erase c))
                ≤ 2 * (children G c).card * (sub.erase c).length +
                    2 * d * (sub.erase c).length * h'' := hq1
              _ ≤ 2 * d * sub.length + 2 * d * sub.length * h'' := by
                  have h1 : 2 * (children G c).card * (sub.erase c).length ≤ 2 * d * sub.length :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard_children) (by omega)
                  have h2 : 2 * d * (sub.erase c).length * h'' ≤ 2 * d * sub.length * h'' :=
                    Nat.mul_le_mul_right h'' (Nat.mul_le_mul_left (2 * d) (by omega))
                  omega
              _ = 2 * d * sub.length * (h'' + 1) := by ring
        obtain ⟨he1, hq1⟩ := hrec1
        -- Combine correctness and query bound
        refine ⟨fun u w => ?_, ?_⟩
        · rw [List.mem_cons, List.mem_append, Prod.mk.injEq, he1, he2]
          constructor
          · rintro (⟨rfl, rfl⟩ | (⟨rfl, hw⟩ | ⟨hu1, hw1, huw⟩) | (⟨rfl, hw⟩ | ⟨hu2, hw2, huw⟩))
            · exact Or.inl ⟨rfl, hc0C⟩
            · refine Or.inr ⟨hc_mem, (hinv.2.2 w).mpr ⟨c, hc0C, .single (mem_children.mp hw)⟩,
                mem_children.mp hw⟩
            · exact Or.inr ⟨(hinv.2.2 u).mpr ⟨c, hc0C, (hsub_mem u).mp (List.mem_of_mem_erase hu1)⟩,
                (hinv.2.2 w).mpr ⟨c, hc0C, (hsub_mem w).mp (List.mem_of_mem_erase hw1)⟩, huw⟩
            · exact Or.inl ⟨rfl, Finset.mem_of_mem_erase hw⟩
            · exact Or.inr ⟨(List.mem_filter.mp hu2).1, (List.mem_filter.mp hw2).1, huw⟩
          · rintro (⟨rfl, hwC⟩ | ⟨hu, hw, huw⟩)
            · by_cases hwc : w = c
              · exact Or.inl ⟨rfl, hwc⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨hwc, hwC⟩⟩))
            · by_cases hcu : Relation.ReflTransGen G.Adj c u
              · have hcw : Relation.ReflTransGen G.Adj c w := hcu.tail huw
                by_cases huc : u = c
                · subst huc
                  exact Or.inr (Or.inl (Or.inl ⟨rfl, mem_children.mpr huw⟩))
                · have hwc : w ≠ c := fun h =>
                    hG.isDAG.irrefl c (Relation.TransGen.tail'_iff.mpr ⟨u, hcu, h ▸ huw⟩)
                  exact Or.inr (Or.inl (Or.inr ⟨(hsub_nodup.mem_erase_iff).mpr ⟨huc,
                    (hsub_mem u).mpr hcu⟩, (hsub_nodup.mem_erase_iff).mpr ⟨hwc,
                    (hsub_mem w).mpr hcw⟩, huw⟩))
              · have hnotcw : ¬Relation.ReflTransGen G.Adj c w := by
                  intro hcw
                  -- `u ∈ v :: vs`, so `u ∈ D(c')` for some `c' ∈ C`; since `G.Adj u w`, `w ∈ D(c')`
                  obtain ⟨c', hc'C, hc'u⟩ := (hinv.2.2 u).mp hu
                  have hc'w : Relation.ReflTransGen G.Adj c' w := hc'u.tail huw
                  have hc'ne : c' ≠ c := fun h => hcu (h ▸ hc'u)
                  have hdisj := hG.disjoint_descendants_children
                    (mem_children.mp (hinv.2.1 hc0C)) (mem_children.mp (hinv.2.1 hc'C))
                    (Ne.symm hc'ne)
                  exact Finset.disjoint_left.mp hdisj (mem_descendants.mpr hcw)
                    (mem_descendants.mpr hc'w)
                exact Or.inr (Or.inr (Or.inr ⟨List.mem_filter.mpr ⟨hu, by simp [hcu]⟩,
                  List.mem_filter.mpr ⟨hw, by simp [hnotcw]⟩, huw⟩))
        · -- Query bound: `vs.length + (v :: vs).length + Q(sub.erase c) + Q(rest)`
          have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c, hc0C⟩
          have hC_erase : (C.erase c).card = C.card - 1 := Finset.card_erase_of_mem hc0C
          have hq2' : Cslib.FreeM.countQueries (pathOracle G)
              (learnShortTreeAux fuel r rest) ≤
              2 * (C.card - 1) * (v :: vs).length + 2 * d * rest.length * h' := by
            have hle1 :
                2 * (C.erase c).card * rest.length ≤ 2 * (C.card - 1) * (v :: vs).length := by
              rw [hC_erase]
              exact Nat.mul_le_mul_left _ (by omega)
            omega
          have hsum_d : 2 * d * sub.length * h' + 2 * d * rest.length * h' =
              2 * d * (v :: vs).length * h' := by
            rw [← hlen_part]
            ring
          have hsum_c : 2 * (v :: vs).length + 2 * (C.card - 1) * (v :: vs).length =
              2 * C.card * (v :: vs).length := by
            have hC_eq : 1 + (C.card - 1) = C.card := by omega
            calc 2 * (v :: vs).length + 2 * (C.card - 1) * (v :: vs).length
                = 2 * (1 + (C.card - 1)) * (v :: vs).length := by ring
              _ = 2 * C.card * (v :: vs).length := by rw [hC_eq]
          simp only [List.length_cons] at hsum_c hsum_d hq1 hq2' ⊢
          omega

/-- Full Algorithm 1 (`learn-short-tree`) given a known root `r`: learns all edges of a rooted
tree on `V` in `≤ 2 * d * |V| * h` path queries. -/
noncomputable def learnShortTreeFromRoot {V : Type} [Fintype V] [DecidableEq V] (r : V) :
    Cslib.FreeM (PathQuery V) (Digraph V) := do
  let edges ← learnShortTreeAux (Fintype.card V) r ((Finset.univ.erase r).toList)
  pure (digraphOfEdgeList edges)

/-- Exact correctness and query bound of `learnShortTreeFromRoot`. -/
theorem learnShortTreeFromRoot_spec {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {d h : ℕ}
    (hdeg : MaxDegreeLe G d) (hh : HeightLe G h) :
    Cslib.FreeM.eval (pathOracle G) (learnShortTreeFromRoot r) = G ∧
    Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeFromRoot r) ≤
      2 * d * Fintype.card V * h := by
  let ws := (Finset.univ.erase r).toList
  have hws_nodup : ws.Nodup := Finset.nodup_toList _
  have hws_mem : ∀ x : V, x ∈ ws ↔ x ≠ r := by
    intro x
    simp [ws]
  have hws_len : ws.length = Fintype.card V - 1 := by
    simp [ws, Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hinv : IsChildSubtreeUnion G r (children G r) ws := by
    refine ⟨hws_nodup, Finset.Subset.refl _, fun x => ?_⟩
    rw [hws_mem]
    constructor
    · intro hxr
      rcases Relation.ReflTransGen.cases_head (hG.reachable_from_root x) with rfl | ⟨c, hrc, hcx⟩
      · exact absurd rfl hxr
      · exact ⟨c, mem_children.mpr hrc, hcx⟩
    · rintro ⟨c, hc, hcx⟩
      exact fun h => hG.isDAG.irrefl r (Relation.TransGen.head'_iff.mpr
        ⟨c, mem_children.mp hc, h ▸ hcx⟩)
  cases h with
  | zero =>
    -- Height 0 implies `V = {r}`, so `ws = []` and `G = ⊥`
    have hws_nil : ws = [] := by
      cases hw : ws with
      | nil => rfl
      | cons x xs =>
        have hxr : x ≠ r := (hws_mem x).mp (hw ▸ List.mem_cons_self)
        rcases Relation.ReflTransGen.cases_head (hG.reachable_from_root x) with rfl | ⟨c, hrc, -⟩
        · exact absurd rfl hxr
        · have hle := hh r c [r, c] (hG.isDAG.isDipath_pair hrc)
          simp at hle
    have hG_bot : ∀ u v : V, ¬G.Adj u v := fun u v huv => by
      have hle := hh u v [u, v] (hG.isDAG.isDipath_pair huv)
      simp at hle
    have heval : Cslib.FreeM.eval (pathOracle G) (learnShortTreeFromRoot r) = G := by
      ext u v
      simp only [learnShortTreeFromRoot, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
        digraphOfEdgeList_adj]
      change (u, v) ∈ Cslib.FreeM.eval (pathOracle G)
        (learnShortTreeAux (Fintype.card V) r ws) ↔ G.Adj u v
      rw [hws_nil]
      cases hcard : Fintype.card V with
      | zero => simp [learnShortTreeAux, hG_bot u v]
      | succ k => simp [learnShortTreeAux, hG_bot u v]
    have hq : Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeFromRoot r) = 0 := by
      simp only [learnShortTreeFromRoot, Cslib.FreeM.countQueries_bind,
        Cslib.FreeM.countQueries_pure, Nat.add_zero]
      change Cslib.FreeM.countQueries (pathOracle G)
        (learnShortTreeAux (Fintype.card V) r ws) = 0
      rw [hws_nil]
      cases hcard : Fintype.card V <;> simp [learnShortTreeAux]
    exact ⟨heval, by omega⟩
  | succ h' =>
    have hh' : ∀ c ∈ children G r, HeightLe (inducedDigraph G (descendants G c)) h' := fun c hc =>
      hG.heightLe_child_subtree (mem_children.mp hc) hh
    obtain ⟨he, hq⟩ := learnShortTreeAux_spec hG hdeg ws.length (Fintype.card V) r (children G r)
      ws h' rfl (by omega) hinv hh'
    have hcard_c : (children G r).card ≤ d := by
      have := hdeg r
      rw [outDegree_eq_card_children] at this
      omega
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [learnShortTreeFromRoot, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
        digraphOfEdgeList_adj]
      change (u, v) ∈ Cslib.FreeM.eval (pathOracle G)
        (learnShortTreeAux (Fintype.card V) r ws) ↔ G.Adj u v
      rw [he]
      constructor
      · rintro (⟨rfl, hv⟩ | ⟨-, -, huv⟩)
        · exact mem_children.mp hv
        · exact huv
      · intro huv
        by_cases hur : u = r
        · exact Or.inl ⟨hur, mem_children.mpr (hur ▸ huv)⟩
        · have hvr : v ≠ r := fun h => (hG.root_unique r).mpr rfl u (h ▸ huv)
          exact Or.inr ⟨(hws_mem u).mpr hur, (hws_mem v).mpr hvr, huv⟩
    · simp only [learnShortTreeFromRoot, Cslib.FreeM.countQueries_bind,
        Cslib.FreeM.countQueries_pure, Nat.add_zero]
      change Cslib.FreeM.countQueries (pathOracle G)
        (learnShortTreeAux (Fintype.card V) r ws) ≤ 2 * d * Fintype.card V * (h' + 1)
      calc Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeAux (Fintype.card V) r ws)
          ≤ 2 * (children G r).card * ws.length + 2 * d * ws.length * h' := hq
        _ ≤ 2 * d * Fintype.card V + 2 * d * Fintype.card V * h' := by
            have h1 : 2 * (children G r).card * ws.length ≤ 2 * d * Fintype.card V :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard_c) (by omega)
            have h2 : 2 * d * ws.length * h' ≤ 2 * d * Fintype.card V * h' :=
              Nat.mul_le_mul_right h' (Nat.mul_le_mul_left (2 * d) (by omega))
            omega
        _ = 2 * d * Fintype.card V * (h' + 1) := by ring

/-- Complete deterministic algorithm to learn a rooted directed tree `(r, E)` from path queries
alone (first finding `r`, then running `learnShortTreeFromRoot r`). -/
noncomputable def learnShortTreeProg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    Cslib.FreeM (PathQuery V) (V × Digraph V) := do
  let r ← findRootProg
  let G ← learnShortTreeFromRoot r
  pure (r, G)

/-- **Theorem (Section 3.1, `main.tex:439-441`)**: One can deterministically learn a fixed-degree
height-`h` directed rooted tree `(r, G)` using at most `(2 * d + 1) * |V| * h` path queries
(i.e. `O(n h)` for fixed `d`). -/
theorem learn_short_directed_tree {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {d h : ℕ}
    (hdeg : MaxDegreeLe G d) (hh : HeightLe G h) :
    Cslib.FreeM.eval (pathOracle G) (learnShortTreeProg (V := V)) = (r, G) ∧
    Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeProg (V := V)) ≤
      (2 * d + 1) * Fintype.card V * h := by
  have hr : Cslib.FreeM.eval (pathOracle G) (findRootProg (V := V)) = r :=
    eval_findRootProg_rooted hG.toIsRootedDAG
  obtain ⟨hGeval, hGq⟩ := learnShortTreeFromRoot_spec hG hdeg hh
  refine ⟨?_, ?_⟩
  · simp [learnShortTreeProg, hr, hGeval]
  · simp only [learnShortTreeProg, Cslib.FreeM.countQueries_bind, hr,
      countQueries_findRootProg, Cslib.FreeM.countQueries_pure, Nat.add_zero]
    cases h with
    | zero =>
      -- Height 0 implies `Fintype.card V = 1`, so `Fintype.card V - 1 = 0`
      have hcard1 : Fintype.card V = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨r, fun x => ?_⟩
        by_contra hxr
        rcases Relation.ReflTransGen.cases_head (hG.reachable_from_root x) with rfl | ⟨c, hrc, -⟩
        · exact hxr rfl
        · have hle := hh r c [r, c] (hG.isDAG.isDipath_pair hrc)
          simp at hle
      omega
    | succ h' =>
      have h1 : Fintype.card V - 1 ≤ Fintype.card V * (h' + 1) := by
        calc Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
          _ = Fintype.card V * 1 := (Nat.mul_one _).symm
          _ ≤ Fintype.card V * (h' + 1) := Nat.mul_le_mul_left _ (by omega)
      calc Fintype.card V - 1 +
            Cslib.FreeM.countQueries (pathOracle G) (learnShortTreeFromRoot r)
          ≤ Fintype.card V * (h' + 1) + 2 * d * Fintype.card V * (h' + 1) :=
            Nat.add_le_add h1 hGq
        _ = (2 * d + 1) * Fintype.card V * (h' + 1) := by ring

end LearnShortTree

/-! ## Undirected Trees and Separator Queries (Appendix B, `main.tex:949-1014`) -/

section UndirectedTrees

variable {V : Type*}

/-- Canonical orientation of an undirected graph `T` away from a root `r`: orient edge `{u, v}`
as `u → v` iff `sep(r, u, v) = true` (i.e., `u` separates `r` from `v`). -/
@[expose] def orientTree (T : SimpleGraph V) (r : V) : Digraph V where
  Adj u v := T.Adj u v ∧ sepQuery T r u v = true

/-- In a tree `T`, `sepQuery T a b c = true` iff `b` lies on the unique simple path from `a` to
`c`. -/
theorem sepQuery_iff_mem_unique_path {T : SimpleGraph V} (hT : T.IsTree) (a b c : V) :
    sepQuery T a b c = true ↔ b ∈ (hT.existsUnique_path a c).choose.support := by
  classical
  rw [sepQuery_eq_true]
  constructor
  · intro h
    exact h (hT.existsUnique_path a c).choose
  · intro h w
    have huniq := (hT.existsUnique_path a c).choose_spec.2
    have hred : w.bypass = (hT.existsUnique_path a c).choose := huniq w.bypass w.bypass_isPath
    have hmem : b ∈ w.bypass.support := hred ▸ h
    exact SimpleGraph.Walk.support_bypass_subset_support w hmem

/-- In a tree `T`, for any edge `T.Adj u v`, either `u` lies on the path `r → v` or `v` lies on
the path `r → u`, and not both. -/
private theorem orientTree_adj_or_symm {T : SimpleGraph V} (hT : T.IsTree) (r u v : V)
    (huv : T.Adj u v) :
    (orientTree T r).Adj u v ∨ (orientTree T r).Adj v u := by
  classical
  set p := (hT.existsUnique_path r u).choose
  have hp : p.IsPath := (hT.existsUnique_path r u).choose_spec.1
  set q := (hT.existsUnique_path r v).choose
  by_cases hvu : v ∈ p.support
  · right
    exact ⟨huv.symm, (sepQuery_iff_mem_unique_path hT r v u).mpr hvu⟩
  · left
    refine ⟨huv, (sepQuery_iff_mem_unique_path hT r u v).mpr ?_⟩
    have hcons : (p.concat huv).IsPath := hp.concat hvu huv
    have hEq : p.concat huv = q := (hT.existsUnique_path r v).choose_spec.2 _ hcons
    change u ∈ q.support
    rw [← hEq]
    simp [SimpleGraph.Walk.support_concat]

/-- Height (distance from `r`) in an undirected tree `T`. -/
noncomputable def treeDepth {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (hT.existsUnique_path r v).choose.length

/-- If `q : T.Walk v r` is a simple path in `T`, then `q.reverse.support` is a chain of
`(orientTree T r).Adj`. -/
private theorem orientTree_reverse_isChain {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ {v : V} (q : T.Walk v r), q.IsPath → q.reverse.support.IsChain (orientTree T r).Adj := by
  intro v q hq
  induction q with
  | nil =>
    exact List.isChain_singleton _
  | @cons a b c hab q' ih =>
    have hq' : q'.IsPath := hq.of_cons
    have hrev_path : (SimpleGraph.Walk.cons hab q').reverse.IsPath := hq.reverse
    have huniq : (SimpleGraph.Walk.cons hab q').reverse = (hT.existsUnique_path c a).choose :=
      (hT.existsUnique_path c a).choose_spec.2 _ hrev_path
    have hba : (orientTree T c).Adj b a := by
      refine ⟨hab.symm, (sepQuery_iff_mem_unique_path hT c b a).mpr ?_⟩
      rw [← huniq]
      simp [SimpleGraph.Walk.support_reverse]
    have hch' : q'.reverse.support.IsChain (orientTree T c).Adj := ih hq'
    rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append,
      SimpleGraph.Walk.support_concat, List.isChain_append]
    refine ⟨hch', List.isChain_singleton a, fun x hx y hy => ?_⟩
    rw [List.head?_singleton, Option.mem_some_iff] at hy
    subst hy
    have hne : q'.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
    have hlast : q'.reverse.support.getLast? = some b := by
      rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
    rw [hlast, Option.mem_some_iff] at hx
    subst hx
    exact hba

/-- Every simple path `p : T.Walk r v` in a tree `T` is a directed chain in `orientTree T r`. -/
private theorem orientTree_path_isChain {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V}
    (p : T.Walk r v) (hp : p.IsPath) : p.support.IsChain (orientTree T r).Adj := by
  have h := orientTree_reverse_isChain hT r p.reverse hp.reverse
  simpa using h

/-- In `orientTree T r`, every edge strictly increases `treeDepth hT r` by `1`. -/
theorem orientTree_adj_depth {T : SimpleGraph V} (hT : T.IsTree) (r u v : V)
    (huv : (orientTree T r).Adj u v) :
    treeDepth hT r v = treeDepth hT r u + 1 := by
  classical
  have hu_mem : u ∈ (hT.existsUnique_path r v).choose.support :=
    (sepQuery_iff_mem_unique_path hT r u v).mp huv.2
  set pu := (hT.existsUnique_path r u).choose
  have hpu : pu.IsPath := (hT.existsUnique_path r u).choose_spec.1
  set pv := (hT.existsUnique_path r v).choose
  have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
  by_cases hvu : v ∈ pu.support
  · have h1 := SimpleGraph.Walk.length_takeUntil_lt_length (p := pu) (h := hvu)
      (fun h => T.ne_of_adj huv.1 h.symm)
    have h2 := SimpleGraph.Walk.length_takeUntil_lt_length (p := pv) (h := hu_mem)
      (T.ne_of_adj huv.1)
    have hEq1 : pu.takeUntil v hvu = pv :=
      (hT.existsUnique_path r v).choose_spec.2 _ (hpu.takeUntil hvu)
    have hEq2 : pv.takeUntil u hu_mem = pu :=
      (hT.existsUnique_path r u).choose_spec.2 _ (hpv.takeUntil hu_mem)
    have hl1 : pv.length < pu.length := by rw [← hEq1]; exact h1
    have hl2 : pu.length < pv.length := by rw [← hEq2]; exact h2
    omega
  · have hconcat : (pu.concat huv.1).IsPath := hpu.concat hvu huv.1
    have hEq : pu.concat huv.1 = pv := (hT.existsUnique_path r v).choose_spec.2 _ hconcat
    change pv.length = pu.length + 1
    rw [← hEq, SimpleGraph.Walk.length_concat]

/-- `orientTree T r` is an arborescence rooted at `r`. -/
theorem orientTree_isArborescence [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    IsArborescence (orientTree T r) r := by
  classical
  rw [isArborescence_iff_reverse_isInArborescence]
  refine ⟨?_, ?_, ?_⟩
  · intro w hwr
    have hd := orientTree_adj_depth hT r w r hwr
    have h0 : treeDepth hT r r = 0 := by
      have hEq : (SimpleGraph.Walk.nil : T.Walk r r) = (hT.existsUnique_path r r).choose :=
        (hT.existsUnique_path r r).choose_spec.2 _ SimpleGraph.Walk.IsPath.nil
      unfold treeDepth
      rw [← hEq]
      rfl
    omega
  · intro v hv
    set pv := (hT.existsUnique_path r v).choose
    have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
    cases hrev : pv.reverse with
    | nil =>
      exact absurd rfl hv
    | @cons _ u _ hvu q' =>
      have huv : (orientTree T r).Adj u v := by
        have hch := orientTree_reverse_isChain hT r pv.reverse hpv.reverse
        rw [hrev, SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append,
          SimpleGraph.Walk.support_concat, List.isChain_append] at hch
        refine hch.2.2 u ?_ v (by simp)
        have hne : q'.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
        rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
        rfl
      refine ⟨u, huv, fun w hwv => ?_⟩
      set pw := (hT.existsUnique_path r w).choose
      have hpw : pw.IsPath := (hT.existsUnique_path r w).choose_spec.1
      have hnotvw : v ∉ pw.support := by
        intro hmem
        have hlt := SimpleGraph.Walk.length_takeUntil_lt_length (p := pw) (h := hmem)
          (fun h => T.ne_of_adj hwv.1 h.symm)
        have hEq : pw.takeUntil v hmem = pv :=
          (hT.existsUnique_path r v).choose_spec.2 _ (hpw.takeUntil hmem)
        have hd : pv.length = pw.length + 1 := orientTree_adj_depth hT r w v hwv
        have : pv.length < pw.length := by rw [← hEq]; exact hlt
        omega
      have hEqw : pw.concat hwv.1 = pv :=
        (hT.existsUnique_path r v).choose_spec.2 _ (hpw.concat hnotvw hwv.1)
      have hrevw : pv.reverse = SimpleGraph.Walk.cons hwv.1.symm pw.reverse := by
        rw [← hEqw, SimpleGraph.Walk.reverse_concat]
      rw [hrev] at hrevw
      injection hrevw with _ huw
      exact huw.symm
  · intro v
    refine (Relation.reflTransGen_swap (r := (orientTree T r).Adj)).mpr ?_
    let pv := (hT.existsUnique_path r v).choose
    have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
    have hch := orientTree_path_isChain hT r pv hpv
    have hne : pv.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
    have hdip : (orientTree T r).IsDipath r v pv.support := by
      refine ⟨hpv.support_nodup, ?_, ?_, hch⟩
      · rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]
      · rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
    exact reflTransGen_of_isDipath hdip

/-- Forgetting orientations of `orientTree T r` recovers `T`. -/
theorem toSimpleGraph_orientTree {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    toSimpleGraph (orientTree T r) = T := by
  ext u v
  simp only [toSimpleGraph_adj, orientTree]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.1
    · exact h.1.symm
  · intro huv
    exact ⟨T.ne_of_adj huv, orientTree_adj_or_symm hT r u v huv⟩

/-- Key equivalence for Algorithm 8 (`main.tex:973, 1003`): in any undirected tree `T` rooted at
`r`, `sep(r, u, v) = path(u, v)` in the oriented tree `orientTree T r`. -/
theorem sepQuery_eq_pathQuery_orientTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u v : V) :
    sepQuery T r u v = pathQuery (orientTree T r) u v := by
  rw [Bool.eq_iff_iff, sepQuery_iff_mem_unique_path hT r u v, pathQuery_eq_true]
  have harb := orientTree_isArborescence hT r
  let pv := (hT.existsUnique_path r v).choose
  have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
  have hch := orientTree_path_isChain hT r pv hpv
  have hne : pv.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
  have hdip : (orientTree T r).IsDipath r v pv.support := by
    refine ⟨hpv.support_nodup, ?_, ?_, hch⟩
    · rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]
    · rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
  constructor
  · intro hu_mem
    exact (mem_isDipath_reach hdip hu_mem).2
  · intro huv
    obtain ⟨p1, hp1⟩ :=
      harb.isDAG.reflTransGen_iff_exists_dipath.mp (harb.reachable_from_root u)
    obtain ⟨p2, hp2⟩ := harb.isDAG.reflTransGen_iff_exists_dipath.mp huv
    have hp := harb.isDAG.isDipath_append hp1 hp2
    have hEq : p1 ++ p2.tail = pv.support := (harb.unique_dipath v).unique hp hdip
    rw [← hEq]
    exact List.mem_append_left _ (List.mem_of_getLast? hp1.2.2.1)

/-- `orientTree T r` has the same total degree `d_i(v) + d_o(v) = T.degree v` at every vertex. -/
theorem orientTree_maxDegreeLe [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) {d : ℕ} (hdeg : ∀ v : V, T.degree v ≤ d) :
    MaxDegreeLe (orientTree T r) d := by
  classical
  have harb := orientTree_isArborescence hT r
  intro v
  have hdisj : Disjoint (parents (orientTree T r) v) (children (orientTree T r) v) := by
    rw [Finset.disjoint_left]
    intro u hup huc
    have h1 : (orientTree T r).Adj u v := mem_parents.mp hup
    have h2 : (orientTree T r).Adj v u := mem_children.mp huc
    exact harb.isDAG.irrefl u (Relation.TransGen.head h1 (.single h2))
  have hunion :
      parents (orientTree T r) v ∪ children (orientTree T r) v = T.neighborFinset v := by
    ext u
    simp only [Finset.mem_union, mem_parents, mem_children, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h | h)
      · exact h.1.symm
      · exact h.1
    · intro hvu
      rcases orientTree_adj_or_symm hT r u v hvu.symm with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hsum : inDegree (orientTree T r) v + outDegree (orientTree T r) v = T.degree v := by
    rw [inDegree_eq_card_parents, outDegree_eq_card_children]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hsum]
  exact hdeg v

/-- An undirected tree `T` has height at most `h` if there exists a root `r₀` from which every
vertex lies at distance at most `h` (equivalently, radius `≤ h`). -/
@[expose] def UndirectedTreeHeightLe {T : SimpleGraph V} (hT : T.IsTree) (h : ℕ) : Prop :=
  ∃ r₀ : V, ∀ v : V, treeDepth hT r₀ v ≤ h

/-- Orienting a height-`≤ h` undirected tree from an arbitrary vertex `r` yields a directed tree
of height at most `2 * h`. -/
theorem orientTree_heightLe_two_mul {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {h : ℕ} (hh : UndirectedTreeHeightLe hT h) :
    HeightLe (orientTree T r) (2 * h) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hh
  intro u v p hp
  have hlen_le_depth : p.length - 1 ≤ treeDepth hT r v := by
    have haux : ∀ {l : List V} {a b : V}, l.head? = some a → l.getLast? = some b →
        l.IsChain (orientTree T r).Adj → l.length - 1 + treeDepth hT r a = treeDepth hT r b := by
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons x xs ih =>
        intro a b hhd hlst hch
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlst
          subst hlst
          simp
        | cons y ys =>
          rw [List.isChain_cons_cons] at hch
          rw [List.getLast?_cons_cons] at hlst
          have hih := ih rfl hlst hch.2
          have hd := orientTree_adj_depth hT r x y hch.1
          simp only [List.length_cons] at hih ⊢
          omega
    have heq := haux hp.2.1 hp.2.2.1 hp.2.2.2
    omega
  have htri : treeDepth hT r v ≤ treeDepth hT r₀ r + treeDepth hT r₀ v := by
    let p1 := (hT.existsUnique_path r₀ r).choose
    let p2 := (hT.existsUnique_path r₀ v).choose
    let w : T.Walk r v := p1.reverse.append p2
    have hEq : w.bypass = (hT.existsUnique_path r v).choose :=
      (hT.existsUnique_path r v).choose_spec.2 w.bypass w.bypass_isPath
    calc treeDepth hT r v = w.bypass.length := by simp [treeDepth, hEq]
      _ ≤ w.length := SimpleGraph.Walk.length_bypass_le_length w
      _ = p1.length + p2.length := by simp [w]
      _ = treeDepth hT r₀ r + treeDepth hT r₀ v := rfl
  have h1 := hr₀ r
  have h2 := hr₀ v
  have hp_pos : 1 ≤ p.length := by
    cases p with
    | nil => simp [Digraph.IsDipath] at hp
    | cons _ _ => simp
  omega

/-- Generic Algorithm 8 reduction (`learn-undirected-tree`, `main.tex:977-998`): given any
deterministic path-query algorithm `alg r` that learns an arborescence rooted at known root `r`,
choosing an arbitrary `r ∈ V`, translating `path(u, v)` to `sep(r, u, v)`, and forgetting edge
orientations learns any undirected tree `T` with identical query complexity. -/
noncomputable def learnUndirectedTreeOfDirected {V : Type} [Nonempty V]
    (alg : V → Cslib.FreeM (PathQuery V) (Digraph V)) :
    Cslib.FreeM (SepQuery V) (SimpleGraph V) :=
  let r := Classical.arbitrary V
  toSimpleGraph <$> pathToSep r (alg r)

/-- Correctness and query-count preservation of the generic Algorithm 8 reduction. -/
theorem learnUndirectedTreeOfDirected_spec {V : Type} [Finite V] [Nonempty V]
    (alg : V → Cslib.FreeM (PathQuery V) (Digraph V))
    {T : SimpleGraph V} (hT : T.IsTree) {Q : ℕ}
    (halg : ∀ r : V,
      Cslib.FreeM.eval (pathOracle (orientTree T r)) (alg r) = orientTree T r ∧
      Cslib.FreeM.countQueries (pathOracle (orientTree T r)) (alg r) ≤ Q) :
    Cslib.FreeM.eval (sepOracle T) (learnUndirectedTreeOfDirected alg) = T ∧
    Cslib.FreeM.countQueries (sepOracle T) (learnUndirectedTreeOfDirected alg) ≤ Q := by
  let r := Classical.arbitrary V
  obtain ⟨heval, hq⟩ := halg r
  have hsim : ∀ u v : V, sepQuery T r u v = pathQuery (orientTree T r) u v :=
    sepQuery_eq_pathQuery_orientTree hT r
  refine ⟨?_, ?_⟩
  · simp only [learnUndirectedTreeOfDirected, Cslib.FreeM.eval_map]
    rw [eval_pathToSep r (orientTree T r) T hsim, heval, toSimpleGraph_orientTree hT r]
  · simp only [learnUndirectedTreeOfDirected, Cslib.FreeM.countQueries_map]
    rw [countQueries_pathToSep r (orientTree T r) T hsim]
    exact hq

/-- **Theorem `thm:alg_reduction` (height-`h` part, `main.tex:459-461, 1008-1014`)**: Any
fixed-degree undirected tree `T` of height `≤ h` can be deterministically learned using at most
`4 * d * |V| * h` separator queries (i.e. `O(n h)` for fixed `d`). -/
theorem learn_undirected_tree_short {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d h : ℕ}
    (hdeg : ∀ v : V, T.degree v ≤ d) (hh : UndirectedTreeHeightLe hT h) :
    Cslib.FreeM.eval (sepOracle T) (learnUndirectedTreeOfDirected learnShortTreeFromRoot) = T ∧
    Cslib.FreeM.countQueries (sepOracle T)
      (learnUndirectedTreeOfDirected learnShortTreeFromRoot) ≤ 4 * d * Fintype.card V * h := by
  refine learnUndirectedTreeOfDirected_spec learnShortTreeFromRoot hT (fun r => ?_)
  obtain ⟨he, hq⟩ := learnShortTreeFromRoot_spec (orientTree_isArborescence hT r)
    (orientTree_maxDegreeLe hT r hdeg) (orientTree_heightLe_two_mul hT r hh)
  exact ⟨he, hq.trans_eq (by ring)⟩

end UndirectedTrees

end Papers.arxiv_2208_04216

