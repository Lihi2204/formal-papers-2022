module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Exoo, "A Mixed Graph Achieving A
   Moore-like Bound", arXiv:2206.07153, https://arxiv.org/abs/2206.07153. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07153.Defs
import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Existence of `(r, 1, g)`-Graphs for All `g ≥ 1`

This module constructs finite general `(r, 1, g)`-graphs for every `r : ℕ` and every girth
`1 ≤ g`, supporting the well-definedness of the mixed cage order $f(r, 1, g)$ in Geoffrey Exoo,
*"A Mixed Graph Achieving a Moore-like Bound"* (`arXiv:2206.07153v2`).

- For `g = 1`, `loopMixedGraph r` on `Fin (r + 1)` takes the undirected complete graph $K_{r+1}$
  together with a directed self-loop at every vertex, yielding an `(r, 1, 1)`-graph of order
  `r + 1`.
- For `g = 2`, `digonPrismMixedGraph r` on `Fin (r + 1) × ZMod 2` takes two undirected copies of
  $K_{r+1}$ joined by directed `2`-cycles `(x, 0) ↔ (x, 1)`, yielding an `(r, 1, 2)`-graph of
  order `2 * (r + 1)`.
- For `3 ≤ g`, given a finite `r`-regular simple graph `H` on `Fin m` of extended girth at least
  `g`, the cyclic prism `H □ C⃗_g` on `Fin m × ZMod g` (with undirected copies of `H` in each
  fiber and directed `g`-cycles connecting corresponding vertices across consecutive fibers) is a
  simple `(r, 1, g)`-graph of order `m * g`. Combining this with `r = 0, 1` base graphs, the
  Erdős–Sachs theorem for `2 ≤ r`, and `existsRZGOrder_one_iff_simple` yields finite `(r, 1, g)`-
  graphs for all `r : ℕ` and `1 ≤ g` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_07153.loopMixedGraph`, `Papers.arxiv_2206_07153.isRZG_loopMixedGraph`:
  general `(r, 1, 1)`-graph on `Fin (r + 1)`.
- `Papers.arxiv_2206_07153.digonPrismMixedGraph`,
  `Papers.arxiv_2206_07153.isRZG_digonPrismMixedGraph`:
  general `(r, 1, 2)`-graph on `Fin (r + 1) × ZMod 2`.
- `Papers.arxiv_2206_07153.exists_isRZG_one`: for every `r : ℕ` and `1 ≤ g`, there exists a
  finite general `(r, 1, g)`-graph (`∃ n : ℕ, ExistsRZGOrder r 1 g n`).
-/

public section

open Finset Function TauCeti

namespace Papers.arxiv_2206_07153

section PrismExistence

private def castTarget {V : Type*} {Q : V → V → Type*} {u w₁ w₂ : V} (h : w₁ = w₂)
    (p : ArrowWalk Q u w₁) : ArrowWalk Q u w₂ :=
  h ▸ p

private def prismMixedGraph {m g : ℕ} (H : SimpleGraph (Fin m)) (hg : 3 ≤ g) :
    MixedGraph (Fin m × ZMod g) where
  digon :=
    { Adj := fun u v ↦ H.Adj u.1 v.1 ∧ u.2 = v.2
      symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, heq.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ H.loopless.irrefl _ hadj⟩ }
  arc u v := u.1 = v.1 ∧ v.2 = u.2 + 1
  arc_asymm := fun u v ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    have hadd : u.2 + 2 = u.2 := by
      calc u.2 + 2 = (u.2 + 1) + 1 := by ring
        _ = v.2 + 1 := by rw [← h1]
        _ = u.2 := h2.symm
    have h2z : ((2 : ℕ) : ZMod g) = 0 := by
      have := congrArg (fun x : ZMod g ↦ x - u.2) hadd
      simpa [sub_eq_add_neg, add_assoc] using this
    have hdvd : g ∣ 2 := (ZMod.natCast_eq_zero_iff 2 g).mp h2z
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  disjoint_digon_arc := fun u v ⟨_, heq⟩ ⟨_, harc⟩ ↦ by
    have h1z : ((1 : ℕ) : ZMod g) = 0 := by
      have := congrArg (fun x : ZMod g ↦ x - u.2) (heq.trans harc)
      simpa [sub_eq_add_neg] using this.symm
    have hdvd : g ∣ 1 := (ZMod.natCast_eq_zero_iff 1 g).mp h1z
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

private def prismCycleWalk {m g : ℕ} (hm : 0 < m) (hg : 3 ≤ g) (H : SimpleGraph (Fin m)) :
    ∀ k : ℕ, ArrowWalk (prismMixedGraph H hg).toDigraph.AdjHom (⟨0, hm⟩, ((0 : ℕ) : ZMod g))
      (⟨0, hm⟩, (k : ZMod g))
  | 0 => ArrowWalk.nil _
  | k + 1 =>
    (prismCycleWalk hm hg H k).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (And.intro rfl (Nat.cast_succ k)))⟩

private lemma length_prismCycleWalk {m g : ℕ} (hm : 0 < m) (hg : 3 ≤ g)
    (H : SimpleGraph (Fin m)) (k : ℕ) :
    (prismCycleWalk hm hg H k).length = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change (prismCycleWalk hm hg H n).length + 1 = n + 1
    rw [ih]

private lemma vertices_prismCycleWalk {m g : ℕ} (hm : 0 < m) (hg : 3 ≤ g)
    (H : SimpleGraph (Fin m)) (k : ℕ) :
    ArrowWalk.vertices (prismCycleWalk hm hg H k) =
      (List.range (k + 1)).map fun i : ℕ ↦ (⟨0, hm⟩, (i : ZMod g)) := by
  induction k with
  | zero => simp [prismCycleWalk]
  | succ n ih =>
    rw [prismCycleWalk, ArrowWalk.vertices_cons, ih, List.concat_eq_append]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]

private lemma prism_arc_step_invariant {m g : ℕ} {H : SimpleGraph (Fin m)} (hg : 3 ≤ g)
    {s t : Fin m × ZMod g} (p : ArrowWalk (prismMixedGraph H hg).toDigraph.AdjHom s t) :
    ∃ a : ℕ, a ≤ p.length ∧
      (a = 0 → ∀ arr ∈ ArrowWalk.arrows p, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1) ∧
      t.2 = s.2 + (a : ZMod g) := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun _ _ ha ↦ by simp [ArrowWalk.arrows_nil] at ha, by simp⟩
  | @cons x y q e ih =>
    obtain ⟨a, ha_le, hdig, hpos⟩ := ih
    rcases (MixedGraph.toDigraph_adj _ _ _).mp e.down with hdx | hax
    · refine ⟨a, Nat.le_succ_of_le ha_le, fun ha0 arr har ↦ ?_, ?_⟩
      · rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at har
        rcases har with har | rfl
        · exact hdig ha0 arr har
        · exact hdx
      · rw [← hdx.2]
        exact hpos
    · refine ⟨a + 1, Nat.succ_le_succ ha_le, fun h0 ↦ by omega, ?_⟩
      rw [hax.2, hpos, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma prism_vertices_snd_eq {m g : ℕ} {H : SimpleGraph (Fin m)} (hg : 3 ≤ g)
    {u w : Fin m × ZMod g} (p : ArrowWalk (prismMixedGraph H hg).toDigraph.AdjHom u w)
    (hdig : ∀ arr ∈ ArrowWalk.arrows p, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1) :
    ∀ z ∈ ArrowWalk.vertices p, z.2 = u.2 := by
  induction p with
  | nil =>
    intro z hz
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons x y q e ih =>
    have hq : ∀ arr ∈ ArrowWalk.arrows q, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1 :=
      fun arr har ↦
        hdig arr (ArrowWalk.arrows_cons q e ▸ List.mem_append.mpr (.inl har))
    have he : (prismMixedGraph H hg).digon.Adj x y :=
      hdig ⟨x, y, e⟩
        (ArrowWalk.arrows_cons q e ▸ List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))
    intro z hz
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact ih hq z hz
    · have hxmem : x ∈ ArrowWalk.vertices q :=
        List.mem_of_getLast? (ArrowWalk.vertices_getLast? q)
      exact he.2.symm.trans (ih hq x hxmem)

private lemma exists_walk_of_prism_digon {m g : ℕ} {H : SimpleGraph (Fin m)} (hg : 3 ≤ g)
    {u w : Fin m × ZMod g} (p : ArrowWalk (prismMixedGraph H hg).toDigraph.AdjHom u w)
    (hdig : ∀ arr ∈ ArrowWalk.arrows p, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1) :
    ∃ q : H.Walk u.1 w.1,
      q.length = ArrowWalk.length p ∧ q.support = (ArrowWalk.vertices p).map Prod.fst := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons x y r e ih =>
    have hr : ∀ arr ∈ ArrowWalk.arrows r, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1 :=
      fun arr har ↦
        hdig arr (ArrowWalk.arrows_cons r e ▸ List.mem_append.mpr (.inl har))
    have he : (prismMixedGraph H hg).digon.Adj x y :=
      hdig ⟨x, y, e⟩
        (ArrowWalk.arrows_cons r e ▸ List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))
    obtain ⟨q, hql, hqs⟩ := ih hr
    refine ⟨q.concat he.1, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.length_concat, hql]
      rfl
    · rw [SimpleGraph.Walk.support_concat, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.map_append, List.map_singleton, hqs]

private lemma not_mem_edges_of_isPath_of_two_le_length {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length) : s(b, a) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ x _ hadj₁ p₁ =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (hs | hs)
    · have hx : x = b := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact (h1.trans h2).symm
        · exact h1.symm
      have hp₁_nil : p₁.Nil := hp.of_cons.nil_iff_eq.mpr hx
      have hp₁_len : p₁.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hp₁_nil
      rw [SimpleGraph.Walk.length_cons, hp₁_len] at hlen
      omega
    · have ha_mem : a ∈ p₁.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ (Sym2.eq_swap ▸ hs)
      have hsup := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsup
      exact hsup.1 ha_mem

private lemma isCycle_of_prism_digon {m g : ℕ} {H : SimpleGraph (Fin m)} (hg : 3 ≤ g)
    {v : Fin m × ZMod g} {c : ArrowWalk (prismMixedGraph H hg).toDigraph.AdjHom v v}
    (hc : (prismMixedGraph H hg).IsMixedCycle c)
    (hdig : ∀ arr ∈ ArrowWalk.arrows c, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1) :
    ∃ (x : Fin m) (w : H.Walk x x), w.IsCycle ∧ w.length = c.length := by
  cases c with
  | nil => exact (Nat.lt_irrefl 0 hc.pos_length).elim
  | @cons u _ q e =>
    have hq_dig : ∀ arr ∈ ArrowWalk.arrows q, (prismMixedGraph H hg).digon.Adj arr.1 arr.2.1 :=
      fun arr har ↦
        hdig arr (ArrowWalk.arrows_cons q e ▸ List.mem_append.mpr (.inl har))
    have he_dig : (prismMixedGraph H hg).digon.Adj u v :=
      hdig ⟨u, v, e⟩
        (ArrowWalk.arrows_cons q e ▸ List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))
    obtain ⟨p, hp_len_eq, hp_sup_eq⟩ := exists_walk_of_prism_digon hg q hq_dig
    have hq_ne : ArrowWalk.vertices q ≠ [] :=
      @Quiver.Path.vertices_ne_nil (Fin m × ZMod g)
        ⟨(prismMixedGraph H hg).toDigraph.AdjHom⟩ v u q
    have hq_head : ArrowWalk.vertices q = v :: (ArrowWalk.vertices q).tail := by
      conv_lhs => rw [← List.cons_head_tail hq_ne]
      rw [@Quiver.Path.vertices_head_eq (Fin m × ZMod g)
        ⟨(prismMixedGraph H hg).toDigraph.AdjHom⟩ v u q hq_ne]
    have hc_verts : (ArrowWalk.cons (Q := (prismMixedGraph H hg).toDigraph.AdjHom) q e).vertices =
        v :: ((ArrowWalk.vertices q).tail ++ [v]) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, hq_head]
      rfl
    have htail_nodup : ((ArrowWalk.vertices q).tail ++ [v]).Nodup := by
      have h2 := ((ArrowWalk.isCycle_def _).mp hc.1).2
      change (ArrowWalk.cons (Q := (prismMixedGraph H hg).toDigraph.AdjHom) q e).vertices.tail.Nodup
        at h2
      rw [hc_verts] at h2
      exact h2
    have hq_nodup : (ArrowWalk.vertices q).Nodup := by
      rw [hq_head, List.nodup_cons]
      rw [List.nodup_append] at htail_nodup
      exact ⟨fun hv_mem ↦ htail_nodup.2.2 v hv_mem v (List.mem_singleton_self v) rfl,
        htail_nodup.1⟩
    have hq_snd : ∀ z ∈ ArrowWalk.vertices q, z.2 = v.2 := prism_vertices_snd_eq hg q hq_dig
    have hmap_nodup : ((ArrowWalk.vertices q).map Prod.fst).Nodup := by
      refine hq_nodup.map_on fun x hx y hy hfst ↦ ?_
      exact Prod.ext hfst ((hq_snd x hx).trans (hq_snd y hy).symm)
    have hp_path : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr <| by
      rw [hp_sup_eq]
      exact hmap_nodup
    have hp_len : 2 ≤ p.length := by
      have h3 := hc.three_le_length
      change 3 ≤ ArrowWalk.length q + 1 at h3
      omega
    have hnot_mem : s(u.1, v.1) ∉ p.edges :=
      not_mem_edges_of_isPath_of_two_le_length hp_path hp_len
    refine ⟨u.1, SimpleGraph.Walk.cons he_dig.1 p, ?_, ?_⟩
    · exact (SimpleGraph.Walk.cons_isCycle_iff p he_dig.1).mpr ⟨hp_path, hnot_mem⟩
    · rw [SimpleGraph.Walk.length_cons, hp_len_eq]
      rfl

private lemma exists_isRZG_of_simpleGraph {m r g : ℕ} (hm : 0 < m) (hg : 3 ≤ g)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree r) (heg : (g : ℕ∞) ≤ H.egirth) :
    MixedGraph.ExistsMixedRegularGirthOfOrder 1 r g (m * g) := by
  have : NeZero g := ⟨by omega⟩
  let X := prismMixedGraph H hg
  classical
  have hX_reg : IsRegularParams X r 1 := by
    rw [isRegularParams_iff]
    refine ⟨⟨(⟨0, hm⟩, (0 : ZMod g))⟩, fun ⟨x, t⟩ ↦ ?_, fun ⟨x, t⟩ ↦ ?_, fun ⟨x, t⟩ ↦ ?_⟩
    · rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree, ← hreg x,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : Fin m × ZMod g) _ ↦ w.1) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun y hy ↦ ?_)
      · simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw.1
      · simp only [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        exact Prod.ext heq (hw₁.2.symm.trans hw₂.2)
      · refine ⟨(y, t), ?_, rfl⟩
        simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact ⟨hy, rfl⟩
    · rw [MixedGraph.outArcDegree_def]
      have hset : Finset.univ.filter (X.arc (x, t)) = {(x, t + 1)} := by
        ext ⟨y, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, X, prismMixedGraph]
        exact and_congr eq_comm .rfl
      rw [hset, Finset.card_singleton]
    · rw [MixedGraph.inArcDegree_def]
      have hset : Finset.univ.filter (fun u ↦ X.arc u (x, t)) = {(x, t - 1)} := by
        ext ⟨y, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, X, prismMixedGraph]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]; ring⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]; ring⟩⟩
      rw [hset, Finset.card_singleton]
  have hX_eg : X.mixedEgirth = g := by
    refine le_antisymm ?_ ?_
    · have hmod : ((g : ℕ) : ZMod g) = ((0 : ℕ) : ZMod g) := by simp
      let c₀ := prismCycleWalk hm hg H g
      let c : ArrowWalk X.toDigraph.AdjHom
          (⟨0, hm⟩, ((0 : ℕ) : ZMod g)) (⟨0, hm⟩, ((0 : ℕ) : ZMod g)) :=
        castTarget (congrArg (fun k : ZMod g ↦ ((⟨0, hm⟩, k) : Fin m × ZMod g)) hmod) c₀
      have hc_verts : ArrowWalk.vertices c =
          (List.range (g + 1)).map fun i : ℕ ↦ (⟨0, hm⟩, (i : ZMod g)) := by
        have hv0 := vertices_prismCycleWalk hm hg H g
        have hcast : ∀ {k₁ k₂ : ZMod g} (hk : k₁ = k₂)
            (p : ArrowWalk X.toDigraph.AdjHom
              (⟨0, hm⟩, ((0 : ℕ) : ZMod g)) (⟨0, hm⟩, k₁)),
            ArrowWalk.vertices
              (castTarget
                (congrArg (fun k : ZMod g ↦ ((⟨0, hm⟩, k) : Fin m × ZMod g)) hk) p) =
              ArrowWalk.vertices p := fun hk _ ↦ by cases hk; rfl
        exact (hcast hmod c₀).trans hv0
      have htail_nodup : (ArrowWalk.vertices c).tail.Nodup := by
        rw [hc_verts, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
        refine (List.nodup_range).map_on fun i hi j hj heq ↦ ?_
        rw [List.mem_range] at hi hj
        have hz : ((i + 1 : ℕ) : ZMod g) = ((j + 1 : ℕ) : ZMod g) := by
          simpa using congrArg Prod.snd heq
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        by_cases hi1 : i + 1 < g <;> by_cases hj1 : j + 1 < g
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval
          omega
        · have hjg : j + 1 = g := by omega
          rw [Nat.mod_eq_of_lt hi1, hjg, Nat.mod_self] at hval
          omega
        · have hig : i + 1 = g := by omega
          rw [hig, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval
          omega
        · omega
      have hc_len : c.length = g := by
        have hlen0 := length_prismCycleWalk hm hg H g
        have hcast : ∀ {k₁ k₂ : ZMod g} (hk : k₁ = k₂)
            (p : ArrowWalk X.toDigraph.AdjHom
              (⟨0, hm⟩, ((0 : ℕ) : ZMod g)) (⟨0, hm⟩, k₁)),
            (castTarget
              (congrArg (fun k : ZMod g ↦ ((⟨0, hm⟩, k) : Fin m × ZMod g)) hk) p).length =
              p.length := fun hk _ ↦ by cases hk; rfl
        exact (hcast hmod c₀).trans hlen0
      have hc_mix : X.IsMixedCycle c :=
        MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length.mpr
          ⟨(ArrowWalk.isCycle_def c).mpr ⟨by omega, htail_nodup⟩, by omega⟩
      simpa [hc_len] using hc_mix.mixedEgirth_le_length
    · rw [MixedGraph.le_mixedEgirth_iff]
      intro v c hc
      by_contra hlt
      have hltN : c.length < g := Nat.cast_lt.mp (not_le.mp hlt)
      obtain ⟨a, ha_le, ha_dig, hmod⟩ := prism_arc_step_invariant hg c
      have ha_zero : (a : ZMod g) = 0 := by
        simpa using (congrArg (fun x : ZMod g ↦ x - v.2) hmod).symm
      have hdvd : g ∣ a := (ZMod.natCast_eq_zero_iff a g).mp ha_zero
      have ha0 : a = 0 := by_contra fun hne ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (by omega)
      obtain ⟨x, w, hw, hw_len⟩ := isCycle_of_prism_digon hg hc (ha_dig ha0)
      have hge := (SimpleGraph.le_egirth.mp heg) x w hw
      have hgeN : g ≤ w.length := Nat.cast_le.mp hge
      omega
  have hX_rzg : X.IsMixedRegularOfGirth 1 r g :=
    MixedGraph.isMixedRegularOfGirth_iff.mpr
      ⟨(isRegularParams_iff_isMixedRegular.mp hX_reg).2,
        (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by omega)).mpr hX_eg⟩
  have : Nonempty (Fin m × ZMod g) := (isRegularParams_iff_isMixedRegular.mp hX_reg).1
  simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using
    MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype hX_rzg

private lemma sum_ite_ne_self (m : ℕ) (x : Fin (m + 1)) :
    ∑ y : Fin (m + 1), (if y = x then 0 else 1) = m := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
    (fun y ↦ if y = x then 0 else 1) (Finset.mem_univ x)
  simp only [↓reduceIte, zero_add] at h
  rw [← h]
  calc ∑ y ∈ Finset.univ.erase x, (if y = x then 0 else 1)
      = ∑ _y ∈ Finset.univ.erase x, 1 :=
        Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
    _ = m := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]

/-- Explicit general `(r, 1, 1)`-graph on `Fin (r + 1)`: the complete graph $K_{r+1}$ with a
directed self-loop at every vertex. -/
@[expose, nolint defsWithUnderscore] noncomputable def loopMixedGraph (r : ℕ) :
    GeneralMixedGraph (Fin (r + 1)) where
  edgeMult e := by classical exact if e.IsDiag then 0 else 1
  arcMult u v := by classical exact if u = v then 1 else 0

/-- `loopMixedGraph r` is a general `(r, 1, 1)`-graph of order `r + 1`. -/
theorem isRZG_loopMixedGraph (r : ℕ) : IsRZG (loopMixedGraph r) r 1 1 := by
  classical
  have hdeg : ∀ v : Fin (r + 1), (loopMixedGraph r).edgeDegree v = r := fun v ↦ by
    have h0 : (loopMixedGraph r).edgeMult s(v, v) = 0 := by simp [loopMixedGraph]
    rw [GeneralMixedGraph.edgeDegree_def, h0, zero_add]
    have hterm : ∀ w : Fin (r + 1),
        (loopMixedGraph r).edgeMult s(v, w) = if w = v then 0 else 1 := fun w ↦ by
      simp only [loopMixedGraph, Sym2.mk_isDiag_iff]
      by_cases h : v = w
      · simp [h]
      · simp [h, ne_comm.mp h]
    simp_rw [hterm]
    exact sum_ite_ne_self r v
  have hout : ∀ v : Fin (r + 1), (loopMixedGraph r).outArcDegree v = 1 := fun v ↦ by
    rw [GeneralMixedGraph.outArcDegree_def]
    have hterm : ∀ w : Fin (r + 1),
        (loopMixedGraph r).arcMult v w = if w = v then 1 else 0 := fun w ↦ by
      by_cases h : v = w <;> simp [loopMixedGraph, h, eq_comm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hin : ∀ v : Fin (r + 1), (loopMixedGraph r).inArcDegree v = 1 := fun v ↦ by
    rw [GeneralMixedGraph.inArcDegree_def]
    have hterm : ∀ u : Fin (r + 1),
        (loopMixedGraph r).arcMult u v = if u = v then 1 else 0 := fun u ↦ by
      by_cases h : u = v <;> simp [loopMixedGraph, h]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hreg : IsGenRegularParams (loopMixedGraph r) r 1 :=
    isGenRegularParams_iff.mpr ⟨⟨0⟩, hdeg, hout, hin⟩
  have heg : (loopMixedGraph r).mixedEgirth = 1 := by
    refine le_antisymm ?_ (GeneralMixedGraph.one_le_mixedEgirth (loopMixedGraph r))
    have hpos : 0 < (loopMixedGraph r).arcMult 0 0 := by simp [loopMixedGraph]
    let c : ArrowWalk (loopMixedGraph r).Step 0 0 := (ArrowWalk.nil 0).cons (.arc ⟨0, hpos⟩)
    have hc : (loopMixedGraph r).IsCycle c := by
      rw [GeneralMixedGraph.isCycle_iff]
      refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
      · simp [c]
      · simp [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
    simpa [c, ArrowWalk.length] using hc.mixedEgirth_le_length
  have hmg : (loopMixedGraph r).mixedGirth = 1 :=
    (GeneralMixedGraph.mixedGirth_eq_iff_mixedEgirth_eq one_ne_zero).mpr heg
  exact isRZG_iff_isGenRegularParams.mpr ⟨hreg, hmg⟩

/-- Explicit general `(r, 1, 2)`-graph on `Fin (r + 1) × ZMod 2`: two undirected copies of
$K_{r+1}$ joined by directed `2`-cycles `(x, 0) ↔ (x, 1)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def digonPrismMixedGraph (r : ℕ) :
    GeneralMixedGraph (Fin (r + 1) × ZMod 2) where
  edgeMult := Sym2.lift ⟨fun u v ↦ by
      classical exact if u.1 ≠ v.1 ∧ u.2 = v.2 then 1 else 0,
    fun u v ↦ by classical simp [eq_comm]⟩
  arcMult u v := by classical exact if u.1 = v.1 ∧ v.2 = u.2 + 1 then 1 else 0

/-- `digonPrismMixedGraph r` is a general `(r, 1, 2)`-graph of order `2 * (r + 1)`. -/
theorem isRZG_digonPrismMixedGraph (r : ℕ) : IsRZG (digonPrismMixedGraph r) r 1 2 := by
  classical
  have hdeg : ∀ v : Fin (r + 1) × ZMod 2, (digonPrismMixedGraph r).edgeDegree v = r := by
    rintro ⟨x, t⟩
    have h0 : (digonPrismMixedGraph r).edgeMult s((x, t), (x, t)) = 0 := by
      simp [digonPrismMixedGraph]
    rw [GeneralMixedGraph.edgeDegree_def, h0, zero_add, Fintype.sum_prod_type]
    have hinner : ∀ y : Fin (r + 1),
        ∑ s : ZMod 2, (digonPrismMixedGraph r).edgeMult s((x, t), (y, s)) =
          if y = x then 0 else 1 := fun y ↦ by
      by_cases hyx : y = x
      · simp [digonPrismMixedGraph, hyx]
      · have hterm : ∀ s : ZMod 2,
            (digonPrismMixedGraph r).edgeMult s((x, t), (y, s)) = if s = t then 1 else 0 :=
          fun s ↦ by
            by_cases hs : s = t
            · simp [digonPrismMixedGraph, ne_comm.mp hyx, hs]
            · have hts : t ≠ s := ne_comm.mp hs
              simp [digonPrismMixedGraph, hs, hts]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
        simp [hyx]
    simp_rw [hinner]
    exact sum_ite_ne_self r x
  have hout : ∀ v : Fin (r + 1) × ZMod 2, (digonPrismMixedGraph r).outArcDegree v = 1 := by
    rintro ⟨x, t⟩
    rw [GeneralMixedGraph.outArcDegree_def]
    have hterm : ∀ w : Fin (r + 1) × ZMod 2,
        (digonPrismMixedGraph r).arcMult (x, t) w = if w = (x, t + 1) then 1 else 0 :=
      fun ⟨y, s⟩ ↦ by
        by_cases hy : (y, s) = (x, t + 1)
        · simp [hy, digonPrismMixedGraph]
        · have hne : ¬ (x = y ∧ s = t + 1) := fun ⟨h1, h2⟩ ↦ hy (Prod.ext h1.symm h2)
          simp only [digonPrismMixedGraph, hne, ↓reduceIte, hy]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hin : ∀ v : Fin (r + 1) × ZMod 2, (digonPrismMixedGraph r).inArcDegree v = 1 := by
    rintro ⟨x, t⟩
    rw [GeneralMixedGraph.inArcDegree_def]
    have hterm : ∀ u : Fin (r + 1) × ZMod 2,
        (digonPrismMixedGraph r).arcMult u (x, t) = if u = (x, t - 1) then 1 else 0 :=
      fun ⟨y, s⟩ ↦ by
        by_cases hu : (y, s) = (x, t - 1)
        · have hts : t = s + 1 := by
            have := congrArg Prod.snd hu
            dsimp only at this
            rw [this]
            ring
          have hyx : y = x := congrArg Prod.fst hu
          simp [digonPrismMixedGraph, hyx, hts]
        · have hne : ¬ (y = x ∧ t = s + 1) := fun ⟨h1, h2⟩ ↦
            hu (Prod.ext h1 (by rw [h2]; ring))
          simp only [digonPrismMixedGraph, hne, ↓reduceIte, hu]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hreg : IsGenRegularParams (digonPrismMixedGraph r) r 1 :=
    isGenRegularParams_iff.mpr ⟨⟨(0, 0)⟩, hdeg, hout, hin⟩
  have heg : (digonPrismMixedGraph r).mixedEgirth = 2 := by
    refine le_antisymm ?_ ?_
    · have h01 : 0 < (digonPrismMixedGraph r).arcMult (0, (0 : ZMod 2)) (0, 1) := by
        simp [digonPrismMixedGraph]
      have h10 : 0 < (digonPrismMixedGraph r).arcMult (0, (1 : ZMod 2)) (0, 0) := by
        simp only [digonPrismMixedGraph, true_and]
        have h2 : ((0 : ZMod 2) = 1 + 1) := by decide
        simp [h2]
      let c : ArrowWalk (digonPrismMixedGraph r).Step (0, (0 : ZMod 2)) (0, 0) :=
        ((ArrowWalk.nil (0, (0 : ZMod 2))).cons (.arc ⟨0, h01⟩)).cons (.arc ⟨0, h10⟩)
      have hc : (digonPrismMixedGraph r).IsCycle c := by
        rw [GeneralMixedGraph.isCycle_iff]
        refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
        · dsimp only [c]
          rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
            List.concat_eq_append, List.concat_eq_append, List.singleton_append,
            List.cons_append, List.tail_cons, List.singleton_append, List.nodup_cons,
            List.mem_singleton]
          have hne : (1 : ZMod 2) ≠ 0 := by decide
          exact ⟨fun heq ↦ hne (congrArg Prod.snd heq), by simp⟩
        · dsimp only [c]
          rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
            List.nil_append, List.singleton_append, List.map_cons, List.map_cons, List.map_nil,
            List.nodup_cons, List.mem_singleton]
          refine ⟨fun heq ↦ ?_, by simp⟩
          simp only [GeneralMixedGraph.stepId_arc, Sum.inr.injEq, Prod.ext_iff] at heq
          exact absurd heq.1.2 (by decide)
      simpa [c, ArrowWalk.length] using hc.mixedEgirth_le_length
    · rw [GeneralMixedGraph.le_mixedEgirth_iff]
      intro v c hc
      cases c with
      | nil => exact (Nat.lt_irrefl 0 hc.pos_length).elim
      | @cons u _ q s =>
        cases q with
        | nil =>
          cases s with
          | edge idx =>
            have hlt : 0 < (digonPrismMixedGraph r).edgeMult s(v, v) :=
              lt_of_le_of_lt (Nat.zero_le _) idx.isLt
            simp [digonPrismMixedGraph] at hlt
          | arc idx =>
            have hlt : 0 < (digonPrismMixedGraph r).arcMult v v :=
              lt_of_le_of_lt (Nat.zero_le _) idx.isLt
            simp only [digonPrismMixedGraph, true_and] at hlt
            split_ifs at hlt with h1
            · have h1z : (1 : ZMod 2) = 0 := by
                have := congrArg (fun x : ZMod 2 ↦ x - v.2) h1
                rw [sub_self, add_sub_cancel_left] at this
                exact this.symm
              exact absurd h1z (by decide)
            · omega
        | @cons w _ q' s' =>
          have h2 : 2 ≤ ArrowWalk.length (ArrowWalk.cons (ArrowWalk.cons q' s') s) := by
            rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
              List.length_append, List.length_append, List.length_singleton,
              List.length_singleton]
            omega
          exact Nat.cast_le.mpr h2
  have hmg : (digonPrismMixedGraph r).mixedGirth = 2 :=
    (GeneralMixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide)).mpr heg
  exact isRZG_iff_isGenRegularParams.mpr ⟨hreg, hmg⟩

/-- Every `(r, 1, g)` with `1 ≤ g` admits at least one general `(r, 1, g)`-graph of finite
order. -/
theorem exists_isRZG_one (r g : ℕ) (hg : 1 ≤ g) :
    ∃ n : ℕ, ExistsRZGOrder r 1 g n := by
  by_cases hg1 : g = 1
  · subst hg1
    have : Nonempty (Fin (r + 1)) := (isRZG_loopMixedGraph r).1
    refine ⟨Fintype.card (Fin (r + 1)), ?_⟩
    exact GeneralMixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype (isRZG_loopMixedGraph r).2
  · by_cases hg2 : g = 2
    · subst hg2
      have : Nonempty (Fin (r + 1) × ZMod 2) := (isRZG_digonPrismMixedGraph r).1
      refine ⟨Fintype.card (Fin (r + 1) × ZMod 2), ?_⟩
      exact GeneralMixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype
        (isRZG_digonPrismMixedGraph r).2
    · have hg3 : 3 ≤ g := by omega
      rw [show (∃ n : ℕ, ExistsRZGOrder r 1 g n) ↔
          ∃ n : ℕ, MixedGraph.ExistsMixedRegularGirthOfOrder 1 r g n from
        exists_congr fun n ↦ existsRZGOrder_one_iff_simple hg3]
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨1 * g, exists_isRZG_of_simpleGraph (m := 1) Nat.one_pos hg3
          (⊥ : SimpleGraph (Fin 1)) (fun v ↦ by simp) (by simp)⟩
      · by_cases hr1 : r = 1
        · subst hr1
          have heg : (g : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 2)).egirth := by
            rw [SimpleGraph.le_egirth]
            intro v c hc
            have h3 := hc.three_le_length
            have hcard := hc.support_nodup.length_le_card
            have hlen : c.support.tail.length = c.length := by
              rw [List.length_tail, SimpleGraph.Walk.length_support]
              omega
            simp only [Fintype.card_fin] at hcard
            omega
          exact ⟨2 * g, exists_isRZG_of_simpleGraph (m := 2) (by decide) hg3
            (⊤ : SimpleGraph (Fin 2)) (fun v ↦ by fin_cases v <;> decide) heg⟩
        · have hr2 : 2 ≤ r := by omega
          obtain ⟨m, hm, _, H, _, hreg, heg⟩ := SimpleGraph.exists_erdos_sachs hr2 hg3
          exact ⟨m * g, exists_isRZG_of_simpleGraph hm hg3 H hreg heg⟩

end PrismExistence

end Papers.arxiv_2206_07153
