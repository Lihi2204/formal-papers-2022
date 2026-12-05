module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.Preliminaries
public import Papers.arxiv_2207_03623.AuxiliaryGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Harary--Nash-Williams Theorems on $L_n(G)$ and $L_2(G)$

This module formalizes under standard Lean axioms the three Harary--Nash-Williams
characterizations relating Eulerian and supereulerian multigraphs `G` to Hamiltonicity of their
auxiliary graphs `L_n(G)` and `L_2(G)`:

1. **Eulerian to Hamiltonian (`hararyNashWilliams_eulerian_to_hamiltonian`)**: if `G` is a
   loopless spanning Eulerian multigraph with a nonempty edge set, then `LnGraph G n` is
   Hamiltonian for every `n ≥ 2` on which `LnVert G n` is finite.
2. **Hamiltonian to Eulerian (`hararyNashWilliams_hamiltonian_to_eulerian`,
   `hararyNashWilliams_hamiltonian_to_eulerian_of`)**: if `G` is a loopless multigraph with no
   isolated vertices and `LnGraph G n` is Hamiltonian for some `n ≥ 3`, then `G` is spanning
   Eulerian (and `hararyNashWilliams_eulerian_iff` gives the equivalence).
3. **Supereulerian iff `L_2(G)` Hamiltonian (`hararyNashWilliams_supereulerian_iff`,
   `hararyNashWilliams_supereulerian_iff_lnGraph_two`)**: a loopless multigraph `G` with no
   isolated vertices and finite `L2Vert G` (equivalently `LnVert G 2`) is supereulerian if and only
   if `L2Graph G` (equivalently `LnGraph G 2`) is Hamiltonian.

## Main declarations

* `Papers.arxiv_2207_03623.hararyNashWilliams_eulerian_to_hamiltonian`: spanning Eulerian with
  `E(G).Nonempty` implies `LnGraph G n` is Hamiltonian for all `n ≥ 2`.
* `Papers.arxiv_2207_03623.hararyNashWilliams_hamiltonian_to_eulerian_of` and
  `Papers.arxiv_2207_03623.hararyNashWilliams_hamiltonian_to_eulerian`: `LnGraph G n`
  Hamiltonian for some `n ≥ 3` implies spanning Eulerian.
* `Papers.arxiv_2207_03623.hararyNashWilliams_eulerian_iff`: spanning Eulerian iff
  `LnGraph G n` is Hamiltonian for `n ≥ 3`.
* `Papers.arxiv_2207_03623.hararyNashWilliams_supereulerian_iff` and
  `Papers.arxiv_2207_03623.hararyNashWilliams_supereulerian_iff_lnGraph_two`: supereulerian iff
  `L2Graph G` (equivalently `LnGraph G 2`) is Hamiltonian.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v1`):

* Section 1 (lines 54--63): Harary--Nash-Williams theorem on `L_n(G)` and `L_2(G)`.

## Formalization Notes

In Section 1 (`main.tex` lines 56--63, `arXiv:2207.03623v1`), the restated Harary--Nash-Williams
theorem omits the standing hypothesis from Harary and Nash-Williams (*Canad. Math. Bull.* 8, 1965,
Prop. 8) that `G` has no isolated vertices (and `E(G)` is nonempty in (1)): under the explicit
definition on line 52 requiring a spanning circuit or Euler trail to contain every vertex of `G`,
the single-vertex edgeless graph `K_1` is spanning Eulerian with empty non-Hamiltonian `L_n(K_1)`,
while `G = K_3 ⊔ K_1` (`hnwIsolatedGraph` in `Counterexamples.lean`) has Hamiltonian
`L_2(G) ≅ C_6` and `L_3(G) ≅ C_9` yet admits no spanning circuit. Adding `(hE : E(G).Nonempty)` in
(1) and `(hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)` in (2)--(3) restores the exact
characterization.
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph Sym2

section Helpers

private theorem isHamiltonian_of_iso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} [DecidableEq V₁] [Fintype V₁] [DecidableEq V₂] [Fintype V₂]
    (e : H₁ ≃g H₂) (hH₁ : H₁.IsHamiltonian) : H₂.IsHamiltonian := by
  by_cases hcard : Fintype.card V₂ = 1
  · exact SimpleGraph.IsHamiltonian.of_card_eq_one hcard
  · have hcard₁ : Fintype.card V₁ ≠ 1 :=
      fun h1 ↦ hcard ((Fintype.card_congr e.toEquiv).symm.trans h1)
    obtain ⟨a, p, hp⟩ := hH₁ hcard₁
    exact (hp.map (f := e.toHom) (RelIso.bijective e)).isHamiltonian

private theorem isHamiltonian_iff_of_iso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} [DecidableEq V₁] [Fintype V₁] [DecidableEq V₂] [Fintype V₂]
    (e : H₁ ≃g H₂) : H₁.IsHamiltonian ↔ H₂.IsHamiltonian :=
  ⟨isHamiltonian_of_iso e, isHamiltonian_of_iso e.symm⟩

private theorem isHamiltonian_of_cyclicList {V : Type*} {H : SimpleGraph V}
    [DecidableEq V] [Fintype V] (L : List V)
    (hnd : L.Nodup) (hmem : ∀ v : V, v ∈ L) (hlen : 3 ≤ L.length)
    (hchain : L.IsChain H.Adj)
    (hwrap : ∀ hne : L ≠ [], H.Adj (L.getLast hne) (L.head hne)) :
    H.IsHamiltonian := by
  have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have : NeZero L.length := ⟨by omega⟩
  let f : Fin L.length → V := fun i ↦ L[i]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), fun v ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
    exact ⟨⟨i, hi⟩, rfl⟩
  let e : Fin L.length ≃ V := Equiv.ofBijective f hf_bij
  have h1 : ((1 : Fin L.length) : ℕ) = 1 := by
    change 1 % L.length = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ i : Fin L.length, H.Adj (e i) (e (i + 1)) := by
    intro i
    change H.Adj L[i.1] L[(i + 1).1]
    by_cases hlt : i.1 + 1 < L.length
    · have hval : (i + 1).1 = i.1 + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      simp only [hval]
      exact List.isChain_iff_getElem.mp hchain i.1 hlt
    · have heq : i.1 + 1 = L.length := by omega
      have hval : (i + 1).1 = 0 := by rw [Fin.val_add, h1, heq, Nat.mod_self]
      have hilast : L[i.1] = L.getLast hLne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : L[0] = L.head hLne := (List.head_eq_getElem hLne).symm
      simp only [hval, hilast, hhead]
      exact hwrap hLne
  have hle : SimpleGraph.cycleGraph L.length ≤ H.comap e := by
    intro i j hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    rcases hij with hsub | hsub
    · have hij1 : i - j = (1 : Fin L.length) := Fin.ext (by rw [hsub, h1])
      rw [eq_add_of_sub_eq hij1, add_comm 1 j]
      exact (hadj_succ j).symm
    · have hji1 : j - i = (1 : Fin L.length) := Fin.ext (by rw [hsub, h1])
      rw [eq_add_of_sub_eq hji1, add_comm 1 i]
      exact hadj_succ i
  exact isHamiltonian_of_iso (SimpleGraph.Iso.comap e H)
    ((SimpleGraph.isHamiltonian_cycleGraph hlen).mono hle)

private theorem isChain_flatMap_of_chain {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop)
    (f : X → List Y) (hf_ne : ∀ x, f x ≠ []) (hf_chain : ∀ x, (f x).IsChain S)
    (hf_join : ∀ x₁ x₂, R x₁ x₂ → S ((f x₁).getLast (hf_ne x₁)) ((f x₂).head (hf_ne x₂))) :
    ∀ {l : List X}, l.IsChain R → (l.flatMap f).IsChain S
  | [], _ => by simp
  | [x], _ => by simpa using hf_chain x
  | x₁ :: x₂ :: xs, hch => by
    have ih := isChain_flatMap_of_chain R S f hf_ne hf_chain hf_join (List.isChain_cons.mp hch).2
    have hrel := (List.isChain_cons_cons.mp hch).1
    refine (hf_chain x₁).append ih fun a ha b hb ↦ ?_
    have hne₂ : (x₂ :: xs).flatMap f ≠ [] := by
      rw [List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (hf_ne x₂) _
    rw [List.getLast?_eq_some_getLast (hf_ne x₁), Option.mem_some_iff] at ha
    change b ∈ ((x₂ :: xs).flatMap f).head? at hb
    rw [List.head?_eq_some_head hne₂, Option.mem_some_iff] at hb
    have hhead : ((x₂ :: xs).flatMap f).head hne₂ = (f x₂).head (hf_ne x₂) := by
      simp [List.flatMap_cons, List.head_append_of_ne_nil (hf_ne x₂)]
    rw [← ha, ← hb, hhead]
    exact hf_join x₁ x₂ hrel

private structure WalkDart {α β : Type*} (G : Graph α β) where
  fst : α
  snd : α
  edge : E(G)
  isLink : G.IsLink edge.1 fst snd

private def walkDarts {α β : Type*} {G : Graph α β} :
    {u v : α} → G.Walk u v → List (WalkDart G)
  | _, _, .nil => []
  | u, _, .cons (y := y) e h q => ⟨u, y, ⟨e, h.edge_mem⟩, h⟩ :: walkDarts q

private theorem walkDarts_map_edge_val {α β : Type*} {G : Graph α β} {u v : α}
    (p : G.Walk u v) : (walkDarts p).map (fun d ↦ d.edge.1) = p.edges := by
  induction p with
  | nil => simp [walkDarts]
  | cons _ _ _ ih => simp [walkDarts, ih]

private theorem walkDarts_length {α β : Type*} {G : Graph α β} {u v : α}
    (p : G.Walk u v) : (walkDarts p).length = p.length := by
  rw [← List.length_map (fun d : WalkDart G ↦ d.edge.1), walkDarts_map_edge_val, p.length_edges]

private theorem walkDarts_isChain {α β : Type*} {G : Graph α β} {u v : α}
    (p : G.Walk u v) : (walkDarts p).IsChain (fun d₁ d₂ ↦ d₁.snd = d₂.fst) := by
  induction p with
  | nil => simp [walkDarts]
  | cons e h q ih =>
    cases q with
    | nil => simp [walkDarts]
    | cons f hf q' =>
      rw [walkDarts, List.isChain_cons]
      refine ⟨fun d hd ↦ ?_, ih⟩
      simp only [walkDarts, List.head?_cons, Option.mem_some_iff] at hd
      subst hd; rfl

private theorem walkDarts_head_fst {α β : Type*} {G : Graph α β} {u v : α}
    {p : G.Walk u v} (hne : walkDarts p ≠ []) : ((walkDarts p).head hne).fst = u := by
  cases p with | nil => exact (hne rfl).elim | cons _ _ _ => rfl

private theorem walkDarts_getLast_snd {α β : Type*} {G : Graph α β} {u v : α}
    {p : G.Walk u v} (hne : walkDarts p ≠ []) : ((walkDarts p).getLast hne).snd = v := by
  induction p with
  | nil => exact (hne rfl).elim
  | cons e h q ih =>
    cases q with
    | nil => simp [walkDarts]
    | cons f hf q' =>
      have hq : walkDarts (.cons f hf q') ≠ [] := by simp [walkDarts]
      simpa [walkDarts, List.getLast_cons hq] using ih hq

private theorem mem_support_imp_walkDarts_fst_or_eq {α β : Type*} {G : Graph α β} {u v : α}
    (p : G.Walk u v) {x : α} (hx : x ∈ p.support) :
    (∃ d ∈ walkDarts p, d.fst = x) ∨ x = v := by
  induction p with
  | nil =>
    simp only [Graph.Walk.support_nil, List.mem_singleton] at hx; exact Or.inr hx
  | cons e h q ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact Or.inl ⟨⟨_, _, ⟨e, h.edge_mem⟩, h⟩, by simp [walkDarts], rfl⟩
    · rcases ih hxq with ⟨d, hd, hdx⟩ | hxv
      · exact Or.inl ⟨d, by simp [walkDarts, hd], hdx⟩
      · exact Or.inr hxv

private theorem two_le_length_of_closed_trail_of_nonempty {α β : Type*} {G : Graph α β}
    [G.Loopless] {u : α} {p : G.Walk u u}
    (hne : E(G).Nonempty) (hall : ∀ e ∈ E(G), e ∈ p.edges) : 2 ≤ p.length := by
  cases p with
  | nil => obtain ⟨e, he⟩ := hne; have hm := hall e he; simp at hm
  | cons e h q =>
    cases q with | nil => exact (G.not_isLoopAt e u h).elim | cons _ _ _ => simp

private theorem lnGraph_adj_of_fst_eq_edge_ne {α β : Type*} (G : Graph α β) (n : ℕ)
    {u v : L2Vert G} (hfst : u.fst = v.fst) (hedge : u.edge ≠ v.edge) :
    (LnGraph G n).Adj (.inl u) (.inl v) := by
  rw [lnGraph_adj_inl_inl]; exact Or.inl ⟨hfst, hedge⟩

private theorem l2Graph_adj_of_fst_eq_edge_ne {α β : Type*} (G : Graph α β)
    {u v : L2Vert G} (hfst : u.fst = v.fst) (hedge : u.edge ≠ v.edge) :
    (L2Graph G).Adj u v := by
  rw [l2Graph_adj]; exact Or.inl ⟨hfst, hedge⟩

end Helpers

section EulerianToHamiltonian

private noncomputable def dartMidVerts {α β : Type*} (G : Graph α β) (n : ℕ)
    (d : WalkDart G) : List (LnVert G n) :=
  (List.finRange (n - 2)).map fun i ↦ by
    classical
    exact if d.fst = (edgeEndsPair G d.edge).1 then .inr (d.edge, i)
    else .inr (d.edge, ⟨n - 3 - i.1, by omega⟩)

private noncomputable def dartLnPath {α β : Type*} (G : Graph α β) (n : ℕ)
    (d : WalkDart G) : List (LnVert G n) :=
  .inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ ::
    (dartMidVerts G n d ++ [.inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩])

private theorem dartLnPath_ne_nil {α β : Type*} (G : Graph α β) (n : ℕ) (d : WalkDart G) :
    dartLnPath G n d ≠ [] := by simp [dartLnPath]

private theorem dartLnPath_length {α β : Type*} (G : Graph α β) {n : ℕ} (hn : 2 ≤ n)
    (d : WalkDart G) : (dartLnPath G n d).length = n := by
  simp [dartLnPath, dartMidVerts]; omega

private theorem dartLnPath_head {α β : Type*} (G : Graph α β) (n : ℕ) (d : WalkDart G) :
    (dartLnPath G n d).head (dartLnPath_ne_nil G n d) =
      .inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ := rfl

private theorem dartLnPath_getLast {α β : Type*} (G : Graph α β) (n : ℕ) (d : WalkDart G) :
    (dartLnPath G n d).getLast (dartLnPath_ne_nil G n d) =
      .inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩ := by simp [dartLnPath]

private def lnVertEdge {α β : Type*} {G : Graph α β} {n : ℕ} : LnVert G n → β
  | .inl u => u.edge
  | .inr (e, _) => e.1

private theorem dartLnPath_lnVertEdge {α β : Type*} (G : Graph α β) (n : ℕ) (d : WalkDart G)
    {w : LnVert G n} (hw : w ∈ dartLnPath G n d) : lnVertEdge w = d.edge.1 := by
  classical
  simp only [dartLnPath, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, dartMidVerts, List.mem_map] at hw
  rcases hw with rfl | ⟨i, _, hi⟩ | rfl
  · rfl
  · rw [← hi]; split_ifs <;> rfl
  · rfl

private theorem dartLnPath_nodup {α β : Type*} (G : Graph α β) [G.Loopless] (n : ℕ)
    (d : WalkDart G) : (dartLnPath G n d).Nodup := by
  classical
  have hne : d.fst ≠ d.snd := d.isLink.ne
  rw [dartLnPath, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton, dartMidVerts, List.mem_map, not_or]
    exact ⟨fun ⟨_, _, hi⟩ ↦ (by split_ifs at hi),
      fun heq ↦ hne (congrArg L2Vert.fst (Sum.inl.inj heq))⟩
  · rw [List.nodup_append]
    refine ⟨List.Nodup.map (fun i j hij ↦ ?_) (List.nodup_finRange _),
        List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
    · split_ifs at hij with h
      · exact (Prod.mk.inj (Sum.inr.inj hij)).2
      · have hfin : (⟨n - 3 - i.1, by omega⟩ : Fin (n - 2)) = ⟨n - 3 - j.1, by omega⟩ :=
          (Prod.mk.inj (Sum.inr.inj hij)).2
        exact Fin.ext (by have hval := congrArg Fin.val hfin; dsimp at hval; omega)
    · rw [List.mem_singleton] at hb; subst heq hb
      rw [dartMidVerts, List.mem_map] at ha
      obtain ⟨i, _, hi⟩ := ha; split_ifs at hi

private theorem dartLnPath_isChain {α β : Type*} (G : Graph α β) [G.Loopless] {n : ℕ}
    (hn : 2 ≤ n) (d : WalkDart G) : (dartLnPath G n d).IsChain (LnGraph G n).Adj := by
  classical
  have hne : d.fst ≠ d.snd := d.isLink.ne
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hm : dartMidVerts G 2 d = [] := by simp [dartMidVerts]
    rw [dartLnPath, hm, List.nil_append, List.isChain_cons_cons, lnGraph_adj_inl_inl]
    exact ⟨Or.inr ⟨rfl, hne, rfl⟩, List.isChain_singleton _⟩
  · have hpos : 0 < n - 2 := by omega
    let m := dartMidVerts G n d
    have hm_len : m.length = n - 2 := by simp [m, dartMidVerts]
    have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlink_ends := d.isLink.eq_and_eq_or_eq_and_eq (edgeEndsPair_isLink G d.edge)
    have hm_chain : m.IsChain (LnGraph G n).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj; rw [hm_len] at hj
      simp only [m, dartMidVerts, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnGraph_adj_inr_inr]
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (by dsimp; omega)⟩
    have hhead_adj : (LnGraph G n).Adj (.inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩)
        (m.head hm_ne) := by
      rw [List.head_eq_getElem hm_ne]
      simp only [m, dartMidVerts, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnGraph_adj_inl_inr]
      · exact ⟨rfl, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨(hlink_ends.resolve_left (fun h ↦ h1 h.1)).1, by dsimp; omega⟩⟩
    have hlast_adj : (LnGraph G n).Adj (m.getLast hm_ne)
        (.inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩) := by
      rw [List.getLast_eq_getElem hm_ne]
      simp only [m, dartMidVerts, List.length_map, List.length_finRange, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnGraph_adj_inr_inl]
      · refine ⟨rfl, Or.inr ⟨?_, by dsimp; omega⟩⟩
        exact (hlink_ends.resolve_right (fun h ↦ (edgeEndsPair_ne G d.edge) (h1.symm.trans h.1))).2
      · exact ⟨rfl, Or.inl ⟨(hlink_ends.resolve_left (fun h ↦ h1 h.1)).2, by dsimp; omega⟩⟩
    change List.IsChain (LnGraph G n).Adj (.inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ :: (m ++ [_]))
    rw [List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, hm_chain.append (List.isChain_singleton _) ?_⟩
    · rw [List.head?_append_of_ne_nil _ hm_ne, List.head?_eq_some_head hm_ne,
        Option.mem_some_iff] at hy
      exact hy ▸ hhead_adj
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hm_ne, Option.mem_some_iff] at hx
      rw [List.head?_singleton, Option.mem_some_iff] at hy
      subst hx hy; exact hlast_adj

private theorem mem_dartLnPath_of_edge_eq {α β : Type*} (G : Graph α β) {n : ℕ} (hn : 2 ≤ n)
    (d : WalkDart G) (w : LnVert G n) (hw : lnVertEdge w = d.edge.1) : w ∈ dartLnPath G n d := by
  classical
  cases w with
  | inl u =>
    have heq : u.edge = d.edge.1 := hw
    have huinc : G.Inc d.edge.1 u.fst := heq ▸ u.inc
    rw [dartLnPath, List.mem_cons]
    rcases huinc.eq_or_eq_of_isLink d.isLink with h1 | h2
    · exact Or.inl (congrArg Sum.inl (L2Vert.ext h1 heq))
    · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr
        (congrArg Sum.inl (L2Vert.ext h2 heq)))))
  | inr p =>
    rcases p with ⟨e, i⟩
    have he : e = d.edge := Subtype.ext hw; subst he
    rw [dartLnPath, List.mem_cons]
    refine Or.inr (List.mem_append.mpr (Or.inl ?_))
    rw [dartMidVerts, List.mem_map]
    by_cases h1 : d.fst = (edgeEndsPair G d.edge).1
    · refine ⟨i, List.mem_finRange i, ?_⟩
      split_ifs; rfl
    · refine ⟨⟨n - 3 - i.1, by omega⟩, List.mem_finRange _, ?_⟩
      split_ifs
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))

/-- **Harary--Nash-Williams Theorem (Forward Direction)**: if a loopless multigraph `G` with a
nonempty edge set is spanning Eulerian, then `LnGraph G n` is Hamiltonian for every `n ≥ 2` on
which `LnVert G n` is finite. -/
theorem hararyNashWilliams_eulerian_to_hamiltonian
    {α β : Type*} (G : Graph α β) [G.Loopless] (hE : E(G).Nonempty)
    (hEul : IsSpanningEulerian G) (n : ℕ) (hn : 2 ≤ n)
    [DecidableEq (LnVert G n)] [Fintype (LnVert G n)] :
    (LnGraph G n).IsHamiltonian := by
  classical
  rw [isSpanningEulerian_def] at hEul
  obtain ⟨_, _, p, hp_eul, _⟩ := hEul
  rw [Graph.Walk.isEulerianTrail_def] at hp_eul
  obtain ⟨hp_trail, hp_edges⟩ := hp_eul
  have hp_len2 : 2 ≤ p.length :=
    two_le_length_of_closed_trail_of_nonempty hE (fun e he ↦ hp_edges he)
  let ds := walkDarts p
  have hds_len : ds.length = p.length := walkDarts_length p
  have hds_ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hds_nodup : (ds.map (fun d ↦ d.edge)).Nodup := by
    have hmap : (ds.map (fun d ↦ d.edge)).map Subtype.val = p.edges := by
      rw [List.map_map]; exact walkDarts_map_edge_val p
    exact List.Nodup.of_map Subtype.val (hmap ▸ ((Graph.Walk.isTrail_def p).mp hp_trail))
  have hds_pw : ds.Pairwise (fun d₁ d₂ ↦ d₁.edge ≠ d₂.edge) := List.pairwise_map.mp hds_nodup
  have hds_chain2 : ds.IsChain (fun d₁ d₂ ↦ d₁.snd = d₂.fst ∧ d₁.edge ≠ d₂.edge) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact ⟨List.isChain_iff_getElem.mp (walkDarts_isChain p) i hi,
      List.pairwise_iff_getElem.mp hds_pw i (i + 1) (by omega) (by omega) (by omega)⟩
  let L : List (LnVert G n) := ds.flatMap (dartLnPath G n)
  have hL_nodup : L.Nodup := by
    change (ds.map (dartLnPath G n)).flatten.Nodup
    rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rw [List.mem_map] at hl; obtain ⟨d, _, rfl⟩ := hl; exact dartLnPath_nodup G n d
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {d₁ d₂} hne x hx₁ hx₂ ↦ ?_) hds_pw
      exact hne (Subtype.ext ((dartLnPath_lnVertEdge G n d₁ hx₁).symm.trans
        (dartLnPath_lnVertEdge G n d₂ hx₂)))
  have hL_mem : ∀ v : LnVert G n, v ∈ L := by
    intro v
    have he_mem : lnVertEdge v ∈ E(G) := by
      cases v with | inl u => exact u.edge_mem | inr p => exact p.1.2
    have he_p : lnVertEdge v ∈ p.edges := hp_edges he_mem
    rw [← walkDarts_map_edge_val p, List.mem_map] at he_p
    obtain ⟨d, hd, hed⟩ := he_p
    exact List.mem_flatMap.mpr ⟨d, hd, mem_dartLnPath_of_edge_eq G hn d v hed.symm⟩
  have hL_len : 3 ≤ L.length := by
    have hflat : L.length = (ds.map (fun d ↦ (dartLnPath G n d).length)).sum := by
      simp [L, List.length_flatMap]
    have hconst : ds.map (fun d ↦ (dartLnPath G n d).length) = List.replicate ds.length n := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp [dartLnPath_length G hn]
    rw [hflat, hconst, List.sum_replicate, smul_eq_mul, hds_len]
    exact le_trans (by omega : 3 ≤ 2 * 2) (Nat.mul_le_mul hp_len2 hn)
  have hL_chain : L.IsChain (LnGraph G n).Adj := by
    refine isChain_flatMap_of_chain _ _ (dartLnPath G n) (dartLnPath_ne_nil G n)
      (dartLnPath_isChain G hn) (fun d₁ d₂ hrel ↦ ?_) hds_chain2
    rw [dartLnPath_getLast, dartLnPath_head]
    exact lnGraph_adj_of_fst_eq_edge_ne G n hrel.1 (fun heq ↦ hrel.2 (Subtype.ext heq))
  have hL_wrap : ∀ hne : L ≠ [], (LnGraph G n).Adj (L.getLast hne) (L.head hne) := by
    intro hne
    have hhd : L.head hne = (dartLnPath G n (ds.head hds_ne)).head (dartLnPath_ne_nil G n _) :=
      DynamicHWalk.head_flatMap_of_ne_nil (dartLnPath G n) ds hds_ne
        (fun d _ ↦ dartLnPath_ne_nil G n d)
    have hlt : L.getLast hne =
        (dartLnPath G n (ds.getLast hds_ne)).getLast (dartLnPath_ne_nil G n _) :=
      DynamicHWalk.getLast_flatMap_of_ne_nil (dartLnPath G n) ds hds_ne
        (fun d _ ↦ dartLnPath_ne_nil G n d)
    rw [hlt, hhd, dartLnPath_getLast, dartLnPath_head]
    have hfst : (ds.getLast hds_ne).snd = (ds.head hds_ne).fst :=
      (walkDarts_getLast_snd hds_ne).trans (walkDarts_head_fst hds_ne).symm
    have hedge : (ds.getLast hds_ne).edge ≠ (ds.head hds_ne).edge := by
      have h0 : ds.head hds_ne = ds[0] := List.head_eq_getElem hds_ne
      have hl : ds.getLast hds_ne = ds[ds.length - 1] := List.getLast_eq_getElem hds_ne
      rw [hl, h0]
      exact (List.pairwise_iff_getElem.mp hds_pw 0 (ds.length - 1)
        (by omega) (by omega) (by omega)).symm
    exact lnGraph_adj_of_fst_eq_edge_ne G n hfst (fun heq ↦ hedge (Subtype.ext heq))
  exact isHamiltonian_of_cyclicList L hL_nodup hL_mem hL_len hL_chain hL_wrap

end EulerianToHamiltonian

section HamiltonianToEulerian

private theorem prevVert_zero {α β : Type*} (G : Graph α β) (n : ℕ) (hn : 3 ≤ n) (e : E(G)) :
    prevVert G n e ⟨0, by omega⟩ =
      .inl ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩ := by
  rw [prevVert_def]; simp

private theorem prevVert_succ {α β : Type*} (G : Graph α β) (n : ℕ) (e : E(G))
    (j : ℕ) (hj : j + 1 < n - 2) :
    prevVert G n e ⟨j + 1, hj⟩ = .inr (e, ⟨j, by omega⟩) := by
  rw [prevVert_def]; simp

private theorem nextVert_last {α β : Type*} (G : Graph α β) (n : ℕ) (hn : 3 ≤ n) (e : E(G)) :
    nextVert G n e ⟨n - 3, by omega⟩ =
      .inl ⟨(edgeEndsPair G e).2, e.1, (edgeEndsPair_isLink G e).inc_right⟩ := by
  rw [nextVert_def]
  have h : n - 3 + 1 = n - 2 := by omega
  simp [h]

private theorem nextVert_lt {α β : Type*} (G : Graph α β) (n : ℕ) (e : E(G))
    (j : ℕ) (hj : j + 1 < n - 2) :
    nextVert G n e ⟨j, by omega⟩ = .inr (e, ⟨j + 1, hj⟩) := by
  rw [nextVert_def]
  have h : j + 1 ≠ n - 2 := by omega
  simp [h]

private noncomputable def midEnd {α β : Type*} (G : Graph α β) (n : ℕ) (hn : 3 ≤ n)
    (u : L2Vert G) : LnVert G n := by
  classical
  exact let e : E(G) := ⟨u.edge, u.edge_mem⟩
  if u.fst = (edgeEndsPair G e).1 then .inr (e, ⟨0, by omega⟩)
  else .inr (e, ⟨n - 3, by omega⟩)

private theorem midEnd_eq_prev_or_next {α β : Type*} (G : Graph α β) (n : ℕ) (hn : 3 ≤ n)
    (u : L2Vert G) :
    let e : E(G) := ⟨u.edge, u.edge_mem⟩
    (u.fst = (edgeEndsPair G e).1 ∧ midEnd G n hn u = .inr (e, ⟨0, by omega⟩) ∧
      prevVert G n e ⟨0, by omega⟩ = .inl u) ∨
    (u.fst ≠ (edgeEndsPair G e).1 ∧ midEnd G n hn u = .inr (e, ⟨n - 3, by omega⟩) ∧
      nextVert G n e ⟨n - 3, by omega⟩ = .inl u) := by
  classical
  by_cases h1 : u.fst = (edgeEndsPair G ⟨u.edge, u.edge_mem⟩).1
  · refine Or.inl ⟨h1, ?_, ?_⟩
    · simp only [midEnd]; split_ifs; rfl
    · rw [prevVert_zero G n hn, Sum.inl.injEq]; exact L2Vert.ext h1.symm rfl
  · refine Or.inr ⟨h1, ?_, ?_⟩
    · simp only [midEnd]; split_ifs; rfl
    · have h2 : u.fst = (edgeEndsPair G ⟨u.edge, u.edge_mem⟩).2 :=
        (edgeEndsPair_eq_or_eq u).resolve_left h1
      rw [nextVert_last G n hn, Sum.inl.injEq]; exact L2Vert.ext h2.symm rfl

private theorem neighborSet_toSubgraph_inr_eq {α β : Type*} (G : Graph α β) [G.Loopless]
    {n : ℕ} [DecidableEq (LnVert G n)] {a : LnVert G n} {C : (LnGraph G n).Walk a a}
    (hC : C.IsHamiltonianCycle) (e : E(G)) (i : Fin (n - 2)) :
    C.toSubgraph.neighborSet (.inr (e, i)) = (LnGraph G n).neighborSet (.inr (e, i)) := by
  classical
  have hsub : C.toSubgraph.neighborSet (.inr (e, i)) ⊆ (LnGraph G n).neighborSet (.inr (e, i)) :=
    fun _ hw ↦ C.toSubgraph.adj_sub hw
  have hfin : ((LnGraph G n).neighborSet (.inr (e, i))).Finite := by
    rw [lnGraph_neighborSet_inr]; exact Set.toFinite _
  have h1 : (C.toSubgraph.neighborSet (.inr (e, i))).ncard = 2 :=
    hC.isCycle.ncard_neighborSet_toSubgraph_eq_two (hC.mem_support _)
  have h2 : ((LnGraph G n).neighborSet (.inr (e, i))).ncard = 2 :=
    ncard_lnGraph_neighborSet_inr_eq_two G n e i
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) hfin

private theorem toSubgraph_adj_midEnd {α β : Type*} (G : Graph α β) [G.Loopless] {n : ℕ}
    (hn : 3 ≤ n) [DecidableEq (LnVert G n)] {a : LnVert G n} {C : (LnGraph G n).Walk a a}
    (hC : C.IsHamiltonianCycle) (u : L2Vert G) : C.toSubgraph.Adj (.inl u) (midEnd G n hn u) := by
  rcases midEnd_eq_prev_or_next G n hn u with ⟨_, hmid, hprev⟩ | ⟨_, hmid, hnext⟩
  · rw [hmid, SimpleGraph.Subgraph.adj_comm, ← hprev, ← SimpleGraph.Subgraph.mem_neighborSet,
      neighborSet_toSubgraph_inr_eq G hC, SimpleGraph.mem_neighborSet]
    exact lnGraph_adj_prevVert G n ⟨u.edge, u.edge_mem⟩ ⟨0, by omega⟩
  · rw [hmid, SimpleGraph.Subgraph.adj_comm, ← hnext, ← SimpleGraph.Subgraph.mem_neighborSet,
      neighborSet_toSubgraph_inr_eq G hC, SimpleGraph.mem_neighborSet]
    exact lnGraph_adj_nextVert G n ⟨u.edge, u.edge_mem⟩ ⟨n - 3, by omega⟩

private theorem walk_getVert_eq_of_toSubgraph_neighbor_ne {V : Type*}
    {H : SimpleGraph V} {a : V} {C : H.Walk a a} (hC : C.IsCycle) {s : ℕ} (hs0 : 0 < s)
    (hslt : s < C.length) {x y : V} (hy : C.toSubgraph.Adj (C.getVert s) y) (hne : x ≠ y)
    (hprev : C.getVert (s - 1) = x) :
    C.getVert (s + 1) = y := by
  have hy_mem : y ∈ C.toSubgraph.neighborSet (C.getVert s) := hy
  rw [hC.neighborSet_toSubgraph_internal (Nat.ne_of_gt hs0) hslt,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
  exact hy_mem.elim (fun heq ↦ (hne (hprev.symm.trans heq.symm)).elim) Eq.symm

private theorem block_traversal {α β : Type*} (G : Graph α β) [G.Loopless] {n : ℕ}
    (hn : 3 ≤ n) [DecidableEq (LnVert G n)] {u₀ : L2Vert G}
    {C : (LnGraph G n).Walk (.inl u₀) (.inl u₀)} (hC : C.IsHamiltonianCycle)
    {t₀ : ℕ} (ht₀ : t₀ + n ≤ C.length) {u : L2Vert G} (hu : C.getVert t₀ = .inl u)
    (hmid : C.getVert (t₀ + 1) = midEnd G n hn u) :
    ∃ v : L2Vert G,
      C.getVert (t₀ + n - 1) = .inl v ∧
      G.IsLink u.edge u.fst v.fst ∧
      C.getVert (t₀ + n - 2) = midEnd G n hn v ∧
      (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ n - 2 ∧
        C.getVert (t₀ + idx) = .inr (⟨u.edge, u.edge_mem⟩, ⟨0, by omega⟩)) ∧
      (∃ u' : L2Vert G,
        C.getVert (t₀ + n) = .inl u' ∧ v.fst = u'.fst ∧
        (t₀ + n < C.length → C.getVert (t₀ + n + 1) = midEnd G n hn u')) := by
  classical
  let e : E(G) := ⟨u.edge, u.edge_mem⟩
  have hmid_step : ∀ {s : ℕ} (hs0 : 0 < s) (hslt : s < C.length)
      {i : Fin (n - 2)} (hget : C.getVert s = .inr (e, i)),
      (C.getVert (s - 1) = prevVert G n e i → C.getVert (s + 1) = nextVert G n e i) ∧
      (C.getVert (s - 1) = nextVert G n e i → C.getVert (s + 1) = prevVert G n e i) := by
    intro s hs0 hslt i hget
    have hadj_p : C.toSubgraph.Adj (C.getVert s) (prevVert G n e i) := by
      rw [hget, ← SimpleGraph.Subgraph.mem_neighborSet, neighborSet_toSubgraph_inr_eq G hC,
        SimpleGraph.mem_neighborSet]
      exact lnGraph_adj_prevVert G n e i
    have hadj_n : C.toSubgraph.Adj (C.getVert s) (nextVert G n e i) := by
      rw [hget, ← SimpleGraph.Subgraph.mem_neighborSet, neighborSet_toSubgraph_inr_eq G hC,
        SimpleGraph.mem_neighborSet]
      exact lnGraph_adj_nextVert G n e i
    have hne := prevVert_ne_nextVert G n e i
    exact ⟨walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle hs0 hslt hadj_n hne,
      walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle hs0 hslt hadj_p hne.symm⟩
  have hv_block : ∃ v : L2Vert G,
      C.getVert (t₀ + n - 1) = .inl v ∧
      G.IsLink u.edge u.fst v.fst ∧
      C.getVert (t₀ + n - 2) = midEnd G n hn v ∧
      (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ n - 2 ∧
        C.getVert (t₀ + idx) = .inr (e, ⟨0, by omega⟩)) := by
    rcases midEnd_eq_prev_or_next G n hn u with ⟨h1, hmid_eq, hprev0⟩ | ⟨h1, hmid_eq, hnext0⟩
    · have hind : ∀ j (hj : j < n - 2), C.getVert (t₀ + 1 + j) = .inr (e, ⟨j, hj⟩) := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj
          rcases j with _ | j'
          · simpa [hmid_eq] using hmid
          · have hj' : j' < n - 2 := by omega
            have hs0 : 0 < t₀ + 1 + j' := by omega
            have hslt : t₀ + 1 + j' < C.length := by omega
            have hprev_eq : C.getVert (t₀ + 1 + j' - 1) = prevVert G n e ⟨j', hj'⟩ := by
              rcases j' with _ | j''
              · simpa [hu] using hprev0.symm
              · rw [show t₀ + 1 + (j'' + 1) - 1 = t₀ + 1 + j'' by omega,
                  ih j'' (by omega) (by omega), prevVert_succ]
            rw [show t₀ + 1 + (j' + 1) = t₀ + 1 + j' + 1 by omega,
              (hmid_step hs0 hslt (ih j' (by omega) hj')).1 hprev_eq, nextVert_lt G n e j' hj]
      let v : L2Vert G := ⟨(edgeEndsPair G e).2, e.1, (edgeEndsPair_isLink G e).inc_right⟩
      have hlast_s : C.getVert (t₀ + n - 2) = .inr (e, ⟨n - 3, by omega⟩) := by
        rw [show t₀ + n - 2 = t₀ + 1 + (n - 3) by omega]
        exact hind (n - 3) (by omega)
      have hget_end : C.getVert (t₀ + n - 1) = .inl v := by
        have hs0 : 0 < t₀ + n - 2 := by omega
        have hslt : t₀ + n - 2 < C.length := by omega
        have hprev_eq : C.getVert (t₀ + n - 2 - 1) = prevVert G n e ⟨n - 3, by omega⟩ := by
          by_cases hn3 : n = 3
          · subst hn3
            rw [show t₀ + 3 - 2 - 1 = t₀ by omega, hu]; simpa using hprev0.symm
          · have hm : n - 4 < n - 2 := by omega
            have hsucc : (⟨n - 3, by omega⟩ : Fin (n - 2)) = ⟨(n - 4) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [show t₀ + n - 2 - 1 = t₀ + 1 + (n - 4) by omega, hind (n - 4) hm, hsucc,
              prevVert_succ]
        rw [show t₀ + n - 1 = t₀ + n - 2 + 1 by omega,
          (hmid_step hs0 hslt hlast_s).1 hprev_eq, nextVert_last G n hn e]
      have hmid_v : midEnd G n hn v = .inr (e, ⟨n - 3, by omega⟩) := by
        simp only [midEnd]
        split_ifs with h
        · exact ((edgeEndsPair_ne G e).symm h).elim
        · rfl
      refine ⟨v, hget_end, h1 ▸ edgeEndsPair_isLink G e, hlast_s.trans hmid_v.symm,
        ⟨1, le_rfl, by omega, by simpa [hmid_eq] using hmid⟩⟩
    · have hind : ∀ j (hj : j < n - 2),
          C.getVert (t₀ + 1 + j) = .inr (e, ⟨n - 3 - j, by omega⟩) := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj
          rcases j with _ | j'
          · simpa [hmid_eq] using hmid
          · have hj' : j' < n - 2 := by omega
            have hs0 : 0 < t₀ + 1 + j' := by omega
            have hslt : t₀ + 1 + j' < C.length := by omega
            have hnext_eq : C.getVert (t₀ + 1 + j' - 1) =
                nextVert G n e ⟨n - 3 - j', by omega⟩ := by
              rcases j' with _ | j''
              · rw [show t₀ + 1 + 0 - 1 = t₀ by omega, hu]; simpa using hnext0.symm
              · have hlt : (n - 3 - (j'' + 1)) + 1 < n - 2 := by omega
                have hfin : (⟨n - 3 - (j'' + 1) + 1, hlt⟩ : Fin (n - 2)) =
                    ⟨n - 3 - j'', by omega⟩ := Fin.ext (by dsimp; omega)
                rw [show t₀ + 1 + (j'' + 1) - 1 = t₀ + 1 + j'' by omega,
                  ih j'' (by omega) (by omega), nextVert_lt G n e (n - 3 - (j'' + 1)) hlt, hfin]
            have hsucc : (⟨n - 3 - j', by omega⟩ : Fin (n - 2)) =
                ⟨(n - 3 - (j' + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hprev_eq := (hmid_step hs0 hslt (ih j' (by omega) hj')).2 hnext_eq
            rw [hsucc, prevVert_succ] at hprev_eq
            rw [show t₀ + 1 + (j' + 1) = t₀ + 1 + j' + 1 by omega, hprev_eq]
      let v : L2Vert G := ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩
      have hlast_s : C.getVert (t₀ + n - 2) = .inr (e, ⟨0, by omega⟩) := by
        rw [show t₀ + n - 2 = t₀ + 1 + (n - 3) by omega]
        simpa [Nat.sub_self] using hind (n - 3) (by omega)
      have hget_end : C.getVert (t₀ + n - 1) = .inl v := by
        have hs0 : 0 < t₀ + n - 2 := by omega
        have hslt : t₀ + n - 2 < C.length := by omega
        have hnext_eq : C.getVert (t₀ + n - 2 - 1) = nextVert G n e ⟨0, by omega⟩ := by
          by_cases hn3 : n = 3
          · subst hn3
            rw [show t₀ + 3 - 2 - 1 = t₀ by omega, hu]; simpa using hnext0.symm
          · have hm : n - 4 < n - 2 := by omega
            have hfin : (⟨n - 3 - (n - 4), by omega⟩ : Fin (n - 2)) = ⟨0 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [show t₀ + n - 2 - 1 = t₀ + 1 + (n - 4) by omega, hind (n - 4) hm, hfin,
              nextVert_lt G n e 0 (by omega)]
        rw [show t₀ + n - 1 = t₀ + n - 2 + 1 by omega,
          (hmid_step hs0 hslt hlast_s).2 hnext_eq, prevVert_zero G n hn e]
      have hmid_v : midEnd G n hn v = .inr (e, ⟨0, by omega⟩) := by
        simp only [midEnd]
        split_ifs with h
        · rfl
        · exact (h rfl).elim
      refine ⟨v, hget_end,
        (edgeEndsPair_eq_or_eq u).resolve_left h1 ▸ (edgeEndsPair_isLink G e).symm,
        hlast_s.trans hmid_v.symm,
        ⟨n - 2, by omega, le_rfl, by rw [← Nat.add_sub_assoc (by omega : 2 ≤ n)]; exact hlast_s⟩⟩
  obtain ⟨v, hv_end, hv_link, hmid_v, hidx⟩ := hv_block
  refine ⟨v, hv_end, hv_link, hmid_v, hidx, ?_⟩
  have htn_ne_mid : C.getVert (t₀ + n) ≠ midEnd G n hn v := by
    by_cases hlt : t₀ + n < C.length
    · have hne := (hC.isCycle.getVert_sub_one_ne_getVert_add_one (i := t₀ + n - 1) (by omega)).symm
      rw [show t₀ + n - 1 + 1 = t₀ + n by omega,
        show t₀ + n - 1 - 1 = t₀ + n - 2 by omega, hmid_v] at hne
      exact hne
    · rw [show t₀ + n = C.length by omega, C.getVert_length]
      rcases midEnd_eq_prev_or_next G n hn v with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;>
        · rw [hm]; exact Sum.inl_ne_inr
  have hadj_next : (LnGraph G n).Adj (.inl v) (C.getVert (t₀ + n)) := by
    have ha := (C.toSubgraph_adj_getVert (i := t₀ + n - 1) (by omega)).adj_sub
    rwa [hv_end, show t₀ + n - 1 + 1 = t₀ + n by omega] at ha
  cases hnext_vert : C.getVert (t₀ + n) with
  | inr p =>
    rcases p with ⟨g, j⟩
    rw [hnext_vert, lnGraph_adj_inl_inr] at hadj_next
    have hg : g = ⟨v.edge, v.edge_mem⟩ := Subtype.ext hadj_next.1.symm; subst hg
    exfalso; apply htn_ne_mid; rw [hnext_vert]
    rcases midEnd_eq_prev_or_next G n hn v with ⟨hv1, hm, _⟩ | ⟨hv1, hm, _⟩
    · rw [hm]
      rcases hadj_next.2 with ⟨_, hj0⟩ | ⟨hv2, _⟩
      · exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hj0))
      · exact ((edgeEndsPair_ne G ⟨v.edge, v.edge_mem⟩) (hv1.symm.trans hv2)).elim
    · rw [hm]
      rcases hadj_next.2 with ⟨hv2, _⟩ | ⟨_, hjlast⟩
      · exact (hv1 hv2).elim
      · have hj_eq : j = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hj_eq ▸ rfl
  | inl u' =>
    rw [hnext_vert, lnGraph_adj_inl_inl] at hadj_next
    have hfst : v.fst = u'.fst :=
      hadj_next.elim And.left (fun ⟨hn2, _⟩ ↦ ((by omega : n ≠ 2) hn2).elim)
    refine ⟨u', rfl, hfst, fun hlt ↦ ?_⟩
    have hadj_u' : C.toSubgraph.Adj (C.getVert (t₀ + n)) (midEnd G n hn u') := by
      rw [hnext_vert]; exact toSubgraph_adj_midEnd G hn hC u'
    have hne_end : C.getVert (t₀ + n - 1) ≠ midEnd G n hn u' := by
      rw [hv_end]
      rcases midEnd_eq_prev_or_next G n hn u' with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;>
        · rw [hm]; exact Sum.inl_ne_inr
    exact walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle (by omega) hlt hadj_u' hne_end rfl

/-- **Harary--Nash-Williams Theorem (Reverse Direction, Fixed `n ≥ 3`)**: if `G` is a loopless
multigraph with no isolated vertices and `LnGraph G n` is Hamiltonian for some `n ≥ 3`, then `G`
is spanning Eulerian. -/
theorem hararyNashWilliams_hamiltonian_to_eulerian_of
    {α β : Type*} (G : Graph α β) [G.Loopless]
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)
    {n : ℕ} (hn : 3 ≤ n) [DecidableEq (LnVert G n)] [Fintype (LnVert G n)]
    (hHam : (LnGraph G n).IsHamiltonian) :
    IsSpanningEulerian G := by
  classical
  have : Finite E(G) := Finite.of_injective
    (fun e : E(G) ↦ (.inl ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩ :
      LnVert G n))
    fun _ _ h ↦ Subtype.ext (congrArg L2Vert.edge (Sum.inl.inj h))
  have hEne : E(G).Nonempty := by
    obtain ⟨w⟩ := hHam.nonempty
    cases w with
    | inl u => exact ⟨u.edge, u.edge_mem⟩
    | inr p => exact ⟨p.1.1, p.1.2⟩
  have hcard : Nat.card (LnVert G n) = n * Nat.card E(G) := card_lnVert G (by omega)
  have hEpos : 0 < Nat.card E(G) := Nat.card_pos_iff.mpr ⟨hEne.to_subtype, inferInstance⟩
  have hcard3 : 3 ≤ Fintype.card (LnVert G n) := by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact le_trans (by omega : 3 ≤ n * 1) (Nat.mul_le_mul_left n hEpos)
  obtain ⟨a, C, hC⟩ := hHam (by omega)
  obtain ⟨e₀_val, he₀_mem⟩ := hEne
  let e₀ : E(G) := ⟨e₀_val, he₀_mem⟩
  let u₀ : L2Vert G := ⟨(edgeEndsPair G e₀).1, e₀.1, (edgeEndsPair_isLink G e₀).inc_left⟩
  have hE2 : 2 ≤ Nat.card E(G) := by
    by_contra! hlt
    have hsub : Subsingleton E(G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let m₀ : LnVert G n := .inr (e₀, ⟨0, by omega⟩)
    have hsub_n : (LnGraph G n).neighborSet (.inl u₀) ⊆ {m₀} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      cases w with
      | inl v =>
        rw [lnGraph_adj_inl_inl] at hw
        rcases hw with ⟨_, hne⟩ | ⟨hn2, _⟩
        · exact (hne (congrArg Subtype.val
            (Subsingleton.elim (⟨v.edge, v.edge_mem⟩ : E(G)) e₀)).symm).elim
        · omega
      | inr p =>
        rcases p with ⟨g, j⟩
        rw [lnGraph_adj_inl_inr] at hw
        have hg : g = e₀ := Subsingleton.elim g e₀; subst hg
        rcases hw.2 with ⟨_, hj0⟩ | ⟨hu2, _⟩
        · exact Set.mem_singleton_iff.mpr (congrArg Sum.inr (Prod.ext rfl (Fin.ext hj0)))
        · exact ((edgeEndsPair_ne G e₀) hu2).elim
    have hnc1 : ((LnGraph G n).neighborSet (.inl u₀)).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub_n (Set.toFinite {m₀})
    have hnc2 : (C.toSubgraph.neighborSet (.inl u₀)).ncard = 2 :=
      hC.isCycle.ncard_neighborSet_toSubgraph_eq_two (hC.mem_support (.inl u₀))
    have hnc_le : (C.toSubgraph.neighborSet (.inl u₀)).ncard ≤
        ((LnGraph G n).neighborSet (.inl u₀)).ncard :=
      Set.ncard_le_ncard (fun _ hw ↦ C.toSubgraph.adj_sub hw) (Set.toFinite _)
    omega
  let C₁ := C.rotate (.inl u₀) (hC.mem_support (.inl u₀))
  have hC₁ : C₁.IsHamiltonianCycle := hC.rotate (hC.mem_support (.inl u₀))
  have hadj_m0 : C₁.toSubgraph.Adj (.inl u₀) (.inr (e₀, ⟨0, by omega⟩)) := by
    have hm0 : midEnd G n hn u₀ = .inr (e₀, ⟨0, by omega⟩) := by simp [midEnd, u₀]
    exact hm0 ▸ toSubgraph_adj_midEnd G hn hC₁ u₀
  let C' : (LnGraph G n).Walk (.inl u₀) (.inl u₀) :=
    if C₁.snd = .inr (e₀, ⟨0, by omega⟩) then C₁ else C₁.reverse
  have hC' : C'.IsHamiltonianCycle := by
    dsimp only [C']; split_ifs <;> [exact hC₁; exact hC₁.reverse]
  have hC'_snd : C'.snd = .inr (e₀, ⟨0, by omega⟩) := by
    dsimp only [C']; split_ifs with hs
    · exact hs
    · have hmem : (.inr (e₀, ⟨0, by omega⟩) : LnVert G n) ∈
          C₁.toSubgraph.neighborSet (.inl u₀) := hadj_m0
      have hpen : C₁.penultimate = .inr (e₀, ⟨0, by omega⟩) := by
        rw [hC₁.isCycle.neighborSet_toSubgraph_endpoint,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact (hmem.resolve_left (fun h ↦ hs h.symm)).symm
      simpa [SimpleGraph.Walk.snd_reverse] using hpen
  let q := Nat.card E(G)
  have hC'len : C'.length = q * n := by
    rw [hC'.length_eq, ← Nat.card_eq_fintype_card, hcard, mul_comm]
  have hget1_C' : C'.getVert 1 = midEnd G n hn u₀ := by
    have h1 : C'.getVert 1 = C'.snd := by
      cases hC'w : C' with | nil => exact (hC'.isCycle.ne_nil hC'w).elim | cons _ _ => rfl
    have hm0 : midEnd G n hn u₀ = .inr (e₀, ⟨0, by omega⟩) := by simp [midEnd, u₀]
    rw [h1, hC'_snd, hm0]
  let BlockState (k : ℕ) : Prop :=
    k < q → ∃ u : L2Vert G, C'.getVert (k * n) = .inl u ∧ C'.getVert (k * n + 1) = midEnd G n hn u
  have hblocks : ∀ k, BlockState k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨u₀, by simp [C'.getVert_zero], by simpa using hget1_C'⟩
    | succ k ih =>
      intro hkq
      obtain ⟨u, hu, hmid⟩ := ih (by omega)
      have htn : k * n + n ≤ C'.length := by
        rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hkq)
      obtain ⟨_, _, _, _, _, u', hu', _, hnext⟩ := block_traversal G hn hC' htn hu hmid
      have hlt : k * n + n < C'.length := by
        rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_lt_mul_of_pos_right hkq (by omega)
      rw [Nat.succ_mul]; exact ⟨u', hu', hnext hlt⟩
  let blockVert (k : ℕ) : L2Vert G := if hk : k < q then (hblocks k hk).choose else u₀
  have hblockVert_get : ∀ k ≤ q, C'.getVert (k * n) = .inl (blockVert k) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [blockVert, lt_irrefl q, ↓reduceDIte, ← hC'len, C'.getVert_length]
    · simp only [blockVert, hlt, ↓reduceDIte]; exact (hblocks k hlt).choose_spec.1
  have hblockVert_step : ∀ k (hk : k < q),
      G.IsLink (blockVert k).edge (blockVert k).fst (blockVert (k + 1)).fst ∧
      (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ n - 2 ∧
        C'.getVert (k * n + idx) =
          .inr (⟨(blockVert k).edge, (blockVert k).edge_mem⟩, ⟨0, by omega⟩)) := by
    intro k hk
    have hu : C'.getVert (k * n) = .inl (blockVert k) := hblockVert_get k (by omega)
    have hmid : C'.getVert (k * n + 1) = midEnd G n hn (blockVert k) := by
      simpa only [blockVert, hk, ↓reduceDIte] using (hblocks k hk).choose_spec.2
    have htn : k * n + n ≤ C'.length := by
      rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk
    obtain ⟨v, _, hv_link, _, hidx, u', hu', hfst, _⟩ := block_traversal G hn hC' htn hu hmid
    have hnext : C'.getVert ((k + 1) * n) = .inl (blockVert (k + 1)) := hblockVert_get (k + 1) hk
    rw [Nat.succ_mul, hu'] at hnext
    exact ⟨(Sum.inl.inj hnext) ▸ hfst ▸ hv_link, hidx⟩
  have hwalkFrom : ∀ (m j : ℕ) (hj : j ≤ q) (hdiff : q - j = m),
      ∃ p : G.Walk (blockVert j).fst (blockVert q).fst,
        p.edges = (List.range m).map (fun r ↦ (blockVert (j + r)).edge) := by
    intro m
    induction m with
    | zero =>
      intro j hj hdiff
      have heq : j = q := by omega
      subst heq
      exact ⟨.nil, by simp⟩
    | succ m ih =>
      intro j hj hdiff
      have hlt : j < q := by omega
      obtain ⟨p', hp'⟩ := ih (j + 1) hlt (by omega)
      refine ⟨.cons (blockVert j).edge (hblockVert_step j hlt).1 p', ?_⟩
      rw [Graph.Walk.edges_cons, hp', List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Nat.add_assoc, Nat.add_comm 1]
  obtain ⟨p₀, hp₀⟩ := hwalkFrom q 0 (Nat.zero_le q) rfl
  have h0 : blockVert 0 = u₀ := by
    have h := hblockVert_get 0 (by omega)
    rw [Nat.zero_mul, C'.getVert_zero] at h
    exact Sum.inl.inj h.symm
  have hq : blockVert q = u₀ := by
    have h := hblockVert_get q le_rfl
    rw [← hC'len, C'.getVert_length] at h
    exact Sum.inl.inj h.symm
  let p : G.Walk (blockVert 0).fst (blockVert 0).fst := p₀.copy rfl (by rw [hq, h0])
  have hp_edges : p.edges = (List.range q).map (fun r ↦ (blockVert r).edge) := by
    simpa [p] using hp₀
  have hp_inj : ∀ r₁ r₂ : ℕ, r₁ < q → r₂ < q → (blockVert r₁).edge = (blockVert r₂).edge →
      r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ hedge
    obtain ⟨idx₁, h1a, h1b, hget₁⟩ := (hblockVert_step r₁ hr₁).2
    obtain ⟨idx₂, h2a, h2b, hget₂⟩ := (hblockVert_step r₂ hr₂).2
    have hsub : (⟨(blockVert r₁).edge, (blockVert r₁).edge_mem⟩ : E(G)) =
        ⟨(blockVert r₂).edge, (blockVert r₂).edge_mem⟩ := Subtype.ext hedge
    have hlt₁ : r₁ * n + idx₁ < C'.length := by
      rw [hC'len]
      have hmul : r₁ * n + n ≤ q * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hr₁
      omega
    have hlt₂ : r₂ * n + idx₂ < C'.length := by
      rw [hC'len]
      have hmul : r₂ * n + n ≤ q * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hr₂
      omega
    have heq_idx := hC'.isCycle.getVert_injOn (x₁ := r₁ * n + idx₁) (x₂ := r₂ * n + idx₂)
      ⟨Nat.le_add_left_of_le h1a, hlt₁.le⟩ ⟨Nat.le_add_left_of_le h2a, hlt₂.le⟩
      (by rw [hget₁, hget₂, hsub])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : r₁ * n + n ≤ r₂ * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hlt
      omega
    · have hmul : r₂ * n + n ≤ r₁ * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hgt
      omega
  have hp_nodup : p.edges.Nodup := by
    rw [hp_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_range] at hr₁ hr₂; exact hp_inj r₁ r₂ hr₁ hr₂ heq
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hp_eul : p.IsEulerianTrail := by
    rw [Graph.Walk.isEulerianTrail_def]
    refine ⟨(Graph.Walk.isTrail_def p).mpr hp_nodup, fun e he ↦ ?_⟩
    have hfinset : p.edges.toFinset = E(G).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rw [Set.mem_toFinset]; exact p.edges_subset_edgeSet (List.mem_toFinset.mp hx)
      · rw [List.toFinset_card_of_nodup hp_nodup, hp_edges, List.length_map, List.length_range,
          ← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq E(G)]
    exact List.mem_toFinset.mp (hfinset ▸ Set.mem_toFinset.mpr he)
  rw [isSpanningEulerian_iff_hasEulerianCircuit hnoiso, Graph.hasEulerianCircuit_def]
  exact ⟨(blockVert 0).fst, (blockVert 0).fst_mem, p, hp_eul⟩

/-- **Harary--Nash-Williams Theorem (Reverse Direction)**: if `G` is a loopless multigraph with no
isolated vertices and `LnGraph G n` is Hamiltonian for some `n ≥ 3`, then `G` is spanning
Eulerian. -/
theorem hararyNashWilliams_hamiltonian_to_eulerian
    {α β : Type*} (G : Graph α β) [G.Loopless]
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)
    (h : ∃ (n : ℕ) (_ : DecidableEq (LnVert G n)) (_ : Fintype (LnVert G n)),
      3 ≤ n ∧ (LnGraph G n).IsHamiltonian) :
    IsSpanningEulerian G := by
  rcases h with ⟨n, _, _, hn, hHam⟩
  exact hararyNashWilliams_hamiltonian_to_eulerian_of G hnoiso hn hHam

/-- **Harary--Nash-Williams Characterization for `n ≥ 3`**: a loopless multigraph `G` with no
isolated vertices and finite `LnVert G n` is spanning Eulerian if and only if `LnGraph G n` is
Hamiltonian for any fixed `n ≥ 3`. -/
theorem hararyNashWilliams_eulerian_iff
    {α β : Type*} (G : Graph α β) [G.Loopless]
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)
    {n : ℕ} (hn : 3 ≤ n) [DecidableEq (LnVert G n)] [Fintype (LnVert G n)] :
    IsSpanningEulerian G ↔ (LnGraph G n).IsHamiltonian := by
  refine ⟨fun h ↦ ?_, hararyNashWilliams_hamiltonian_to_eulerian_of G hnoiso hn⟩
  obtain ⟨u₀, hu₀, _⟩ := (isSpanningEulerian_def G).mp h
  obtain ⟨e₀, _, hw₀⟩ := hnoiso u₀ hu₀
  exact hararyNashWilliams_eulerian_to_hamiltonian G ⟨e₀, hw₀.edge_mem⟩ h n (by omega)

end HamiltonianToEulerian

section Supereulerian

private def attachUnused {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) : List α → List (WalkDart G) → List (L2Vert G)
  | _, [] => []
  | seen, d :: ds =>
    let pre := if d.fst ∈ seen then [] else unusedAt d.fst
    pre ++ [⟨d.fst, d.edge.1, d.isLink.inc_left⟩, ⟨d.snd, d.edge.1, d.isLink.inc_right⟩] ++
      attachUnused G unusedAt (if d.fst ∈ seen then seen else d.fst :: seen) ds

private theorem attachUnused_ne_nil_of_ne_nil {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) {seen : List α} {ds : List (WalkDart G)}
    (hne : ds ≠ []) : attachUnused G unusedAt seen ds ≠ [] := by
  cases ds with | nil => exact (hne rfl).elim | cons _ _ => simp [attachUnused]

private theorem attachUnused_head_fst {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) (hunused_fst : ∀ x, ∀ z ∈ unusedAt x, z.fst = x)
    (seen : List α) {ds : List (WalkDart G)} (hne : ds ≠ []) :
    ((attachUnused G unusedAt seen ds).head (attachUnused_ne_nil_of_ne_nil G unusedAt hne)).fst =
      (ds.head hne).fst := by
  cases ds with
  | nil => exact (hne rfl).elim
  | cons d ds' =>
    rw [List.head_eq_getElem]
    by_cases hseen : d.fst ∈ seen
    · simp [attachUnused, hseen]
    · by_cases hun : unusedAt d.fst = []
      · simp [attachUnused, hseen, hun]
      · have hpos : 0 < (unusedAt d.fst).length := List.length_pos_of_ne_nil hun
        simp only [attachUnused, hseen, ↓reduceIte, List.head_cons, List.append_assoc]
        rw [List.getElem_append_left hpos]
        exact hunused_fst d.fst _ (List.getElem_mem hpos)

private theorem attachUnused_getLast? {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) :
    ∀ (seen : List α) (ds : List (WalkDart G)) (hne : ds ≠ []),
      (attachUnused G unusedAt seen ds).getLast? =
        some ⟨(ds.getLast hne).snd, (ds.getLast hne).edge.1, (ds.getLast hne).isLink.inc_right⟩
  | _, [], hne => (hne rfl).elim
  | _, [_], _ => by simp [attachUnused]
  | seen, d₁ :: d₂ :: ds, _ => by
    have hne₂ : d₂ :: ds ≠ [] := List.cons_ne_nil _ _
    have hne_rec := attachUnused_ne_nil_of_ne_nil G unusedAt
      (seen := if d₁.fst ∈ seen then seen else d₁.fst :: seen) hne₂
    have ih := attachUnused_getLast? G unusedAt
      (if d₁.fst ∈ seen then seen else d₁.fst :: seen) (d₂ :: ds) hne₂
    conv_lhs => rw [attachUnused]
    rw [List.getLast?_append_of_ne_nil _ hne_rec, ih]
    simp [List.getLast_cons hne₂]

private theorem attachUnused_getLast {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) (seen : List α) (ds : List (WalkDart G)) (hne : ds ≠ []) :
    (attachUnused G unusedAt seen ds).getLast (attachUnused_ne_nil_of_ne_nil G unusedAt hne) =
      ⟨(ds.getLast hne).snd, (ds.getLast hne).edge.1, (ds.getLast hne).isLink.inc_right⟩ :=
  Option.some_inj.mp
    ((List.getLast?_eq_some_getLast (attachUnused_ne_nil_of_ne_nil G unusedAt hne)).symm.trans
      (attachUnused_getLast? G unusedAt seen ds hne))

private theorem mem_attachUnused_iff {α β : Type*} [DecidableEq α] (G : Graph α β)
    (unusedAt : α → List (L2Vert G)) (hunused_fst : ∀ x, ∀ z ∈ unusedAt x, z.fst = x) :
    ∀ (seen : List α) (ds : List (WalkDart G)) (z : L2Vert G),
      z ∈ attachUnused G unusedAt seen ds ↔
        (∃ d ∈ ds, z = ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ ∨
          z = ⟨d.snd, d.edge.1, d.isLink.inc_right⟩) ∨
        (∃ d ∈ ds, d.fst ∉ seen ∧ z ∈ unusedAt d.fst)
  | _, [], z => by simp [attachUnused]
  | seen, d :: ds, z => by
    have ih := mem_attachUnused_iff G unusedAt hunused_fst
      (if d.fst ∈ seen then seen else d.fst :: seen) ds z
    conv_lhs =>
      simp only [attachUnused, List.mem_append, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false]
    rw [ih]
    by_cases hseen : d.fst ∈ seen
    · simp only [hseen, ↓reduceIte, List.not_mem_nil, false_or]
      constructor
      · rintro ((rfl | rfl) | (⟨d', hd', h⟩ | ⟨d', hd', hns, hz⟩))
        · exact Or.inl ⟨d, List.mem_cons_self, Or.inl rfl⟩
        · exact Or.inl ⟨d, List.mem_cons_self, Or.inr rfl⟩
        · exact Or.inl ⟨d', List.mem_cons_of_mem _ hd', h⟩
        · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', hns, hz⟩
      · rintro (⟨d', hd', h⟩ | ⟨d', hd', hns, hz⟩)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨d', hd', h⟩)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · exact (hns hseen).elim
          · exact Or.inr (Or.inr ⟨d', hd', hns, hz⟩)
    · simp only [hseen, ↓reduceIte]
      constructor
      · rintro ((hz | (rfl | rfl)) | (⟨d', hd', h⟩ | ⟨d', hd', hns, hz⟩))
        · exact Or.inr ⟨d, List.mem_cons_self, hseen, hz⟩
        · exact Or.inl ⟨d, List.mem_cons_self, Or.inl rfl⟩
        · exact Or.inl ⟨d, List.mem_cons_self, Or.inr rfl⟩
        · exact Or.inl ⟨d', List.mem_cons_of_mem _ hd', h⟩
        · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd',
            fun hm ↦ hns (List.mem_cons_of_mem _ hm), hz⟩
      · rintro (⟨d', hd', h⟩ | ⟨d', hd', hns, hz⟩)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl ⟨d', hd', h⟩)
        · rcases List.mem_cons.mp hd' with rfl | hd'
          · exact Or.inl (Or.inl hz)
          · by_cases heq : d'.fst = d.fst
            · rw [heq] at hz; exact Or.inl (Or.inl hz)
            · exact Or.inr (Or.inr ⟨d', hd', fun hm ↦ (List.mem_cons.mp hm).elim heq hns, hz⟩)

private theorem attachUnused_nodup {α β : Type*} [DecidableEq α] (G : Graph α β) [G.Loopless]
    (used : Set β) (unusedAt : α → List (L2Vert G))
    (hunused_nd : ∀ x, (unusedAt x).Nodup)
    (hunused_fst : ∀ x, ∀ z ∈ unusedAt x, z.fst = x)
    (hunused_nmem : ∀ x, ∀ z ∈ unusedAt x, z.edge ∉ used) :
    ∀ (seen : List α) (ds : List (WalkDart G)),
      (ds.map (fun d ↦ d.edge)).Nodup → (∀ d ∈ ds, d.edge.1 ∈ used) →
      (attachUnused G unusedAt seen ds).Nodup
  | _, [], _, _ => by simp [attachUnused]
  | seen, d :: ds, hnd, hused => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnot_tail := hnd.1
    have hnd_tail := hnd.2
    have hused_d := hused d List.mem_cons_self
    have hused_tail : ∀ d' ∈ ds, d'.edge.1 ∈ used :=
      fun d' hd' ↦ hused d' (List.mem_cons_of_mem _ hd')
    have ih := attachUnused_nodup G used unusedAt hunused_nd hunused_fst hunused_nmem
      (if d.fst ∈ seen then seen else d.fst :: seen) ds hnd_tail hused_tail
    rw [attachUnused, List.nodup_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.nodup_append]
      have hpair_nd : ([⟨d.fst, d.edge.1, d.isLink.inc_left⟩,
          ⟨d.snd, d.edge.1, d.isLink.inc_right⟩] : List (L2Vert G)).Nodup := by
        rw [List.nodup_cons, List.mem_singleton]
        refine ⟨fun heq ↦ d.isLink.ne (congrArg L2Vert.fst heq), List.nodup_singleton _⟩
      refine ⟨by split_ifs <;> [exact List.nodup_nil; exact hunused_nd d.fst], hpair_nd, ?_⟩
      intro a ha b hb heq
      split_ifs at ha
      · simp at ha
      · rw [List.mem_cons, List.mem_singleton] at hb
        rw [heq] at ha
        rcases hb with rfl | rfl <;> exact hunused_nmem d.fst _ ha hused_d
    · intro a ha b hb heq; subst heq
      rw [mem_attachUnused_iff G unusedAt hunused_fst] at hb
      rw [List.mem_append] at ha
      rcases ha with ha_pre | ha_pair
      · by_cases hseen : d.fst ∈ seen
        · simp [hseen] at ha_pre
        · simp only [hseen, ↓reduceIte] at ha_pre hb
          rcases hb with ⟨d', hd', rfl | rfl⟩ | ⟨d', hd', hns, hzun⟩
          · exact hunused_nmem d.fst _ ha_pre (hused_tail d' hd')
          · exact hunused_nmem d.fst _ ha_pre (hused_tail d' hd')
          · exact hns ((hunused_fst d'.fst a hzun).symm.trans (hunused_fst d.fst a ha_pre) ▸
              List.mem_cons_self)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pair
        have ha_edge : a.edge = d.edge.1 := by rcases ha_pair with rfl | rfl <;> rfl
        rcases hb with ⟨d', hd', h⟩ | ⟨d', hd', _, hzun⟩
        · have hb_edge : a.edge = d'.edge.1 := by rcases h with rfl | rfl <;> rfl
          exact hnot_tail (List.mem_map.mpr ⟨d', hd', Subtype.ext (hb_edge.symm.trans ha_edge)⟩)
        · exact hunused_nmem d'.fst a hzun (ha_edge ▸ hused_d)

private theorem attachUnused_isChain {α β : Type*} [DecidableEq α] (G : Graph α β) [G.Loopless]
    (used : Set β) (unusedAt : α → List (L2Vert G))
    (hunused_nd : ∀ x, (unusedAt x).Nodup)
    (hunused_fst : ∀ x, ∀ z ∈ unusedAt x, z.fst = x)
    (hunused_nmem : ∀ x, ∀ z ∈ unusedAt x, z.edge ∉ used) :
    ∀ (seen : List α) (ds : List (WalkDart G)),
      ds.IsChain (fun d₁ d₂ ↦ d₁.snd = d₂.fst ∧ d₁.edge ≠ d₂.edge) →
      (∀ d ∈ ds, d.edge.1 ∈ used) →
      (attachUnused G unusedAt seen ds).IsChain (L2Graph G).Adj
  | _, [], _, _ => by simp [attachUnused]
  | seen, d :: ds, hch, hused => by
    have hused_d : d.edge.1 ∈ used := hused d List.mem_cons_self
    have hused_tail : ∀ d' ∈ ds, d'.edge.1 ∈ used :=
      fun d' hd' ↦ hused d' (List.mem_cons_of_mem _ hd')
    have hpre_chain : (if d.fst ∈ seen then [] else unusedAt d.fst).IsChain (L2Graph G).Adj := by
      split_ifs
      · simp
      · rw [List.isChain_iff_getElem]
        intro j hj
        have hne_elem : (unusedAt d.fst)[j] ≠ (unusedAt d.fst)[j + 1] :=
          mt ((hunused_nd d.fst).getElem_inj_iff).mp (by omega)
        have hfst1 := hunused_fst d.fst (unusedAt d.fst)[j] (List.getElem_mem (by omega))
        have hfst2 := hunused_fst d.fst (unusedAt d.fst)[j + 1] (List.getElem_mem hj)
        exact l2Graph_adj_of_fst_eq_edge_ne G (hfst1.trans hfst2.symm)
          fun hedge ↦ hne_elem (L2Vert.ext (hfst1.trans hfst2.symm) hedge)
    have hpair_chain : ([⟨d.fst, d.edge.1, d.isLink.inc_left⟩,
        ⟨d.snd, d.edge.1, d.isLink.inc_right⟩] : List (L2Vert G)).IsChain (L2Graph G).Adj := by
      rw [List.isChain_cons_cons, l2Graph_adj]
      exact ⟨Or.inr ⟨d.isLink.ne, rfl⟩, List.isChain_singleton _⟩
    have hblock_chain : ((if d.fst ∈ seen then [] else unusedAt d.fst) ++
        ([⟨d.fst, d.edge.1, d.isLink.inc_left⟩,
          ⟨d.snd, d.edge.1, d.isLink.inc_right⟩] : List (L2Vert G))).IsChain (L2Graph G).Adj := by
      refine hpre_chain.append hpair_chain fun a ha b hb ↦ ?_
      split_ifs at ha with hseen
      · simp at ha
      · rw [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        have hmem_a := List.mem_of_mem_getLast? ha
        exact l2Graph_adj_of_fst_eq_edge_ne G (hunused_fst d.fst a hmem_a)
          (fun hedge ↦ hunused_nmem d.fst a hmem_a (hedge ▸ hused_d))
    rcases ds with _ | ⟨d₂, ds'⟩
    · simp only [attachUnused, List.append_nil]; exact hblock_chain
    · have ih := attachUnused_isChain G used unusedAt hunused_nd hunused_fst hunused_nmem
        (if d.fst ∈ seen then seen else d.fst :: seen) (d₂ :: ds') (List.isChain_cons.mp hch).2
        hused_tail
      have hrel := (List.isChain_cons_cons.mp hch).1
      have hne_tail := attachUnused_ne_nil_of_ne_nil G unusedAt
        (seen := if d.fst ∈ seen then seen else d.fst :: seen) (List.cons_ne_nil d₂ ds')
      refine hblock_chain.append ih fun a ha b hb ↦ ?_
      have hlast_a : a = ⟨d.snd, d.edge.1, d.isLink.inc_right⟩ := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
        exact (Option.mem_some_iff.mp (by simpa using ha)).symm
      rw [List.head?_eq_some_head hne_tail, Option.mem_some_iff] at hb
      subst hlast_a hb
      have hbfst := attachUnused_head_fst G unusedAt hunused_fst
        (if d.fst ∈ seen then seen else d.fst :: seen) (List.cons_ne_nil d₂ ds')
      have hbedge : ((attachUnused G unusedAt (if d.fst ∈ seen then seen else d.fst :: seen)
          (d₂ :: ds')).head hne_tail).edge ≠ d.edge.1 := by
        rw [List.head_eq_getElem]
        by_cases hseen2 : d₂.fst ∈ (if d.fst ∈ seen then seen else d.fst :: seen)
        · simp only [attachUnused, hseen2, ↓reduceIte, List.nil_append, List.cons_append,
            List.getElem_cons_zero]
          exact fun heq ↦ hrel.2 (Subtype.ext heq.symm)
        · by_cases hun : unusedAt d₂.fst = []
          · simp only [attachUnused, hseen2, ↓reduceIte, hun, List.nil_append, List.cons_append,
              List.getElem_cons_zero]
            exact fun heq ↦ hrel.2 (Subtype.ext heq.symm)
          · have hpos : 0 < (unusedAt d₂.fst).length := List.length_pos_of_ne_nil hun
            simp only [attachUnused, hseen2, ↓reduceIte, List.append_assoc]
            rw [List.getElem_append_left hpos]
            exact fun heq ↦ hunused_nmem d₂.fst _ (List.getElem_mem hpos) (heq ▸ hused_d)
      exact l2Graph_adj_of_fst_eq_edge_ne G (hrel.1.trans hbfst.symm) hbedge.symm

/-- **Harary--Nash-Williams Theorem for `L_2(G)`**: a loopless multigraph `G` with no isolated
vertices and finite `L2Vert G` is supereulerian if and only if `L2Graph G` is Hamiltonian. -/
theorem hararyNashWilliams_supereulerian_iff
    {α β : Type*} (G : Graph α β) [G.Loopless]
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)
    [DecidableEq (L2Vert G)] [Fintype (L2Vert G)] :
    IsSupereulerian G ↔ (L2Graph G).IsHamiltonian := by
  classical
  have : Finite E(G) := Finite.of_injective
    (fun e : E(G) ↦ (⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩ : L2Vert G))
    fun _ _ h ↦ Subtype.ext (congrArg L2Vert.edge h)
  have : Finite V(G) := Finite.of_injective
    (fun v : V(G) ↦ (⟨v.1, (hnoiso v.1 v.2).choose, (hnoiso v.1 v.2).choose_spec⟩ : L2Vert G))
    fun _ _ h ↦ Subtype.ext (congrArg L2Vert.fst h)
  constructor
  · intro hSup
    rw [isSupereulerian_def] at hSup
    obtain ⟨u₀, hu₀, p, hp_trail, hsupp⟩ := hSup
    obtain ⟨e₀, w₀, hw₀⟩ := hnoiso u₀ hu₀
    have hp_len2 : 2 ≤ p.length := by
      cases p with
      | nil =>
        have hw_supp := hsupp w₀ hw₀.right_mem
        simp only [Graph.Walk.support_nil, List.mem_singleton] at hw_supp
        exact (hw₀.ne hw_supp.symm).elim
      | cons e h q =>
        cases q with | nil => exact (G.not_isLoopAt e u₀ h).elim | cons _ _ _ => simp
    let ds := walkDarts p
    have hds_len : ds.length = p.length := walkDarts_length p
    have hds_ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hds_nodup : (ds.map (fun d ↦ d.edge)).Nodup := by
      have hmap : (ds.map (fun d ↦ d.edge)).map Subtype.val = p.edges := by
        rw [List.map_map]; exact walkDarts_map_edge_val p
      exact List.Nodup.of_map Subtype.val (hmap ▸ ((Graph.Walk.isTrail_def p).mp hp_trail))
    have hds_pw : ds.Pairwise (fun d₁ d₂ ↦ d₁.edge ≠ d₂.edge) := List.pairwise_map.mp hds_nodup
    have hds_chain2 : ds.IsChain (fun d₁ d₂ ↦ d₁.snd = d₂.fst ∧ d₁.edge ≠ d₂.edge) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      exact ⟨List.isChain_iff_getElem.mp (walkDarts_isChain p) i hi,
        List.pairwise_iff_getElem.mp hds_pw i (i + 1) (by omega) (by omega) (by omega)⟩
    let used : Set β := {e | e ∈ p.edges}
    let unusedAt : α → List (L2Vert G) :=
      fun x ↦ (Finset.univ.filter fun z : L2Vert G ↦ z.fst = x ∧ z.edge ∉ used).toList
    have hunused_nd : ∀ x, (unusedAt x).Nodup := fun _ ↦ Finset.nodup_toList _
    have hunused_fst : ∀ x, ∀ z ∈ unusedAt x, z.fst = x := fun x z hz ↦ by
      dsimp only [unusedAt] at hz; rw [Finset.mem_toList, Finset.mem_filter] at hz; exact hz.2.1
    have hunused_nmem : ∀ x, ∀ z ∈ unusedAt x, z.edge ∉ used := fun x z hz ↦ by
      dsimp only [unusedAt] at hz
      rw [Finset.mem_toList, Finset.mem_filter] at hz
      exact hz.2.2
    have hused_ds : ∀ d ∈ ds, d.edge.1 ∈ used := fun d hd ↦ by
      rw [Set.mem_ofPred_eq, ← walkDarts_map_edge_val p, List.mem_map]; exact ⟨d, hd, rfl⟩
    let L := attachUnused G unusedAt [] ds
    have hL_nd : L.Nodup :=
      attachUnused_nodup G used unusedAt hunused_nd hunused_fst hunused_nmem [] ds hds_nodup
        hused_ds
    have hL_mem : ∀ z : L2Vert G, z ∈ L := by
      intro z
      rw [mem_attachUnused_iff G unusedAt hunused_fst]
      by_cases hz_used : z.edge ∈ used
      · left
        rw [Set.mem_ofPred_eq, ← walkDarts_map_edge_val p, List.mem_map] at hz_used
        obtain ⟨d, hd, hed⟩ := hz_used
        rcases (hed ▸ z.inc).eq_or_eq_of_isLink d.isLink with h1 | h2
        · exact ⟨d, hd, Or.inl (L2Vert.ext h1 hed.symm)⟩
        · exact ⟨d, hd, Or.inr (L2Vert.ext h2 hed.symm)⟩
      · right
        have hd_ex : ∃ d ∈ ds, d.fst = z.fst := by
          rcases mem_support_imp_walkDarts_fst_or_eq p (hsupp z.fst z.fst_mem) with h | rfl
          · exact h
          · exact ⟨ds.head hds_ne, List.head_mem hds_ne, walkDarts_head_fst hds_ne⟩
        obtain ⟨d, hd, hdfst⟩ := hd_ex
        refine ⟨d, hd, by simp, ?_⟩
        dsimp only [unusedAt]; rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hdfst.symm, hz_used⟩
    have hL_len : 3 ≤ L.length := by
      have hcard_eq : L.length = Fintype.card (L2Vert G) := by
        rw [← List.toFinset_card_of_nodup hL_nd]; congr 1; ext z; simp [hL_mem z]
      have hE2 : 2 ≤ Nat.card E(G) := by
        have hnc := Set.ncard_le_ncard (s := {e | e ∈ p.edges})
          (fun _ he ↦ p.edges_subset_edgeSet he) (Set.toFinite E(G))
        have hp_card : {e | e ∈ p.edges}.ncard = p.edges.length := by
          have heq : (p.edges.toFinset : Set β) = {e | e ∈ p.edges} := by ext; simp
          rw [← heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup
            ((Graph.Walk.isTrail_def p).mp hp_trail)]
        rw [hp_card, p.length_edges, ← Nat.card_coe_set_eq E(G)] at hnc; omega
      rw [hcard_eq, ← Nat.card_eq_fintype_card, card_l2Vert G]; omega
    have hL_chain : L.IsChain (L2Graph G).Adj :=
      attachUnused_isChain G used unusedAt hunused_nd hunused_fst hunused_nmem [] ds hds_chain2
        hused_ds
    have hL_wrap : ∀ hne : L ≠ [], (L2Graph G).Adj (L.getLast hne) (L.head hne) := by
      intro hne
      have hlt : L.getLast hne =
          ⟨(ds.getLast hds_ne).snd, (ds.getLast hds_ne).edge.1,
            (ds.getLast hds_ne).isLink.inc_right⟩ :=
        attachUnused_getLast G unusedAt [] ds hds_ne
      have hhd_fst : (L.head hne).fst = (ds.head hds_ne).fst :=
        attachUnused_head_fst G unusedAt hunused_fst [] hds_ne
      have hhd_edge : (L.head hne).edge ≠ (ds.getLast hds_ne).edge.1 := by
        dsimp only [L]
        rcases ds with _ | ⟨d₀, ds₀⟩
        · exact (hds_ne rfl).elim
        · have hne_d0 : d₀ :: ds₀ ≠ [] := List.cons_ne_nil _ _
          have hd_last : (d₀ :: ds₀).getLast hne_d0 ∈ d₀ :: ds₀ := List.getLast_mem hne_d0
          have hne_edges : d₀.edge ≠ ((d₀ :: ds₀).getLast hne_d0).edge := by
            have hl : (d₀ :: ds₀).getLast hne_d0 = (d₀ :: ds₀)[(d₀ :: ds₀).length - 1] :=
              List.getLast_eq_getElem hne_d0
            rw [hl]
            exact List.pairwise_iff_getElem.mp hds_pw 0 ((d₀ :: ds₀).length - 1)
              (by omega) (by omega) (by omega)
          rw [List.head_eq_getElem]
          by_cases hun : unusedAt d₀.fst = []
          · simp only [attachUnused, hun, List.not_mem_nil, ↓reduceIte, List.nil_append,
              List.cons_append, List.getElem_cons_zero]
            exact fun heq ↦ hne_edges (Subtype.ext heq)
          · have hpos : 0 < (unusedAt d₀.fst).length := List.length_pos_of_ne_nil hun
            simp only [attachUnused, List.not_mem_nil, ↓reduceIte, List.append_assoc]
            rw [List.getElem_append_left hpos]
            exact fun heq ↦ hunused_nmem d₀.fst _ (List.getElem_mem hpos)
              (heq ▸ hused_ds _ hd_last)
      have hfst_eq : (ds.getLast hds_ne).snd = (L.head hne).fst :=
        (walkDarts_getLast_snd hds_ne).trans ((walkDarts_head_fst hds_ne).symm.trans hhd_fst.symm)
      rw [hlt]
      exact l2Graph_adj_of_fst_eq_edge_ne G hfst_eq hhd_edge.symm
    exact isHamiltonian_of_cyclicList L hL_nd hL_mem hL_len hL_chain hL_wrap
  · intro hHam
    obtain ⟨a₀⟩ := hHam.nonempty
    have hcard : Nat.card (L2Vert G) = 2 * Nat.card E(G) := card_l2Vert G
    have hcard1 : Fintype.card (L2Vert G) ≠ 1 := by
      rw [← Nat.card_eq_fintype_card, hcard]; omega
    obtain ⟨a, C, hC⟩ := hHam hcard1
    let S : Set β :=
      {e : β | ∃ u v : L2Vert G, u.fst ≠ v.fst ∧ u.edge = e ∧ v.edge = e ∧ s(u, v) ∈ C.edges}
    let G' := G.restrict S
    have hV' : V(G') = V(G) := G.vertexSet_restrict S
    have hfinV' : Finite V(G') := hV' ▸ ‹Finite V(G)›
    have hfinE' : Finite E(G') := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
    have hloop' : G'.Loopless := Graph.Loopless.anti Graph.restrict_le
    have hinc_deg : ∀ x ∈ V(G), (G'.incidenceSet x).Nonempty ∧ Even (G'.degree x) := by
      intro x hx
      let Vx : Set (L2Vert G) := {v : L2Vert G | v.fst = x}
      obtain ⟨e₁, w₁, hw₁⟩ := hnoiso x hx
      let v₁ : L2Vert G := ⟨x, e₁, hw₁.inc_left⟩
      let v₂ : L2Vert G := ⟨w₁, e₁, hw₁.inc_right⟩
      have hv₁ : v₁ ∈ Vx := rfl
      have hv₂ : v₂ ∉ Vx := hw₁.ne.symm
      let Cg := C.toGraph
      have hCg_cyc : Cg.IsCycle := (SimpleGraph.Walk.isCycle_toGraph_iff C).mpr hC.isCycle
      let K : Set (Sym2 (L2Vert G)) :=
        {s | s ∈ Cg.edges} ∩ (Graph.ofSimpleGraph (L2Graph G)).edgeCut Vx
      have hK_even : Even K.ncard := hCg_cyc.even_ncard_setOf_mem_edges_inter_edgeCut Vx
      have hK_ne : K.Nonempty := by
        let C₁ := C.rotate v₁ (hC.mem_support v₁)
        have hC₁_mem : v₂ ∈ C₁.support :=
          (SimpleGraph.Walk.mem_support_rotate_iff C v₁ _).mpr (hC.mem_support v₂)
        let W := C₁.takeUntil v₂ hC₁_mem
        obtain ⟨s, hsW, hs_cut⟩ := W.toGraph.exists_mem_edges_mem_edgeCut (S := Vx) hv₁ hv₂
        refine ⟨s, ?_, hs_cut⟩
        have hsW' : s ∈ W.edges := (SimpleGraph.Walk.edges_toGraph W) ▸ hsW
        have hsC₁ : s ∈ C₁.edges := C₁.edges_takeUntil_subset_edges hC₁_mem hsW'
        have hsC : s ∈ C.edges := (C.rotate_edges v₁ (hC.mem_support v₁)).mem_iff.mp hsC₁
        simpa [Cg] using hsC
      let φ : G'.incidenceSet x → K := fun ⟨e, he⟩ ↦ by
        have heG : G.Inc e x := ((G.restrict_inc).mp he).1
        have heS : e ∈ S := ((G.restrict_inc).mp he).2
        let u : L2Vert G := ⟨x, e, heG⟩
        let v : L2Vert G := ⟨heG.other, e, heG.inc_other⟩
        refine ⟨s(u, v), ?_, ?_⟩
        · obtain ⟨a', b', hab, hae, hbe, hs_mem⟩ := heS
          have hainc : G.Inc e a'.fst := hae ▸ a'.inc
          have hbinc : G.Inc e b'.fst := hbe ▸ b'.inc
          have heq_s : s(a', b') = s(u, v) := by
            rcases hainc.eq_or_eq_of_isLink heG.isLink_other with hax | haother
            · have hbx := hbinc.eq_of_isLink_of_ne_left heG.isLink_other (hax ▸ hab.symm)
              have ha_eq : a' = u := L2Vert.ext hax hae
              have hb_eq : b' = v := L2Vert.ext hbx hbe
              rw [ha_eq, hb_eq]
            · rcases hbinc.eq_or_eq_of_isLink heG.isLink_other with hbx | hbother
              · have ha_eq : a' = v := L2Vert.ext haother hae
                have hb_eq : b' = u := L2Vert.ext hbx hbe
                rw [ha_eq, hb_eq, Sym2.eq_swap]
              · exact (hab (haother.trans hbother.symm)).elim
          simpa [Cg, heq_s] using hs_mem
        · rw [Graph.mem_edgeCut_iff]
          refine ⟨u, v, ?_, rfl, heG.isLink_other.ne.symm⟩
          rw [Graph.ofSimpleGraph_isLink]
          exact ⟨rfl, by
            rw [SimpleGraph.mem_edgeSet, l2Graph_adj]
            exact Or.inr ⟨heG.isLink_other.ne, rfl⟩⟩
      have hφ_bij : Function.Bijective φ := by
        refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq ↦ Subtype.ext ?_, fun ⟨s, hsK⟩ ↦ ?_⟩
        · have hs_eq := congrArg Subtype.val heq
          dsimp only [φ] at hs_eq; rw [Sym2.eq_iff] at hs_eq
          rcases hs_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg L2Vert.edge h1
        · obtain ⟨hsC, hscut⟩ := hsK
          obtain ⟨u, v, huv, huVx, hvVx⟩ := Graph.mem_edgeCut_iff.mp hscut
          rw [Graph.ofSimpleGraph_isLink] at huv
          rcases huv with ⟨hs_eq, hadj⟩
          rw [hs_eq, SimpleGraph.mem_edgeSet, l2Graph_adj] at hadj
          have hfst_ne : u.fst ≠ v.fst := fun h ↦ hvVx (h.symm.trans huVx)
          have hedge_eq : u.edge = v.edge :=
            hadj.elim (fun ⟨hf, _⟩ ↦ (hfst_ne hf).elim) And.right
          have hufst : u.fst = x := huVx
          have heS : u.edge ∈ S :=
            ⟨u, v, hfst_ne, rfl, hedge_eq.symm, by simpa [Cg, hs_eq] using hsC⟩
          have heG' : G'.Inc u.edge x := (G.restrict_inc).mpr ⟨hufst ▸ u.inc, heS⟩
          refine ⟨⟨u.edge, heG'⟩, Subtype.ext ?_⟩
          have hv_other : v.fst = ((G.restrict_inc.mp heG').1).other :=
            (hedge_eq ▸ v.inc).eq_of_isLink_of_ne_left
              (G.restrict_inc.mp heG').1.isLink_other (hufst ▸ hfst_ne.symm)
          dsimp only [φ]; rw [hs_eq]
          congr 1; exacts [L2Vert.ext hufst.symm rfl, L2Vert.ext hv_other.symm hedge_eq]
      have hnc_eq : (G'.incidenceSet x).ncard = K.ncard :=
        Nat.card_congr (Equiv.ofBijective φ hφ_bij)
      have hinc_ne : (G'.incidenceSet x).Nonempty := by
        obtain ⟨s, hs⟩ := hK_ne; obtain ⟨⟨e, he⟩, _⟩ := hφ_bij.2 ⟨s, hs⟩; exact ⟨e, he⟩
      have hloop_empty : G'.loopSet x = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ hloop'.not_isLoopAt e x he
      have hdeg_eq : G'.degree x = (G'.incidenceSet x).ncard := by
        rw [G'.degree_eq_ncard_add_ncard (G'.finite_incidenceSet x), hloop_empty,
          Set.ncard_empty, add_zero]
      exact ⟨hinc_ne, hdeg_eq ▸ hnc_eq ▸ hK_even⟩
    have hG'_even : G'.IsEven :=
      G'.isEven_iff_forall_even_degree.mpr fun x hx ↦ (hinc_deg x (hV' ▸ hx)).2
    have hG'_conn : G'.Connected := by
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨a₀.fst, hV' ▸ a₀.fst_mem⟩, fun x y hx hy ↦ ?_⟩
      obtain ⟨ex, wx, hwx⟩ := hnoiso x (hV' ▸ hx)
      obtain ⟨ey, wy, hwy⟩ := hnoiso y (hV' ▸ hy)
      let ux : L2Vert G := ⟨x, ex, hwx.inc_left⟩
      let uy : L2Vert G := ⟨y, ey, hwy.inc_left⟩
      let Cx := C.rotate ux (hC.mem_support ux)
      have huy_mem : uy ∈ Cx.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff C ux _).mpr (hC.mem_support uy)
      let W := Cx.takeUntil uy huy_mem
      have hW_sub : ∀ s ∈ W.edges, s ∈ C.edges := fun s hs ↦
        (C.rotate_edges ux (hC.mem_support ux)).mem_iff.mp
          (Cx.edges_takeUntil_subset_edges huy_mem hs)
      have hproj : ∀ {u v : L2Vert G} (q : (L2Graph G).Walk u v),
          (∀ s ∈ q.edges, s ∈ C.edges) → G'.Reachable u.fst v.fst := by
        intro u v q hq
        induction q with
        | @nil u => exact Graph.Reachable.refl (hV' ▸ u.fst_mem)
        | @cons a b c hab q' ih =>
          have hmem_ab : s(a, b) ∈ C.edges := hq s(a, b) (by simp)
          have ih' := ih (fun s hs ↦ hq s (by simp [hs]))
          by_cases hfst : a.fst = b.fst
          · exact hfst ▸ ih'
          · have hedge : a.edge = b.edge := by
              rw [l2Graph_adj] at hab
              exact hab.elim (fun ⟨hf, _⟩ ↦ (hfst hf).elim) And.right
            have haS : a.edge ∈ S := ⟨a, b, hfst, rfl, hedge.symm, hmem_ab⟩
            have hbo : b.fst = a.inc.other :=
              (hedge ▸ b.inc).eq_of_isLink_of_ne_left a.inc.isLink_other (Ne.symm hfst)
            have hlink : G'.IsLink a.edge a.fst b.fst := by
              rw [Graph.restrict_isLink]; exact ⟨haS, hbo ▸ a.inc.isLink_other⟩
            exact hlink.reachable.trans ih'
      exact hproj W hW_sub
    obtain ⟨p, hp_eul⟩ :=
      (hG'_conn.exists_isEulerianTrail_self_iff (hV' ▸ a₀.fst_mem)).mpr hG'_even
    rw [Graph.Walk.isEulerianTrail_def] at hp_eul
    obtain ⟨hp_trail, hp_edges⟩ := hp_eul
    let q : G.Walk a₀.fst a₀.fst := p.mapLe Graph.restrict_le
    rw [isSupereulerian_def]
    refine ⟨a₀.fst, a₀.fst_mem, q, (Graph.Walk.isTrail_mapLe Graph.restrict_le p).mpr hp_trail, ?_⟩
    intro v hv
    obtain ⟨e, he⟩ := (hinc_deg v hv).1
    have hv_p : v ∈ p.support :=
      p.mem_support_of_isLink_of_mem_edges he.choose_spec (hp_edges he.edge_mem)
    simpa [q, Graph.Walk.support_mapLe_eq_support] using hv_p

/-- **Harary--Nash-Williams Theorem for `L_n(G)` at `n = 2`**: a loopless multigraph `G` with no
isolated vertices and finite `LnVert G 2` is supereulerian if and only if `LnGraph G 2` is
Hamiltonian. -/
theorem hararyNashWilliams_supereulerian_iff_lnGraph_two
    {α β : Type*} (G : Graph α β) [G.Loopless]
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)
    [DecidableEq (LnVert G 2)] [Fintype (LnVert G 2)] :
    IsSupereulerian G ↔ (LnGraph G 2).IsHamiltonian := by
  classical
  have : DecidableEq (L2Vert G) := Classical.decEq _
  have : Fintype (L2Vert G) := Fintype.ofEquiv (LnVert G 2) (lnVertTwoEquiv G)
  exact (hararyNashWilliams_supereulerian_iff G hnoiso).trans
    (isHamiltonian_iff_of_iso (lnGraph_two_iso G)).symm

end Supereulerian

end Papers.arxiv_2207_03623
