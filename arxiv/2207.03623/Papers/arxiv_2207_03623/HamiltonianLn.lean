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

public import Papers.arxiv_2207_03623.AuxiliaryGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Papers.arxiv_2207_03623.DartCycle

/-!
# Hamiltonicity of $L_n^H(G)$ and Closed Euler Dynamic $H$-Trails

This module formalizes under standard Lean axioms the characterization of closed Euler dynamic
`H`-trails in an `H`-colored loopless multigraph `G` via Hamiltonicity of the auxiliary graph
`LnH G H c n`:

1. **Forward direction (`hasClosedEulerDynamicHTrail_to_hamiltonian`,
   `hasClosedEulerDynamicHTrail_to_l2H_isHamiltonian`)**: if `G` admits a closed Euler dynamic
   `H`-trail, then `LnH G H c n` is Hamiltonian for every `n ≥ 2` (and in particular `L2H G H c` is
   Hamiltonian).
2. **Reverse direction (`hasClosedEulerDynamicHTrail_of_isHamiltonian`,
   `hasClosedEulerDynamicHTrail_of_exists_isHamiltonian`)**: if `LnH G H c n` is Hamiltonian for
   some `n ≥ 3` (with `Fintype (LnVert G n)`), then `G` admits a closed Euler dynamic `H`-trail.
3. **Full equivalence (`hasClosedEulerDynamicHTrail_iff_forall_isHamiltonian`,
   `hasClosedEulerDynamicHTrail_iff_isHamiltonian_of`)**: `HasClosedEulerDynamicHTrail G H c` holds
   if and only if `LnH G H c n` is Hamiltonian for every `n ≥ 3` (equivalently, for any fixed
   `n ≥ 3`).

## Main declarations

* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_to_hamiltonian`: existence of a closed
  Euler dynamic `H`-trail implies `(LnH G H c n).IsHamiltonian` for all `n ≥ 2`.
* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_to_l2H_isHamiltonian`: specialization to
  `L2H G H c` via `lnH_two_iso`.
* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_of_isHamiltonian`: for fixed `n ≥ 3`,
  `(LnH G H c n).IsHamiltonian` implies `HasClosedEulerDynamicHTrail G H c`.
* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_of_exists_isHamiltonian`: existence of
  `n ≥ 3` with `(LnH G H c n).IsHamiltonian` implies `HasClosedEulerDynamicHTrail G H c`.
* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_iff_forall_isHamiltonian`: equivalence
  between `HasClosedEulerDynamicHTrail G H c` and Hamiltonicity of `LnH G H c n` for all `n ≥ 3`.
* `Papers.arxiv_2207_03623.hasClosedEulerDynamicHTrail_iff_isHamiltonian_of`: equivalence for any
  fixed `n ≥ 3`.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`):

* Section 3:
  * Part (a): `hasClosedEulerDynamicHTrail_to_hamiltonian`,
    `hasClosedEulerDynamicHTrail_to_l2H_isHamiltonian`.
  * Part (b): `hasClosedEulerDynamicHTrail_of_isHamiltonian`,
    `hasClosedEulerDynamicHTrail_of_exists_isHamiltonian`.
  * Part (c): `hasClosedEulerDynamicHTrail_iff_forall_isHamiltonian`,
    `hasClosedEulerDynamicHTrail_iff_isHamiltonian_of`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph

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

private structure DynDart {α β : Type*} (G : Graph α β) where
  fst : α
  snd : α
  edge : E(G)
  isLink : G.IsLink edge.1 fst snd

private noncomputable def dartMidVerts {α β : Type*} (G : Graph α β) (n : ℕ)
    (d : DynDart G) : List (LnVert G n) :=
  (List.finRange (n - 2)).map fun i ↦ by
    classical
    exact if d.fst = (edgeEndsPair G d.edge).1 then .inr (d.edge, i)
    else .inr (d.edge, ⟨n - 3 - i.1, by omega⟩)

private noncomputable def dartLnPath {α β : Type*} (G : Graph α β) (n : ℕ)
    (d : DynDart G) : List (LnVert G n) :=
  .inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ ::
    (dartMidVerts G n d ++ [.inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩])

private theorem dartLnPath_ne_nil {α β : Type*} (G : Graph α β) (n : ℕ) (d : DynDart G) :
    dartLnPath G n d ≠ [] := by simp [dartLnPath]

private theorem dartLnPath_length {α β : Type*} (G : Graph α β) {n : ℕ} (hn : 2 ≤ n)
    (d : DynDart G) : (dartLnPath G n d).length = n := by
  simp [dartLnPath, dartMidVerts]; omega

private theorem dartLnPath_head {α β : Type*} (G : Graph α β) (n : ℕ) (d : DynDart G) :
    (dartLnPath G n d).head (dartLnPath_ne_nil G n d) =
      .inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ := rfl

private theorem dartLnPath_getLast {α β : Type*} (G : Graph α β) (n : ℕ) (d : DynDart G) :
    (dartLnPath G n d).getLast (dartLnPath_ne_nil G n d) =
      .inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩ := by simp [dartLnPath]

private def lnVertEdge {α β : Type*} {G : Graph α β} {n : ℕ} : LnVert G n → β
  | .inl u => u.edge
  | .inr (e, _) => e.1

private theorem dartLnPath_lnVertEdge {α β : Type*} (G : Graph α β) (n : ℕ) (d : DynDart G)
    {w : LnVert G n} (hw : w ∈ dartLnPath G n d) : lnVertEdge w = d.edge.1 := by
  classical
  simp only [dartLnPath, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, dartMidVerts, List.mem_map] at hw
  rcases hw with rfl | ⟨i, _, hi⟩ | rfl
  · rfl
  · rw [← hi]; split_ifs <;> rfl
  · rfl

private theorem dartLnPath_nodup {α β : Type*} (G : Graph α β) [G.Loopless] (n : ℕ)
    (d : DynDart G) : (dartLnPath G n d).Nodup := by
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

private theorem mem_dartLnPath_of_edge_eq {α β : Type*} (G : Graph α β) (n : ℕ)
    (d : DynDart G) (w : LnVert G n) (hw : lnVertEdge w = d.edge.1) : w ∈ dartLnPath G n d := by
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

private theorem dartLnPath_isChain {α β γ δ : Type*} (G : Graph α β) [G.Loopless]
    (H : Graph γ δ) (c : E(G) → V(H)) {n : ℕ} (hn : 2 ≤ n) (d : DynDart G) :
    (dartLnPath G n d).IsChain (LnH G H c n).Adj := by
  classical
  have hne : d.fst ≠ d.snd := d.isLink.ne
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hm : dartMidVerts G 2 d = [] := by simp [dartMidVerts]
    rw [dartLnPath, hm, List.nil_append, List.isChain_cons_cons, lnH_adj_inl_inl]
    exact ⟨Or.inr ⟨hne, parallel_self_of_mem d.edge.2, Or.inl rfl⟩, List.isChain_singleton _⟩
  · have hpos : 0 < n - 2 := by omega
    let m := dartMidVerts G n d
    have hm_len : m.length = n - 2 := by simp [m, dartMidVerts]
    have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlink_ends := d.isLink.eq_and_eq_or_eq_and_eq (edgeEndsPair_isLink G d.edge)
    have hm_chain : m.IsChain (LnH G H c n).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj; rw [hm_len] at hj
      simp only [m, dartMidVerts, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnH_adj_inr_inr]
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (by dsimp; omega)⟩
    have hhead_adj : (LnH G H c n).Adj (.inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩)
        (m.head hm_ne) := by
      rw [List.head_eq_getElem hm_ne]
      simp only [m, dartMidVerts, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnH_adj_inl_inr]
      · exact ⟨rfl, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨(hlink_ends.resolve_left (fun h ↦ h1 h.1)).1, by dsimp; omega⟩⟩
    have hlast_adj : (LnH G H c n).Adj (m.getLast hm_ne)
        (.inl ⟨d.snd, d.edge.1, d.isLink.inc_right⟩) := by
      rw [List.getLast_eq_getElem hm_ne]
      simp only [m, dartMidVerts, List.length_map, List.length_finRange, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      split_ifs with h1 <;> rw [lnH_adj_inr_inl]
      · refine ⟨rfl, Or.inr ⟨?_, by dsimp; omega⟩⟩
        exact (hlink_ends.resolve_right (fun h ↦ (edgeEndsPair_ne G d.edge) (h1.symm.trans h.1))).2
      · exact ⟨rfl, Or.inl ⟨(hlink_ends.resolve_left (fun h ↦ h1 h.1)).2, by dsimp; omega⟩⟩
    change List.IsChain (LnH G H c n).Adj
      (.inl ⟨d.fst, d.edge.1, d.isLink.inc_left⟩ :: (m ++ [_]))
    rw [List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, hm_chain.append (List.isChain_singleton _) ?_⟩
    · rw [List.head?_append_of_ne_nil _ hm_ne, List.head?_eq_some_head hm_ne,
        Option.mem_some_iff] at hy
      exact hy ▸ hhead_adj
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hm_ne, Option.mem_some_iff] at hx
      rw [List.head?_singleton, Option.mem_some_iff] at hy
      subst hx hy; exact hlast_adj

private theorem lnH_adj_of_dynamicStep {α β γ δ : Type*} {G : Graph α β} [G.Loopless]
    {H : Graph γ δ} {c : E(G) → V(H)} (n : ℕ) {d₁ d₂ : DynDart G}
    (hstep : DynamicStep G H c (d₁.fst, d₁.snd, d₁.edge.1) (d₂.fst, d₂.snd, d₂.edge.1))
    (hne : d₁.edge ≠ d₂.edge) :
    (LnH G H c n).Adj (.inl ⟨d₁.snd, d₁.edge.1, d₁.isLink.inc_right⟩)
      (.inl ⟨d₂.fst, d₂.edge.1, d₂.isLink.inc_left⟩) := by
  rw [dynamicStep_def] at hstep
  rw [lnH_adj_inl_inl]
  have hedge_ne : d₁.edge.1 ≠ d₂.edge.1 := fun h ↦ hne (Subtype.ext h)
  rcases hstep with ⟨hfst, hsnd⟩ | ⟨hjoin, hadj⟩
  · refine Or.inr ⟨?_, ?_, Or.inr hedge_ne⟩
    · dsimp only at hfst hsnd
      change d₁.snd ≠ d₂.fst
      rw [← hfst]
      exact d₁.isLink.ne.symm
    · rw [parallel_def]
      refine ⟨d₁.fst, d₁.snd, d₁.isLink, ?_⟩
      dsimp only at hfst hsnd
      rw [hfst, hsnd]
      exact d₂.isLink
  · dsimp only at hjoin
    refine Or.inl ⟨hjoin, hedge_ne, hadj d₁.edge.2 d₂.edge.2⟩

end Helpers

section ForwardDirection

/-- If an `H`-colored loopless multigraph `G` admits a closed Euler dynamic `H`-trail, then
`LnH G H c n` is Hamiltonian for every `n ≥ 2` on which `LnVert G n` is finite. -/
theorem hasClosedEulerDynamicHTrail_to_hamiltonian
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [G.Loopless] (hTrail : HasClosedEulerDynamicHTrail G H c)
    (n : ℕ) (hn : 2 ≤ n) [DecidableEq (LnVert G n)] [Fintype (LnVert G n)] :
    (LnH G H c n).IsHamiltonian := by
  classical
  rw [hasClosedEulerDynamicHTrail_def] at hTrail
  obtain ⟨W, hWEul, hWCl⟩ := hTrail
  rw [DynamicHWalk.isEuler_def] at hWEul
  let D := toDartSeq W hWEul.1 hWCl
  have hD_valid := D.valid
  rw [isValidDartCycle_def] at hD_valid
  obtain ⟨hD_len, hD_nodup, hD_link, hD_chain, hD_wrap⟩ := hD_valid
  have hDEul : D.IsEuler := (toDartSeq_isEuler_iff W hWEul.1 hWCl).mpr hWEul
  rw [DynamicDartSeq.isEuler_def, DynamicDartSeq.edges_def] at hDEul
  let ds : List (DynDart G) := D.darts.attach.map
    fun ⟨d, hd⟩ ↦ ⟨d.1, d.2.1, ⟨d.2.2, (hD_link d hd).edge_mem⟩, hD_link d hd⟩
  have hds_len : ds.length = D.darts.length := by simp [ds]
  have hD_ne : D.darts ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hds_ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hds_map_val : ds.map (fun d ↦ d.edge.1) = D.darts.map (·.2.2) := by
    refine List.ext_getElem (by simp [ds]) fun i _ _ ↦ by simp [ds]
  have hds_nodup : (ds.map (fun d ↦ d.edge)).Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    change (ds.map (fun d ↦ d.edge.1)).Nodup
    rw [hds_map_val]
    exact hD_nodup
  have hds_pw : ds.Pairwise (fun d₁ d₂ ↦ d₁.edge ≠ d₂.edge) := List.pairwise_map.mp hds_nodup
  have hds_chain2 : ds.IsChain
      (fun d₁ d₂ ↦ DynamicStep G H c (d₁.fst, d₁.snd, d₁.edge.1) (d₂.fst, d₂.snd, d₂.edge.1) ∧
        d₁.edge ≠ d₂.edge) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hiD : i + 1 < D.darts.length := by omega
    have hstep_i := List.isChain_iff_getElem.mp hD_chain i hiD
    have hget_i : (ds[i].fst, ds[i].snd, ds[i].edge.1) = D.darts[i] := by
      simp [ds]
    have hget_i1 : (ds[i + 1].fst, ds[i + 1].snd, ds[i + 1].edge.1) = D.darts[i + 1] := by
      simp [ds]
    refine ⟨?_, List.pairwise_iff_getElem.mp hds_pw i (i + 1) (by omega) (by omega) (by omega)⟩
    rw [hget_i, hget_i1]
    exact hstep_i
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
    have he_D : lnVertEdge v ∈ D.darts.map (·.2.2) := hDEul (lnVertEdge v) he_mem
    rw [← hds_map_val, List.mem_map] at he_D
    obtain ⟨d, hd, hed⟩ := he_D
    exact List.mem_flatMap.mpr ⟨d, hd, mem_dartLnPath_of_edge_eq G n d v hed.symm⟩
  have hL_len : 3 ≤ L.length := by
    have hflat : L.length = (ds.map (fun d ↦ (dartLnPath G n d).length)).sum := by
      simp [L, List.length_flatMap]
    have hconst : ds.map (fun d ↦ (dartLnPath G n d).length) = List.replicate ds.length n := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp [dartLnPath_length G hn]
    rw [hflat, hconst, List.sum_replicate, smul_eq_mul, hds_len]
    exact le_trans (by omega : 3 ≤ 2 * 2) (Nat.mul_le_mul hD_len hn)
  have hL_chain : L.IsChain (LnH G H c n).Adj := by
    refine isChain_flatMap_of_chain _ _ (dartLnPath G n) (dartLnPath_ne_nil G n)
      (dartLnPath_isChain G H c hn) (fun d₁ d₂ hrel ↦ ?_) hds_chain2
    rw [dartLnPath_getLast, dartLnPath_head]
    exact lnH_adj_of_dynamicStep n hrel.1 hrel.2
  have hL_wrap : ∀ hne : L ≠ [], (LnH G H c n).Adj (L.getLast hne) (L.head hne) := by
    intro hne
    have hhd : L.head hne = (dartLnPath G n (ds.head hds_ne)).head (dartLnPath_ne_nil G n _) :=
      DynamicHWalk.head_flatMap_of_ne_nil (dartLnPath G n) ds hds_ne
        (fun d _ ↦ dartLnPath_ne_nil G n d)
    have hlt : L.getLast hne =
        (dartLnPath G n (ds.getLast hds_ne)).getLast (dartLnPath_ne_nil G n _) :=
      DynamicHWalk.getLast_flatMap_of_ne_nil (dartLnPath G n) ds hds_ne
        (fun d _ ↦ dartLnPath_ne_nil G n d)
    rw [hlt, hhd, dartLnPath_getLast, dartLnPath_head]
    have h0 : ds.head hds_ne = ds[0] := List.head_eq_getElem hds_ne
    have hl : ds.getLast hds_ne = ds[ds.length - 1] := List.getLast_eq_getElem hds_ne
    have hstep_wrap : DynamicStep G H c
        ((ds.getLast hds_ne).fst, (ds.getLast hds_ne).snd, (ds.getLast hds_ne).edge.1)
        ((ds.head hds_ne).fst, (ds.head hds_ne).snd, (ds.head hds_ne).edge.1) := by
      have hlast_eq :
          ((ds.getLast hds_ne).fst, (ds.getLast hds_ne).snd, (ds.getLast hds_ne).edge.1) =
            D.darts.getLast hD_ne := by
        rw [hl, List.getLast_eq_getElem hD_ne]
        simp [ds, hds_len]
      have hhead_eq :
          ((ds.head hds_ne).fst, (ds.head hds_ne).snd, (ds.head hds_ne).edge.1) =
            D.darts.head hD_ne := by
        rw [h0, List.head_eq_getElem hD_ne]
        simp [ds]
      rw [hlast_eq, hhead_eq]
      exact hD_wrap hD_ne
    have hedge : (ds.getLast hds_ne).edge ≠ (ds.head hds_ne).edge := by
      rw [hl, h0]
      exact (List.pairwise_iff_getElem.mp hds_pw 0 (ds.length - 1)
        (by omega) (by omega) (by omega)).symm
    exact lnH_adj_of_dynamicStep n hstep_wrap hedge
  exact isHamiltonian_of_cyclicList L hL_nodup hL_mem hL_len hL_chain hL_wrap

/-- If an `H`-colored loopless multigraph `G` admits a closed Euler dynamic `H`-trail, then
`L2H G H c` is Hamiltonian. -/
theorem hasClosedEulerDynamicHTrail_to_l2H_isHamiltonian
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [G.Loopless] (hTrail : HasClosedEulerDynamicHTrail G H c)
    [DecidableEq (L2Vert G)] [Fintype (L2Vert G)] :
    (L2H G H c).IsHamiltonian := by
  classical
  have : DecidableEq (LnVert G 2) := Classical.decEq _
  have : Fintype (LnVert G 2) := Fintype.ofEquiv (L2Vert G) (lnVertTwoEquiv G).symm
  exact isHamiltonian_of_iso (lnH_two_iso G H c)
    (hasClosedEulerDynamicHTrail_to_hamiltonian hTrail 2 le_rfl)

end ForwardDirection

section ReverseDirection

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

private theorem neighborSet_toSubgraph_inr_eq {α β γ δ : Type*} (G : Graph α β) [G.Loopless]
    (H : Graph γ δ) (c : E(G) → V(H)) {n : ℕ} [DecidableEq (LnVert G n)] {a : LnVert G n}
    {C : (LnH G H c n).Walk a a} (hC : C.IsHamiltonianCycle) (e : E(G)) (i : Fin (n - 2)) :
    C.toSubgraph.neighborSet (.inr (e, i)) = (LnH G H c n).neighborSet (.inr (e, i)) := by
  classical
  have hsub : C.toSubgraph.neighborSet (.inr (e, i)) ⊆ (LnH G H c n).neighborSet (.inr (e, i)) :=
    fun _ hw ↦ C.toSubgraph.adj_sub hw
  have hfin : ((LnH G H c n).neighborSet (.inr (e, i))).Finite := by
    rw [lnH_neighborSet_inr]; exact Set.toFinite _
  have h1 : (C.toSubgraph.neighborSet (.inr (e, i))).ncard = 2 :=
    hC.isCycle.ncard_neighborSet_toSubgraph_eq_two (hC.mem_support _)
  have h2 : ((LnH G H c n).neighborSet (.inr (e, i))).ncard = 2 :=
    ncard_neighborSet_inr_eq_two G H c n e i
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) hfin

private theorem toSubgraph_adj_midEnd {α β γ δ : Type*} (G : Graph α β) [G.Loopless]
    (H : Graph γ δ) (c : E(G) → V(H)) {n : ℕ} (hn : 3 ≤ n) [DecidableEq (LnVert G n)]
    {a : LnVert G n} {C : (LnH G H c n).Walk a a} (hC : C.IsHamiltonianCycle) (u : L2Vert G) :
    C.toSubgraph.Adj (.inl u) (midEnd G n hn u) := by
  rcases midEnd_eq_prev_or_next G n hn u with ⟨_, hmid, hprev⟩ | ⟨_, hmid, hnext⟩
  · rw [hmid, SimpleGraph.Subgraph.adj_comm, ← hprev, ← SimpleGraph.Subgraph.mem_neighborSet,
      neighborSet_toSubgraph_inr_eq G H c hC, SimpleGraph.mem_neighborSet]
    exact lnH_adj_prevVert G H c n ⟨u.edge, u.edge_mem⟩ ⟨0, by omega⟩
  · rw [hmid, SimpleGraph.Subgraph.adj_comm, ← hnext, ← SimpleGraph.Subgraph.mem_neighborSet,
      neighborSet_toSubgraph_inr_eq G H c hC, SimpleGraph.mem_neighborSet]
    exact lnH_adj_nextVert G H c n ⟨u.edge, u.edge_mem⟩ ⟨n - 3, by omega⟩

private theorem walk_getVert_eq_of_toSubgraph_neighbor_ne {V : Type*}
    {H : SimpleGraph V} {a : V} {C : H.Walk a a} (hC : C.IsCycle) {s : ℕ} (hs0 : 0 < s)
    (hslt : s < C.length) {x y : V} (hy : C.toSubgraph.Adj (C.getVert s) y) (hne : x ≠ y)
    (hprev : C.getVert (s - 1) = x) :
    C.getVert (s + 1) = y := by
  have hy_mem : y ∈ C.toSubgraph.neighborSet (C.getVert s) := hy
  rw [hC.neighborSet_toSubgraph_internal (Nat.ne_of_gt hs0) hslt,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
  exact hy_mem.elim (fun heq ↦ (hne (hprev.symm.trans heq.symm)).elim) Eq.symm

private theorem block_traversal {α β γ δ : Type*} (G : Graph α β) [G.Loopless]
    (H : Graph γ δ) (c : E(G) → V(H)) {n : ℕ} (hn : 3 ≤ n) [DecidableEq (LnVert G n)]
    {u₀ : L2Vert G} {C : (LnH G H c n).Walk (.inl u₀) (.inl u₀)} (hC : C.IsHamiltonianCycle)
    {t₀ : ℕ} (ht₀ : t₀ + n ≤ C.length) {u : L2Vert G} (hu : C.getVert t₀ = .inl u)
    (hmid : C.getVert (t₀ + 1) = midEnd G n hn u) :
    ∃ v : L2Vert G,
      C.getVert (t₀ + n - 1) = .inl v ∧
      G.IsLink u.edge u.fst v.fst ∧
      v.edge = u.edge ∧
      C.getVert (t₀ + n - 2) = midEnd G n hn v ∧
      (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ n - 2 ∧
        C.getVert (t₀ + idx) = .inr (⟨u.edge, u.edge_mem⟩, ⟨0, by omega⟩)) ∧
      (∃ u' : L2Vert G,
        C.getVert (t₀ + n) = .inl u' ∧
        (LnH G H c n).Adj (.inl v) (.inl u') ∧
        (t₀ + n < C.length → C.getVert (t₀ + n + 1) = midEnd G n hn u')) := by
  classical
  let e : E(G) := ⟨u.edge, u.edge_mem⟩
  have hmid_step : ∀ {s : ℕ} (hs0 : 0 < s) (hslt : s < C.length)
      {i : Fin (n - 2)} (hget : C.getVert s = .inr (e, i)),
      (C.getVert (s - 1) = prevVert G n e i → C.getVert (s + 1) = nextVert G n e i) ∧
      (C.getVert (s - 1) = nextVert G n e i → C.getVert (s + 1) = prevVert G n e i) := by
    intro s hs0 hslt i hget
    have hadj_p : C.toSubgraph.Adj (C.getVert s) (prevVert G n e i) := by
      rw [hget, ← SimpleGraph.Subgraph.mem_neighborSet, neighborSet_toSubgraph_inr_eq G H c hC,
        SimpleGraph.mem_neighborSet]
      exact lnH_adj_prevVert G H c n e i
    have hadj_n : C.toSubgraph.Adj (C.getVert s) (nextVert G n e i) := by
      rw [hget, ← SimpleGraph.Subgraph.mem_neighborSet, neighborSet_toSubgraph_inr_eq G H c hC,
        SimpleGraph.mem_neighborSet]
      exact lnH_adj_nextVert G H c n e i
    have hne := prevVert_ne_nextVert G n e i
    exact ⟨walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle hs0 hslt hadj_n hne,
      walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle hs0 hslt hadj_p hne.symm⟩
  have hv_block : ∃ v : L2Vert G,
      C.getVert (t₀ + n - 1) = .inl v ∧
      G.IsLink u.edge u.fst v.fst ∧
      v.edge = u.edge ∧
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
      refine ⟨v, hget_end, h1 ▸ edgeEndsPair_isLink G e, rfl, hlast_s.trans hmid_v.symm,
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
        (edgeEndsPair_eq_or_eq u).resolve_left h1 ▸ (edgeEndsPair_isLink G e).symm, rfl,
        hlast_s.trans hmid_v.symm,
        ⟨n - 2, by omega, le_rfl, by rw [← Nat.add_sub_assoc (by omega : 2 ≤ n)]; exact hlast_s⟩⟩
  obtain ⟨v, hv_end, hv_link, hv_edge, hmid_v, hidx⟩ := hv_block
  refine ⟨v, hv_end, hv_link, hv_edge, hmid_v, hidx, ?_⟩
  have htn_ne_mid : C.getVert (t₀ + n) ≠ midEnd G n hn v := by
    by_cases hlt : t₀ + n < C.length
    · have hne := (hC.isCycle.getVert_sub_one_ne_getVert_add_one (i := t₀ + n - 1) (by omega)).symm
      rw [show t₀ + n - 1 + 1 = t₀ + n by omega,
        show t₀ + n - 1 - 1 = t₀ + n - 2 by omega, hmid_v] at hne
      exact hne
    · rw [show t₀ + n = C.length by omega, C.getVert_length]
      rcases midEnd_eq_prev_or_next G n hn v with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;>
        · rw [hm]; exact Sum.inl_ne_inr
  have hadj_next : (LnH G H c n).Adj (.inl v) (C.getVert (t₀ + n)) := by
    have ha := (C.toSubgraph_adj_getVert (i := t₀ + n - 1) (by omega)).adj_sub
    rwa [hv_end, show t₀ + n - 1 + 1 = t₀ + n by omega] at ha
  cases hnext_vert : C.getVert (t₀ + n) with
  | inr p =>
    rcases p with ⟨g, j⟩
    rw [hnext_vert, lnH_adj_inl_inr] at hadj_next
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
    rw [hnext_vert] at hadj_next
    refine ⟨u', rfl, hadj_next, fun hlt ↦ ?_⟩
    have hadj_u' : C.toSubgraph.Adj (C.getVert (t₀ + n)) (midEnd G n hn u') := by
      rw [hnext_vert]; exact toSubgraph_adj_midEnd G H c hn hC u'
    have hne_end : C.getVert (t₀ + n - 1) ≠ midEnd G n hn u' := by
      rw [hv_end]
      rcases midEnd_eq_prev_or_next G n hn u' with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;>
        · rw [hm]; exact Sum.inl_ne_inr
    exact walk_getVert_eq_of_toSubgraph_neighbor_ne hC.isCycle (by omega) hlt hadj_u' hne_end rfl

/-- If `G` is a loopless multigraph and `LnH G H c n` is Hamiltonian for some fixed `n ≥ 3`, then
`G` admits a closed Euler dynamic `H`-trail. -/
theorem hasClosedEulerDynamicHTrail_of_isHamiltonian
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [G.Loopless] {n : ℕ} (hn : 3 ≤ n)
    [DecidableEq (LnVert G n)] [Fintype (LnVert G n)]
    (hHam : (LnH G H c n).IsHamiltonian) :
    HasClosedEulerDynamicHTrail G H c := by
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
    have hsub_n : (LnH G H c n).neighborSet (.inl u₀) ⊆ {m₀} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      cases w with
      | inl v =>
        rw [lnH_adj_inl_inl] at hw
        have heq_e : u₀.edge = v.edge :=
          (congrArg Subtype.val
            (Subsingleton.elim (⟨v.edge, v.edge_mem⟩ : E(G)) e₀)).symm
        rcases hw with ⟨_, hne, _⟩ | ⟨_, _, hn2 | hne⟩
        · exact (hne heq_e).elim
        · omega
        · exact (hne heq_e).elim
      | inr p =>
        rcases p with ⟨g, j⟩
        rw [lnH_adj_inl_inr] at hw
        have hg : g = e₀ := Subsingleton.elim g e₀; subst hg
        rcases hw.2 with ⟨_, hj0⟩ | ⟨hu2, _⟩
        · exact Set.mem_singleton_iff.mpr (congrArg Sum.inr (Prod.ext rfl (Fin.ext hj0)))
        · exact ((edgeEndsPair_ne G e₀) hu2).elim
    have hnc1 : ((LnH G H c n).neighborSet (.inl u₀)).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub_n (Set.toFinite {m₀})
    have hnc2 : (C.toSubgraph.neighborSet (.inl u₀)).ncard = 2 :=
      hC.isCycle.ncard_neighborSet_toSubgraph_eq_two (hC.mem_support (.inl u₀))
    have hnc_le : (C.toSubgraph.neighborSet (.inl u₀)).ncard ≤
        ((LnH G H c n).neighborSet (.inl u₀)).ncard :=
      Set.ncard_le_ncard (fun _ hw ↦ C.toSubgraph.adj_sub hw) (Set.toFinite _)
    omega
  let C₁ := C.rotate (.inl u₀) (hC.mem_support (.inl u₀))
  have hC₁ : C₁.IsHamiltonianCycle := hC.rotate (hC.mem_support (.inl u₀))
  have hadj_m0 : C₁.toSubgraph.Adj (.inl u₀) (.inr (e₀, ⟨0, by omega⟩)) := by
    have hm0 : midEnd G n hn u₀ = .inr (e₀, ⟨0, by omega⟩) := by simp [midEnd, u₀]
    exact hm0 ▸ toSubgraph_adj_midEnd G H c hn hC₁ u₀
  let C' : (LnH G H c n).Walk (.inl u₀) (.inl u₀) :=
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
    | zero => intro hq0; exact ⟨u₀, by simp [C'.getVert_zero], by simpa using hget1_C'⟩
    | succ k ih =>
      intro hkq
      obtain ⟨u, hu, hmid⟩ := ih (by omega)
      have htn : k * n + n ≤ C'.length := by
        rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hkq)
      obtain ⟨_, _, _, _, _, _, u', hu', _, hnext⟩ := block_traversal G H c hn hC' htn hu hmid
      have hlt : k * n + n < C'.length := by
        rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_lt_mul_of_pos_right hkq (by omega)
      rw [Nat.succ_mul]; exact ⟨u', hu', hnext hlt⟩
  let blockVert (k : ℕ) : L2Vert G := if hk : k < q then (hblocks k hk).choose else u₀
  have hblockVert_get : ∀ k ≤ q, C'.getVert (k * n) = .inl (blockVert k) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [blockVert, lt_irrefl q, ↓reduceDIte, ← hC'len, C'.getVert_length]
    · simp only [blockVert, hlt, ↓reduceDIte]; exact (hblocks k hlt).choose_spec.1
  let dart (k : ℕ) : α × α × β :=
    ((blockVert k).fst, (blockVert k).inc.other, (blockVert k).edge)
  have hd_step : ∀ k (hk : k < q),
      DynamicStep G H c (dart k) (dart ((k + 1) % q)) ∧
      (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ n - 2 ∧
        C'.getVert (k * n + idx) =
          .inr (⟨(blockVert k).edge, (blockVert k).edge_mem⟩, ⟨0, by omega⟩)) := by
    intro k hk
    have hu : C'.getVert (k * n) = .inl (blockVert k) := hblockVert_get k (by omega)
    have hmid : C'.getVert (k * n + 1) = midEnd G n hn (blockVert k) := by
      simpa only [blockVert, hk, ↓reduceDIte] using (hblocks k hk).choose_spec.2
    have htn : k * n + n ≤ C'.length := by
      rw [hC'len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk
    obtain ⟨v, _, hv_link, hv_edge, _, hidx, u', hu', hadj_vu', _⟩ :=
      block_traversal G H c hn hC' htn hu hmid
    refine ⟨?_, hidx⟩
    let k' := (k + 1) % q
    have hu'_eq : u' = blockVert k' := by
      rcases lt_or_eq_of_le (by omega : k + 1 ≤ q) with hk1 | hkq
      · have hk'_eq : k' = k + 1 := Nat.mod_eq_of_lt hk1
        have hnext := hblockVert_get (k + 1) hk
        rw [Nat.succ_mul, hu', Sum.inl.injEq] at hnext
        rw [hk'_eq]
        exact hnext
      · have hk'_eq : k' = 0 := by simp [k', hkq]
        have h0_eq : blockVert 0 = u₀ := by
          have h0 := hblockVert_get 0 (by omega)
          rw [Nat.zero_mul, C'.getVert_zero, Sum.inl.injEq] at h0
          exact h0.symm
        have hlen_eq : k * n + n = C'.length := by
          rw [hC'len, ← Nat.add_one_mul, hkq]
        rw [hlen_eq, C'.getVert_length, Sum.inl.injEq] at hu'
        rw [hk'_eq, h0_eq]
        exact hu'.symm
    have hadj_v : (LnH G H c n).Adj (.inl v) (.inl (blockVert k')) := hu'_eq ▸ hadj_vu'
    have hv_fst : v.fst = (blockVert k).inc.other := by
      rcases ((blockVert k).inc.isLink_other).eq_and_eq_or_eq_and_eq hv_link with
        ⟨_, heq⟩ | ⟨hbad, _⟩
      · exact heq.symm
      · exact (hv_link.ne hbad).elim
    rw [lnH_adj_inl_inl] at hadj_v
    rw [dynamicStep_def]
    rcases hadj_v with ⟨hfst, _, hadj⟩ | ⟨hfst_ne, hpar, _⟩
    · refine Or.inr ⟨hv_fst.symm.trans hfst, fun h₁ h₂ ↦ ?_⟩
      have he₁ : (⟨(dart k).2.2, h₁⟩ : E(G)) = ⟨v.edge, v.edge_mem⟩ :=
        Subtype.ext hv_edge.symm
      have he₂ : (⟨(dart k').2.2, h₂⟩ : E(G)) = ⟨(blockVert k').edge, (blockVert k').edge_mem⟩ :=
        rfl
      rw [he₁, he₂]
      exact hadj
    · have hpar' : Parallel G (blockVert k).edge (blockVert k').edge := hv_edge ▸ hpar
      rcases hpar'.eq_and_eq_or_eq_and_eq (blockVert k).inc.isLink_other
          (blockVert k').inc.isLink_other with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact (hfst_ne (hv_fst.trans h2)).elim
  let darts : List (α × α × β) := (List.range q).map dart
  have hdarts_len : darts.length = q := by simp [darts]
  have hdarts_inj : ∀ r₁ r₂ : ℕ, r₁ < q → r₂ < q → (blockVert r₁).edge = (blockVert r₂).edge →
      r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ hedge
    obtain ⟨idx₁, h1a, h1b, hget₁⟩ := (hd_step r₁ hr₁).2
    obtain ⟨idx₂, h2a, h2b, hget₂⟩ := (hd_step r₂ hr₂).2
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
  have hdarts_edges : darts.map (·.2.2) = (List.range q).map (fun r ↦ (blockVert r).edge) := by
    simp [darts, dart, Function.comp_def]
  have hdarts_nodup : (darts.map (·.2.2)).Nodup := by
    rw [hdarts_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_range] at hr₁ hr₂; exact hdarts_inj r₁ r₂ hr₁ hr₂ heq
  have hdarts_valid : IsValidDartCycle G H c darts := by
    rw [isValidDartCycle_def]
    refine ⟨by omega, hdarts_nodup, ?_, ?_, ?_⟩
    · intro d hd
      rw [List.mem_map] at hd
      obtain ⟨r, _, rfl⟩ := hd
      exact (blockVert r).inc.isLink_other
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hiq : i + 1 < q := by omega
      simp only [darts, List.getElem_map, List.getElem_range]
      have hmod : (i + 1) % q = i + 1 := Nat.mod_eq_of_lt hiq
      simpa [hmod] using (hd_step i (by omega)).1
    · intro hne
      have hhd : darts.head hne = dart 0 := by
        rw [List.head_eq_getElem hne]; simp [darts]
      have hlt : darts.getLast hne = dart (q - 1) := by
        rw [List.getLast_eq_getElem hne]; simp [darts]
      have hmod : (q - 1 + 1) % q = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_self]
      rw [hlt, hhd]
      simpa [hmod] using (hd_step (q - 1) (by omega)).1
  let D : DynamicDartSeq G H c := ⟨darts, hdarts_valid⟩
  have hFintypeE : Fintype E(G) := Fintype.ofFinite E(G)
  have hDEul : D.IsEuler := by
    rw [DynamicDartSeq.isEuler_def, DynamicDartSeq.edges_def]
    intro e he
    change e ∈ darts.map (·.2.2)
    have hfinset : (darts.map (·.2.2)).toFinset = E(G).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rw [Set.mem_toFinset]
        have hx' := List.mem_toFinset.mp hx
        rw [hdarts_edges, List.mem_map] at hx'
        obtain ⟨r, _, rfl⟩ := hx'
        exact (blockVert r).edge_mem
      · rw [List.toFinset_card_of_nodup hdarts_nodup, hdarts_edges, List.length_map,
          List.length_range, ← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq E(G)]
    exact List.mem_toFinset.mp (hfinset ▸ Set.mem_toFinset.mpr he)
  rw [hasClosedEulerDynamicHTrail_def]
  exact ⟨ofDartSeq D, (ofDartSeq_isEuler_iff D).mpr hDEul, ofDartSeq_isClosed D⟩

/-- If `G` is a loopless multigraph and `LnH G H c n` is Hamiltonian for some `n ≥ 3`, then `G`
admits a closed Euler dynamic `H`-trail. -/
theorem hasClosedEulerDynamicHTrail_of_exists_isHamiltonian
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [G.Loopless]
    (h : ∃ (n : ℕ) (_ : DecidableEq (LnVert G n)) (_ : Fintype (LnVert G n)),
      3 ≤ n ∧ (LnH G H c n).IsHamiltonian) :
    HasClosedEulerDynamicHTrail G H c := by
  rcases h with ⟨n, _, _, hn, hHam⟩
  exact hasClosedEulerDynamicHTrail_of_isHamiltonian hn hHam

/-- An `H`-colored loopless multigraph `G` with finitely many edges admits a closed Euler dynamic
`H`-trail if and only if `LnH G H c n` is Hamiltonian for every `n ≥ 3`. -/
theorem hasClosedEulerDynamicHTrail_iff_forall_isHamiltonian
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [Finite E(G)] [G.Loopless] :
    HasClosedEulerDynamicHTrail G H c ↔
      ∀ n : ℕ, 3 ≤ n → ∀ [DecidableEq (LnVert G n)] [Fintype (LnVert G n)],
        (LnH G H c n).IsHamiltonian := by
  classical
  refine ⟨fun h n hn _ _ ↦
    hasClosedEulerDynamicHTrail_to_hamiltonian h n (by omega), fun h ↦ ?_⟩
  have : Fintype E(G) := Fintype.ofFinite E(G)
  have : DecidableEq (LnVert G 3) := Classical.decEq _
  have : Fintype (LnVert G 3) := inferInstance
  exact hasClosedEulerDynamicHTrail_of_isHamiltonian (n := 3) le_rfl (h 3 le_rfl)

/-- For any fixed `n ≥ 3` with `Fintype (LnVert G n)`, an `H`-colored loopless multigraph `G`
admits a closed Euler dynamic `H`-trail if and only if `LnH G H c n` is Hamiltonian. -/
theorem hasClosedEulerDynamicHTrail_iff_isHamiltonian_of
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [G.Loopless] {n : ℕ} (hn : 3 ≤ n)
    [DecidableEq (LnVert G n)] [Fintype (LnVert G n)] :
    HasClosedEulerDynamicHTrail G H c ↔ (LnH G H c n).IsHamiltonian := by
  exact ⟨fun h ↦ hasClosedEulerDynamicHTrail_to_hamiltonian h n (by omega),
    hasClosedEulerDynamicHTrail_of_isHamiltonian hn⟩

end ReverseDirection

end Papers.arxiv_2207_03623
