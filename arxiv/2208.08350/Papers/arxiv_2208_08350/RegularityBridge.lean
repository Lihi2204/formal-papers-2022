module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
public import Papers.arxiv_2208_08350.Defs
public import Papers.arxiv_2208_08350.RegularityFacts

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Regularity Matching-Path Bridge

This module formalizes the regularity matching-path bridge from Section 4 of
Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey number for a pair
of cycles* (`arXiv:2208.08350v1`):

1. **Multigraph Eulerian traversal in non-bipartite components**: given a matching `M` inside a
   non-bipartite connected component of `H`, extend `M` to a spanning tree `T`, locate an
   even-length tree path forming an odd cycle with a non-tree edge, and construct a walk of either
   parity of length `1 ≤ L.length ≤ 2 * #W - 1` traversing every edge of `M` at least once.
2. **Trimming and path lifting (`lemma_regularity_matching_paths_sharp`,
   `lemma_regularity_matching_paths`)**: trim every matching pair via
   `exists_stronglyUniform_highDeg_subset`, lift the reduced-graph walk to a short simple path
   (`≤ 2 * #P.parts + 3`), and splice odd-length paths inside the pairwise disjoint trimmed
   matching pairs via `exists_odd_path_in_trimmed_uniform_pair` to realize every path length `ℓ`
   with `2 * #P.parts + 5 ≤ ℓ ≤ (a - 12 * ε) * (2 * n)` (and hence `3 * #P.parts ≤ ℓ`).

## Main declarations

- `Papers.arxiv_2208_08350.lemma_regularity_matching_paths_sharp`
- `Papers.arxiv_2208_08350.lemma_regularity_matching_paths`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 4, Lemma  (lines 470–495):
    `lemma_regularity_matching_paths_sharp`, `lemma_regularity_matching_paths` (enforcing `w ≠ w'`
    for simple paths `Walk.IsPath` of length `ℓ ≥ 1`, standard for "two vertices" in graph
    theory).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Multigraph Eulerian Walks -/

section MultigraphWalk

private lemma walk_edges_countP_mem_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (x : V) :
    (p.edges.countP fun e ↦ decide (x ∈ e)) % 2 =
      ((if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 := by
  induction p with
  | nil => simp only [Walk.edges_nil, List.countP_nil]; split_ifs <;> omega
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.countP_cons, Nat.add_mod, ih]
    have hmem : (if decide (x ∈ s(a, b)) then 1 else 0) =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      rcases eq_or_ne x a with rfl | hxa <;> rcases eq_or_ne x b with rfl | hxb
      · exact absurd rfl hadj.ne
      all_goals simp [*, Sym2.mem_iff]
    rw [← Nat.add_mod, hmem]; split_ifs <;> omega

private lemma sum_edgeFinset_count_eq_length {α : Type*} [DecidableEq α]
    (S : Finset α) (l : List α) (hl : ∀ a ∈ l, a ∈ S) : ∑ a ∈ S, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    simp_rw [List.count_cons, Finset.sum_add_distrib, ih fun a ha ↦ hl a (.tail _ ha)]
    rw [Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne.symm]) (fun hn ↦ absurd hx hn)]
    simp [List.length_cons]

private lemma sum_edgeFinset_if_mem_count_eq_countP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (l : List (Sym2 V))
    (hl : ∀ e ∈ l, e ∈ G.edgeFinset) (x : V) :
    ∑ e ∈ G.edgeFinset, (if x ∈ e then l.count e else 0) = l.countP (fun e ↦ decide (x ∈ e)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    rw [List.countP_cons, ← ih fun e he ↦ hl e (.tail _ he)]
    have hsplit : ∑ e ∈ G.edgeFinset, (if x ∈ e then (a :: t).count e else 0) =
        (∑ e ∈ G.edgeFinset, if x ∈ e then t.count e else 0) +
          ∑ e ∈ G.edgeFinset, if x ∈ e then (if a == e then 1 else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [List.count_cons]; split_ifs <;> omega
    rw [hsplit, add_right_inj,
      Finset.sum_eq_single a (fun _ _ hne ↦ by simp [hne.symm]) (fun hn ↦ absurd ha hn)]
    by_cases hx : x ∈ a <;> simp [hx]

private lemma exists_adj_of_mem_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} {y : V}
    (he : e ∈ G.edgeFinset) (hy : y ∈ e) : ∃ z : V, G.Adj y z ∧ s(y, z) = e := by
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    rcases Sym2.mem_iff.mp hy with rfl | rfl; exacts [⟨b, hab, rfl⟩, ⟨a, hab.symm, Sym2.eq_swap⟩]

private lemma walk_length_le_sum_mult {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (mult : Sym2 V → ℕ)
    {a b : V} (w : G.Walk a b) (hw : ∀ e, w.edges.count e ≤ mult e) :
    w.length ≤ ∑ e ∈ G.edgeFinset, mult e := by
  rw [← w.length_edges, ← sum_edgeFinset_count_eq_length G.edgeFinset w.edges
    fun e he ↦ mem_edgeFinset.mpr (w.edges_subset_edgeSet he)]
  exact Finset.sum_le_sum fun e _ ↦ hw e

private lemma parity_sum_if_mem_sub_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (mult : Sym2 V → ℕ)
    {u v : V} (p : G.Walk u v) (hp : ∀ e, p.edges.count e ≤ mult e) (x : V) :
    ((∑ e ∈ G.edgeFinset, if x ∈ e then mult e - p.edges.count e else 0) +
      (if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 =
      (∑ e ∈ G.edgeFinset, if x ∈ e then mult e else 0) % 2 := by
  have hsub_sum : (∑ e ∈ G.edgeFinset, if x ∈ e then mult e - p.edges.count e else 0) +
      (∑ e ∈ G.edgeFinset, if x ∈ e then p.edges.count e else 0) =
      ∑ e ∈ G.edgeFinset, if x ∈ e then mult e else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs; exacts [Nat.sub_add_cancel (hp e), rfl]
  rw [sum_edgeFinset_if_mem_count_eq_countP p.edges
    (fun e he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet he)) x] at hsub_sum
  have := walk_edges_countP_mem_parity p x; omega

private lemma exists_closed_walk_le_of_even_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (mult : Sym2 V → ℕ)
    (heven : ∀ x : V, Even (∑ e ∈ G.edgeFinset, if x ∈ e then mult e else 0))
    (z : V) (hz : 0 < ∑ e ∈ G.edgeFinset, if z ∈ e then mult e else 0) :
    ∃ c : G.Walk z z, 0 < c.length ∧ ∀ e, c.edges.count e ≤ mult e := by
  set N : ℕ := ∑ e ∈ G.edgeFinset, mult e; have hstep : ∀ n : ℕ, ∀ (y : V) (w : G.Walk z y),
      0 < w.length → (∀ e, w.edges.count e ≤ mult e) → N - w.length = n →
      ∃ c : G.Walk z z, 0 < c.length ∧ ∀ e, c.edges.count e ≤ mult e := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y w hw_pos hw_le _
      by_cases hyz : y = z
      · subst hyz; exact ⟨w, hw_pos, hw_le⟩
      · have hrem_odd :
            Odd (∑ e ∈ G.edgeFinset, if y ∈ e then mult e - w.edges.count e else 0) := by
          have hsub := parity_sum_if_mem_sub_count mult w hw_le y
          simp only [hyz, ↓reduceIte] at hsub; obtain ⟨k, hk⟩ := heven y
          exact Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ by omega
        have hrem_pos : 0 < ∑ e ∈ G.edgeFinset, if y ∈ e then mult e - w.edges.count e else 0 :=
          Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hrem_odd
        obtain ⟨e, heG, he_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_pos.ne'
        have hy_e : y ∈ e := by_contra fun h ↦ by simp [h] at he_pos
        simp only [hy_e, ↓reduceIte] at he_pos
        obtain ⟨b, hab, rfl⟩ := exists_adj_of_mem_edgeFinset heG hy_e; let w' := w.concat hab
        have hw'_le : ∀ e', w'.edges.count e' ≤ mult e' := fun e' ↦ by
          rw [Walk.edges_concat, List.concat_eq_append, List.count_append, List.count_singleton]
          have := hw_le e'; by_cases heq : s(y, b) = e'; · subst heq; simp; omega
          · simp [heq, this]
        have := walk_length_le_sum_mult mult w' hw'_le; simp only [w', Walk.length_concat] at this
        exact ih (N - w'.length) (by rw [Walk.length_concat]; omega) b w'
          (by rw [Walk.length_concat]; omega) hw'_le rfl
  obtain ⟨e, heG, he_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
  have hz_e : z ∈ e := by_contra fun h ↦ by simp [h] at he_pos
  simp only [hz_e, ↓reduceIte] at he_pos
  obtain ⟨b, hab, rfl⟩ := exists_adj_of_mem_edgeFinset heG hz_e
  let w₀ : G.Walk z b := Walk.cons hab .nil
  have hw₀_le : ∀ e', w₀.edges.count e' ≤ mult e' := fun e' ↦ by
    rw [Walk.edges_cons, Walk.edges_nil, List.count_singleton]
    by_cases heq : s(z, b) = e'; · subst heq; simp; omega
    · simp [heq]
  exact hstep (N - w₀.length) b w₀ (by simp [w₀]) hw₀_le rfl

private def multGraph {V : Type*} (G : SimpleGraph V) (mult : Sym2 V → ℕ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ 0 < mult s(a, b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.ne_of_adj h.1 rfl⟩

private lemma exists_walk_count_eq_of_mult {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (mult : Sym2 V → ℕ) (u v : V)
    (hdeg : ∀ x : V, Even ((∑ e ∈ G.edgeFinset, if x ∈ e then mult e else 0) +
      (if x = u then 1 else 0) + (if x = v then 1 else 0)))
    (hconn : ∀ e ∈ G.edgeFinset, mult e ≠ 0 → ∃ x ∈ e, (multGraph G mult).Reachable u x) :
    ∃ p : G.Walk u v, ∀ e ∈ G.edgeFinset, p.edges.count e = mult e := by
  let Gm := multGraph G mult; have hGm_le : Gm ≤ G := fun _ _ h ↦ h.1
  have hp0 : ∃ p₀ : G.Walk u v, ∀ e, p₀.edges.count e ≤ mult e := by
    by_cases huv : u = v; · subst huv; exact ⟨.nil, fun _ ↦ by simp⟩
    · have hv_odd : Odd (∑ e ∈ G.edgeFinset, if v ∈ e then mult e else 0) := by
        have hdv := hdeg v; simp only [huv, eq_comm (a := v) (b := u), ↓reduceIte] at hdv
        obtain ⟨k, hk⟩ := hdv; exact ⟨k - 1, by omega⟩
      have hv_pos : 0 < ∑ e ∈ G.edgeFinset, if v ∈ e then mult e else 0 :=
        Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hv_odd
      obtain ⟨e₀, he₀G, he₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_pos.ne'
      have hv_e₀ : v ∈ e₀ := by_contra fun h ↦ by simp [h] at he₀_pos
      simp only [hv_e₀, ↓reduceIte] at he₀_pos; obtain ⟨x, hx_e₀, hux⟩ := hconn e₀ he₀G he₀_pos
      have hxv : Gm.Reachable x v := by
        obtain ⟨w, hvw, rfl⟩ := exists_adj_of_mem_edgeFinset he₀G hv_e₀
        have hGm_vw : Gm.Adj v w := ⟨hvw, Nat.pos_of_ne_zero he₀_pos⟩
        rcases Sym2.mem_iff.mp hx_e₀ with rfl | rfl; exacts [.rfl, hGm_vw.symm.reachable]
      obtain ⟨q, hq_path⟩ := (hux.trans hxv).exists_isPath
      let hp := q.mapLe hGm_le; have hnd := (hq_path.mapLe hGm_le).edges_nodup
      refine ⟨hp, fun e ↦ ?_⟩
      by_cases he_mem : e ∈ hp.edges
      · rw [List.count_eq_one_of_mem hnd he_mem, Walk.edges_mapLe_eq_edges] at *
        obtain ⟨d, _, he_d⟩ := List.mem_map.mp he_mem
        change d.edge = e at he_d; rw [← he_d]; exact d.adj.2
      · simp [List.count_eq_zero.mpr he_mem]
  obtain ⟨p₀, hp₀⟩ := hp0; set N : ℕ := ∑ e ∈ G.edgeFinset, mult e
  have hloop : ∀ n : ℕ, ∀ p : G.Walk u v, (∀ e, p.edges.count e ≤ mult e) → N - p.length = n →
      ∃ p' : G.Walk u v, ∀ e ∈ G.edgeFinset, p'.edges.count e = mult e := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hp _; let rem : Sym2 V → ℕ := fun e ↦ mult e - p.edges.count e
      by_cases hdone : ∀ e ∈ G.edgeFinset, rem e = 0
      · exact ⟨p, fun e he ↦ by have := hdone e he; have := hp e; dsimp only [rem] at *; omega⟩
      · push Not at hdone; obtain ⟨e₁, he₁G, he₁_ne⟩ := hdone
        have he₁_pos : 0 < rem e₁ := Nat.pos_of_ne_zero he₁_ne
        obtain ⟨x₁, hx₁_e₁, ⟨w_r⟩⟩ := hconn e₁ he₁G (by dsimp only [rem] at he₁_pos; omega)
        have hfind : ∀ {a b : V} (w : Gm.Walk a b), a ∈ p.support →
            (0 < ∑ e ∈ G.edgeFinset, if b ∈ e then rem e else 0) →
            ∃ z ∈ p.support, 0 < ∑ e ∈ G.edgeFinset, if z ∈ e then rem e else 0 := by
          intro a b w ha hb_pos; induction w with
          | nil => exact ⟨_, ha, hb_pos⟩
          | @cons a' b' _ hadj _ ihw =>
            by_cases hrem : 0 < rem s(a', b')
            · exact ⟨a', ha, Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨s(a', b'), mem_edgeFinset.mpr hadj.1, by simp [hrem]⟩⟩
            · have hcnt : p.edges.count s(a', b') = mult s(a', b') := by
                have := hp s(a', b'); dsimp only [rem] at hrem; omega
              exact ihw (p.snd_mem_support_of_mem_edges (List.count_pos_iff.mp (hcnt ▸ hadj.2)))
                hb_pos
        obtain ⟨z, hz_supp, hz_deg⟩ := hfind w_r p.start_mem_support
          (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨e₁, he₁G, by simp [hx₁_e₁, he₁_pos]⟩)
        have hrem_even : ∀ x : V, Even (∑ e ∈ G.edgeFinset, if x ∈ e then rem e else 0) :=
          fun x ↦ by
            dsimp only [rem]; have := parity_sum_if_mem_sub_count mult p hp x
            obtain ⟨k, hk⟩ := hdeg x; rw [Nat.even_iff]; omega
        obtain ⟨c, hc_pos, hc_le⟩ := exists_closed_walk_le_of_even_deg rem hrem_even z hz_deg
        let p' : G.Walk u v := (p.takeUntil z hz_supp).append (c.append (p.dropUntil z hz_supp))
        have hspec := p.take_spec hz_supp
        have hcnt_p' : ∀ e, p'.edges.count e = p.edges.count e + c.edges.count e := fun e ↦ by
          have hed := congrArg (List.count e ∘ Walk.edges) hspec
          simp only [Function.comp_apply, Walk.edges_append, List.count_append] at hed
          simp only [p', Walk.edges_append, List.count_append]; omega
        have hp'_le : ∀ e, p'.edges.count e ≤ mult e := fun e ↦ by
          rw [hcnt_p']; have := hc_le e; have := hp e; dsimp only [rem] at *; omega
        have hp'_len : p'.length = p.length + c.length := by
          have := congrArg Walk.length hspec; simp only [p', Walk.length_append] at this ⊢; omega
        have := walk_length_le_sum_mult mult p' hp'_le
        exact ih (N - p'.length) (by rw [hp'_len] at this ⊢; omega) p' hp'_le rfl
  exact hloop (N - p₀.length) p₀ hp₀ rfl

end MultigraphWalk

/-! ### 2. Non-Bipartite Component Walk Covering a Matching -/

section NonBipartiteTraversal

private lemma induce_connectedComponent_connected {W : Type*} {H : SimpleGraph W}
    (comp : H.ConnectedComponent) : (H.induce comp.supp).Connected := by classical
  have : Nonempty comp.supp := comp.nonempty_supp.to_subtype; refine ⟨fun a b ↦ ?_⟩
  have ha := (ConnectedComponent.mem_supp_iff _ _).mp a.2
  have hb := (ConnectedComponent.mem_supp_iff _ _).mp b.2
  obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
  exact ⟨(p.induce comp.supp fun z hz ↦ (ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.sound (p.takeUntil z hz).reachable).symm.trans ha)).copy rfl rfl⟩

private lemma even_length_iff_coloring_fin2_eq {V : Type*} {T : SimpleGraph V}
    (col : T.Coloring (Fin 2)) {a b : V} (p : T.Walk a b) : Even p.length ↔ col a = col b := by
  induction p with
  | nil => simp
  | @cons x y z hxy _ ih =>
    have hne : col x ≠ col y := col.valid hxy
    rw [Walk.length_cons, Nat.even_add_one, ih]; simp only [Fin.ext_iff] at hne ⊢
    have := (col x).isLt; have := (col y).isLt; have := (col z).isLt; omega

private lemma sum_mod_two_eq_of_mod_two {α : Type*} (S : Finset α) (f g : α → ℕ)
    (hfg : ∀ e ∈ S, f e % 2 = g e % 2) : (∑ e ∈ S, f e) % 2 = (∑ e ∈ S, g e) % 2 := by classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; have := hfg a (Finset.mem_insert_self a s)
    have := ih fun e he ↦ hfg e (Finset.mem_insert_of_mem he); omega

private lemma exists_walk_parity_covering_matching_of_nonbipartite {W : Type*} [Fintype W]
    {H : SimpleGraph W} (comp : H.ConnectedComponent) (M : H.Subgraph)
    (hnb : ¬(H.induce comp.supp).IsBipartite) (hM : M.IsMatching)
    (hsub : M.verts ⊆ comp.supp) (hM_ne : M.edgeSet.Nonempty)
    {X_start X_end : W} (hX_start : X_start ∈ M.verts) (hX_end : X_end ∈ M.verts) (ℓ : ℕ) :
    ∃ L : H.Walk X_start X_end, 1 ≤ L.length ∧ L.length ≤ 2 * Fintype.card W - 1 ∧
      L.length % 2 = ℓ % 2 ∧ ∀ e ∈ M.edgeSet, e ∈ L.edges := by classical
  let V₀ := comp.supp; let Gc : SimpleGraph V₀ := H.induce comp.supp
  have hGc_conn : Gc.Connected := induce_connectedComponent_connected comp
  let Mc : SimpleGraph V₀ :=
    ⟨fun a b ↦ M.Adj a.1 b.1, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ h ↦ H.ne_of_adj (M.adj_sub h) rfl⟩⟩
  have hMc_acyc : Mc.IsAcyclic := fun v c hc ↦ by
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ u _ h₁ p => cases p with
      | nil => exact (M.adj_sub h₁).ne rfl
      | @cons _ w _ h₂ _ =>
        obtain rfl : v = w := Subtype.ext (hM.eq_of_adj_left h₁.symm h₂)
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, Sym2.eq_swap, true_or,
          not_true_eq_false] at hnd
        exact hnd.1
  obtain ⟨T, hMT, hTG, hT_tree⟩ :=
    hGc_conn.exists_isTree_le_of_le_of_isAcyclic (fun _ _ h ↦ M.adj_sub h) hMc_acyc
  obtain ⟨col⟩ := hT_tree.isBipartite
  have hnot_col : ¬(∀ a b : V₀, Gc.Adj a b → col a ≠ col b) :=
    fun hval ↦ hnb ⟨Coloring.mk col fun h ↦ hval _ _ h⟩
  push Not at hnot_col; obtain ⟨u₀, v₀, hu₀v₀, hcol_eq⟩ := hnot_col
  have hnot_T : ¬T.Adj u₀ v₀ := fun hT_uv ↦ col.valid hT_uv hcol_eq
  obtain ⟨P₀, hP₀_path⟩ := hT_tree.connected.exists_isPath u₀ v₀
  have hP₀_even : Even P₀.length := (even_length_iff_coloring_fin2_eq col P₀).mpr hcol_eq
  let e₀ : Sym2 V₀ := s(u₀, v₀)
  have he₀_not_T : e₀ ∉ T.edgeFinset := fun hmem ↦ hnot_T (mem_edgeFinset.mp hmem)
  have he₀_not_P₀ : e₀ ∉ P₀.edges :=
    fun hmem ↦ he₀_not_T (mem_edgeFinset.mpr (P₀.edges_subset_edgeSet hmem))
  let xs : V₀ := ⟨X_start, hsub hX_start⟩; let xe : V₀ := ⟨X_end, hsub hX_end⟩
  obtain ⟨Q, hQ_path⟩ := hT_tree.connected.exists_isPath xs xe; let mult₁ : Sym2 V₀ → ℕ :=
    fun e ↦ if e ∈ T.edgeFinset then (if e ∈ Q.edges then 1 else 2) else 0
  let mult₂ : Sym2 V₀ → ℕ := fun e ↦ if e = e₀ then 1 else
    if e ∈ P₀.edges then (if e ∈ Q.edges then mult₁ e + 1 else mult₁ e - 1) else mult₁ e
  have hT_ge1 : ∀ e ∈ T.edgeFinset, 1 ≤ mult₁ e ∧ 1 ≤ mult₂ e := fun e heT ↦ by
    dsimp only [mult₂, mult₁]; refine ⟨by simp only [heT, ↓reduceIte]; split_ifs <;> omega, ?_⟩
    by_cases hee₀ : e = e₀; · simp [hee₀]
    · simp only [hee₀, ↓reduceIte, heT]; split_ifs <;> omega
  have hT_sub : T.edgeFinset ⊆ Gc.edgeFinset :=
    fun e he ↦ mem_edgeFinset.mpr (edgeSet_mono hTG (mem_edgeFinset.mp he))
  have hdeg₁ : ∀ x : V₀, Even ((∑ e ∈ Gc.edgeFinset, if x ∈ e then mult₁ e else 0) +
      (if x = xs then 1 else 0) + (if x = xe then 1 else 0)) := fun x ↦ by
    have hsum_eq : (∑ e ∈ Gc.edgeFinset, if x ∈ e then mult₁ e else 0) +
        (∑ e ∈ Gc.edgeFinset, if x ∈ e then Q.edges.count e else 0) =
        2 * ∑ e ∈ T.edgeFinset, if x ∈ e then 1 else 0 := by
      rw [← Finset.sum_add_distrib]; have hzero : ∀ e ∈ Gc.edgeFinset, e ∉ T.edgeFinset →
          (if x ∈ e then mult₁ e else 0) + (if x ∈ e then Q.edges.count e else 0) = 0 :=
        fun e _ heT ↦ by
          have hm0 : mult₁ e = 0 := by
            dsimp only [mult₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h heT
          simp [hm0, List.count_eq_zero.mpr fun h ↦
            heT (mem_edgeFinset.mpr (Q.edges_subset_edgeSet h))]
      rw [← Finset.sum_subset hT_sub hzero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e heT ↦ ?_; by_cases hx : x ∈ e
      · simp only [hx, ↓reduceIte, mult₁]; by_cases heQ : e ∈ Q.edges
        · simp [heT, heQ, hQ_path.isTrail.count_edges_eq_one heQ]
        · simp [heT, heQ, List.count_eq_zero.mpr heQ]
      · simp [hx]
    rw [sum_edgeFinset_if_mem_count_eq_countP Q.edges
      (fun e he ↦ mem_edgeFinset.mpr (edgeSet_mono hTG (Q.edges_subset_edgeSet he))) x] at hsum_eq
    have := walk_edges_countP_mem_parity Q x; rw [Nat.even_iff]; omega
  let C_walk : Gc.Walk u₀ u₀ := (P₀.mapLe hTG).concat hu₀v₀.symm
  have hC_sub : ∀ e ∈ C_walk.edges, e ∈ Gc.edgeFinset :=
    fun e he ↦ mem_edgeFinset.mpr (C_walk.edges_subset_edgeSet he)
  have hC_nd : C_walk.edges.Nodup := by
    rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
    refine ⟨by simpa [C_walk] using hP₀_path.isTrail.edges_nodup, List.nodup_singleton _,
      fun e he1 b hb heq ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb heq
    simp only [Walk.edges_mapLe_eq_edges] at he1; rw [Sym2.eq_swap] at he1; exact he₀_not_P₀ he1
  have hC_count : ∀ e, C_walk.edges.count e = if e = e₀ ∨ e ∈ P₀.edges then 1 else 0 := fun e ↦ by
    have hmem : e ∈ C_walk.edges ↔ e = e₀ ∨ e ∈ P₀.edges := by
      simp [C_walk, Walk.edges_concat, e₀, Sym2.eq_swap, or_comm]
    split_ifs with h
    exacts [List.count_eq_one_of_mem hC_nd (hmem.mpr h), List.count_eq_zero.mpr (mt hmem.mp h)]
  have hmult₂_par : ∀ e, mult₂ e % 2 = (mult₁ e + C_walk.edges.count e) % 2 := fun e ↦ by
    rw [hC_count]; dsimp only [mult₂, mult₁]
    by_cases hee₀ : e = e₀; · subst hee₀; simp [he₀_not_T]
    · by_cases heP₀ : e ∈ P₀.edges
      · have heT := mem_edgeFinset.mpr (P₀.edges_subset_edgeSet heP₀)
        simp only [hee₀, heP₀, heT, ↓reduceIte, false_or]; split_ifs <;> omega
      · simp [hee₀, heP₀]
  have hdeg₂ : ∀ x : V₀, Even ((∑ e ∈ Gc.edgeFinset, if x ∈ e then mult₂ e else 0) +
      (if x = xs then 1 else 0) + (if x = xe then 1 else 0)) := fun x ↦ by
    have hpar_deg : (∑ e ∈ Gc.edgeFinset, if x ∈ e then mult₂ e else 0) % 2 =
        ((∑ e ∈ Gc.edgeFinset, if x ∈ e then mult₁ e else 0) +
          (∑ e ∈ Gc.edgeFinset, if x ∈ e then C_walk.edges.count e else 0)) % 2 := by
      rw [← Finset.sum_add_distrib]
      exact sum_mod_two_eq_of_mod_two Gc.edgeFinset _ _ fun e _ ↦ by
        by_cases hx : x ∈ e; · simp only [hx, ↓reduceIte]; exact hmult₂_par e
        · simp [hx]
    rw [sum_edgeFinset_if_mem_count_eq_countP C_walk.edges hC_sub x] at hpar_deg
    have := walk_edges_countP_mem_parity C_walk x; obtain ⟨k, hk⟩ := hdeg₁ x
    rw [Nat.even_iff]; omega
  have hsum_opp : (∑ e ∈ Gc.edgeFinset, mult₂ e) % 2 ≠ (∑ e ∈ Gc.edgeFinset, mult₁ e) % 2 := by
    have hmod_sum : (∑ e ∈ Gc.edgeFinset, mult₂ e) % 2 =
        ((∑ e ∈ Gc.edgeFinset, mult₁ e) + C_walk.length) % 2 := by
      rw [← C_walk.length_edges, ← sum_edgeFinset_count_eq_length Gc.edgeFinset C_walk.edges
        hC_sub, ← Finset.sum_add_distrib]
      exact sum_mod_two_eq_of_mod_two Gc.edgeFinset _ _ fun e _ ↦ hmult₂_par e
    have hC_odd : C_walk.length % 2 = 1 := by
      simp only [C_walk, Walk.length_concat, Walk.length_mapLe]; obtain ⟨r, hr⟩ := hP₀_even; omega
    omega
  let use₁ : Bool := decide ((∑ e ∈ Gc.edgeFinset, mult₁ e) % 2 = ℓ % 2)
  let mult : Sym2 V₀ → ℕ := if use₁ then mult₁ else mult₂
  have hmult_T : ∀ e ∈ T.edgeFinset, 1 ≤ mult e := fun e he ↦ by
    dsimp only [mult]; split_ifs; exacts [(hT_ge1 e he).1, (hT_ge1 e he).2]
  have hmult_deg : ∀ x : V₀, Even ((∑ e ∈ Gc.edgeFinset, if x ∈ e then mult e else 0) +
      (if x = xs then 1 else 0) + (if x = xe then 1 else 0)) := fun x ↦ by
    by_cases huse : use₁
    · simpa only [mult, huse, ↓reduceIte] using hdeg₁ x
    · simpa only [mult, huse, Bool.false_eq_true, ↓reduceIte] using hdeg₂ x
  have hmult_conn : ∀ e ∈ Gc.edgeFinset, mult e ≠ 0 →
      ∃ x ∈ e, (multGraph Gc mult).Reachable xs x := fun e _ _ ↦ by
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨p⟩ := hT_tree.connected xs a; let g : T →g multGraph Gc mult :=
        ⟨id, fun {x y} hxy ↦ ⟨hTG hxy, hmult_T s(x, y) (mem_edgeFinset.mpr hxy)⟩⟩
      exact ⟨a, Sym2.mem_mk_left a b, ⟨p.map g⟩⟩
  obtain ⟨L₀, hL₀⟩ := exists_walk_count_eq_of_mult mult xs xe hmult_deg hmult_conn
  let f : Gc →g H := ⟨Subtype.val, fun h ↦ h⟩; let L : H.Walk X_start X_end := L₀.map f
  have hL_len : L.length = ∑ e ∈ Gc.edgeFinset, mult e := by
    rw [Walk.length_map, ← L₀.length_edges, ← sum_edgeFinset_count_eq_length Gc.edgeFinset
      L₀.edges (fun e he ↦ mem_edgeFinset.mpr (L₀.edges_subset_edgeSet he))]
    exact Finset.sum_congr rfl fun e he ↦ hL₀ e he
  have hT_le : T.edgeFinset.card + 1 ≤ Fintype.card W := hT_tree.card_edgeFinset.le.trans
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  obtain ⟨eM, heM⟩ := hM_ne; obtain ⟨eTc, heTc⟩ : ∃ eTc, eTc ∈ T.edgeFinset := by
    induction eM using Sym2.ind with | _ a b =>
      have hadj := M.mem_edgeSet.mp heM
      exact ⟨s(⟨a, hsub (M.edge_vert hadj)⟩, ⟨b, hsub (M.edge_vert hadj.symm)⟩),
        mem_edgeFinset.mpr (hMT hadj)⟩
  have he₀_G : e₀ ∈ Gc.edgeFinset := mem_edgeFinset.mpr hu₀v₀
  have hT_sum2 : (∑ e ∈ Gc.edgeFinset, if e ∈ T.edgeFinset then 2 else 0) =
      2 * T.edgeFinset.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT_sub,
      Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [hL_len]; exact le_trans (hmult_T eTc heTc)
      (Finset.single_le_sum (f := mult) (fun _ _ ↦ Nat.zero_le _) (hT_sub heTc))
  · rw [hL_len]; dsimp only [mult]; split_ifs
    · have hle : ∑ e ∈ Gc.edgeFinset, mult₁ e ≤
          ∑ e ∈ Gc.edgeFinset, if e ∈ T.edgeFinset then 2 else 0 :=
        Finset.sum_le_sum fun e _ ↦ by dsimp only [mult₁]; split_ifs <;> omega
      rw [hT_sum2] at hle; omega
    · have hle : ∑ e ∈ Gc.edgeFinset, mult₂ e ≤ ∑ e ∈ Gc.edgeFinset,
          ((if e = e₀ then 1 else 0) + (if e ∈ T.edgeFinset then 2 else 0)) :=
        Finset.sum_le_sum fun e _ ↦ by
          dsimp only [mult₂, mult₁]; by_cases heT : e ∈ T.edgeFinset
          · split_ifs <;> omega
          · have : e ∉ P₀.edges := fun h ↦ heT (mem_edgeFinset.mpr (P₀.edges_subset_edgeSet h))
            simp [heT, this]
      have h1 : (∑ e ∈ Gc.edgeFinset, if e = e₀ then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne]) (fun hn ↦ absurd he₀_G hn)]
        simp
      rw [Finset.sum_add_distrib, h1, hT_sum2] at hle; omega
  · rw [hL_len]; dsimp only [mult, use₁]
    by_cases hpar : (∑ e ∈ Gc.edgeFinset, mult₁ e) % 2 = ℓ % 2; · simp [hpar]
    · simp only [decide_eq_false hpar, Bool.false_eq_true, ↓reduceIte]; omega
  · intro e he; induction e using Sym2.ind with | _ a b =>
      have hadj := M.mem_edgeSet.mp he
      let ec : Sym2 V₀ := s(⟨a, hsub (M.edge_vert hadj)⟩, ⟨b, hsub (M.edge_vert hadj.symm)⟩)
      have hec_T : ec ∈ T.edgeFinset := mem_edgeFinset.mpr (hMT hadj)
      have hec_mem := List.count_pos_iff.mp ((hL₀ ec (hT_sub hec_T)) ▸ hmult_T ec hec_T)
      rw [show s(a, b) = Sym2.map f ec from rfl, Walk.edges_map]
      exact List.mem_map.mpr ⟨ec, hec_mem, rfl⟩

end NonBipartiteTraversal

/-! ### 3. Path Splicing and Regularity Lifting Helpers -/

section SplicingAndLifting

private lemma walk_split_at_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (a b : V) (h : G.Adj a b) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      s(a, b) = e ∧ p = p₁.append (Walk.cons h p₂) := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he; rcases he with rfl | heq
    · exact ⟨x, y, hxy, .nil, q, rfl, rfl⟩
    · obtain ⟨a, b, hab, p₁, p₂, hse, rfl⟩ := ih heq
      exact ⟨a, b, hab, Walk.cons hxy p₁, p₂, hse, rfl⟩

private lemma walk_splice_at_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (hp : p.IsPath) (he : s(a, b) ∈ p.edges)
    (q₀ : G.Walk a b) (hq₀ : q₀.IsPath) (hq₀_len : 1 ≤ q₀.length)
    (hq₀_disj : ∀ z ∈ q₀.support, z = a ∨ z = b ∨ z ∉ p.support) :
    ∃ p' : G.Walk u v, p'.IsPath ∧ p'.length = p.length + (q₀.length - 1) ∧
      (∀ z ∈ p'.support, z ∈ p.support ∨ z ∈ q₀.support) ∧
      ∀ e' ∈ p.edges, e' ≠ s(a, b) → e' ∈ p'.edges := by
  obtain ⟨x, y, hxy, p₁, p₂, hsxy, rfl⟩ := walk_split_at_edge p he
  have hchoose : ∃ q : G.Walk x y, q.IsPath ∧ q.length = q₀.length ∧
      (∀ z ∈ q.support, z ∈ q₀.support) ∧
      (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∉ (p₁.append (Walk.cons hxy p₂)).support) := by
    rcases Sym2.eq_iff.mp hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨q₀, hq₀, rfl, fun _ hz ↦ hz, hq₀_disj⟩
    · refine ⟨q₀.reverse, hq₀.reverse, q₀.length_reverse,
        fun z hz ↦ by simpa [Walk.support_reverse] using hz, fun z hz ↦ ?_⟩
      rcases hq₀_disj z (by simpa [Walk.support_reverse] using hz) with rfl | rfl | hz_out
      exacts [.inr (.inl rfl), .inl rfl, .inr (.inr hz_out)]
  obtain ⟨q, hq_path, hq_len, hq_sub, hq_disj⟩ := hchoose
  obtain ⟨hp₁_dl, hcons_p, hp₁_disj⟩ := (Walk.isPath_append' p₁ (Walk.cons hxy p₂)).mp hp
  have hp₂_path : p₂.IsPath := hcons_p.of_cons
  have hx_not_p₂ : x ∉ p₂.support := ((Walk.cons_isPath_iff hxy p₂).mp hcons_p).2
  have hq_nil : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hy_not_qdl : y ∉ q.support.dropLast := by
    have hnd := hq_path.support_nodup
    rw [← Walk.support_dropLast_concat hq_nil, Walk.support_dropLast hq_nil,
      List.nodup_append] at hnd
    exact fun hmem ↦ hnd.2.2 y hmem y (List.mem_singleton.mpr rfl) rfl
  have hqp₂_path : (q.append p₂).IsPath := by
    rw [Walk.isPath_append']; refine ⟨hq_path.dropLast, hp₂_path, fun z hzq hzp₂ ↦ ?_⟩
    rcases hq_disj z (List.mem_of_mem_dropLast hzq) with rfl | rfl | hz_out
    exacts [hx_not_p₂ hzp₂, hy_not_qdl hzq,
      hz_out (Walk.support_subset_support_append_right _ _ (List.mem_cons_of_mem _ hzp₂))]
  let p' : G.Walk u v := p₁.append (q.append p₂); have hp'_path : p'.IsPath := by
    rw [Walk.isPath_append']; refine ⟨hp₁_dl, hqp₂_path, fun z hzp₁ hzq₂ ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp hzq₂ with hzq | hzp₂
    · rcases hq_disj z hzq with rfl | rfl | hz_out
      exacts [hp₁_disj hzp₁ List.mem_cons_self,
        hp₁_disj hzp₁ (List.mem_cons_of_mem _ p₂.start_mem_support),
        hz_out (Walk.support_subset_support_append_left _ _ (List.mem_of_mem_dropLast hzp₁))]
    · exact hp₁_disj hzp₁ (List.mem_cons_of_mem _ hzp₂)
  refine ⟨p', hp'_path, by simp only [p', Walk.length_append, Walk.length_cons]; omega,
    fun z hz ↦ ?_, fun e' he' hne ↦ ?_⟩
  · simp only [p', Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with h1 | h2 | h3
    exacts [.inl (.inl h1), .inr (hq_sub z h2), .inl (.inr (.inr h3))]
  · simp only [p', Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he' ⊢
    rcases he' with h1 | rfl | h3; exacts [.inl h1, absurd hsxy hne, .inr (.inr h3)]

private lemma splice_edge_list {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hP : P.IsPath) (m : ℕ) (a b : Fin m → V) (U_box : Fin m → Set V)
    (q : ∀ i : Fin m, G.Walk (a i) (b i)) (hq_path : ∀ i : Fin m, (q i).IsPath)
    (hq_len : ∀ i : Fin m, 1 ≤ (q i).length) (hq_edge : ∀ i : Fin m, s(a i, b i) ∈ P.edges)
    (hq_sup : ∀ i : Fin m, ∀ z ∈ (q i).support, z ∈ U_box i)
    (hdisj_box : ∀ i j : Fin m, i ≠ j → Disjoint (U_box i) (U_box j))
    (hdisj_P : ∀ i : Fin m, ∀ z ∈ (q i).support, z = a i ∨ z = b i ∨ z ∉ P.support) :
    ∃ P' : G.Walk u v, P'.IsPath ∧ P'.length = P.length + ∑ i : Fin m, ((q i).length - 1) ∧
      ∀ z ∈ P'.support, z ∈ P.support ∨ ∃ i : Fin m, z ∈ (q i).support := by
  have hstep : ∀ k ≤ m, ∃ p : G.Walk u v, p.IsPath ∧
      p.length = P.length + ∑ i : Fin m, (if i.val < k then (q i).length - 1 else 0) ∧
      (∀ z ∈ p.support, z ∈ P.support ∨ ∃ i : Fin m, i.val < k ∧ z ∈ (q i).support) ∧
      (∀ j : Fin m, k ≤ j.val → s(a j, b j) ∈ p.edges) := by
    intro k hk; induction k with
    | zero => refine ⟨P, hP, by simp, fun z hz ↦ .inl hz, fun j _ ↦ hq_edge j⟩
    | succ k ih =>
      obtain ⟨p, hp, hlen, hsup, hed⟩ := ih (Nat.le_of_succ_le hk); let i₀ : Fin m := ⟨k, hk⟩
      have hdisj_i₀ : ∀ z ∈ (q i₀).support, z = a i₀ ∨ z = b i₀ ∨ z ∉ p.support := fun z hz ↦ by
        rcases hdisj_P i₀ z hz with rfl | rfl | hzP
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr fun hzp ↦ by
          rcases hsup z hzp with h | ⟨j, _, hzj⟩
          · exact hzP h
          · exact Set.disjoint_left.mp (hdisj_box i₀ j (fun h ↦ by
              have := congrArg Fin.val h; dsimp [i₀] at this; omega))
              (hq_sup i₀ z hz) (hq_sup j z hzj))]
      obtain ⟨p', hp', hp'_len, hp'_sup, hp'_ed⟩ :=
        walk_splice_at_edge p hp (hed i₀ le_rfl) (q i₀) (hq_path i₀) (hq_len i₀) hdisj_i₀
      refine ⟨p', hp', ?_, ?_, ?_⟩
      · rw [hp'_len, hlen, add_assoc, add_right_inj, ← Finset.add_sum_erase Finset.univ
          (fun i : Fin m ↦ if i.val < k + 1 then (q i).length - 1 else 0) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ
          (fun i : Fin m ↦ if i.val < k then (q i).length - 1 else 0) (Finset.mem_univ i₀)]
        simp only [show i₀.val = k from rfl, lt_add_one, ↓reduceIte, lt_self_iff_false, zero_add]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i.val < k + 1 then (q i).length - 1 else 0) =
            ∑ i ∈ Finset.univ.erase i₀, (if i.val < k then (q i).length - 1 else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp [show i.val < k + 1 ↔ i.val < k by omega]
        rw [hrest, add_comm]
      · intro z hz; rcases hp'_sup z hz with hzp | hzq
        · rcases hsup z hzp with hP_z | ⟨j, hj, hzj⟩; exacts [.inl hP_z, .inr ⟨j, by omega, hzj⟩]
        · exact .inr ⟨i₀, Nat.lt_succ_self k, hzq⟩
      · intro j hj
        have hne : j ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
        have he_ne : s(a j, b j) ≠ s(a i₀, b i₀) := fun heq ↦ by
          have haj := hq_sup j (a j) (q j).start_mem_support
          rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left (a j) (b j)) with h | h
          exacts [Set.disjoint_left.mp (hdisj_box j i₀ hne) haj
              (h ▸ hq_sup i₀ (a i₀) (q i₀).start_mem_support),
            Set.disjoint_left.mp (hdisj_box j i₀ hne) haj
              (h ▸ hq_sup i₀ (b i₀) (q i₀).end_mem_support)]
        exact hp'_ed (s(a j, b j)) (hed j (by omega)) he_ne
  obtain ⟨p, hp, hlen, hsup, _⟩ := hstep m le_rfl
  exact ⟨p, hp, by simpa using hlen, fun z hz ↦ (hsup z hz).imp id fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

private lemma exists_split_le_of_le_sum {m L : ℕ} (f : Fin m → ℕ) (hL : L ≤ ∑ i : Fin m, f i) :
    ∃ g : Fin m → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i : Fin m, g i = L := by
  induction m generalizing L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, nonpos_iff_eq_zero] at hL
    subst hL; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hL; let g0 := min L (f 0); obtain ⟨g', hg'_le, hg'_sum⟩ :=
      ih (fun i ↦ f i.succ) (by omega : L - g0 ≤ ∑ i : Fin m, f i.succ)
    refine ⟨Fin.cons g0 g', fun i ↦ Fin.cases (min_le_right _ _) (fun j ↦ hg'_le j) i, ?_⟩
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hg'_sum]; dsimp [g0]; omega

private lemma card_part_ge_of_isEquipartition {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsNFit n G)
    {P : Finpartition (Finset.univ : Finset V)} (hP : P.IsEquipartition)
    {U : Finset V} (hU : U ∈ P.parts) : (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U := by
  have hs_pos := Finset.card_pos.mpr ⟨U, hU⟩
  have hs_r : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hs_pos
  have h1 := hP.average_le_card_part hU; rw [Finset.card_univ, hG.card_verts] at h1
  have hlt : 2 * n - 1 < #P.parts * ((2 * n - 1) / #P.parts + 1) := by
    have := Nat.div_add_mod (2 * n - 1) #P.parts; have := Nat.mod_lt (2 * n - 1) hs_pos; nlinarith
  have hle_mul : (2 * (n : ℝ)) ≤ (#P.parts : ℝ) * ((#U : ℝ) + 1) := by
    exact_mod_cast (show 2 * n ≤ #P.parts * (#U + 1) from
      (by omega : 2 * n ≤ #P.parts * ((2 * n - 1) / #P.parts + 1)).trans
        (Nat.mul_le_mul_left #P.parts (by omega)))
  linarith [(div_le_iff₀' hs_r).mpr hle_mul]

private lemma bad_target_card_lt_mul_eps {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {U W T : Finset V} (hε : 0 < ε) (hε_ub : ε < 1 / 5) (hU_pos : 0 < #U)
    (hu : G.IsUniform ε U W) (hd : (1 / 5 : ℝ) ≤ (G.edgeDensity U W : ℝ))
    (hT_sub : T ⊆ W) (hT_card : (#W : ℝ) * ε ≤ #T) :
    (#(U.filter fun v ↦ (#(G.neighborFinset v ∩ T) : ℝ) < (1 / 5 - ε) * #T) : ℝ) < #U * ε := by
  set B := U.filter fun v ↦ (#(G.neighborFinset v ∩ T) : ℝ) < (1 / 5 - ε) * #T
  have hW_pos : 0 < #W := Nat.pos_of_ne_zero fun h ↦ by
    rw [Finset.card_eq_zero.mp h, edgeDensity_empty_right] at hd; norm_num at hd
  by_contra! hB
  have hB_pos : 0 < #B := Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hU_pos) hε).trans_le hB)
  have hT_pos : 0 < #T :=
    Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hW_pos) hε).trans_le hT_card)
  have habs := hu (Finset.filter_subset _ _) hT_sub hB hT_card
  have heq : #(G.interedges B T) = ∑ v ∈ B, #(G.neighborFinset v ∩ T) := by
    let f : V → V ↪ V × V := fun v ↦ ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hbi : G.interedges B T = B.biUnion fun v ↦ (G.neighborFinset v ∩ T).map (f v) := by
      ext ⟨v, w⟩; simp only [f, mem_interedges_iff, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨hv, hw, hvw⟩ ↦ ⟨v, hv, w, ⟨hvw, hw⟩, rfl⟩, fun ⟨_, hu, _, ⟨huw, hw'⟩, h⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hu, hw', huw⟩⟩
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb ↦ by
      simp only [f, Finset.mem_map] at ha hb; obtain ⟨_, _, ha'⟩ := ha
      obtain ⟨_, _, hb'⟩ := hb; exact huv ((Prod.mk.inj ha').1.trans (Prod.mk.inj hb').1.symm))]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
  have hsum : (#(G.interedges B T) : ℝ) < #B * #T * (1 / 5 - ε) := by
    rw [heq, Nat.cast_sum]
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hB_pos)
      fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hconst : ∑ _v ∈ B, (1 / 5 - ε) * #T = #B * #T * (1 / 5 - ε) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hBT_pos : (0 : ℝ) < (#B : ℝ) * #T :=
    mul_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr hT_pos)
  have hmul : (#B : ℝ) * #T * (G.edgeDensity B T : ℝ) = #(G.interedges B T) := by
    rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, mul_div_cancel₀ _ hBT_pos.ne']
  rw [← hmul] at hsum; have hdens : (G.edgeDensity B T : ℝ) < 1 / 5 - ε := by nlinarith
  rw [abs_sub_lt_iff] at habs; linarith

private lemma exists_good_pool_step {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite]
    {ε : ℝ} (hε_ub : ε < 10⁻¹ ^ 5) {U_next pool_next avoid Bad_next : Finset V} {v : V}
    (hv_deg : (1 / 5 - 2 * ε) * #U_next ≤ #(G.neighborFinset v ∩ pool_next))
    (hBad_card : (#Bad_next : ℝ) < ε * #U_next) (havoid_card : (#avoid : ℝ) ≤ ε * #U_next)
    (hU_pos : 0 < #U_next) : ∃ u ∈ pool_next, G.Adj v u ∧ u ∉ avoid ∧ u ∉ Bad_next := by
  classical
  let S := (G.neighborFinset v ∩ pool_next) \ (Bad_next ∪ avoid)
  have hS_pos : 0 < #S := by
    have hsub : G.neighborFinset v ∩ pool_next ⊆ S ∪ (Bad_next ∪ avoid) :=
      fun x _ ↦ by rw [Finset.mem_union, Finset.mem_sdiff]; tauto
    have h1r : (#(G.neighborFinset v ∩ pool_next) : ℝ) ≤ #S + #(Bad_next ∪ avoid) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (#(Bad_next ∪ avoid) : ℝ) ≤ #Bad_next + #avoid := by
      exact_mod_cast Finset.card_union_le Bad_next avoid
    have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
    have hgap : (0 : ℝ) < (1 / 5 - 4 * ε) * #U_next :=
      mul_pos (by linarith) (Nat.cast_pos.mpr hU_pos)
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < #S)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hS_pos
  rw [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset, Finset.mem_union, not_or] at hu
  exact ⟨u, hu.1.2, hu.1.1, hu.2.2, hu.2.1⟩

end SplicingAndLifting

/-! ### 4. Main Bridge Theorems -/

section MainBridge

private lemma card_nat_le_two_mul_edges_of_matching {W : Type*}
    {H : SimpleGraph W} {M : H.Subgraph} (hM : M.IsMatching)
    (E_M : Finset (Sym2 W)) (hE_M : ∀ e, e ∈ E_M ↔ e ∈ M.edgeSet) (left right : Sym2 W → W)
    (hleft_right : ∀ e ∈ E_M, M.Adj (left e) (right e) ∧ s(left e, right e) = e)
    (M_verts : Finset W) (hMv : ∀ X, X ∈ M_verts ↔ X ∈ M.verts) :
    M_verts.card = 2 * E_M.card := by classical
  let f : W → Sym2 W := fun X ↦ if hX : X ∈ M.verts then (hM.toEdge ⟨X, hX⟩).1 else s(X, X)
  have hmaps : ∀ X ∈ M_verts, f X ∈ E_M := fun X hX ↦ by
    have hXm := (hMv X).mp hX
    rw [hE_M]; dsimp only [f]; simp only [hXm, ↓reduceDIte]; exact (hM.toEdge ⟨X, hXm⟩).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ E_M, #{X ∈ M_verts | f X = e} = 2 := fun e he ↦ by
    obtain ⟨hadj, hse⟩ := hleft_right e he
    have hset : {X ∈ M_verts | f X = e} = {left e, right e} := by
      ext X; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hX, hfX⟩ ↦ ?_, ?_⟩
      · have hXm := (hMv X).mp hX; dsimp only [f] at hfX; simp only [hXm, ↓reduceDIte] at hfX
        have hmem := hM.mem_coe_toEdge hXm; rw [hfX, ← hse] at hmem; exact Sym2.mem_iff.mp hmem
      · rintro (rfl | rfl)
        · have hl := M.edge_vert hadj; refine ⟨(hMv _).mpr hl, ?_⟩
          dsimp only [f]; simp only [hl, ↓reduceDIte]
          exact (congrArg Subtype.val (hM.toEdge_eq_of_adj hadj)).trans hse
        · have hr := M.edge_vert hadj.symm; refine ⟨(hMv _).mpr hr, ?_⟩
          dsimp only [f]; simp only [hr, ↓reduceDIte]
          exact (congrArg Subtype.val (hM.toEdge_eq_of_adj hadj.symm)).trans
            (Sym2.eq_swap.trans hse)
    rw [hset, Finset.card_pair hadj.ne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma part_bounds_of_isNFit {ε : ℝ} {S n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hε : 0 < ε) (hs_pos : 0 < #P.parts) (hs_ub : #P.parts ≤ S) (hn_S : S ≤ n)
    (hn_pow : (10 * S ^ 2) ^ 4 ≤ n) (hn_eps1 : ⌈((2 * (S : ℝ) + 6) * S) / ε⌉₊ ≤ n)
    (hG : IsNFit n G) (hP : P.IsEquipartition) :
    (∀ U : P.parts, (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 ∧ (n : ℝ) / S ≤ #U.1 ∧
      2 * S + 6 ≤ ε * #U.1 ∧ 2 / ε ≤ #U.1 ∧ 0 < #U.1) ∧
    (∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ)) := by
  have hs_r : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hs_pos
  have hS_pos : 0 < S := lt_of_lt_of_le hs_pos hs_ub
  have hS_r : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (lt_of_lt_of_le hS_pos hn_S)
  have hpart_bounds : ∀ U : P.parts,
      (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 ∧ (n : ℝ) / S ≤ #U.1 ∧
      2 * S + 6 ≤ ε * #U.1 ∧ 2 / ε ≤ #U.1 ∧ 0 < #U.1 := fun U ↦ by
    have hU_lb := card_part_ge_of_isEquipartition hG hP U.2
    have hS_le_n : (S : ℝ) ≤ n := by exact_mod_cast hn_S
    have hs_le_S : (#P.parts : ℝ) ≤ S := by exact_mod_cast hs_ub
    have hns_lb : (n : ℝ) / S ≤ #U.1 := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ n) hs_r hs_le_S
      have h2eq : (2 * (n : ℝ)) / (#P.parts : ℝ) = 2 * ((n : ℝ) / (#P.parts : ℝ)) := by ring
      have h1 : 1 ≤ (n : ℝ) / S := (one_le_div hS_r).mpr hS_le_n; linarith
    have h2S6 : 2 * (S : ℝ) + 6 ≤ ε * #U.1 := by
      have hmul : (2 * (S : ℝ) + 6) * S ≤ ε * n :=
        (div_le_iff₀' hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn_eps1))
      have hdiv : 2 * (S : ℝ) + 6 ≤ ε * ((n : ℝ) / S) := by
        rw [show ε * ((n : ℝ) / S) = (ε * n) / S by ring, le_div_iff₀ hS_r]; exact hmul
      exact hdiv.trans (mul_le_mul_of_nonneg_left hns_lb hε.le)
    have h2eps : 2 / ε ≤ #U.1 := (div_le_iff₀' hε).mpr (by linarith)
    exact ⟨hU_lb, hns_lb, h2S6, h2eps,
      Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) h2eps)⟩
  refine ⟨hpart_bounds, fun U W' ↦ ?_⟩
  have h10S2 : 10 * (S : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (10 * (S : ℝ) ^ 2) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hn_pow
    have heq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)]
  have hmain : 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ ((n : ℝ) / S) * ((n : ℝ) / S) := by
    have hrpow : (n : ℝ) ^ (1.7 : ℝ) ≤ (n : ℝ) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_r (by norm_num)
    have hsplit : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [show ((n : ℝ) / S) * ((n : ℝ) / S) = (n : ℝ) ^ 2 / (S : ℝ) ^ 2 by ring,
      le_div_iff₀ (by positivity : 0 < (S : ℝ) ^ 2),
      show 10 * (n : ℝ) ^ (1.7 : ℝ) * (S : ℝ) ^ 2 = (10 * (S : ℝ) ^ 2) * (n : ℝ) ^ (1.7 : ℝ) by
        ring]
    exact (mul_le_mul h10S2 hrpow (by positivity) (by positivity)).trans_eq hsplit
  exact hmain.trans (mul_le_mul (hpart_bounds U).2.1 (hpart_bounds W').2.1
    (by positivity) (by positivity))

private lemma deg_inter_pool_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {ε : ℝ} {x : V} {Y poolY : Finset V}
    (hdiff : (#(Y \ poolY) : ℝ) < ε * #Y) (hdeg : (1 / 5 - ε) * #Y ≤ #(G.neighborFinset x ∩ Y)) :
    (1 / 5 - 2 * ε) * #Y ≤ #(G.neighborFinset x ∩ poolY) := by
  have hcov : G.neighborFinset x ∩ Y ⊆ (G.neighborFinset x ∩ poolY) ∪ (Y \ poolY) := fun z hz ↦ by
    rw [Finset.mem_inter] at hz; rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hzp : z ∈ poolY; exacts [.inl ⟨hz.1, hzp⟩, .inr ⟨hz.2, hzp⟩]
  have hle_r : (#(G.neighborFinset x ∩ Y) : ℝ) ≤
      #(G.neighborFinset x ∩ poolY) + #(Y \ poolY) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  linarith

private lemma card_insert_sdiff_ge {V : Type*} [DecidableEq V] {ε : ℝ}
    {U poolU Used : Finset V} {a : V}
    (hpool_gt : (1 - ε) * #U < #poolU) (hUsed : (#Used : ℝ) ≤ ε * #U) :
    (1 - 2 * ε) * #U ≤ #(insert a (poolU \ Used)) := by
  have h1 := Finset.card_le_card (Finset.subset_insert a (poolU \ Used))
  have h2 : #poolU ≤ #(poolU \ Used) + #Used := by
    have := Finset.card_sdiff_add_card_inter poolU Used
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := poolU) (s₂ := Used)); omega
  have h2r : (#poolU : ℝ) ≤ #(insert a (poolU \ Used)) + #Used := by
    exact_mod_cast (by omega : _)
  linarith

private lemma deg_inter_insert_sdiff_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {ε : ℝ} (hε_ub : ε < 10⁻¹ ^ 5) {x y : V} {Y poolY Used : Finset V}
    (hUsed : (#Used : ℝ) ≤ ε * #Y)
    (hdeg : (1 / 5 - 2 * ε) * #Y ≤ #(G.neighborFinset x ∩ poolY)) :
    2 * ε * #Y ≤ #(G.neighborFinset x ∩ insert y (poolY \ Used)) := by
  have hsub : G.neighborFinset x ∩ poolY ⊆
      (G.neighborFinset x ∩ insert y (poolY \ Used)) ∪ Used := fun z hz ↦ by
    rw [Finset.mem_inter] at hz; rw [Finset.mem_union, Finset.mem_inter]
    by_cases hzu : z ∈ Used
    exacts [.inr hzu, .inl ⟨hz.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz.2, hzu⟩)⟩]
  have hle_r : (#(G.neighborFinset x ∩ poolY) : ℝ) ≤
      #(G.neighborFinset x ∩ insert y (poolY \ Used)) + #Used := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 * ε ≤ 1 / 5 - 3 * ε)
    (Nat.cast_nonneg (α := ℝ) #Y); linarith

private lemma card_avoid_support_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (pm : G.Walk u v) (w' : V) {S : ℕ} {ε : ℝ} {U : Finset V}
    (hlen : pm.length ≤ 2 * S + 3) (hU : 2 * (S : ℝ) + 6 ≤ ε * #U) :
    (#(insert w' pm.support.toFinset) : ℝ) ≤ ε * #U := by
  have h1 := Finset.card_insert_le w' pm.support.toFinset
  have h2 := List.toFinset_card_le pm.support; have h3 := pm.length_support
  have h4 : (#(insert w' pm.support.toFinset) : ℝ) ≤ 2 * (S : ℝ) + 5 := by
    exact_mod_cast (show #(insert w' pm.support.toFinset) ≤ 2 * S + 5 by omega)
  linarith

private lemma getVert_concat_pool_step {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (pool : W → Finset V) {u x y : V} (pm : G.Walk u x) (hxy : G.Adj x y)
    {xs xe : W} (L : H.Walk xs xe) (r : ℕ) (hpm_len : pm.length = 2 + r)
    (hx_p : x ∈ pool (L.getVert r)) (hy_p : y ∈ pool (L.getVert (r + 1)))
    (hpm_gv : ∀ t < r, pm.getVert (2 + t) ∈ pool (L.getVert t) ∧
      pm.getVert (2 + t + 1) ∈ pool (L.getVert (t + 1))) :
    ∀ t < r + 1, (pm.concat hxy).getVert (2 + t) ∈ pool (L.getVert t) ∧
      (pm.concat hxy).getVert (2 + t + 1) ∈ pool (L.getVert (t + 1)) := by
  intro t ht; rw [Walk.concat_eq_append, Walk.getVert_append', Walk.getVert_append']
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | hteq
  · obtain ⟨ha, hb⟩ := hpm_gv t hlt
    simp only [show 2 + t ≤ pm.length by omega, show 2 + t + 1 ≤ pm.length by omega, ↓reduceIte]
    exact ⟨ha, hb⟩
  · rw [hteq]; have h1 : 2 + r ≤ pm.length := by omega
    have h2 : ¬ (2 + r + 1 ≤ pm.length) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [show 2 + r = pm.length by omega, Walk.getVert_length,
      show pm.length + 1 - pm.length = 1 by omega]; exact ⟨hx_p, hy_p⟩

private lemma exists_trimmed_matching_pools {ε a : ℝ} {S n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (Finset.univ : Finset V)) (c : Fin 2) (H : SimpleGraph P.parts)
    (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5) (ha0 : 0 < a) (ha1 : a < 1)
    (hs_pos : 0 < #P.parts) (hs_ub : #P.parts ≤ S) (hn_S : S ≤ n)
    (hn_eps2 : ⌈(5 * (S : ℝ)) / (4 * ε)⌉₊ ≤ n)
    (hG : IsNFit n G) (hH : H ≤ (reducedColoring C P ε).labelGraph c)
    (hpart_bounds : ∀ U : P.parts, (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 ∧
      (n : ℝ) / S ≤ #U.1 ∧ 2 * S + 6 ≤ ε * #U.1 ∧ 2 / ε ≤ #U.1 ∧ 0 < #U.1)
    (hpart_prod : ∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ))
    {M : H.Subgraph} (hM_match : M.IsMatching) (hM_card : ⌈a * #P.parts⌉₊ ≤ M.verts.ncard) :
    ∃ (E_M : Finset (Sym2 P.parts)) (left right : Sym2 P.parts → P.parts)
      (pool : P.parts → Finset V) (W : Finset V),
      (∀ e, e ∈ E_M ↔ e ∈ M.edgeSet) ∧ 0 < E_M.card ∧ a * (#P.parts : ℝ) ≤ 2 * E_M.card ∧
      (∀ e ∈ E_M, M.Adj (left e) (right e) ∧ s(left e, right e) = e) ∧
      (∀ X : P.parts, pool X ⊆ X.1) ∧ (∀ X : P.parts, (1 - ε) * #X.1 < #(pool X)) ∧
      (∀ X : P.parts, (#(X.1 \ pool X) : ℝ) < ε * #X.1) ∧
      (∀ {X Y : P.parts}, M.Adj X Y → ∀ x ∈ pool X,
        (1 / 5 - 2 * ε) * #Y.1 ≤ #((C.labelGraph c).neighborFinset x ∩ pool Y)) ∧
      (∀ X ∈ M.verts, pool X ⊆ W) ∧ (∀ w ∈ W, ∃ X ∈ M.verts, w ∈ pool X) ∧
      (∀ w ∈ W, ∃ U ∈ H.support, w ∈ U.1) ∧ (a - 2 * ε) * (2 * n) ≤ #W := by classical
  have hs_r : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hs_pos
  have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
  let M_verts : Finset P.parts := M.verts.toFinset
  have hMv : ∀ X, X ∈ M_verts ↔ X ∈ M.verts := fun X ↦ Set.mem_toFinset
  have hMv_card : M_verts.card = M.verts.ncard := by
    simpa [M_verts] using (Set.ncard_eq_toFinset_card' M.verts).symm
  let E_M : Finset (Sym2 P.parts) := Finset.univ.filter fun e ↦ e ∈ M.edgeSet
  have hE_M : ∀ e, e ∈ E_M ↔ e ∈ M.edgeSet := fun e ↦ by simp [E_M]
  have hE_ex : ∀ e ∈ E_M, ∃ U V : P.parts, M.Adj U V ∧ s(U, V) = e := fun e he ↦ by
    rw [hE_M] at he
    induction e using Sym2.ind with | _ U V => exact ⟨U, V, M.mem_edgeSet.mp he, rfl⟩
  have hP_ne : P.parts.Nonempty := Finset.card_pos.mp hs_pos
  let left : Sym2 P.parts → P.parts := fun e ↦
    if he : e ∈ E_M then (hE_ex e he).choose else ⟨hP_ne.choose, hP_ne.choose_spec⟩
  let right : Sym2 P.parts → P.parts := fun e ↦
    if he : e ∈ E_M then (hE_ex e he).choose_spec.choose else left e
  have hleft_right : ∀ e ∈ E_M, M.Adj (left e) (right e) ∧ s(left e, right e) = e :=
    fun e he ↦ by
      dsimp only [left, right]; simp only [he, ↓reduceDIte]
      exact (hE_ex e he).choose_spec.choose_spec
  have hMv_two_EM : M_verts.card = 2 * E_M.card :=
    card_nat_le_two_mul_edges_of_matching hM_match E_M hE_M left right hleft_right M_verts hMv
  have hMv_ge_real : a * (#P.parts : ℝ) ≤ M_verts.card :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hMv_card ▸ hM_card))
  have hEM_card_real : a * (#P.parts : ℝ) ≤ 2 * E_M.card := by
    linarith [show (#M_verts : ℝ) = 2 * E_M.card by exact_mod_cast hMv_two_EM]
  have hEM_pos : 0 < E_M.card := Nat.cast_pos (α := ℝ).mp (by linarith [mul_pos ha0 hs_r])
  let TrimSpec (e : Sym2 P.parts) (U'' V'' : Finset V) : Prop :=
    U'' ⊆ (left e).1 ∧ V'' ⊆ (right e).1 ∧
    (1 - ε) * #(left e).1 < #U'' ∧ (1 - ε) * #(right e).1 < #V'' ∧
    (∀ v ∈ U'', (1 / 5 - ε) * #(right e).1 ≤ #((C.labelGraph c).neighborFinset v ∩ (right e).1)) ∧
    (∀ w ∈ V'', (1 / 5 - ε) * #(left e).1 ≤ #((C.labelGraph c).neighborFinset w ∩ (left e).1))
  have hpair_trim : ∀ e ∈ E_M, ∃ U'' V'' : Finset V, TrimSpec e U'' V'' := fun e he ↦ by
    obtain ⟨hadj, _⟩ := hleft_right e he; have hadj_c := hH (M.adj_sub hadj)
    have hadj_r := ((EdgeLabeling.labelGraph_adj _ _).mp hadj_c).1
    rw [reducedGraph_adj] at hadj_r; have hdisj : Disjoint (left e).1 (right e).1 :=
      P.disjoint (left e).2 (right e).2 (Subtype.coe_ne_coe.mpr hadj_r.1)
    have hu : (C.labelGraph c).IsUniform ε (left e).1 (right e).1 := by
      fin_cases c; exacts [hadj_r.2.1, hadj_r.2.2]
    have hd_ge :=
      edgeDensity_ge_one_fifth_of_reducedColoring hG hadj_c (hpart_prod (left e) (right e))
    obtain ⟨U'', hU''_s, V'', hV''_s, hU''_g, hV''_g, hU''_d, hV''_d, _, _⟩ :=
      exists_stronglyUniform_highDeg_subset (C.labelGraph c) hε (by linarith) hdisj hu rfl
    exact ⟨U'', V'', hU''_s, hV''_s, hU''_g, hV''_g,
      fun v hv ↦
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (hU''_d v hv),
      fun w hw ↦
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (hV''_d w hw)⟩
  let leftTrim : Sym2 P.parts → Finset V :=
    fun e ↦ if he : e ∈ E_M then (hpair_trim e he).choose else ∅
  let rightTrim : Sym2 P.parts → Finset V :=
    fun e ↦ if he : e ∈ E_M then (hpair_trim e he).choose_spec.choose else ∅
  have htrim_spec : ∀ e ∈ E_M, TrimSpec e (leftTrim e) (rightTrim e) := fun e he ↦ by
    dsimp only [leftTrim, rightTrim]; simp only [he, ↓reduceDIte]
    exact (hpair_trim e he).choose_spec.choose_spec
  let pool : P.parts → Finset V := fun X ↦ if hX : X ∈ M.verts then
      let e := (hM_match.toEdge ⟨X, hX⟩).1; if X = left e then leftTrim e else rightTrim e
    else X.1
  have hpool_props : ∀ X : P.parts, pool X ⊆ X.1 ∧ (1 - ε) * #X.1 < #(pool X) := fun X ↦ by
    dsimp only [pool]; by_cases hX : X ∈ M.verts
    · simp only [hX, ↓reduceDIte]; set e := (hM_match.toEdge ⟨X, hX⟩).1
      have he_EM : e ∈ E_M := (hE_M e).mpr (hM_match.toEdge ⟨X, hX⟩).2
      have hX_in := hM_match.mem_coe_toEdge hX; change X ∈ e at hX_in
      obtain ⟨hadj_lr, hse⟩ := hleft_right e he_EM; rw [← hse, Sym2.mem_iff] at hX_in
      by_cases hXl : X = left e
      · exact ⟨by simpa [hXl] using (htrim_spec e he_EM).1,
          by simpa [hXl] using (htrim_spec e he_EM).2.2.1⟩
      · have hXr : X = right e := hX_in.resolve_left hXl
        exact ⟨by simpa [hXl, hXr, hadj_lr.ne.symm] using (htrim_spec e he_EM).2.1,
          by simpa [hXl, hXr, hadj_lr.ne.symm] using (htrim_spec e he_EM).2.2.2.1⟩
    · simp only [hX, ↓reduceDIte]
      have hpos : (0 : ℝ) < #X.1 := Nat.cast_pos.mpr (hpart_bounds X).2.2.2.2
      exact ⟨Finset.Subset.rfl, by nlinarith⟩
  have hpool_sub : ∀ X : P.parts, pool X ⊆ X.1 := fun X ↦ (hpool_props X).1
  have hpool_gt : ∀ X : P.parts, (1 - ε) * #X.1 < #(pool X) := fun X ↦ (hpool_props X).2
  have hpool_sdiff_lt : ∀ X : P.parts, (#(X.1 \ pool X) : ℝ) < ε * #X.1 := fun X ↦ by
    have hr : (#(X.1 \ pool X) : ℝ) + #(pool X) = #X.1 := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (hpool_sub X)
    linarith [hpool_gt X]
  have hpool_deg_adj : ∀ {X Y : P.parts}, M.Adj X Y → ∀ x ∈ pool X,
      (1 / 5 - 2 * ε) * #Y.1 ≤ #((C.labelGraph c).neighborFinset x ∩ pool Y) := by
    intro X Y hadj x hx; have hXm := M.edge_vert hadj; set e := (hM_match.toEdge ⟨X, hXm⟩).1
    have he_EM : e ∈ E_M := (hE_M e).mpr (hM_match.toEdge ⟨X, hXm⟩).2
    obtain ⟨hadj_lr, hse⟩ := hleft_right e he_EM; have hse_eq : s(X, Y) = s(left e, right e) :=
      (congrArg Subtype.val (hM_match.toEdge_eq_of_adj hadj)).symm.trans hse.symm
    dsimp only [pool] at hx; simp only [hXm, ↓reduceDIte] at hx
    change x ∈ if X = left e then leftTrim e else rightTrim e at hx
    have hXY_deg : (1 / 5 - ε) * #Y.1 ≤ #((C.labelGraph c).neighborFinset x ∩ Y.1) := by
      rcases Sym2.eq_iff.mp hse_eq with ⟨hXl, hYr⟩ | ⟨hXr, hYl⟩
      · simp only [hXl, ↓reduceIte] at hx; rw [hYr]; exact (htrim_spec e he_EM).2.2.2.2.1 x hx
      · have hX_ne : X ≠ left e := hXr ▸ hadj_lr.ne.symm
        simp only [hX_ne, ↓reduceIte] at hx; rw [hYl]; exact (htrim_spec e he_EM).2.2.2.2.2 x hx
    exact deg_inter_pool_ge (hpool_sdiff_lt Y) hXY_deg
  let W : Finset V := M_verts.biUnion pool
  have hpool_W : ∀ X ∈ M.verts, pool X ⊆ W := fun X hX ↦
    Finset.subset_biUnion_of_mem pool ((hMv X).mpr hX)
  have hW_mem : ∀ w ∈ W, ∃ X ∈ M.verts, w ∈ pool X := fun w hw ↦ by
    obtain ⟨X, hXM, hwX⟩ := Finset.mem_biUnion.mp hw; exact ⟨X, (hMv X).mp hXM, hwX⟩
  have hW_supp : ∀ w ∈ W, ∃ U ∈ H.support, w ∈ U.1 := fun w hw ↦ by
    obtain ⟨X, hXm, hwX⟩ := hW_mem w hw; obtain ⟨Y, hadj, _⟩ := hM_match hXm
    exact ⟨X, ⟨Y, M.adj_sub hadj⟩, hpool_sub X hwX⟩
  have hW_card : (a - 2 * ε) * (2 * n) ≤ #W := by
    have hdisj_pool : Set.PairwiseDisjoint (M_verts : Set P.parts) pool := fun X _ Y _ hne ↦
      (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hne)).mono (hpool_sub X) (hpool_sub Y)
    rw [Finset.card_biUnion hdisj_pool]; by_cases ha2 : a < 2 * ε
    · exact (show (a - 2 * ε) * (2 * n) ≤ 0 by nlinarith).trans (Nat.cast_nonneg _)
    · push Not at ha2
      have hsum_ge : (#M_verts : ℝ) * ((1 - ε) * ((2 * (n : ℝ)) / (#P.parts : ℝ) - 1)) ≤
          ((∑ X ∈ M_verts, #(pool X) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun X _ ↦ by
          have := (hpart_bounds X).1; have := hpool_gt X; nlinarith
      have h2_lb : (2 : ℝ) ≤ 2 * (n : ℝ) / (#P.parts : ℝ) := (le_div_iff₀ hs_r).mpr
        (by exact_mod_cast Nat.mul_le_mul_left 2 (le_trans hs_ub hn_S))
      have hmul_a := mul_le_mul_of_nonneg_right hMv_ge_real
        (show 0 ≤ (1 - ε) * ((2 * (n : ℝ)) / (#P.parts : ℝ) - 1) by nlinarith)
      have heq_id : a * (#P.parts : ℝ) * ((1 - ε) * ((2 * (n : ℝ)) / (#P.parts : ℝ) - 1)) =
          (a - 2 * ε) * (2 * n) + (2 - a) * ε * (2 * n) - a * (1 - ε) * (#P.parts : ℝ) := by
        rw [show a * (#P.parts : ℝ) * ((1 - ε) * ((2 * (n : ℝ)) / (#P.parts : ℝ) - 1)) =
            a * (1 - ε) * ((#P.parts : ℝ) * (2 * (n : ℝ) / (#P.parts : ℝ)) - #P.parts) by ring,
          mul_div_cancel₀ _ hs_r.ne']; ring
      have hS_eps : (S : ℝ) ≤ ε * (2 * n) := by
        have hmul := (div_le_iff₀ (show (0 : ℝ) < 4 * ε by positivity)).mp
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn_eps2)); linarith
      have hs_le_S : (#P.parts : ℝ) ≤ S := by exact_mod_cast hs_ub
      have h_ae : a * (1 - ε) ≤ 1 := by nlinarith
      have ha1_le : a * (1 - ε) * (#P.parts : ℝ) ≤ S := by nlinarith
      have h2a_ge : ε * (2 * n) ≤ (2 - a) * ε * (2 * n) := by nlinarith
      linarith
  exact ⟨E_M, left, right, pool, W, hE_M, hEM_pos, hEM_card_real, hleft_right,
    hpool_sub, hpool_gt, hpool_sdiff_lt, hpool_deg_adj, hpool_W, hW_mem, hW_supp, hW_card⟩

private lemma lift_walk_to_short_path {ε : ℝ} {S n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (Finset.univ : Finset V)) (c : Fin 2) (H : SimpleGraph P.parts)
    (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5) (hs_ub : #P.parts ≤ S) (hG : IsNFit n G)
    (hH : H ≤ (reducedColoring C P ε).labelGraph c)
    (hpart_bounds : ∀ U : P.parts, (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 ∧
      (n : ℝ) / S ≤ #U.1 ∧ 2 * S + 6 ≤ ε * #U.1 ∧ 2 / ε ≤ #U.1 ∧ 0 < #U.1)
    (hpart_prod : ∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ))
    {M : H.Subgraph} (hM_match : M.IsMatching) (pool : P.parts → Finset V)
    (hpool_sub : ∀ X : P.parts, pool X ⊆ X.1)
    (hpool_sdiff_lt : ∀ X : P.parts, (#(X.1 \ pool X) : ℝ) < ε * #X.1)
    (hpool_deg_adj : ∀ {X Y : P.parts}, M.Adj X Y → ∀ x ∈ pool X,
      (1 / 5 - 2 * ε) * #Y.1 ≤ #((C.labelGraph c).neighborFinset x ∩ pool Y))
    {X_start X_end : P.parts} (hXs_M : X_start ∈ M.verts) (hXe_M : X_end ∈ M.verts)
    {L : H.Walk X_start X_end} (hL_pos : 1 ≤ L.length) (hL_ub : L.length ≤ 2 * #P.parts - 1)
    {w w' : V} (hw_pool : w ∈ pool X_start) (hw'_pool : w' ∈ pool X_end) (hww' : w ≠ w') :
    ∃ P₀ : (C.labelGraph c).Walk w w', P₀.IsPath ∧ P₀.length = L.length + 4 ∧
      (∀ t < L.length, P₀.getVert (2 + t) ∈ pool (L.getVert t) ∧
        P₀.getVert (2 + t + 1) ∈ pool (L.getVert (t + 1))) ∧
      ∀ z ∈ P₀.support, ∃ U ∈ H.support, z ∈ U.1 := by classical
  let Gc := C.labelGraph c; have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
  have hM_supp : ∀ {X : P.parts}, X ∈ M.verts → X ∈ H.support := fun {X} hX ↦
    let ⟨Y, hadj, _⟩ := hM_match hX; ⟨Y, M.adj_sub hadj⟩
  have hgood_pool_of_adj : ∀ {X Y : P.parts}, H.Adj X Y → ∀ {T : Finset V},
      T ⊆ Y.1 → (#Y.1 : ℝ) * ε ≤ #T →
      (#(X.1.filter fun v ↦ (#(Gc.neighborFinset v ∩ T) : ℝ) < (1 / 5 - ε) * #T) : ℝ) <
        ε * #X.1 := fun {X Y} hadj {T} hT_sub hT_card ↦ by
    have hadj_c := hH hadj; have hadj_r := ((EdgeLabeling.labelGraph_adj _ _).mp hadj_c).1
    rw [reducedGraph_adj] at hadj_r
    have hu : Gc.IsUniform ε X.1 Y.1 := by fin_cases c; exacts [hadj_r.2.1, hadj_r.2.2]
    rw [mul_comm ε]
    exact bad_target_card_lt_mul_eps hε (by linarith) (hpart_bounds X).2.2.2.2 hu
      (edgeDensity_ge_one_fifth_of_reducedColoring hG hadj_c (hpart_prod X Y)) hT_sub hT_card
  let Y₀ : P.parts := (hM_match hXs_M).choose
  have hY₀_adj : M.Adj X_start Y₀ := (hM_match hXs_M).choose_spec.1
  have h2_av : (#({w, w'} : Finset V) : ℝ) ≤ ε * #Y₀.1 := by
    have : (#({w, w'} : Finset V) : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    linarith [(hpart_bounds Y₀).2.2.1]
  obtain ⟨u₁, hu₁_pool, hwu₁, hu₁_av, _⟩ := exists_good_pool_step (Bad_next := (∅ : Finset V))
    hε_ub (hpool_deg_adj hY₀_adj w hw_pool)
    (by simpa only [Finset.card_empty, Nat.cast_zero] using
      mul_pos hε (Nat.cast_pos.mpr (hpart_bounds Y₀).2.2.2.2)) h2_av (hpart_bounds Y₀).2.2.2.2
  let X₁ : P.parts := L.getVert 1
  have hX₀X₁ : H.Adj X_start X₁ := by simpa [X₁] using L.adj_getVert_succ (i := 0) hL_pos
  let Bad₀ := X_start.1.filter fun x ↦ (#(Gc.neighborFinset x ∩ X₁.1) : ℝ) < (1 / 5 - ε) * #X₁.1
  have hBad₀_lt : (#Bad₀ : ℝ) < ε * #X_start.1 := hgood_pool_of_adj hX₀X₁ Finset.Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  have h3_av : (#({w, w', u₁} : Finset V) : ℝ) ≤ ε * #X_start.1 := by
    have : (#({w, w', u₁} : Finset V) : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    linarith [(hpart_bounds X_start).2.2.1]
  obtain ⟨u₂, hu₂_pool, hu₁u₂, hu₂_av, hu₂_good⟩ := exists_good_pool_step hε_ub
    (hpool_deg_adj hY₀_adj.symm u₁ hu₁_pool) hBad₀_lt h3_av (hpart_bounds X_start).2.2.2.2
  let p_start : Gc.Walk w u₂ := Walk.cons hwu₁ (Walk.cons hu₁u₂ .nil)
  have hp_start_path : p_start.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil,
      fun h ↦ hu₂_av (by rw [Walk.mem_support_nil_iff] at h; simp [h])⟩, fun h ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl; exacts [hu₁_av (by simp), hu₂_av (by simp)]
  have hp_start_supp : ∀ z ∈ p_start.support, ∃ U ∈ H.support, z ∈ U.1 := fun z hz ↦ by
    simp only [p_start, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨X_start, hM_supp hXs_M, hpool_sub _ hw_pool⟩
    · exact ⟨Y₀, hM_supp (M.edge_vert hY₀_adj.symm), hpool_sub _ hu₁_pool⟩
    · exact ⟨X_start, hM_supp hXs_M, hpool_sub _ hu₂_pool⟩
  have hw'_not_start : w' ∉ p_start.support := by
    simp only [p_start, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro (rfl | rfl | rfl); exacts [hww' rfl, hu₁_av (by simp), hu₂_av (by simp)]
  have hu₂_deg_X₁ : (1 / 5 - 2 * ε) * #X₁.1 ≤ #(Gc.neighborFinset u₂ ∩ pool X₁) := by
    simp only [Bad₀, Finset.mem_filter, hpool_sub X_start hu₂_pool, true_and, not_lt] at hu₂_good
    exact deg_inter_pool_ge (hpool_sdiff_lt X₁) hu₂_good
  have hmid : ∀ r ≤ L.length - 1, ∃ (v : V) (pm : Gc.Walk w v),
      v ∈ pool (L.getVert r) ∧ pm.IsPath ∧ pm.length = 2 + r ∧ w' ∉ pm.support ∧
      (1 / 5 - 2 * ε) * #(L.getVert (r + 1)).1 ≤
        #(Gc.neighborFinset v ∩ pool (L.getVert (r + 1))) ∧
      (∀ t < r, pm.getVert (2 + t) ∈ pool (L.getVert t) ∧
        pm.getVert (2 + t + 1) ∈ pool (L.getVert (t + 1))) ∧
      (∀ z ∈ pm.support, ∃ U ∈ H.support, z ∈ U.1) := by
    intro r; induction r with
    | zero => exact fun _ ↦ ⟨u₂, p_start, by simpa using hu₂_pool, hp_start_path, rfl,
        hw'_not_start, by simpa [X₁] using hu₂_deg_X₁, fun _ ht ↦ by omega, hp_start_supp⟩
    | succ r ih =>
      intro hr
      obtain ⟨vr, pm, hvr_p, hpm_path, hpm_len, hw'_pm, hvr_deg, hpm_gv, hpm_sup⟩ :=
        ih (Nat.le_of_succ_le hr)
      let Xr1 := L.getVert (r + 1); let Xr2 := L.getVert (r + 2)
      have hXr1_Xr2 : H.Adj Xr1 Xr2 := L.adj_getVert_succ (i := r + 1) (by omega)
      let Bad_next := Xr1.1.filter fun x ↦
        (#(Gc.neighborFinset x ∩ Xr2.1) : ℝ) < (1 / 5 - ε) * #Xr2.1
      have hBad_lt : (#Bad_next : ℝ) < ε * #Xr1.1 :=
        hgood_pool_of_adj hXr1_Xr2 Finset.Subset.rfl
          (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
      obtain ⟨v', hv'_pool, hvr_v', hv'_av, hv'_good⟩ := exists_good_pool_step hε_ub hvr_deg
        hBad_lt (card_avoid_support_le pm w' (by omega) (hpart_bounds Xr1).2.2.1)
        (hpart_bounds Xr1).2.2.2.2
      have hv'_deg_Xr2 : (1 / 5 - 2 * ε) * #Xr2.1 ≤ #(Gc.neighborFinset v' ∩ pool Xr2) := by
        simp only [Bad_next, Finset.mem_filter, hpool_sub Xr1 hv'_pool, true_and, not_lt]
          at hv'_good
        exact deg_inter_pool_ge (hpool_sdiff_lt Xr2) hv'_good
      refine ⟨v', pm.concat hvr_v', hv'_pool,
        hpm_path.concat (fun h ↦ hv'_av (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
          hvr_v', by simp [hpm_len]; omega, ?_, hv'_deg_Xr2,
        getVert_concat_pool_step pool pm hvr_v' L r hpm_len hvr_p hv'_pool hpm_gv,
        fun z hz ↦ ?_⟩
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | rfl); exacts [hw'_pm h, hv'_av (Finset.mem_insert_self _ _)]
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact hpm_sup z h
        · exact ⟨Xr1, ⟨Xr2, hXr1_Xr2⟩, hpool_sub Xr1 hv'_pool⟩
  obtain ⟨v_last, pm, hvl_p, hpm_path, hpm_len, hw'_pm, hvl_deg, hpm_gv, hpm_sup⟩ :=
    hmid (L.length - 1) le_rfl
  rw [show L.getVert (L.length - 1 + 1) = X_end by
    rw [show L.length - 1 + 1 = L.length by omega, Walk.getVert_length]] at hvl_deg
  let Y_end : P.parts := (hM_match hXe_M).choose
  have hY_end_adj : M.Adj X_end Y_end := (hM_match hXe_M).choose_spec.1
  have hdisj_end : Disjoint X_end.1 Y_end.1 :=
    P.disjoint X_end.2 Y_end.2 (Subtype.coe_ne_coe.mpr hY_end_adj.ne)
  let avoid_end := insert w' pm.support.toFinset
  have havoid_end_card := card_avoid_support_le pm w' (by omega) (hpart_bounds Y_end).2.2.1
  have havoid_end_X := card_avoid_support_le pm w' (by omega) (hpart_bounds X_end).2.2.1
  let T_end := (Gc.neighborFinset w' ∩ pool Y_end) \ avoid_end
  have hT_end_eps : (#Y_end.1 : ℝ) * ε ≤ #T_end := by
    have hw'_deg := hpool_deg_adj hY_end_adj w' hw'_pool
    have hsub_s : Gc.neighborFinset w' ∩ pool Y_end ⊆ T_end ∪ avoid_end := fun z _ ↦ by
      rw [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hle_r : (#(Gc.neighborFinset w' ∩ pool Y_end) : ℝ) ≤ #T_end + #avoid_end := by
      exact_mod_cast (Finset.card_le_card hsub_s).trans (Finset.card_union_le _ _)
    have hY_pos : (0 : ℝ) < #Y_end.1 := Nat.cast_pos.mpr (hpart_bounds Y_end).2.2.2.2; nlinarith
  let Bad_end := X_end.1.filter fun x ↦
    (#(Gc.neighborFinset x ∩ T_end) : ℝ) < (1 / 5 - ε) * #T_end
  have hBad_end_lt : (#Bad_end : ℝ) < ε * #X_end.1 := hgood_pool_of_adj (M.adj_sub hY_end_adj)
    (Finset.sdiff_subset.trans (Finset.inter_subset_right.trans (hpool_sub Y_end)))
    (mul_comm ε _ ▸ hT_end_eps)
  obtain ⟨z_k, hzk_pool, hvl_zk, hzk_av, hzk_good⟩ :=
    exists_good_pool_step hε_ub hvl_deg hBad_end_lt havoid_end_X (hpart_bounds X_end).2.2.2.2
  have hzk_T_pos : 0 < #(Gc.neighborFinset z_k ∩ T_end) := by
    simp only [Bad_end, Finset.mem_filter, hpool_sub X_end hzk_pool, true_and, not_lt] at hzk_good
    have hT_pos : (0 : ℝ) < #T_end :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (hpart_bounds Y_end).2.2.2.2) hε) hT_end_eps
    exact Nat.cast_pos (α := ℝ).mp ((mul_pos (by linarith) hT_pos).trans_le hzk_good)
  obtain ⟨y', hy'_mem⟩ := Finset.card_pos.mp hzk_T_pos
  rw [Finset.mem_inter, mem_neighborFinset] at hy'_mem; obtain ⟨hzk_y', hy'_T⟩ := hy'_mem
  obtain ⟨hy'_int, hy'_not_av⟩ := Finset.mem_sdiff.mp hy'_T
  obtain ⟨hy'_w'_nb, hy'_pool⟩ := Finset.mem_inter.mp hy'_int
  have hy'_w' : Gc.Adj y' w' := ((mem_neighborFinset Gc w' y').mp hy'_w'_nb).symm
  let P₀ : Gc.Walk w w' := ((pm.concat hvl_zk).concat hzk_y').concat hy'_w'
  have hy'_not_p₁ : y' ∉ (pm.concat hvl_zk).support := by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton]; rintro (h | rfl)
    · exact hy'_not_av (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
    · exact Finset.disjoint_left.mp hdisj_end
        (hpool_sub X_end hzk_pool) (hpool_sub Y_end hy'_pool)
  have hw'_not_p₂ : w' ∉ ((pm.concat hvl_zk).concat hzk_y').support := by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro ((h | rfl) | rfl)
    exacts [hw'_pm h, hzk_av (Finset.mem_insert_self _ _),
      hy'_not_av (Finset.mem_insert_self _ _)]
  refine ⟨P₀, (((hpm_path.concat (fun h ↦ hzk_av (Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr h))) hvl_zk).concat hy'_not_p₁ hzk_y').concat hw'_not_p₂ hy'_w'),
    by simp only [P₀, Walk.length_concat, hpm_len]; omega, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · have hgv_eq : ∀ k ≤ pm.length + 1, P₀.getVert k = (pm.concat hvl_zk).getVert k :=
      fun k hk ↦ by
        simp only [P₀, Walk.concat_eq_append, Walk.getVert_append', Walk.length_append,
          Walk.length_cons, Walk.length_nil]
        simp [show k ≤ pm.length + (0 + 1) + (0 + 1) by omega,
          show k ≤ pm.length + (0 + 1) by omega]
    rw [hgv_eq (2 + t) (by rw [hpm_len]; omega), hgv_eq (2 + t + 1) (by rw [hpm_len]; omega)]
    exact getVert_concat_pool_step pool pm hvl_zk L (L.length - 1) hpm_len hvl_p
      (by simpa [show L.length - 1 + 1 = L.length by omega] using hzk_pool) hpm_gv t (by omega)
  · simp only [P₀, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with ((h | rfl) | rfl) | rfl
    · exact hpm_sup z h
    · exact ⟨X_end, hM_supp hXe_M, hpool_sub X_end hzk_pool⟩
    · exact ⟨Y_end, hM_supp (M.edge_vert hY_end_adj.symm), hpool_sub Y_end hy'_pool⟩
    · exact ⟨X_end, hM_supp hXe_M, hpool_sub X_end hw'_pool⟩

private lemma splice_matching_odd_paths {ε a : ℝ} {S n ℓ : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (Finset.univ : Finset V)) (c : Fin 2) (H : SimpleGraph P.parts)
    (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5) (ha1 : a < 1)
    (hs_pos : 0 < #P.parts) (hs_ub : #P.parts ≤ S) (hn_eps2 : ⌈(5 * (S : ℝ)) / (4 * ε)⌉₊ ≤ n)
    (hG : IsNFit n G) (hH : H ≤ (reducedColoring C P ε).labelGraph c)
    (hpart_bounds : ∀ U : P.parts, (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 ∧
      (n : ℝ) / S ≤ #U.1 ∧ 2 * S + 6 ≤ ε * #U.1 ∧ 2 / ε ≤ #U.1 ∧ 0 < #U.1)
    (hpart_prod : ∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ))
    {M : H.Subgraph} (hM_match : M.IsMatching)
    (E_M : Finset (Sym2 P.parts)) (hE_M : ∀ e, e ∈ E_M ↔ e ∈ M.edgeSet)
    (hM_card : a * (#P.parts : ℝ) ≤ 2 * E_M.card) (left right : Sym2 P.parts → P.parts)
    (hleft_right : ∀ e ∈ E_M, M.Adj (left e) (right e) ∧ s(left e, right e) = e)
    (pool : P.parts → Finset V) (hpool_sub : ∀ X : P.parts, pool X ⊆ X.1)
    (hpool_gt : ∀ X : P.parts, (1 - ε) * #X.1 < #(pool X))
    (hpool_deg_adj : ∀ {X Y : P.parts}, M.Adj X Y → ∀ x ∈ pool X,
      (1 / 5 - 2 * ε) * #Y.1 ≤ #((C.labelGraph c).neighborFinset x ∩ pool Y))
    {X_start X_end : P.parts} {L : H.Walk X_start X_end} (hL_ub : L.length ≤ 2 * #P.parts - 1)
    (hL_par : L.length % 2 = ℓ % 2) (hL_edges : ∀ e ∈ M.edgeSet, e ∈ L.edges)
    {w w' : V} (P₀ : (C.labelGraph c).Walk w w') (hP₀_path : P₀.IsPath)
    (hP₀_len : P₀.length = L.length + 4)
    (hP₀_gv : ∀ t < L.length, P₀.getVert (2 + t) ∈ pool (L.getVert t) ∧
      P₀.getVert (2 + t + 1) ∈ pool (L.getVert (t + 1)))
    (hP₀_supp : ∀ z ∈ P₀.support, ∃ U ∈ H.support, z ∈ U.1)
    (hℓ_lb : 2 * #P.parts + 5 ≤ ℓ) (hℓ_ub : (ℓ : ℝ) ≤ (a - 12 * ε) * (2 * n)) :
    ∃ P_final : (C.labelGraph c).Walk w w', P_final.IsPath ∧ P_final.length = ℓ ∧
      ∀ z ∈ P_final.support, ∃ U ∈ H.support, z ∈ U.1 := by classical
  let Gc := C.labelGraph c; have hs_r : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hs_pos
  have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
  obtain ⟨L_rem, hL_rem⟩ : ∃ L_rem : ℕ, ℓ - P₀.length = 2 * L_rem :=
    ⟨(ℓ - P₀.length) / 2, by omega⟩
  set m := E_M.card; let e_equiv : Fin m ≃ E_M := E_M.equivFin.symm
  let U_p : Fin m → P.parts := fun i ↦ left (e_equiv i).1
  let V_p : Fin m → P.parts := fun i ↦ right (e_equiv i).1
  have hUV_match : ∀ i : Fin m, M.Adj (U_p i) (V_p i) ∧ s(U_p i, V_p i) = (e_equiv i).1 :=
    fun i ↦ hleft_right _ (e_equiv i).2
  have ha_b_ex : ∀ i : Fin m, ∃ a_i b_i : V,
      a_i ∈ pool (U_p i) ∧ b_i ∈ pool (V_p i) ∧ s(a_i, b_i) ∈ P₀.edges := fun i ↦ by
    obtain ⟨t, ht_lt, ht_se⟩ := L.mk_mem_edges_iff_exists.mp
      ((hUV_match i).2.symm ▸ hL_edges _ ((hE_M _).mp (e_equiv i).2))
    obtain ⟨hp1, hp2⟩ := hP₀_gv t ht_lt
    have he_P₀ : s(P₀.getVert (2 + t), P₀.getVert (2 + t + 1)) ∈ P₀.edges :=
      (Walk.mk_mem_edges_iff_exists P₀).mpr ⟨2 + t, by rw [hP₀_len]; omega, rfl⟩
    rcases Sym2.eq_iff.mp ht_se with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨P₀.getVert (2 + t), P₀.getVert (2 + t + 1), h1 ▸ hp1, h2 ▸ hp2, he_P₀⟩
    · exact ⟨P₀.getVert (2 + t + 1), P₀.getVert (2 + t), h2 ▸ hp2, h1 ▸ hp1,
        Sym2.eq_swap ▸ he_P₀⟩
  let a_v : Fin m → V := fun i ↦ (ha_b_ex i).choose
  let b_v : Fin m → V := fun i ↦ (ha_b_ex i).choose_spec.choose
  have hab_spec : ∀ i : Fin m, a_v i ∈ pool (U_p i) ∧ b_v i ∈ pool (V_p i) ∧
      s(a_v i, b_v i) ∈ P₀.edges := fun i ↦ (ha_b_ex i).choose_spec.choose_spec
  let cap : Fin m → ℕ := fun i ↦
    Nat.floor ((1 - 10 * ε) * min (#(U_p i).1 : ℝ) (#(V_p i).1 : ℝ) - 1 / 2)
  have hcap_sum : L_rem ≤ ∑ i : Fin m, cap i := by
    have h2cap_lb : ∀ i : Fin m,
        (1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5 ≤ 2 * (cap i : ℝ) := fun i ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (le_min (hpart_bounds (U_p i)).1 (hpart_bounds (V_p i)).1) (show (0 : ℝ) ≤ 1 - 10 * ε by
          linarith)
      have hfl := Nat.sub_one_lt_floor
        ((1 - 10 * ε) * min (#(U_p i).1 : ℝ) (#(V_p i).1 : ℝ) - 1 / 2)
      have : (1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) =
          2 * ((1 - 10 * ε) * (2 * (n : ℝ) / (#P.parts : ℝ) - 1)) + 2 * (1 - 10 * ε) := by ring
      linarith
    have hmul := (div_le_iff₀ (show (0 : ℝ) < 4 * ε by positivity)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn_eps2))
    have hs_le_S : (#P.parts : ℝ) ≤ S := by exact_mod_cast hs_ub
    have hns : (2 : ℝ) ≤ (n : ℝ) / (#P.parts : ℝ) := (le_div_iff₀ hs_r).mpr (by nlinarith)
    have h2S : 0 ≤ (1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5 := by
      rw [show 4 * (n : ℝ) / (#P.parts : ℝ) = 4 * ((n : ℝ) / (#P.parts : ℝ)) by ring]; nlinarith
    have h1 : (m : ℝ) * ((1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5) ≤
        2 * ((∑ i : Fin m, cap i : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      calc (m : ℝ) * ((1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5)
          = ∑ _i : Fin m, ((1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin m, 2 * (cap i : ℝ) := Finset.sum_le_sum fun i _ ↦ h2cap_lb i
    have h2 := mul_le_mul_of_nonneg_right (show a * (#P.parts : ℝ) / 2 ≤ m by linarith) h2S
    have h3 : a * (#P.parts : ℝ) / 2 * ((1 - 10 * ε) * (4 * (n : ℝ) / (#P.parts : ℝ)) - 5) =
        (a - 10 * a * ε) * (2 * n) - 5 * a * (#P.parts : ℝ) / 2 := by
      field_simp [hs_r.ne']; ring
    have h4 : 5 * a * (#P.parts : ℝ) / 2 ≤ 5 * (S : ℝ) / 2 := by nlinarith
    have h5S : 5 * (S : ℝ) / 2 ≤ (12 - 10 * a) * ε * (2 * n) := by nlinarith
    have h2L : 2 * (L_rem : ℝ) ≤ (a - 12 * ε) * (2 * n) :=
      (show 2 * (L_rem : ℝ) ≤ ℓ by exact_mod_cast (by omega : 2 * L_rem ≤ ℓ)).trans hℓ_ub
    have hid_a : (a - 12 * ε) * (2 * n) =
        (a - 10 * a * ε) * (2 * n) - (12 - 10 * a) * ε * (2 * n) := by ring
    exact_mod_cast (by linarith : (L_rem : ℝ) ≤ ((∑ i : Fin m, cap i : ℕ) : ℝ))
  obtain ⟨l, hl_le, hl_sum⟩ := exists_split_le_of_le_sum cap hcap_sum
  let Used_P := P₀.support.toFinset
  have hUsed_le : ∀ U : P.parts, (#Used_P : ℝ) ≤ ε * #U.1 := fun U ↦ by
    have h1 := List.toFinset_card_le P₀.support; have h2 := P₀.length_support
    have h4 : (#Used_P : ℝ) ≤ 2 * (S : ℝ) + 4 := by
      exact_mod_cast h1.trans (h2 ▸ (by have := hs_ub; rw [hP₀_len]; omega : P₀.length + 1 ≤ _))
    linarith [(hpart_bounds U).2.2.1]
  let U_fin : Fin m → Finset V := fun i ↦ insert (a_v i) (pool (U_p i) \ Used_P)
  let V_fin : Fin m → Finset V := fun i ↦ insert (b_v i) (pool (V_p i) \ Used_P)
  have hU_sub : ∀ i : Fin m, U_fin i ⊆ (U_p i).1 := fun i ↦ Finset.insert_subset_iff.mpr
    ⟨hpool_sub _ (hab_spec i).1, Finset.sdiff_subset.trans (hpool_sub _)⟩
  have hV_sub : ∀ i : Fin m, V_fin i ⊆ (V_p i).1 := fun i ↦ Finset.insert_subset_iff.mpr
    ⟨hpool_sub _ (hab_spec i).2.1, Finset.sdiff_subset.trans (hpool_sub _)⟩
  have hq_ex : ∀ i : Fin m, ∃ q : Gc.Walk (a_v i) (b_v i),
      q.IsPath ∧ q.length = 2 * l i + 1 ∧ ∀ z ∈ q.support, z ∈ U_fin i ∪ V_fin i := fun i ↦ by
    by_cases hli0 : l i = 0
    · rw [hli0, mul_zero, zero_add]; have hadj_ab : Gc.Adj (a_v i) (b_v i) := by
        obtain ⟨x, y, hxy, _, _, hse, _⟩ := walk_split_at_edge P₀ (hab_spec i).2.2
        rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxy, hxy.symm]
      refine ⟨Walk.cons hadj_ab .nil, (Walk.cons_isPath_iff hadj_ab .nil).mpr
        ⟨Walk.IsPath.nil, by simp [hadj_ab.ne]⟩, rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz; rcases hz with rfl | rfl
      exacts [Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_self _ _)]
    · obtain ⟨hadj_M, _⟩ := hUV_match i; have hadj_c := hH (M.adj_sub hadj_M)
      have hadj_r := ((EdgeLabeling.labelGraph_adj _ _).mp hadj_c).1
      rw [reducedGraph_adj] at hadj_r; have hdisj_UV : Disjoint (U_p i).1 (V_p i).1 :=
        P.disjoint (U_p i).2 (V_p i).2 (Subtype.coe_ne_coe.mpr hadj_r.1)
      have hu_UV : Gc.IsUniform ε (U_p i).1 (V_p i).1 := by
        fin_cases c; exacts [hadj_r.2.1, hadj_r.2.2]
      have hk_ub : ((2 * l i + 1 : ℕ) : ℝ) ≤
          2 * (1 - 10 * ε) * ((min #(U_p i).1 #(V_p i).1 : ℕ) : ℝ) := by
        have hle_cap : (l i : ℝ) ≤ (cap i : ℝ) := Nat.cast_le.mpr (hl_le i)
        have hmin_ge : (1 : ℝ) ≤ min (#(U_p i).1 : ℝ) (#(V_p i).1 : ℝ) :=
          le_min (Nat.one_le_cast.mpr (hpart_bounds (U_p i)).2.2.2.2)
            (Nat.one_le_cast.mpr (hpart_bounds (V_p i)).2.2.2.2)
        have hcap_le := Nat.floor_le (show 0 ≤
          (1 - 10 * ε) * min (#(U_p i).1 : ℝ) (#(V_p i).1 : ℝ) - 1 / 2 by nlinarith)
        rw [Nat.cast_min]; push_cast; linarith
      exact exists_odd_path_in_trimmed_uniform_pair Gc hε hε_ub hdisj_UV hu_UV
        (edgeDensity_ge_one_fifth_of_reducedColoring hG hadj_c (hpart_prod (U_p i) (V_p i)))
        (hU_sub i) (hV_sub i) (card_insert_sdiff_ge (hpool_gt (U_p i)) (hUsed_le (U_p i)))
        (card_insert_sdiff_ge (hpool_gt (V_p i)) (hUsed_le (V_p i)))
        (hpart_bounds (U_p i)).2.2.2.1 (hpart_bounds (V_p i)).2.2.2.1
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        (deg_inter_insert_sdiff_ge hε_ub (hUsed_le (V_p i))
          (hpool_deg_adj hadj_M (a_v i) (hab_spec i).1))
        (deg_inter_insert_sdiff_ge hε_ub (hUsed_le (U_p i))
          (hpool_deg_adj hadj_M.symm (b_v i) (hab_spec i).2.1))
        ⟨l i, rfl⟩ (by omega) hk_ub
  let q_walk : ∀ i : Fin m, Gc.Walk (a_v i) (b_v i) := fun i ↦ (hq_ex i).choose
  have hq_spec : ∀ i : Fin m, (q_walk i).IsPath ∧ (q_walk i).length = 2 * l i + 1 ∧
      ∀ z ∈ (q_walk i).support, z ∈ U_fin i ∪ V_fin i := fun i ↦ (hq_ex i).choose_spec
  let U_box : Fin m → Set V := fun i ↦ ((U_fin i ∪ V_fin i : Finset V) : Set V)
  have hdisj_box : ∀ i j : Fin m, i ≠ j → Disjoint (U_box i) (U_box j) := fun i j hij ↦ by
    have hpart : ∀ k : Fin m, ∀ z ∈ U_box k, ∃ X : P.parts, ∃ hX : X ∈ M.verts,
        (hM_match.toEdge ⟨X, hX⟩).1 = (e_equiv k).1 ∧ z ∈ X.1 := fun k z hz ↦ by
      obtain ⟨hadj, hse⟩ := hUV_match k
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
      · exact ⟨U_p k, M.edge_vert hadj,
          (congrArg Subtype.val (hM_match.toEdge_eq_of_adj hadj)).trans hse, hU_sub k h⟩
      · exact ⟨V_p k, M.edge_vert hadj.symm,
          (congrArg Subtype.val (hM_match.toEdge_eq_of_adj hadj.symm)).trans
            (Sym2.eq_swap.trans hse), hV_sub k h⟩
    rw [Set.disjoint_left]; intro z hzi hzj
    obtain ⟨X, _, hXe, hzX⟩ := hpart i z hzi; obtain ⟨Y, _, hYe, hzY⟩ := hpart j z hzj
    by_cases hXY : X.1 = Y.1
    · obtain rfl : X = Y := Subtype.ext hXY
      exact hij (e_equiv.injective (Subtype.ext (hXe.symm.trans hYe)))
    · exact Finset.disjoint_left.mp (P.disjoint X.2 Y.2 hXY) hzX hzY
  have hdisj_P₀ : ∀ i : Fin m, ∀ z ∈ (q_walk i).support,
      z = a_v i ∨ z = b_v i ∨ z ∉ P₀.support := fun i z hz ↦ by
    rcases Finset.mem_union.mp ((hq_spec i).2.2 z hz) with hzU | hzV
    · rcases Finset.mem_insert.mp hzU with rfl | hzU'
      · exact .inl rfl
      · exact .inr (.inr fun hp ↦ (Finset.mem_sdiff.mp hzU').2 (List.mem_toFinset.mpr hp))
    · rcases Finset.mem_insert.mp hzV with rfl | hzV'
      · exact .inr (.inl rfl)
      · exact .inr (.inr fun hp ↦ (Finset.mem_sdiff.mp hzV').2 (List.mem_toFinset.mpr hp))
  obtain ⟨P_final, hPf_path, hPf_len, hPf_supp⟩ := splice_edge_list P₀ hP₀_path m a_v b_v U_box
    q_walk (fun i ↦ (hq_spec i).1) (fun i ↦ by rw [(hq_spec i).2.1]; omega)
    (fun i ↦ (hab_spec i).2.2) (fun i z hz ↦ Finset.mem_coe.mpr ((hq_spec i).2.2 z hz))
    hdisj_box hdisj_P₀
  have hsum_len : ∑ i : Fin m, ((q_walk i).length - 1) = 2 * L_rem := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by rw [(hq_spec i).2.1]; omega :
      (q_walk i).length - 1 = 2 * l i), ← Finset.mul_sum, hl_sum]
  refine ⟨P_final, hPf_path, by rw [hPf_len, hsum_len]; omega, fun z hz ↦ ?_⟩
  rcases hPf_supp z hz with hzP₀ | ⟨i, hzq⟩
  · exact hP₀_supp z hzP₀
  · obtain ⟨hadj_M, _⟩ := hUV_match i
    rcases Finset.mem_union.mp ((hq_spec i).2.2 z hzq) with hzU | hzV
    · exact ⟨U_p i, ⟨V_p i, M.adj_sub hadj_M⟩, hU_sub i hzU⟩
    · exact ⟨V_p i, ⟨U_p i, (M.adj_sub hadj_M).symm⟩, hV_sub i hzV⟩

/-- Sharp form of **Lemma 4.3** (, `main.tex` lines 470–474): for every
`0 < ε < 10⁻¹ ^ 5` and upper bound `S : ℕ` on the number of parts, there exists `n₀ : ℕ` such
that for every `0 < a < 1`, every `n ≥ n₀`, every `n`-fit graph `G` on `V`, every two-coloring
`C : G.EdgeLabeling (Fin 2)`, every equipartition `P` of `univ : Finset V` into
`1 / ε ≤ #P.parts ≤ S` parts, and every subgraph `H ≤ (reducedColoring C P ε).labelGraph c`
satisfying `HasNonBipartiteMatching (a * #P.parts) H`, there exists `W : Finset V` contained in
the parts of `H.support` with `#W ≥ (a - 2 * ε) * (2 * n)` containing a color-`c` edge such that
every pair of distinct vertices `w ≠ w'` in `W` is joined in `C.labelGraph c` by a simple path
supported in `⋃ U ∈ H.support, U.1` of every length `ℓ` satisfying
`2 * #P.parts + 5 ≤ ℓ ≤ (a - 12 * ε) * (2 * n)`. -/
theorem lemma_regularity_matching_paths_sharp {ε : ℝ} (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5)
    (S : ℕ) : ∃ n₀ : ℕ, ∀ {a : ℝ}, 0 < a → a < 1 →
      ∀ {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
        {G : SimpleGraph V} [DecidableRel G.Adj]
        (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (Finset.univ : Finset V)) (c : Fin 2)
        (H : SimpleGraph P.parts), n₀ ≤ n → IsNFit n G → P.IsEquipartition →
        1 / ε ≤ (#P.parts : ℝ) → #P.parts ≤ S → H ≤ (reducedColoring C P ε).labelGraph c →
        HasNonBipartiteMatching (a * #P.parts) H → ∃ W : Finset V,
          (∀ w ∈ W, ∃ U ∈ H.support, w ∈ U.1) ∧ (a - 2 * ε) * (2 * n) ≤ #W ∧
          (∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ (C.labelGraph c).Adj u v) ∧
          ∀ ⦃w w' : V⦄, w ∈ W → w' ∈ W → w ≠ w' →
            ∀ ⦃ℓ : ℕ⦄, 2 * #P.parts + 5 ≤ ℓ → (ℓ : ℝ) ≤ (a - 12 * ε) * (2 * n) →
            ∃ p : (C.labelGraph c).Walk w w', p.IsPath ∧ p.length = ℓ ∧
              ∀ z ∈ p.support, ∃ U ∈ H.support, z ∈ U.1 := by
  let n₀ : ℕ := max ((10 * S ^ 2) ^ 4)
    (max S (max ⌈((2 * (S : ℝ) + 6) * S) / ε⌉₊ (max ⌈(5 * (S : ℝ)) / (4 * ε)⌉₊ 3)))
  refine ⟨n₀, fun {a} ha0 ha1 {n V} _ _ {G} _ C P c H hn hG hP hs_lb hs_ub hH hM ↦ ?_⟩
  classical
  have hs_pos : 0 < #P.parts := Nat.cast_pos (α := ℝ).mp ((div_pos one_pos hε).trans_le hs_lb)
  rcases max_le_iff.mp hn with ⟨hn_pow, h1⟩; rcases max_le_iff.mp h1 with ⟨hn_S, h2⟩
  rcases max_le_iff.mp h2 with ⟨hn_eps1, h3⟩
  have hn_eps2 : ⌈(5 * (S : ℝ)) / (4 * ε)⌉₊ ≤ n := (le_max_left _ _).trans h3
  obtain ⟨hpart_bounds, hpart_prod⟩ :=
    part_bounds_of_isNFit hε hs_pos hs_ub hn_S hn_pow hn_eps1 hG hP
  rw [hasNonBipartiteMatching_iff] at hM; obtain ⟨comp, M, hnb, hM_match, hM_sub, hM_card⟩ := hM
  obtain ⟨E_M, left, right, pool, W, hE_M, hEM_pos, hM_card_real, hleft_right,
      hpool_sub, hpool_gt, hpool_sdiff_lt, hpool_deg_adj, hpool_W, hW_mem, hW_supp, hW_card⟩ :=
    exists_trimmed_matching_pools C P c H hε hε_ub ha0 ha1 hs_pos hs_ub hn_S hn_eps2
      hG hH hpart_bounds hpart_prod hM_match hM_card
  have hEM_ne : M.edgeSet.Nonempty :=
    let ⟨e, he⟩ := Finset.card_pos.mp hEM_pos; ⟨e, (hE_M e).mp he⟩
  have hW_edge : ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ (C.labelGraph c).Adj u v := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hEM_pos
    obtain ⟨hadj, _⟩ := hleft_right e he
    have hl_M := M.edge_vert hadj
    have hr_M := M.edge_vert hadj.symm
    have h10 : (10⁻¹ : ℝ) ^ 5 = 1 / 100000 := by norm_num
    have hl_pos : 0 < #(pool (left e)) := by
      have h0 : (0 : ℝ) < (1 - ε) * #(left e).1 :=
        mul_pos (by linarith) (Nat.cast_pos.mpr (hpart_bounds (left e)).2.2.2.2)
      exact Nat.cast_pos (α := ℝ).mp (h0.trans (hpool_gt (left e)))
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hl_pos
    have hdeg := hpool_deg_adj hadj u hu
    have hr_pos : 0 < #((C.labelGraph c).neighborFinset u ∩ pool (right e)) := by
      have h0 : (0 : ℝ) < (1 / 5 - 2 * ε) * #(right e).1 :=
        mul_pos (by linarith) (Nat.cast_pos.mpr (hpart_bounds (right e)).2.2.2.2)
      exact Nat.cast_pos (α := ℝ).mp (h0.trans_le hdeg)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hr_pos
    rw [Finset.mem_inter, mem_neighborFinset] at hv
    exact ⟨u, hpool_W _ hl_M hu, v, hpool_W _ hr_M hv.2, hv.1.ne, hv.1⟩
  refine ⟨W, hW_supp, hW_card, hW_edge, fun w w' hw hw' hww' ℓ hℓ_lb hℓ_ub ↦ ?_⟩
  obtain ⟨X_start, hXs_M, hw_pool⟩ := hW_mem w hw
  obtain ⟨X_end, hXe_M, hw'_pool⟩ := hW_mem w' hw'
  obtain ⟨L, hL_pos, hL_ub, hL_par, hL_edges⟩ :=
    exists_walk_parity_covering_matching_of_nonbipartite comp M hnb hM_match hM_sub hEM_ne
      hXs_M hXe_M ℓ
  have hL_ub' : L.length ≤ 2 * #P.parts - 1 := by simpa only [Fintype.card_coe] using hL_ub
  obtain ⟨P₀, hP₀_path, hP₀_len, hP₀_gv, hP₀_supp⟩ :=
    lift_walk_to_short_path C P c H hε hε_ub hs_ub hG hH hpart_bounds hpart_prod
      hM_match pool hpool_sub hpool_sdiff_lt hpool_deg_adj hXs_M hXe_M hL_pos hL_ub'
      hw_pool hw'_pool hww'
  exact splice_matching_odd_paths C P c H hε hε_ub ha1 hs_pos hs_ub hn_eps2 hG hH
    hpart_bounds hpart_prod hM_match E_M hE_M hM_card_real left right hleft_right
    pool hpool_sub hpool_gt hpool_deg_adj hL_ub' hL_par hL_edges P₀ hP₀_path hP₀_len
    hP₀_gv hP₀_supp hℓ_lb hℓ_ub

/-- **Lemma 4.3** (, `main.tex` lines 470–474): for every `0 < ε < 10⁻¹ ^ 5` and
`S : ℕ`, there exists `n₀ : ℕ` such that for every `0 < a < 1`, `n ≥ n₀`, `n`-fit graph `G` on
`V`, two-coloring `C : G.EdgeLabeling (Fin 2)`, equipartition `P` of `univ : Finset V` into
`1 / ε ≤ #P.parts ≤ S` parts, and color `c : Fin 2` whose reduced graph
`(reducedColoring C P ε).labelGraph c` has property `HasNonBipartiteMatching (a * #P.parts)`,
there exists `W : Finset V` with `(a - 2 * ε) * (2 * n) ≤ #W` such that every pair of distinct
vertices `w ≠ w'` in `W` is joined in `C.labelGraph c` by a simple path of every length `ℓ` with
`3 * #P.parts ≤ ℓ ≤ (a - 12 * ε) * (2 * n)`. -/
theorem lemma_regularity_matching_paths {ε : ℝ} (hε : 0 < ε) (hε_ub : ε < 10⁻¹ ^ 5)
    (S : ℕ) : ∃ n₀ : ℕ, ∀ {a : ℝ}, 0 < a → a < 1 →
      ∀ {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
        {G : SimpleGraph V} [DecidableRel G.Adj]
        (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (Finset.univ : Finset V)) (c : Fin 2),
        n₀ ≤ n → IsNFit n G → P.IsEquipartition → 1 / ε ≤ (#P.parts : ℝ) → #P.parts ≤ S →
        HasNonBipartiteMatching (a * #P.parts) ((reducedColoring C P ε).labelGraph c) →
        ∃ W : Finset V, (a - 2 * ε) * (2 * n) ≤ #W ∧
          ∀ ⦃w w' : V⦄, w ∈ W → w' ∈ W → w ≠ w' →
            ∀ ⦃ℓ : ℕ⦄, 3 * #P.parts ≤ ℓ → (ℓ : ℝ) ≤ (a - 12 * ε) * (2 * n) →
            ∃ p : (C.labelGraph c).Walk w w', p.IsPath ∧ p.length = ℓ := by
  obtain ⟨n₀, hn₀⟩ := lemma_regularity_matching_paths_sharp hε hε_ub S
  refine ⟨n₀, fun {a} ha0 ha1 {n V} _ _ {G} _ C P c hn hG hP hs_lb hs_ub hM ↦ ?_⟩
  obtain ⟨W, _, hW_card, _, hW_path⟩ :=
    hn₀ ha0 ha1 C P c ((reducedColoring C P ε).labelGraph c) hn hG hP hs_lb hs_ub le_rfl hM
  have hs6 : 6 ≤ #P.parts := by
    have h1 : (100000 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by norm_num at hε_ub; nlinarith)
    exact_mod_cast (by linarith [h1.trans_le hs_lb] : (6 : ℝ) ≤ (#P.parts : ℝ))
  refine ⟨W, hW_card, fun w w' hw hw' hne ℓ hℓ_lb hℓ_ub ↦ ?_⟩
  obtain ⟨p, hp, hlen, _⟩ := hW_path hw hw' hne (by omega) hℓ_ub
  exact ⟨p, hp, hlen⟩

end MainBridge

end Papers.arxiv_2208_08350
