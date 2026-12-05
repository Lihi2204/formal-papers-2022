module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Structural Graph Theory and MAX CUT Bounds for Tree-Bipartite Decompositions

This module proves the foundational graph-theoretic and MAX CUT structural results underlying
Sections 3 and 4 of `arXiv:2202.13727`:

* Lower bounds on `maxCut G`: `|V| - 1 ≤ mc(G)` for connected graphs and `|V| ≤ mc(G)` for
  connected graphs containing an even cycle (key step in Lemma 2).
* Connectivity preservation when deleting an edge from a cycle, uniqueness of 2-colorings on
  connected bipartite graphs, and edge-count lower bounds for connected graphs with cycles.
* Suffix connectivity `G[H_{≥ i}]` and edge-disjoint odd-cycle upper bounds on `mc(G)` for any
  tree-bipartite decomposition `H` (used in Theorem 1, Lemma 2, and Lemma 3).
* Compiling counterexample disproofs showing that the unguarded ratio `1/2 + n / (2m)` in
  Theorems 2 and 3 exceeds `1` on trees (`m = n - 1`), and `1/2 + 1 / Δ` in Corollary 1 exceeds
  `1` on `K₂` (`Δ = 1`).
-/

public section

namespace Papers.arxiv_2202_13727

section ConnectivityAndColoring

variable {V : Type*}

/-- On a connected graph, any two proper Boolean 2-colorings agree everywhere or are exact
complements of each other. -/
theorem eq_or_eq_not_of_isProper_connected {G : SimpleGraph V} (hconn : G.Connected)
    {c₁ c₂ : V → Bool}
    (h₁ : ∀ ⦃u v : V⦄, G.Adj u v → c₁ u ≠ c₁ v)
    (h₂ : ∀ ⦃u v : V⦄, G.Adj u v → c₂ u ≠ c₂ v) :
    c₁ = c₂ ∨ c₁ = fun v => !c₂ v := by
  obtain ⟨r⟩ := hconn.nonempty
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      (c₁ u = c₂ u → c₁ v = c₂ v) ∧ (c₁ u = !c₂ u → c₁ v = !c₂ v) := by
    intro u v p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b d hab p' ih =>
      have ha1 := h₁ hab
      have ha2 := h₂ hab
      constructor
      · intro h
        apply ih.1
        cases hc1a : c₁ a <;> cases hc2a : c₂ a <;> cases hc1b : c₁ b <;> cases hc2b : c₂ b <;>
          simp_all
      · intro h
        apply ih.2
        cases hc1a : c₁ a <;> cases hc2a : c₂ a <;> cases hc1b : c₁ b <;> cases hc2b : c₂ b <;>
          simp_all
  cases hr1 : c₁ r <;> cases hr2 : c₂ r
  · left
    funext v
    exact (hwalk (hconn r v).some).1 (hr1.trans hr2.symm)
  · right
    funext v
    exact (hwalk (hconn r v).some).2 (by simp [hr1, hr2])
  · right
    funext v
    exact (hwalk (hconn r v).some).2 (by simp [hr1, hr2])
  · left
    funext v
    exact (hwalk (hconn r v).some).1 (hr1.trans hr2.symm)

private theorem walk_split_at_edge {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V}, e ∈ p.edges →
      ∃ (x y : V) (hxy : G.Adj x y) (r₁ : G.Walk u x) (r₂ : G.Walk y v),
        s(x, y) = e ∧ p = r₁.append (.cons hxy r₂)
  | _, _, .nil, _, he => by simp at he
  | u, v, .cons hab q, e, he => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨u, _, hab, .nil, q, rfl, rfl⟩
    · obtain ⟨x, y, hxy, r₁, r₂, hse, hq_eq⟩ := walk_split_at_edge q hq
      exact ⟨x, y, hxy, .cons hab r₁, r₂, hse, by simp [hq_eq]⟩

/-- Deleting an edge that lies on a cycle preserves connectivity of `G`. -/
theorem connected_deleteEdges_of_mem_cycle {G : SimpleGraph V} (hconn : G.Connected)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    (G.deleteEdges {e}).Connected := by
  obtain ⟨x, y, hxy, r₁, r₂, hse, hp_eq⟩ := walk_split_at_edge p he
  have htrail : (r₁.append (.cons hxy r₂)).IsTrail := hp_eq ▸ hp.isTrail
  have hnodup : (r₁.edges ++ s(x, y) :: r₂.edges).Nodup := by
    simpa [SimpleGraph.Walk.isTrail_def] using htrail
  have hnot1 : e ∉ r₁.edges := by
    intro hmem
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact hdisj e hmem s(x, y) List.mem_cons_self hse.symm
  have hnot2 : e ∉ r₂.edges := by
    intro hmem
    have hcons := (List.nodup_append.mp hnodup).2.1
    exact (List.nodup_cons.mp hcons).1 (by rw [hse]; exact hmem)
  have hwalk_del : (G.deleteEdges {e}).Walk y x :=
    (r₂.append r₁).toDeleteEdges {e} (fun e' he' hmem => by
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at he'
      exact he'.elim hnot2 hnot1)
  have hreach_xy : (G.deleteEdges {e}).Reachable x y := ⟨hwalk_del.reverse⟩
  have : Nonempty V := hconn.nonempty
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := hconn a b
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons v₁ v₂ v₃ hv₁₂ _ ih =>
    by_cases hev : s(v₁, v₂) = e
    · have hpair : (v₁ = x ∧ v₂ = y) ∨ (v₁ = y ∧ v₂ = x) := by
        rw [← Sym2.eq_iff, hev, hse]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_xy.trans ih
      · exact hreach_xy.symm.trans ih
    · have hadj : (G.deleteEdges {e}).Adj v₁ v₂ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hv₁₂, fun h => hev (Set.mem_singleton_iff.mp h)⟩
      exact hadj.reachable.trans ih

/-- Every walk of odd length in `G` contains at least one monochromatic edge under any Boolean
2-coloring `c : V → Bool`. -/
theorem exists_uncut_edge_of_odd_walk {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hodd : Odd p.length) (c : V → Bool) :
    ∃ a b : V, s(a, b) ∈ p.edges ∧ G.Adj a b ∧ c a = c b := by
  by_contra h
  push Not at h
  have hflip : ∀ {x y : V} (q : G.Walk x y),
      (∀ a b, s(a, b) ∈ q.edges → c a ≠ c b) →
      (Even q.length ↔ c x = c y) := by
    intro x y q hq
    induction q with
    | nil => simp
    | @cons a b d hab q' ih =>
      have hne : c a ≠ c b := hq a b (by simp)
      have hq' : ∀ x' y', s(x', y') ∈ q'.edges → c x' ≠ c y' :=
        fun x' y' hm => hq x' y' (by simp [hm])
      have hih := ih hq'
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;> simp_all
  have hall : ∀ a b, s(a, b) ∈ p.edges → c a ≠ c b := by
    intro a b hab
    exact h a b hab (p.adj_of_mem_edges hab)
  have heven : Even p.length := (hflip p hall).mpr rfl
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end ConnectivityAndColoring

section FiniteBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private def cutEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : V → Bool) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    e.lift ⟨fun u v => decide ((u ∈ S ∧ v ∈ S) ∧ c u ≠ c v), by
      intro u v
      simp only [decide_eq_decide, ne_comm]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩⟩⟩

private theorem mem_cutEdgesIn {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {c : V → Bool} {a b : V} :
    s(a, b) ∈ cutEdgesIn G S c ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S ∧ c a ≠ c b := by
  simp only [cutEdgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq, and_assoc]

private theorem exists_cut_extending_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (S₀ : Finset V) (hS₀ : S₀.Nonempty) (c₀ : V → Bool) (k : ℕ)
    (hk : k ≤ (cutEdgesIn G S₀ c₀).card) :
    ∃ c : V → Bool, k + (Fintype.card V - S₀.card) ≤ cutSizeBool G c := by
  suffices h : ∀ (d : ℕ) (S : Finset V) (c : V → Bool),
      S.Nonempty → Fintype.card V - S.card = d →
      k + (S.card - S₀.card) ≤ (cutEdgesIn G S c).card →
      S₀.card ≤ S.card →
      ∃ c' : V → Bool, k + (Fintype.card V - S₀.card) ≤ cutSizeBool G c' by
    exact h (Fintype.card V - S₀.card) S₀ c₀ hS₀ rfl (by simpa using hk) le_rfl
  intro d
  induction d with
  | zero =>
    intro S c _ hcard hcut _
    have hSuniv : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      omega
    subst hSuniv
    refine ⟨c, ?_⟩
    have heq : cutEdgesIn G Finset.univ c = G.edgeFinset.filter fun e =>
        e.lift ⟨fun u v => decide (c u ≠ c v), by intro u v; simp [ne_comm]⟩ := by
      ext e
      refine Sym2.ind (fun a b => ?_) e
      simp [mem_cutEdgesIn, SimpleGraph.mem_edgeFinset]
    rw [cutSizeBool_eq_card_filter, ← heq]
    simpa [Finset.card_univ] using hcut
  | succ d ih =>
    intro S c hS hcard hcut hS0S
    have hSne : S ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hcard; omega
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ S := by
      by_contra hall
      push Not at hall
      exact hSne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨w⟩ := hconn x₀ y
    have hbridge : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∉ S →
        ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a₁ a₂ z ha₁₂ rest ihw =>
        intro ha₁ hz
        by_cases ha₂ : a₂ ∈ S
        · exact ihw ha₂ hz
        · exact ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩
    obtain ⟨u, huS, v, hvS, huv⟩ := hbridge w hx₀ hy
    let S' := insert v S
    let c' := Function.update c v (!c u)
    have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hvS
    have hle_univ : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
    have hcard' : Fintype.card V - S'.card = d := by omega
    have hsub : insert s(u, v) (cutEdgesIn G S c) ⊆ cutEdgesIn G S' c' := by
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | heS
      · rw [mem_cutEdgesIn]
        have huv_ne : u ≠ v := fun h => hvS (h ▸ huS)
        refine ⟨huv, Finset.mem_insert_of_mem huS, Finset.mem_insert_self v S, ?_⟩
        simp [c', huv_ne]
      · refine Sym2.ind (fun a b hab => ?_) e heS
        rw [mem_cutEdgesIn] at hab ⊢
        obtain ⟨hadj, haS, hbS, hne⟩ := hab
        have hav : a ≠ v := fun h => hvS (h ▸ haS)
        have hbv : b ≠ v := fun h => hvS (h ▸ hbS)
        refine ⟨hadj, Finset.mem_insert_of_mem haS, Finset.mem_insert_of_mem hbS, ?_⟩
        simpa [c', hav, hbv] using hne
    have hnotmem : s(u, v) ∉ cutEdgesIn G S c := by
      rw [mem_cutEdgesIn]; intro h; exact hvS h.2.2.1
    have hcut' : k + (S'.card - S₀.card) ≤ (cutEdgesIn G S' c').card := by
      have h1 : (cutEdgesIn G S c).card + 1 = (insert s(u, v) (cutEdgesIn G S c)).card :=
        (Finset.card_insert_of_notMem hnotmem).symm
      have h2 : (insert s(u, v) (cutEdgesIn G S c)).card ≤ (cutEdgesIn G S' c').card :=
        Finset.card_le_card hsub
      omega
    exact ih S' c' (Finset.insert_nonempty v S) hcard' hcut' (by omega)

/-- Every connected finite simple graph satisfies `|V| - 1 ≤ mc(G)`. -/
theorem card_sub_one_le_maxCut_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    Fintype.card V - 1 ≤ maxCut G := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨c, hc⟩ := exists_cut_extending_subset hconn {v₀} (Finset.singleton_nonempty v₀)
    (fun _ => false) 0 (Nat.zero_le _)
  have h1 : Fintype.card V - 1 ≤ cutSizeBool G c := by simpa using hc
  exact h1.trans (cutSizeBool_le_maxCut G c)

omit [DecidableEq V] in
/-- Every connected finite simple graph has at least `|V| - 1` edges. -/
theorem card_le_card_edgeFinset_add_one_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  have h1 := card_sub_one_le_maxCut_of_connected hconn
  have h2 := maxCut_le_card_edgeFinset G
  omega

omit [DecidableEq V] in
/-- Every connected finite simple graph containing a cycle has at least `|V|` edges. -/
theorem card_le_card_edgeFinset_of_connected_hasCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcyc : HasCycle G) :
    Fintype.card V ≤ G.edgeFinset.card := by
  classical
  obtain ⟨u, p, hp⟩ := hasCycle_iff.mp hcyc
  have he_ne : p.edges ≠ [] := by
    intro h
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons _ _ => simp at h
  obtain ⟨e, he⟩ : ∃ e, e ∈ p.edges := List.exists_mem_of_ne_nil p.edges he_ne
  have hconn' := connected_deleteEdges_of_mem_cycle hconn hp he
  have hcard' := card_le_card_edgeFinset_add_one_of_connected hconn'
  have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hsub : (G.deleteEdges {e}).edgeFinset ⊆ G.edgeFinset.erase e := by
    intro e' he'
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff] at he'
    exact Finset.mem_erase.mpr ⟨he'.2, SimpleGraph.mem_edgeFinset.mpr he'.1⟩
  have hle : (G.deleteEdges {e}).edgeFinset.card ≤ G.edgeFinset.card - 1 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem heG] at this
  have hpos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨e, heG⟩
  omega

/-- Every connected finite simple graph containing an even cycle satisfies `|V| ≤ mc(G)`.
This is the key lower bound used in Lemma 2 of `arXiv:2202.13727`. -/
theorem card_le_maxCut_of_connected_hasEvenCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : HasEvenCycle G) :
    Fintype.card V ≤ maxCut G := by
  obtain ⟨u, p, hp, hp_even⟩ := hasEvenCycle_iff.mp heven
  let S₀ : Finset V := p.support.toFinset
  have htail_toFinset : p.support.tail.toFinset = S₀ := by
    ext x
    simp only [S₀, List.mem_toFinset]
    constructor
    · exact fun hx => List.mem_of_mem_tail hx
    · intro hx
      cases hp_eq : p with
      | nil => exact absurd hp_eq hp.ne_nil
      | @cons _ w _ haw q =>
        rw [hp_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        rcases hx with rfl | hq
        · exact SimpleGraph.Walk.end_mem_support q
        · exact hq
  have hS₀_card : S₀.card = p.length := by
    rw [← htail_toFinset, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
      p.length_support]
    omega
  have hS₀_ne : S₀.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  let c₀ : V → Bool := fun v => decide (p.support.tail.idxOf v % 2 = 1)
  have hget_tail : ∀ k : ℕ, (hk : k < p.length) → p.support.tail[k]'(by
      rw [List.length_tail, p.length_support]; omega) = p.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hidx_getVert : ∀ k : ℕ, k < p.length → p.support.tail.idxOf (p.getVert (k + 1)) = k := by
    intro k hk
    have hk' : k < p.support.tail.length := by rw [List.length_tail, p.length_support]; omega
    rw [← hget_tail k hk]
    exact List.Nodup.idxOf_getElem hp.support_nodup k hk'
  have hidx_zero : p.support.tail.idxOf (p.getVert 0) = p.length - 1 := by
    have h0 : p.getVert 0 = p.getVert p.length := by simp
    have hpos : 0 < p.length := by
      have := hp.three_le_length; omega
    have h1 : p.getVert p.length = p.getVert ((p.length - 1) + 1) := by
      congr 1; omega
    rw [h0, h1]
    exact hidx_getVert (p.length - 1) (by omega)
  have hedge_cut : ∀ e ∈ p.edges, e ∈ cutEdgesIn G S₀ c₀ := by
    intro e he
    rw [List.mem_iff_getElem] at he
    obtain ⟨k, hk, rfl⟩ := he
    have hk_len : k < p.length := by simpa [p.length_edges] using hk
    have hwalk_edge : ∀ {x y : V} (r : G.Walk x y) (j : ℕ) (hj : j < r.edges.length),
        r.edges[j]'hj = s(r.getVert j, r.getVert (j + 1)) := by
      intro x y r
      induction r with
      | nil => intro j hj; simp at hj
      | @cons _ _ _ _ r' ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ j' => simpa using ih j' (by simpa using hj)
    rw [hwalk_edge p k hk, mem_cutEdgesIn]
    refine ⟨p.adj_getVert_succ hk_len,
      List.mem_toFinset.mpr (p.getVert_mem_support k),
      List.mem_toFinset.mpr (p.getVert_mem_support (k + 1)), ?_⟩
    have hidx2 : p.support.tail.idxOf (p.getVert (k + 1)) = k := hidx_getVert k hk_len
    by_cases hk0 : k = 0
    · subst hk0
      simp only [c₀, hidx_zero, hidx2, ne_eq, decide_eq_decide]
      obtain ⟨m, hm⟩ := hp_even
      have h3 := hp.three_le_length
      omega
    · have hk1 : k - 1 < p.length := by omega
      have hidx1 : p.support.tail.idxOf (p.getVert k) = k - 1 := by
        have hkk : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hkk]
        exact hidx_getVert (k - 1) hk1
      simp only [c₀, hidx1, hidx2, ne_eq, decide_eq_decide]
      omega
  have hsub : p.edges.toFinset ⊆ cutEdgesIn G S₀ c₀ := fun e he =>
    hedge_cut e (List.mem_toFinset.mp he)
  have hk_bound : S₀.card ≤ (cutEdgesIn G S₀ c₀).card := by
    calc S₀.card = p.length := hS₀_card
      _ = p.edges.length := p.length_edges.symm
      _ = p.edges.toFinset.card := (List.toFinset_card_of_nodup hp.isTrail.edges_nodup).symm
      _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨c, hc⟩ := exists_cut_extending_subset hconn S₀ hS₀_ne c₀ S₀.card hk_bound
  have hS₀_le : S₀.card ≤ Fintype.card V := Finset.card_le_univ S₀
  have hfin : Fintype.card V ≤ cutSizeBool G c := by omega
  exact hfin.trans (cutSizeBool_le_maxCut G c)

omit [Fintype V] in
/-- Every suffix induced subgraph `G[H_{≥ i}]` of a tree-bipartite decomposition is connected. -/
theorem IsTreeBipartiteDecomp.connected_suffix {G : SimpleGraph V} {H : List (Finset V)}
    (hH : IsTreeBipartiteDecomp G H) :
    ∀ i, i < H.length → (G.induce (suffixVerts H i : Set V)).Connected := by
  suffices h : ∀ d i, i < H.length → H.length - 1 - i = d →
      (G.induce (suffixVerts H i : Set V)).Connected by
    intro i hi; exact h (H.length - 1 - i) i hi rfl
  intro d
  induction d with
  | zero =>
    intro i hi hd
    have hi_last : i = H.length - 1 := by omega
    have hsuff : suffixVerts H i = H[i] := by
      rw [suffixVerts_eq_union hi, strictSuffixVerts_eq, suffixVerts_of_length_le (by omega),
        Finset.union_empty]
    rw [hsuff]
    have hlast := hH.last_cb_or_tree
    have heq : H[i] = H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil)
        Nat.one_pos) := by congr 1
    rw [heq]
    rcases hlast with hcb | htree
    · exact (isCBGraph_iff.mp hcb).1
    · exact htree.1
  | succ d ih =>
    intro i hi hd
    have hi_lt : i + 1 < H.length := by omega
    have htail_conn : (G.induce (suffixVerts H (i + 1) : Set V)).Connected :=
      ih (i + 1) hi_lt (by omega)
    have hcomp_conn : (G.induce (H[i] : Set V)).Connected := by
      rcases hH.init_ioc_or_cb i hi_lt with hioc | hcb
      · exact (isIOCTree_iff.mp hioc).2.1.1
      · exact (isCBGraph_iff.mp hcb).1
    obtain ⟨j, hij, hj, u, hu, v, hv, huv⟩ := hH.has_forward_edge i hi_lt
    have hv_tail : v ∈ strictSuffixVerts H i :=
      mem_strictSuffixVerts.mpr ⟨j, hij, hj, hv⟩
    have : Nonempty {x : V // x ∈ (suffixVerts H i : Set V)} :=
      ⟨⟨u, by rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_left _ hu⟩⟩
    refine ⟨fun x y => ?_⟩
    have lift_head : ∀ {a b : V} (ha : a ∈ H[i]) (hb : b ∈ H[i]),
        (G.induce (suffixVerts H i : Set V)).Reachable
          ⟨a, by
            rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_left _ ha⟩
          ⟨b, by
            rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_left _ hb⟩ := by
      intro a b ha hb
      obtain ⟨w⟩ := hcomp_conn ⟨a, ha⟩ ⟨b, hb⟩
      let f : G.induce (H[i] : Set V) →g G.induce (suffixVerts H i : Set V) :=
        ⟨fun z => ⟨z.1, by
          rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_left _ z.2⟩,
         fun h => h⟩
      exact ⟨w.map f⟩
    have lift_tail : ∀ {a b : V} (ha : a ∈ strictSuffixVerts H i) (hb : b ∈ strictSuffixVerts H i),
        (G.induce (suffixVerts H i : Set V)).Reachable
          ⟨a, by
            rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_right _ ha⟩
          ⟨b, by
            rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_right _ hb⟩ := by
      intro a b ha hb
      obtain ⟨w⟩ := htail_conn ⟨a, by simpa [strictSuffixVerts_eq] using ha⟩
        ⟨b, by simpa [strictSuffixVerts_eq] using hb⟩
      let f : G.induce (suffixVerts H (i + 1) : Set V) →g G.induce (suffixVerts H i : Set V) :=
        ⟨fun z => ⟨z.1, by
          rw [Finset.mem_coe, suffixVerts_eq_union hi]
          exact Finset.mem_union_right _ (by
            rw [strictSuffixVerts_eq]; exact Finset.mem_coe.mp z.2)⟩,
         fun h => h⟩
      exact ⟨w.map f⟩
    have huv_reach : (G.induce (suffixVerts H i : Set V)).Reachable
        ⟨u, by
          rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_left _ hu⟩
        ⟨v, by
          rw [Finset.mem_coe, suffixVerts_eq_union hi]; exact Finset.mem_union_right _ hv_tail⟩ :=
      SimpleGraph.Adj.reachable huv
    have hx_mem : x.1 ∈ H[i] ∪ strictSuffixVerts H i := by
      rw [← suffixVerts_eq_union hi]; exact Finset.mem_coe.mp x.2
    have hy_mem : y.1 ∈ H[i] ∪ strictSuffixVerts H i := by
      rw [← suffixVerts_eq_union hi]; exact Finset.mem_coe.mp y.2
    rcases Finset.mem_union.mp hx_mem with hx1 | hx2 <;>
      rcases Finset.mem_union.mp hy_mem with hy1 | hy2
    · exact lift_head hx1 hy1
    · exact (lift_head hx1 hu).trans (huv_reach.trans (lift_tail hv_tail hy2))
    · exact (lift_tail hx2 hv_tail).trans (huv_reach.symm.trans (lift_head hu hy1))
    · exact lift_tail hx2 hy2

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- Upper bound on `maxCut G` from IOC trees before index `i` plus the uncut edges inside
`G[H_{≥ i}]`. Used in Theorem 1, Lemma 2, and Lemma 3 of `arXiv:2202.13727`. -/
theorem IsTreeBipartiteDecomp.maxCut_add_iocCountBefore_add_suffix_uncut_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : List (Finset V)}
    (hH : IsTreeBipartiteDecomp G H) (i : ℕ) :
    maxCut G + iocCountBefore G H i +
        ((G.induce (suffixVerts H i : Set V)).edgeFinset.card -
          maxCut (G.induce (suffixVerts H i : Set V))) ≤
      G.edgeFinset.card := by
  classical
  obtain ⟨c, hc⟩ := exists_cutSizeBool_eq_maxCut G
  let pcut : Sym2 V → Prop := fun e =>
    (e.lift ⟨fun u v => decide (c u ≠ c v), by intro u v; simp [ne_comm]⟩) = true
  let uncut : Finset (Sym2 V) := G.edgeFinset.filter fun e => ¬ pcut e
  have hpart : cutSizeBool G c + uncut.card = G.edgeFinset.card := by
    rw [cutSizeBool_eq_card_filter]
    exact card_filter_add_card_filter_not G.edgeFinset pcut
  have hmem_uncut : ∀ {a b : V}, s(a, b) ∈ uncut ↔ G.Adj a b ∧ c a = c b := by
    intro a b
    simp [uncut, pcut, SimpleGraph.mem_edgeFinset]
  let uncutIn (S : Finset V) : Finset (Sym2 V) :=
    uncut.filter fun e => ∀ v ∈ e, v ∈ S
  let uncutAt (k : Fin H.length) : Finset (Sym2 V) :=
    uncut.filter fun e => (∃ u ∈ H[k.val], u ∈ e) ∧ (∀ v ∈ e, v ∈ suffixVerts H k.val)
  let iocIdx : Finset (Fin H.length) :=
    Finset.univ.filter fun k : Fin H.length => k.val < i ∧ IsIOCTree G H k.val k.isLt
  have hioc_card : iocIdx.card = iocCountBefore G H i :=
    (iocCountBefore_eq_card_filter G H i).symm
  have hne_at : ∀ k ∈ iocIdx, (uncutAt k).Nonempty := by
    intro k hk
    simp only [iocIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨_, _, r, hr, hodd_cyc⟩ := isIOCTree_iff.mp hk.2
    obtain ⟨u₀, p, _, hp_odd⟩ := hasOddCycle_iff.mp hodd_cyc
    let c_sub : {v : V // v ∈ (insert r H[k.val] : Set V)} → Bool := fun z => c z.1
    obtain ⟨a, b, _, hab_adj, hab_eq⟩ := exists_uncut_edge_of_odd_walk p hp_odd c_sub
    refine ⟨s(a.1, b.1), ?_⟩
    simp only [uncutAt, Finset.mem_filter, hmem_uncut]
    refine ⟨⟨hab_adj, hab_eq⟩, ?_, ?_⟩
    · have ha : a.1 = r ∨ a.1 ∈ H[k.val] := by
        simpa [Finset.mem_coe] using Set.mem_insert_iff.mp a.2
      have hb : b.1 = r ∨ b.1 ∈ H[k.val] := by
        simpa [Finset.mem_coe] using Set.mem_insert_iff.mp b.2
      rcases ha with har | haH
      · rcases hb with hbr | hbH
        · exact absurd (har.trans hbr.symm) (G.ne_of_adj hab_adj)
        · exact ⟨b.1, hbH, Sym2.mem_mk_right _ _⟩
      · exact ⟨a.1, haH, Sym2.mem_mk_left _ _⟩
    · intro v hv
      rw [Sym2.mem_iff] at hv
      have hmem : v = r ∨ v ∈ H[k.val] := by
        rcases hv with rfl | rfl
        · simpa [Finset.mem_coe] using Set.mem_insert_iff.mp a.2
        · simpa [Finset.mem_coe] using Set.mem_insert_iff.mp b.2
      rw [suffixVerts_eq_union k.isLt]
      rcases hmem with rfl | hvH
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ hvH
  have hdisj_at : Set.PairwiseDisjoint (iocIdx : Set (Fin H.length)) uncutAt := by
    intro k₁ _ k₂ _ hne
    change Disjoint (uncutAt k₁) (uncutAt k₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [uncutAt, Finset.mem_filter] at he₁ he₂
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · obtain ⟨u, hu1, hue⟩ := he₁.2.1
      have hu2 := he₂.2.2 u hue
      rw [mem_suffixVerts] at hu2
      obtain ⟨j, hk2j, hj, huj⟩ := hu2
      exact Finset.disjoint_left.mp (hH.disjoint_getElem k₁.isLt hj (by omega)) hu1 huj
    · obtain ⟨u, hu2, hue⟩ := he₂.2.1
      have hu1 := he₁.2.2 u hue
      rw [mem_suffixVerts] at hu1
      obtain ⟨j, hk1j, hj, huj⟩ := hu1
      exact Finset.disjoint_left.mp (hH.disjoint_getElem k₂.isLt hj (by omega)) hu2 huj
  have hdisj_suff : Disjoint (iocIdx.biUnion uncutAt) (uncutIn (suffixVerts H i)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_biUnion] at he1
    obtain ⟨k, hk, hek⟩ := he1
    simp only [iocIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [uncutAt, uncutIn, Finset.mem_filter] at hek he2
    obtain ⟨u, huk, hue⟩ := hek.2.1
    have hus := he2.2 u hue
    rw [mem_suffixVerts] at hus
    obtain ⟨j, hij, hj, huj⟩ := hus
    exact Finset.disjoint_left.mp (hH.disjoint_getElem k.isLt hj (by omega)) huk huj
  have hsuff_uncut :
      (G.induce (suffixVerts H i : Set V)).edgeFinset.card -
          maxCut (G.induce (suffixVerts H i : Set V)) ≤
        (uncutIn (suffixVerts H i)).card := by
    let cs : {v : V // v ∈ (suffixVerts H i : Set V)} → Bool := fun z => c z.1
    let pcut_s : Sym2 {v : V // v ∈ (suffixVerts H i : Set V)} → Prop := fun e =>
      (e.lift ⟨fun u v => decide (cs u ≠ cs v), by intro u v; simp [ne_comm]⟩) = true
    let uncut_s := (G.induce (suffixVerts H i : Set V)).edgeFinset.filter fun e => ¬ pcut_s e
    have hpart_s : cutSizeBool (G.induce (suffixVerts H i : Set V)) cs + uncut_s.card =
        (G.induce (suffixVerts H i : Set V)).edgeFinset.card := by
      rw [cutSizeBool_eq_card_filter]
      exact card_filter_add_card_filter_not _ pcut_s
    have hmc_s : cutSizeBool (G.induce (suffixVerts H i : Set V)) cs ≤
        maxCut (G.induce (suffixVerts H i : Set V)) :=
      cutSizeBool_le_maxCut _ cs
    have hinj : uncut_s.card ≤ (uncutIn (suffixVerts H i)).card := by
      refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
      · intro e he
        refine Sym2.ind (fun a b hab => ?_) e he
        have hab' : G.Adj a.1 b.1 ∧ c a.1 = c b.1 := by
          simpa [uncut_s, pcut_s, cs, SimpleGraph.mem_edgeFinset] using hab
        change s(a.1, b.1) ∈ uncutIn (suffixVerts H i)
        simp only [uncutIn, Finset.mem_filter, hmem_uncut]
        refine ⟨hab', fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_coe.mp a.2
        · exact Finset.mem_coe.mp b.2
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
    omega
  have hsub_all : iocIdx.biUnion uncutAt ∪ uncutIn (suffixVerts H i) ⊆ uncut := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h1 | h2
    · rw [Finset.mem_biUnion] at h1
      obtain ⟨k, _, hek⟩ := h1
      exact (Finset.mem_filter.mp hek).1
    · exact (Finset.mem_filter.mp h2).1
  have hcard_biUnion : iocCountBefore G H i ≤ (iocIdx.biUnion uncutAt).card := by
    rw [Finset.card_biUnion hdisj_at, ← hioc_card]
    calc iocIdx.card = ∑ _ ∈ iocIdx, 1 := by simp
      _ ≤ ∑ k ∈ iocIdx, (uncutAt k).card :=
        Finset.sum_le_sum fun k hk => Finset.card_pos.mpr (hne_at k hk)
  have hcard_union :
      (iocIdx.biUnion uncutAt).card + (uncutIn (suffixVerts H i)).card ≤ uncut.card := by
    rw [← Finset.card_union_of_disjoint hdisj_suff]
    exact Finset.card_le_card hsub_all
  omega

/-- For any tree-bipartite decomposition `H` of `G`, `mc(G) + x ≤ |E(G)|` where `x` is the number
of IOC trees in `H` (used in Theorem 1 of `arXiv:2202.13727`). -/
theorem IsTreeBipartiteDecomp.maxCut_add_iocCount_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H) :
    maxCut G + iocCount G H ≤ G.edgeFinset.card := by
  have h := hH.maxCut_add_iocCountBefore_add_suffix_uncut_le H.length
  rw [iocCountBefore_eq_iocCount_of_length_le G H le_rfl] at h
  omega

/-- If `mc(G[H_{≥ i}]) < |E(G[H_{≥ i}])| - y` where `y` is the number of IOC trees in
`H_i, …, H_{t-1}`, then `mc(G) + x + 1 ≤ |E(G)|` (used in Lemma 3 of `arXiv:2202.13727`). -/
theorem IsTreeBipartiteDecomp.maxCut_add_iocCount_add_one_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H) (i : ℕ)
    (hstrict : maxCut (G.induce (suffixVerts H i : Set V)) + iocCountFrom G H i <
      (G.induce (suffixVerts H i : Set V)).edgeFinset.card) :
    maxCut G + iocCount G H + 1 ≤ G.edgeFinset.card := by
  have h := hH.maxCut_add_iocCountBefore_add_suffix_uncut_le i
  have hsum := iocCountBefore_add_iocCountFrom G H i
  omega

end FiniteBounds

section Counterexamples

/-- **Formalization Note (Counterexample for Theorems 2 & 3 on trees)**:
For every finite tree `G` on `n ≥ 2` vertices (`m = n - 1 ≥ 1`), the ratio `1/2 + n / (2m)`
strictly exceeds `1`, so no cut of `G` can satisfy `|C| ≥ (1/2 + n / (2m)) * mc(G)`.
In Theorems 2 and 3 of `arXiv:2202.13727`, the sharp repair adds `n ≤ m` (equivalently `G` is not
a tree), or states the unified ratio `min 1 (1/2 + n / (2m))`. -/
theorem no_cut_achieves_thm2_ratio_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (A : Finset V) :
    (cutSize G A : ℝ) <
      (1 / 2 + (Fintype.card V : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) := by
  have hm_eq : G.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hmc_eq : maxCut G = G.edgeFinset.card :=
    (maxCut_eq_card_edgeFinset_iff_isBipartite G).mpr hT.isBipartite
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (show 0 < G.edgeFinset.card by omega)
  have hcut_le : (cutSize G A : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast cutSize_le_card_edgeFinset G A
  have hn_cast : (Fintype.card V : ℝ) = (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast hm_eq.symm
  rw [hmc_eq, hn_cast]
  have hne : (G.edgeFinset.card : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hrhs : (1 / 2 + ((G.edgeFinset.card : ℝ) + 1) / (2 * (G.edgeFinset.card : ℝ))) *
      (G.edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) + 1 / 2 := by
    field_simp
    ring
  rw [hrhs]
  linarith

/-- Concrete standing-hypothesis counterexample witness on `K₂ = (⊤ : SimpleGraph (Fin 2))` for
Theorems 2 and 3 of `arXiv:2202.13727` (`K₂` is connected with `n = 2, m = 1 ≤ 2n`, `mc(K₂) = 1`,
yet `1/2 + n / (2m) = 3/2 > 1`). -/
theorem counterexample_thm2_thm3_K2 :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧ G.edgeFinset.card = 1 ∧ G.edgeFinset.card ≤ 2 * Fintype.card (Fin 2) ∧
      maxCut G = 1 ∧
      ∀ A : Finset (Fin 2),
        (cutSize G A : ℝ) <
          (1 / 2 + (Fintype.card (Fin 2) : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
            (maxCut G : ℝ) := by
  intro G
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  have hacyc : G.IsAcyclic := by
    intro u p hp
    have h3 := hp.three_le_length
    have hle : p.length ≤ Fintype.card (Fin 2) := by
      simpa using hp.length_le_natCard
    simp at hle
    omega
  have hT : G.IsTree := ⟨hconn, hacyc⟩
  have hm : G.edgeFinset.card = 1 := by
    have := hT.card_edgeFinset
    simp at this
    omega
  have hmc : maxCut G = 1 := by
    rw [(maxCut_eq_card_edgeFinset_iff_isBipartite G).mpr hT.isBipartite, hm]
  refine ⟨hconn, hm, by simp [hm], hmc, fun A =>
    no_cut_achieves_thm2_ratio_of_isTree hT (by simp) A⟩

/-- Concrete standing-hypothesis counterexample witness on `K₂ = (⊤ : SimpleGraph (Fin 2))` for
Corollary 1 of `arXiv:2202.13727` (`K₂` is connected with maximum degree `Δ = 1`, yet
`1/2 + 1 / Δ = 3/2 > 1`, so no cut achieves ratio `1/2 + 1 / Δ`; the sharp repair requires
`2 ≤ Δ` or ratio `min 1 (1/2 + 1 / Δ)`). -/
theorem counterexample_cor1_K2 :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧ (∀ v : Fin 2, G.degree v ≤ 1) ∧
      ∀ A : Finset (Fin 2),
        (cutSize G A : ℝ) < (1 / 2 + 1 / (1 : ℝ)) * (maxCut G : ℝ) := by
  intro G
  obtain ⟨hconn, hm, _, hmc, hno⟩ := counterexample_thm2_thm3_K2
  refine ⟨hconn, fun v => by fin_cases v <;> decide, fun A => ?_⟩
  have hA := hno A
  have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hcard2, hm, hmc] at hA
  rw [hmc]
  linarith

end Counterexamples

end Papers.arxiv_2202_13727
