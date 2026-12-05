module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DiameterTwo
public import Papers.arxiv_2205_01796.DiameterThree
public import Papers.arxiv_2205_01796.DiameterFourFive
public import Papers.arxiv_2205_01796.ExplosionLemmas

/-!
# Culminating Results: Accumulation, Explosion, and Non-Periodicity

This module formalizes Section 5 of Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"*
(`arXiv:2205.01796`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Accumulation Theorem (`\ref{Theorem: accumulating}`)**: `accumulation_theorem` proves that
   every finite nonempty simple graph `G` has `d(G) = ⊤` if and only if `G` accumulates
   `cycleGraph 5` or `netGraph`.
2. **Exploding Graph Theorem (`\ref{Theorem: Exploding graph}`)**: `exploding_graph_theorem`
   proves that every finite nonempty simple graph `G` with `d(G) = ⊤` whose non-isolated support
   `G[supp(G)]` is isomorphic to neither `cycleGraph 5` nor `netGraph` satisfies
   `|E(J^k(G))| → ∞` as `k → ∞`.
3. **Periodicity Characterization (`\ref{Theorem: J^k(G)=G}`)**: `iteratedJumpGraph_eq_self_tfae`,
   `iteratedJumpGraph_exists_iso_self_iff`, and `iteratedJumpGraph_ne_self_of_ne` show that for
   every finite nonempty simple graph `G`, `J(G) ≃g G`, `∃ k ≥ 1, J^k(G) ≃g G`, and
   `G ≃g cycleGraph 5 ∨ G ≃g netGraph` are equivalent.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 5):
  - Theorem `\ref{Theorem: accumulating}`: `accumulation_theorem`.
  - Lemma `\ref{Lemma: c5-P_strict_subgraph}`: `strict_cycleFive_or_netGraph_tendsto`
    (`ExplosionLemmas`).
  - Corollary (`Paper.tex:2090-2092`): `snipped_cycleFive_or_netGraph_tendsto`
    (`ExplosionLemmas`).
  - Theorem `\ref{Theorem: Exploding graph}`: `exploding_graph_theorem`.
  - Theorem `\ref{Theorem: J^k(G)=G}`: `iteratedJumpGraph_eq_self_tfae`,
    `iteratedJumpGraph_exists_iso_self_iff`.
  - Corollary (`Paper.tex:2121-2123`): `iteratedJumpGraph_ne_self_of_ne`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph
open PaperLib.Combinatorics.IntervalGraph (netGraph)

public section

/-! ### 1. Accumulation Theorem (`\ref{Theorem: accumulating}`) -/

section AccumulationTheorem

private lemma eq_top_of_diam_eq_one {V : Type*} {G : SimpleGraph V}
    (hdiam : G.diam = 1) : G = ⊤ := by
  have hed1 : G.ediam = 1 := by
    rw [ediam_eq_natCast_diam (by omega), hdiam]; norm_num
  ext u v
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  have hle : G.edist u v ≤ 1 := hed1 ▸ edist_le_ediam
  exact (edist_le_one_iff_adj_or_eq.mp hle).resolve_right huv

private lemma diam_one_infinite_accumulates {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hdiam : G.diam = 1)
    (hinf : dissipationNumber G = ⊤) : Accumulates G (cycleGraph 5) := by
  classical
  let _ := Fintype.ofFinite V
  have hGtop : G = ⊤ := eq_top_of_diam_eq_one hdiam
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, Fintype.card V = n := ⟨_, rfl⟩
  have hn : 1 ≤ n := hn_eq ▸ Fintype.card_pos
  have hiso : G ≃g (⊤ : SimpleGraph (Fin n)) :=
    { toEquiv := (Fintype.equivFin V).trans (finCongr hn_eq)
      map_rel_iff' := fun {a b} ↦ by simp [hGtop] }
  have hdis : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  rcases hdis with rfl | rfl | rfl | rfl | hn5
  · have hbot : dissipationNumber G = 1 := by
      rw [Iso.dissipationNumber_eq hiso, dissipationNumber_complete_one]
    exact ((ENat.natCast_ne_top 1) (hbot.symm.trans hinf)).elim
  · have hbot : dissipationNumber G = 2 := by
      rw [Iso.dissipationNumber_eq hiso, dissipationNumber_complete_two]
    exact ((ENat.natCast_ne_top 2) (hbot.symm.trans hinf)).elim
  · have hbot : dissipationNumber G = 2 := by
      rw [Iso.dissipationNumber_eq hiso, dissipationNumber_complete_three]
    exact ((ENat.natCast_ne_top 2) (hbot.symm.trans hinf)).elim
  · have hbot : dissipationNumber G = 4 := by
      rw [Iso.dissipationNumber_eq hiso, dissipationNumber_complete_four]
    exact ((ENat.natCast_ne_top 4) (hbot.symm.trans hinf)).elim
  · have hc5_top : cycleGraph 5 ⊑ (⊤ : SimpleGraph (Fin n)) := by
      refine ⟨⟨⟨Fin.castLE hn5, fun {a b} hab ↦ ?_⟩, Fin.castLE_injective hn5⟩⟩
      exact (Fin.castLE_injective hn5).ne ((cycleGraph 5).ne_of_adj hab)
    exact (accumulates_iff _ _).mpr
      ⟨0, IsContained.trans hc5_top (SimpleGraph.Iso.isContained hiso.symm)⟩

private lemma accumulates_of_connected_of_dissipationNumber_eq_top
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) (hinf : dissipationNumber G = ⊤) :
    Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph := by
  by_cases h0 : G.diam = 0
  · have hsub : Subsingleton V := by
      refine ⟨fun u v ↦ by_contra fun huv ↦ ?_⟩
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      cases p with
      | nil => exact huv rfl
      | cons _ q =>
        have hle := dist_le_diam (connected_iff_ediam_ne_top.mp hconn) (u := u) (v := v)
        simp only [Walk.length_cons] at hp
        omega
    have hbot : G = ⊥ := Subsingleton.elim G ⊥
    have hd1 : dissipationNumber G = 1 := by rw [hbot, dissipationNumber_bot]
    exact ((ENat.natCast_ne_top 1) (hd1.symm.trans hinf)).elim
  · have hcases : G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 ∨ G.diam = 4 ∨ 5 ≤ G.diam := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (diam_one_infinite_accumulates h1 hinf)
    · exact Or.inl (diam_two_infinite_accumulates h2 hinf)
    · exact diam_three_infinite_accumulates h3 hinf
    · exact (diam_four_dissipationNumber_eq_top_iff_accumulates G h4).mp hinf
    · exact Or.inl (infinite_and_accumulates_of_five_le_diam hconn h5).2

private lemma jumpGraph_connected_of_support_not_connected {V : Type*} {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) (hnc : ¬ (G.induce G.support).Connected) :
    G.jumpGraph.Connected := by
  let S := G.induce G.support
  obtain ⟨z₀, hz₀⟩ := he
  have hne_S : Nonempty G.support := by
    induction z₀ using Sym2.ind with | _ u v => exact ⟨⟨u, G.mem_support.mpr ⟨v, hz₀⟩⟩⟩
  have hne_J : Nonempty G.edgeSet := ⟨⟨z₀, hz₀⟩⟩
  have hnot_reach : ∃ x y : G.support, ¬ S.Reachable x y := by
    by_contra! hall
    exact hnc (S.connected_iff.mpr ⟨hall, hne_S⟩)
  have hdisj_of_not_reach {e₁ e₂ : G.edgeSet} {a b : G.support}
      (ha : a.1 ∈ e₁.1) (hb : b.1 ∈ e₂.1) (hnr : ¬ S.Reachable a b) :
      G.jumpGraph.Adj e₁ e₂ := by
    rw [jumpGraph_adj, Set.disjoint_left]
    intro w hw₁ hw₂
    rcases e₁ with ⟨z₁, hz₁⟩
    rcases e₂ with ⟨z₂, hz₂⟩
    induction z₁ using Sym2.ind with | _ u₁ v₁ =>
    induction z₂ using Sym2.ind with | _ u₂ v₂ =>
    have hw_supp : w ∈ G.support := by
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
      · exact G.mem_support.mpr ⟨v₁, hz₁⟩
      · exact G.mem_support.mpr ⟨u₁, hz₁.symm⟩
    have hwa : S.Reachable a ⟨w, hw_supp⟩ := by
      rcases Sym2.mem_iff.mp ha with hau | hav <;> rcases Sym2.mem_iff.mp hw₁ with hwu | hwv
      · have heq : a = ⟨w, hw_supp⟩ := Subtype.ext (hau.trans hwu.symm)
        exact heq ▸ Reachable.refl _
      · exact Adj.reachable (by simpa [S, hau, hwv] using hz₁)
      · exact Adj.reachable (by simpa [S, hav, hwu] using hz₁.symm)
      · have heq : a = ⟨w, hw_supp⟩ := Subtype.ext (hav.trans hwv.symm)
        exact heq ▸ Reachable.refl _
    have hwb : S.Reachable ⟨w, hw_supp⟩ b := by
      rcases Sym2.mem_iff.mp hw₂ with hwu | hwv <;> rcases Sym2.mem_iff.mp hb with hbu | hbv
      · have heq : ⟨w, hw_supp⟩ = b := Subtype.ext (hwu.trans hbu.symm)
        exact heq ▸ Reachable.refl _
      · exact Adj.reachable (by simpa [S, hwu, hbv] using hz₂)
      · exact Adj.reachable (by simpa [S, hwv, hbu] using hz₂.symm)
      · have heq : ⟨w, hw_supp⟩ = b := Subtype.ext (hwv.trans hbv.symm)
        exact heq ▸ Reachable.refl _
    exact hnr (hwa.trans hwb)
  have pickEnd (e : G.edgeSet) : ∃ u : G.support, u.1 ∈ e.1 := by
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ u v =>
    exact ⟨⟨u, G.mem_support.mpr ⟨v, hz⟩⟩, Sym2.mem_mk_left u v⟩
  refine G.jumpGraph.connected_iff.mpr ⟨fun e₁ e₂ ↦ ?_, hne_J⟩
  obtain ⟨a, ha⟩ := pickEnd e₁
  obtain ⟨b, hb⟩ := pickEnd e₂
  by_cases hab : S.Reachable a b
  · obtain ⟨x, y, hxy⟩ := hnot_reach
    have hz_ex : ∃ z : G.support, ¬ S.Reachable a z ∧ ¬ S.Reachable z b := by
      by_cases hax : S.Reachable a x
      · exact ⟨y, fun hay ↦ hxy (hax.symm.trans hay),
          fun hyb ↦ hxy (hax.symm.trans (hab.trans hyb.symm))⟩
      · exact ⟨x, hax, fun hxb ↦ hax (hab.trans hxb.symm)⟩
    obtain ⟨z, haz, hzb⟩ := hz_ex
    obtain ⟨w, hw⟩ := G.mem_support.mp z.2
    let e₃ : G.edgeSet := ⟨s(z.1, w), hw⟩
    have hz₃ : z.1 ∈ e₃.1 := Sym2.mem_mk_left z.1 w
    exact (Adj.reachable (hdisj_of_not_reach ha hz₃ haz)).trans
      (Adj.reachable (hdisj_of_not_reach hz₃ hb hzb))
  · exact Adj.reachable (hdisj_of_not_reach ha hb hab)

/-- Theorem (`\ref{Theorem: accumulating}`): a finite nonempty simple graph `G` has infinite
dissipation number (`d(G) = ⊤`) if and only if `G` accumulates `cycleGraph 5` or `netGraph`. -/
theorem accumulation_theorem {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    dissipationNumber G = ⊤ ↔
      Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph := by
  refine ⟨fun hinf ↦ ?_, fun hacc ↦ ?_⟩
  · by_cases hconn : G.Connected
    · exact accumulates_of_connected_of_dissipationNumber_eq_top hconn hinf
    · by_cases he : G.edgeSet.Nonempty
      · let S := G.induce G.support
        have ⟨z₀, hz₀⟩ := he
        have hne_S : Nonempty G.support := by
          induction z₀ using Sym2.ind with | _ u v => exact ⟨⟨u, G.mem_support.mpr ⟨v, hz₀⟩⟩⟩
        have hS_copy : S ⊑ G := ⟨⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩⟩
        by_cases hSc : S.Connected
        · have hSinf : dissipationNumber S = ⊤ := (dissipationNumber_support_eq G he).trans hinf
          exact (accumulates_of_connected_of_dissipationNumber_eq_top hSc hSinf).elim
            (fun h ↦ Or.inl (h.mono_left hS_copy)) (fun h ↦ Or.inr (h.mono_left hS_copy))
        · have hJc : G.jumpGraph.Connected := jumpGraph_connected_of_support_not_connected he hSc
          have hne_J : Nonempty G.edgeSet := he.to_subtype
          have hJinf : dissipationNumber G.jumpGraph = ⊤ :=
            dissipationNumber_iteratedJump_eq_top hinf 1
          exact (accumulates_of_connected_of_dissipationNumber_eq_top hJc hJinf).elim
            (fun h ↦ Or.inl h.of_jumpGraph) (fun h ↦ Or.inr h.of_jumpGraph)
      · have hbot : G = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]
          exact fun huv ↦ he ⟨s(u, v), huv⟩
        have hd1 : dissipationNumber G = 1 := by rw [hbot, dissipationNumber_bot]
        exact ((ENat.natCast_ne_top 1) (hd1.symm.trans hinf)).elim
  · rcases hacc with h | h
    · exact dissipationNumber_eq_top_of_accumulates h dissipationNumber_cycleFive
    · exact dissipationNumber_eq_top_of_accumulates h dissipationNumber_netGraph

end AccumulationTheorem

/-! ### 2. Exploding Graph Theorem (`\ref{Theorem: Exploding graph}`) -/

section ExplodingGraph

/-- Exploding Graph Theorem (`\ref{Theorem: Exploding graph}`): if a finite nonempty simple graph
`G` has infinite dissipation number (`d(G) = ⊤`) and its non-isolated support `G[supp(G)]` is
isomorphic to neither `cycleGraph 5` nor `netGraph`, then `|E(J^k(G))| → ∞` as `k → ∞`. -/
theorem exploding_graph_theorem {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hinf : dissipationNumber G = ⊤)
    (hneC5 : ¬ Nonempty (G.induce G.support ≃g cycleGraph 5))
    (hneN : ¬ Nonempty (G.induce G.support ≃g netGraph)) :
    Filter.Tendsto (fun k ↦ Nat.card (iteratedJumpGraph G k).edgeSet)
      Filter.atTop Filter.atTop := by
  rcases (accumulation_theorem G).mp hinf with hC5 | hN
  · obtain ⟨m, hm⟩ := (accumulates_iff _ _).mp hC5
    rw [← Filter.tendsto_add_atTop_iff_nat m]
    refine (strict_cycleFive_or_netGraph_tendsto (Or.inl ⟨hm,
      not_nonempty_induce_support_cycleFive_iteratedJump hneC5 m⟩)).congr fun k ↦ ?_
    exact (Nat.card_congr (iteratedJumpAddIso G m k).symm.mapEdgeSet).trans
      (congrArg (fun t ↦ Nat.card (iteratedJumpGraph G t).edgeSet) (Nat.add_comm m k))
  · obtain ⟨m, hm⟩ := (accumulates_iff _ _).mp hN
    rw [← Filter.tendsto_add_atTop_iff_nat m]
    refine (strict_cycleFive_or_netGraph_tendsto (Or.inr ⟨hm,
      not_nonempty_induce_support_netGraph_iteratedJump hneN m⟩)).congr fun k ↦ ?_
    exact (Nat.card_congr (iteratedJumpAddIso G m k).symm.mapEdgeSet).trans
      (congrArg (fun t ↦ Nat.card (iteratedJumpGraph G t).edgeSet) (Nat.add_comm m k))

end ExplodingGraph

/-! ### 3. Periodicity Characterization (`\ref{Theorem: J^k(G)=G}`) -/

section Periodicity

private lemma iteratedJumpGraph_mul_iso_self {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : Nonempty (iteratedJumpGraph G k ≃g G)) :
    ∀ n : ℕ, 1 ≤ n → Nonempty (iteratedJumpGraph G (n * k) ≃g G)
  | 0, hn => (by omega : False).elim
  | 1, _ => (congrArg (fun m ↦ Nonempty (iteratedJumpGraph G m ≃g G)) (one_mul k)).mpr h
  | m + 2, _ => by
    obtain ⟨ih⟩ := iteratedJumpGraph_mul_iso_self h (m + 1) (by omega)
    obtain ⟨hk⟩ := h
    rw [Nat.add_one_mul]
    exact ⟨(iteratedJumpAddIso G ((m + 1) * k) k).trans ((Iso.iteratedJump ih k).trans hk)⟩

private lemma iso_selfFixed_of_iteratedJump_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k)
    (hGk : Nonempty (iteratedJumpGraph G k ≃g G))
    (hGJ : Nonempty (G.jumpGraph ≃g H))
    (hH_iter : ∀ m : ℕ, iteratedJumpGraph H m ≃g H) :
    Nonempty (G ≃g H) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hGk
  obtain ⟨eGk⟩ := hGk
  obtain ⟨eGJ⟩ := hGJ
  exact ⟨eGk.symm.trans ((iteratedJumpSuccIso G m).trans
    ((Iso.iteratedJump eGJ m).trans (hH_iter m)))⟩

/-- Theorem (`\ref{Theorem: J^k(G)=G}`): for any finite nonempty simple graph `G`, `J(G) ≃g G`,
`∃ k ≥ 1, J^k(G) ≃g G`, and `G ≃g cycleGraph 5 ∨ G ≃g netGraph` are equivalent. -/
theorem iteratedJumpGraph_eq_self_tfae {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    [Nonempty (G.jumpGraph ≃g G),
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (iteratedJumpGraph G k ≃g G),
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph)].TFAE := by
  have h12 : Nonempty (G.jumpGraph ≃g G) →
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (iteratedJumpGraph G k ≃g G) :=
    fun h ↦ ⟨1, le_rfl, h⟩
  have h31 : (Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph)) →
      Nonempty (G.jumpGraph ≃g G) :=
    (jumpGraph_iso_self_iff_of_nonempty G).mpr
  have h23 : (∃ k : ℕ, 1 ≤ k ∧ Nonempty (iteratedJumpGraph G k ≃g G)) →
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
    rintro ⟨k, hk, hGk⟩
    have hinf : dissipationNumber G = ⊤ := by
      rw [dissipationNumber_eq_top_iff]
      intro d
      obtain ⟨e⟩ := iteratedJumpGraph_mul_iso_self hGk (d + 1) (by omega)
      have hnon : Nonempty (IteratedJumpVert G ((d + 1) * k)) := ⟨e.symm (Classical.arbitrary V)⟩
      have hle : d ≤ (d + 1) * k := le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right (d + 1) hk)
      by_contra hem
      rw [not_nonempty_iff] at hem
      exact (not_isEmpty_iff.mpr hnon) (isEmpty_iteratedJumpVert_of_le G hle hem)
    by_cases hC5 : Nonempty (G.induce G.support ≃g cycleGraph 5)
    · exact Or.inl (iso_selfFixed_of_iteratedJump_iso hk hGk
        ((nonempty_jumpGraph_iso_cycleFive_iff G).mpr hC5) iteratedJumpCycleFiveIso)
    by_cases hN : Nonempty (G.induce G.support ≃g netGraph)
    · exact Or.inr (iso_selfFixed_of_iteratedJump_iso hk hGk
        ((nonempty_jumpGraph_iso_netGraph_iff G).mpr hN) iteratedJumpNetGraphIso)
    exfalso
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (exploding_graph_theorem hinf hC5 hN)
      (Nat.card G.edgeSet + 1)
    let n := max M 1
    have hn1 : 1 ≤ n := le_max_right M 1
    have hnkM : M ≤ n * k :=
      le_trans (le_max_left M 1) (Nat.le_mul_of_pos_right n hk)
    obtain ⟨e⟩ := iteratedJumpGraph_mul_iso_self hGk n hn1
    have heq : Nat.card (iteratedJumpGraph G (n * k)).edgeSet = Nat.card G.edgeSet :=
      Nat.card_congr e.mapEdgeSet
    have hge := hM (n * k) hnkM
    omega
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- A finite nonempty simple graph `G` satisfies `J^k(G) ≃g G` for some `k ≥ 1` if and only if
`G` is isomorphic to `cycleGraph 5` or `netGraph` (`\ref{Theorem: J^k(G)=G}`). -/
theorem iteratedJumpGraph_exists_iso_self_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (∃ k : ℕ, 1 ≤ k ∧ Nonempty (iteratedJumpGraph G k ≃g G)) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) :=
  (iteratedJumpGraph_eq_self_tfae G).out 2 3

/-- Corollary (`Paper.tex:2121-2123`): if a finite nonempty simple graph `G` is isomorphic to
neither `cycleGraph 5` nor `netGraph`, then `J^k(G) ≄ G` for every `k ≥ 1`. -/
theorem iteratedJumpGraph_ne_self_of_ne {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hneC5 : ¬ Nonempty (G ≃g cycleGraph 5)) (hneN : ¬ Nonempty (G ≃g netGraph))
    {k : ℕ} (hk : 1 ≤ k) : ¬ Nonempty (iteratedJumpGraph G k ≃g G) := fun hGk ↦ by
  rcases (iteratedJumpGraph_exists_iso_self_iff G).mp ⟨k, hk, hGk⟩ with h | h
  · exact hneC5 h
  · exact hneN h

end Periodicity

end

end Papers.arxiv_2205_01796
