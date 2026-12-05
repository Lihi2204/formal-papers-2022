module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00370.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment-Based Logarithmic Approximation (Section 4.1 of `arXiv:2209.00370`)

This module formalizes Section 4.1 of Florian Adriaens and Aristides Gionis,
*"Diameter Minimization by Shortcutting with Degree Constraints"* (`arXiv:2209.00370`):

* **Proposition 1 (`prop:maxfam`, `main.tex:511–514`)**: `edistToSet_le_of_isMaximalSegmentFamily`
  (plus existence `exists_isMaximalSegmentFamily`).
* **Proposition 2 (`propFrati`, `main.tex:575–583`)**: `exists_subset_edist_gt_of_add_edge`
  and its iterated form `lt_ediam_sup_of_separated_set` (valid even for disconnected graphs).
* **Algorithm 1 (`algo:segmentcenter`, `main.tex:532–548`)**: Formal specification
  (`IsGreedySegmentCenter`, `IsSegmentTreeShortcut`) and constructive existence
  (`exists_isGreedySegmentCenter`, `exists_segmentTreeShortcut`).
* **Lemma 1 (`lem:dkopt`, `main.tex:558–561`)**: `edistBetweenSets_le_optEdiam` and
  `edistBetweenSets_le_optEdiamDeg`.
* **Corollary 1 (sharp repair of `cor:dtotal`, `main.tex:602–605`)**: `edistToSet_selected_le`,
  proving `d_G(v, 𝒳) ≤ 2(β - 1) + D*_{k, δ}` (see `SegmentCounterexamples.lean` for the compiling
  disproof `cor_dtotal_literal_false` of the paper's literal `β - 1 + D*_{k, δ}`).
* **Theorem 3 (sharp repair of `thm:appratio`, `main.tex:639–643`)**: `algo1_diam_le` and
  `exists_algo1_diam_le`, proving
  `diam(G ⊔ M) ≤ 2(2(β - 1) + D*_{k, δ} + β(log_{βδ - 1}(k + 1) + 1)) + (β - 1)` (see
  `SegmentCounterexamples.lean` for `thm_appratio_literal_false`).
* **Corollary 2 (`cor:appratio`, `main.tex:657–661`)**: `algo1_log_approx` and
  `algo1_log_approx_large_k`, establishing the `O(log_{δ + 1} k)` approximation ratio for `β = 3`.
-/

public section

namespace Papers.arxiv_2209_00370

open SimpleGraph

/-! ## Proposition 1: Maximal families of vertex-disjoint $\beta$-segments -/

section MaximalSegments

variable {V : Type*}

/-- Along any walk starting in `S` and ending outside `S`, there is an edge crossing from `S`
to `Sᶜ`. -/
private theorem exists_adj_across_cut {G : SimpleGraph V} {S : Set V} {u v : V}
    (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- In a connected finite graph `G` with `1 ≤ β ≤ |V|`, there exists a `β`-segment. -/
theorem exists_isBetaSegment_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {β : ℕ} (hβ1 : 1 ≤ β) (hβn : β ≤ Fintype.card V) :
    ∃ C : Finset V, IsBetaSegment G β C := by
  classical
  induction β with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨v₀⟩ := hconn.nonempty
      refine ⟨{v₀}, Finset.card_singleton v₀, ?_⟩
      have : Nonempty ({x : V // x ∈ ({v₀} : Finset V)}) := ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxy : x = y := Subtype.ext (by
        have hx := Finset.mem_singleton.mp x.2
        have hy := Finset.mem_singleton.mp y.2
        exact hx.trans hy.symm)
      subst hxy
      exact SimpleGraph.Reachable.refl x
    · obtain ⟨C, hCcard, hCconn⟩ := ih hm (by omega)
      have hnot_univ : C ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        rw [Finset.card_univ] at this
        omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ C := by
        by_contra hall
        push Not at hall
        exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨c₀, hc₀⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p⟩ := hconn c₀ w
      obtain ⟨a, haC, b, hbC, hab⟩ := exists_adj_across_cut p hc₀ hw
      refine ⟨insert b C, by rw [Finset.card_insert_of_notMem hbC, hCcard], ?_⟩
      have : Nonempty ({x : V // x ∈ (insert b C : Finset V)}) :=
        ⟨⟨b, Finset.mem_insert_self b C⟩⟩
      have hreach_C : ∀ x : {x : V // x ∈ (insert b C : Finset V)},
          (G.induce (insert b C : Finset V)).Reachable x ⟨a, Finset.mem_insert_of_mem haC⟩ := by
        intro x
        by_cases hxb : x.1 = b
        · have hx_eq : x = ⟨b, Finset.mem_insert_self b C⟩ := Subtype.ext hxb
          rw [hx_eq]
          exact SimpleGraph.Adj.reachable hab.symm
        · have hxC : x.1 ∈ C := (Finset.mem_insert.mp x.2).resolve_left hxb
          obtain ⟨q⟩ := hCconn ⟨x.1, hxC⟩ ⟨a, haC⟩
          let emb : G.induce (C : Set V) →g G.induce ((insert b C : Finset V) : Set V) :=
            ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem z.2)⟩, fun h => h⟩
          exact ⟨q.map emb⟩
      exact ⟨fun x y => (hreach_C x).trans (hreach_C y).symm⟩

/-- Every finite graph admits a maximal family of pairwise vertex-disjoint `β`-segments. -/
theorem exists_isMaximalSegmentFamily [Finite V] (G : SimpleGraph V) (β : ℕ) :
    ∃ 𝒞 : Finset (Finset V), IsMaximalSegmentFamily G β 𝒞 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let families : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun 𝒞 => IsDisjointSegmentFamily G β 𝒞)
  have hne : families.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  obtain ⟨𝒞, h𝒞mem, h𝒞max⟩ := Finset.exists_max_image families Finset.card hne
  have h𝒞disj : IsDisjointSegmentFamily G β 𝒞 := (Finset.mem_filter.mp h𝒞mem).2
  refine ⟨𝒞, h𝒞disj, ?_⟩
  intro C hC hdisj
  have hnot : C ∉ 𝒞 := by
    intro hmem
    have hCemp : C = ∅ := disjoint_self.mp (hdisj C hmem)
    obtain ⟨x⟩ := hC.connected.nonempty
    exact Finset.notMem_empty x.1 (hCemp ▸ x.2)
  have h𝒞' : IsDisjointSegmentFamily G β (insert C 𝒞) := by
    refine ⟨?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hC
      · exact h𝒞disj.mem_segment X hX'
    · intro X hX Y hY hXY
      simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
      rcases hX with rfl | hX' <;> rcases hY with rfl | hY'
      · exact absurd rfl hXY
      · exact hdisj Y hY'
      · exact (hdisj X hX').symm
      · exact h𝒞disj.pairwise_disjoint hX' hY' hXY
  have hle := h𝒞max (insert C 𝒞) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒞'⟩)
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- A prefix of a walk of length `m` induces a connected subgraph on its support vertices. -/
private theorem prefix_support_connected {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (m : ℕ), m ≤ p.length →
      (G.induce {x : V | x ∈ p.support.take (m + 1)}).Connected
  | u, _, p, 0, _ => by
    have hset : {x : V | x ∈ p.support.take 1} = {u} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      cases p <;> simp
    rw [hset]
    have : Nonempty ({x : V // x ∈ ({u} : Set V)}) := ⟨⟨u, Set.mem_singleton u⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxy : x = y := Subtype.ext (by
      have hx : x.1 = u := x.2
      have hy : y.1 = u := y.2
      exact hx.trans hy.symm)
    subst hxy
    exact SimpleGraph.Reachable.refl x
  | _, _, SimpleGraph.Walk.nil, m + 1, hm => by simp at hm
  | u, v, SimpleGraph.Walk.cons hab q, m + 1, hm => by
    rename_i b
    have hm' : m ≤ q.length := by simp at hm; omega
    have hih := prefix_support_connected q m hm'
    have hsupp : (SimpleGraph.Walk.cons hab q).support.take (m + 2) =
        u :: q.support.take (m + 1) := rfl
    have hmem_u : u ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2) := by
      rw [hsupp]; exact List.mem_cons_self
    have hmem_b : b ∈ q.support.take (m + 1) := by
      cases q <;> simp
    have hmem_b' : b ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2) := by
      rw [hsupp]; exact List.mem_cons_of_mem u hmem_b
    have : Nonempty ({x : V // x ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2)}) :=
      ⟨⟨u, hmem_u⟩⟩
    have hreach_b : ∀ x : {x : V // x ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2)},
        (G.induce {x : V | x ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2)}).Reachable
          x ⟨b, hmem_b'⟩ := by
      intro x
      have hx : x.1 = u ∨ x.1 ∈ q.support.take (m + 1) :=
        List.mem_cons.mp (hsupp ▸ x.2)
      rcases hx with hxu | hxq
      · have hxeq : x = ⟨u, hmem_u⟩ := Subtype.ext hxu
        rw [hxeq]
        exact SimpleGraph.Adj.reachable (G := G.induce _) hab
      · obtain ⟨r⟩ := hih ⟨x.1, hxq⟩ ⟨b, hmem_b⟩
        let emb : G.induce {x : V | x ∈ q.support.take (m + 1)} →g
            G.induce {x : V | x ∈ (SimpleGraph.Walk.cons hab q).support.take (m + 2)} :=
          ⟨fun z => ⟨z.1, by
            have hz : z.1 ∈ q.support.take (m + 1) := z.2
            exact hsupp.symm ▸ List.mem_cons_of_mem u hz⟩, fun h => h⟩
        exact ⟨r.map emb⟩
    exact ⟨fun x y => (hreach_b x).trans (hreach_b y).symm⟩

/-- Every vertex at position `< m` in `p.support` has distance `< m` from the start vertex of `p`.
-/
private theorem edist_le_of_mem_take_support {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (m : ℕ) {x : V},
      x ∈ p.support.take m → G.edist u x < (m : ℕ∞)
  | _, _, _, 0, _, hx => by simp at hx
  | u, _, SimpleGraph.Walk.nil, m + 1, x, hx => by
    simp only [SimpleGraph.Walk.support_nil, List.take_succ_cons, List.take_nil,
      List.mem_singleton] at hx
    subst hx
    simp
  | u, v, SimpleGraph.Walk.cons hab q, m + 1, x, hx => by
    rename_i b
    simp only [SimpleGraph.Walk.support_cons, List.take_succ_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · simp
    · have hih := edist_le_of_mem_take_support q m hxq
      have hstep : G.edist u b ≤ 1 := by
        simpa using (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil).edist_le
      have htri : G.edist u x ≤ G.edist u b + G.edist b x := SimpleGraph.edist_triangle
      have hlt : G.edist u b + G.edist b x < 1 + (m : ℕ∞) := by
        cases hbx : G.edist b x with
        | top => simp [hbx] at hih
        | coe k =>
          rw [hbx] at hih
          have hkm : k < m := ENat.natCast_lt_natCast.mp hih
          calc G.edist u b + (k : ℕ∞) ≤ 1 + (k : ℕ∞) := add_le_add hstep le_rfl
            _ < 1 + (m : ℕ∞) := by exact_mod_cast (show 1 + k < 1 + m by omega)
      have heq : (1 : ℕ∞) + (m : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
      rw [heq] at hlt
      exact lt_of_le_of_lt htri hlt

/-- Any maximal family of disjoint `β`-segments on a connected graph with `1 ≤ β ≤ |V|` is
nonempty. -/
private theorem isMaximalSegmentFamily_nonempty [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {β : ℕ} (hβ1 : 1 ≤ β) (hβn : β ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G β 𝒞) : 𝒞.Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨C, hC⟩ := exists_isBetaSegment_of_connected hconn hβ1 hβn
  exact hmax.maximal C hC (by simp [hemp])

/-- **Proposition 1 (`prop:maxfam`, `main.tex:511–514`)**: Assume `G` is connected and
`1 ≤ β ≤ |V|`. For any maximal family `𝒞` of pairwise vertex-disjoint `β`-segments, every vertex
`v ∈ V` satisfies `d_G(v, 𝒞) ≤ β - 1`. -/
theorem edistToSet_le_of_isMaximalSegmentFamily [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {β : ℕ} (hβ1 : 1 ≤ β) (hβn : β ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G β 𝒞) (v : V) :
    edistToSet G v (familyUnion 𝒞 : Set V) ≤ ((β - 1 : ℕ) : ℕ∞) := by
  have h𝒞ne : 𝒞.Nonempty := isMaximalSegmentFamily_nonempty hconn hβ1 hβn hmax
  have hUne : (familyUnion 𝒞).Nonempty := by
    obtain ⟨C, hC𝒞⟩ := h𝒞ne
    have hCcard : C.card = β := (hmax.isDisjoint.mem_segment C hC𝒞).card_eq
    obtain ⟨x, hxC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨x, mem_familyUnion.mpr ⟨C, hC𝒞, hxC⟩⟩
  obtain ⟨u, huU, hu_eq⟩ := exists_mem_edist_eq_edistToSet (G := G) (v := v) hUne
  rw [← hu_eq]
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist v u
  let q := p.bypass
  have hq_le : q.length ≤ p.length := p.length_bypass_le_length
  have hq_ge : G.edist v u ≤ (q.length : ℕ∞) := q.edist_le
  have hq_len : (q.length : ℕ∞) = G.edist v u :=
    le_antisymm (by rw [← hp]; exact ENat.natCast_le_natCast.mpr hq_le) hq_ge
  have hβ_le_len : β ≤ q.length := by
    rw [← hq_len] at hgt
    have hnat : β - 1 < q.length := ENat.natCast_lt_natCast.mp hgt
    omega
  have htake_len : (q.support.take β).length = β := by
    rw [List.length_take, SimpleGraph.Walk.length_support]
    omega
  have htake_nodup : (q.support.take β).Nodup := p.bypass_isPath.support_nodup.take
  let S : Finset V := (q.support.take β).toFinset
  have hScard : S.card = β := by
    rw [List.toFinset_card_of_nodup htake_nodup, htake_len]
  have hSconn : (G.induce (S : Set V)).Connected := by
    have hset : (S : Set V) = {x : V | x ∈ q.support.take ((β - 1) + 1)} := by
      ext x
      simp only [S, Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq,
        Nat.sub_add_cancel hβ1]
    rw [hset]
    exact prefix_support_connected q (β - 1) (by omega)
  have hSdisj : ∀ C' ∈ 𝒞, Disjoint S C' := by
    intro C' hC'
    rw [Finset.disjoint_left]
    intro x hxS hxC'
    have hxU : x ∈ familyUnion 𝒞 := mem_familyUnion.mpr ⟨C', hC', hxC'⟩
    have htake : x ∈ q.support.take β := List.mem_toFinset.mp hxS
    have hlt : G.edist v x < (β : ℕ∞) := edist_le_of_mem_take_support q β htake
    have hmin : G.edist v u ≤ G.edist v x := by
      rw [hu_eq]
      exact edistToSet_le (Finset.mem_coe.mpr hxU)
    have hβ_le : (β : ℕ∞) ≤ G.edist v u := by
      rw [← hq_len]
      exact ENat.natCast_le_natCast.mpr hβ_le_len
    exact not_lt_of_ge (hβ_le.trans hmin) hlt
  exact hmax.maximal S ⟨hScard, hSconn⟩ hSdisj

/-- In any connected finite graph, distances in `G` between vertices of a `β`-segment `C` are
at most `β - 1`. -/
theorem edist_le_sub_one_of_isBetaSegment {G : SimpleGraph V} {β : ℕ} {C : Finset V}
    (hC : IsBetaSegment G β C) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    G.edist u v ≤ ((β - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨p⟩ := hC.connected ⟨u, hu⟩ ⟨v, hv⟩
  let q := p.bypass
  have hnodup : q.support.Nodup := p.bypass_isPath.support_nodup
  have hlen : q.support.length ≤ C.card := by
    have hsub : q.support.toFinset.image Subtype.val ⊆ C := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have h1 : q.support.length = q.support.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    have h2 : q.support.toFinset.card = (q.support.toFinset.image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [h1, h2]
    exact Finset.card_le_card hsub
  have hqlen : q.length ≤ β - 1 := by
    have := SimpleGraph.Walk.length_support q
    have := hC.card_eq
    omega
  let emb : G.induce (C : Set V) →g G := (SimpleGraph.Embedding.induce (C : Set V)).toHom
  have hwalk : G.edist u v ≤ (q.length : ℕ∞) := by
    have hlen_eq : (q.map emb).length = q.length := SimpleGraph.Walk.length_map emb q
    rw [← hlen_eq]
    exact (q.map emb).edist_le
  exact hwalk.trans (ENat.natCast_le_natCast.mpr hqlen)

end MaximalSegments

/-! ## Proposition 2 (Frati et al., Claim 1) and iterated edge-addition lower bound -/

section FratiClaim

variable {V : Type*}

/-- If a walk in `G ⊔ edge a b` connects `u` to `v`, then either `G.edist u v ≤ w.length`, or
`w` uses the edge `{a, b}`, yielding `G.edist u a + 1 + G.edist b v ≤ w.length` or
`G.edist u b + 1 + G.edist a v ≤ w.length`. -/
private theorem edist_sup_edge_trichotomy {G : SimpleGraph V} {a b u v : V}
    (w : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk u v) :
    G.edist u v ≤ (w.length : ℕ∞) ∨
      G.edist u a + 1 + G.edist b v ≤ (w.length : ℕ∞) ∨
      G.edist u b + 1 + G.edist a v ≤ (w.length : ℕ∞) := by
  induction w with
  | nil => left; simp
  | @cons x y z hxy q ih =>
    have hstep : G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      rcases hxy with hG | hE
      · exact Or.inl hG
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        exact Or.inr hE.1
    rcases hstep with hG | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · have hxyG : G.edist x y ≤ 1 := by
        simpa using (SimpleGraph.Walk.cons hG SimpleGraph.Walk.nil).edist_le
      rcases ih with h1 | h2 | h3
      · left
        calc G.edist x z ≤ G.edist x y + G.edist y z := SimpleGraph.edist_triangle
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add hxyG h1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · right; left
        have hxa' : G.edist x a ≤ 1 + G.edist y a :=
          SimpleGraph.edist_triangle.trans (add_le_add hxyG le_rfl)
        calc G.edist x a + 1 + G.edist b z
            ≤ (1 + G.edist y a) + 1 + G.edist b z :=
              add_le_add (add_le_add hxa' le_rfl) le_rfl
          _ = 1 + (G.edist y a + 1 + G.edist b z) := by ring
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h2
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · right; right
        have hxb' : G.edist x b ≤ 1 + G.edist y b :=
          SimpleGraph.edist_triangle.trans (add_le_add hxyG le_rfl)
        calc G.edist x b + 1 + G.edist a z
            ≤ (1 + G.edist y b) + 1 + G.edist a z :=
              add_le_add (add_le_add hxb' le_rfl) le_rfl
          _ = 1 + (G.edist y b + 1 + G.edist a z) := by ring
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h3
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
    · subst hxa; subst hyb
      rcases ih with h1 | h2 | h3
      · right; left
        simp only [SimpleGraph.edist_self, zero_add, SimpleGraph.Walk.length_cons]
        calc (1 : ℕ∞) + G.edist y z ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · right; left
        have h1 : G.edist y z ≤ (q.length : ℕ∞) := le_add_self.trans h2
        simp only [SimpleGraph.edist_self, zero_add, SimpleGraph.Walk.length_cons]
        calc (1 : ℕ∞) + G.edist y z ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · left
        have h1 : G.edist x z ≤ (q.length : ℕ∞) := le_add_self.trans h3
        exact h1.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ _))
    · subst hxb; subst hya
      rcases ih with h1 | h2 | h3
      · right; right
        simp only [SimpleGraph.edist_self, zero_add, SimpleGraph.Walk.length_cons]
        calc (1 : ℕ∞) + G.edist y z ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · left
        have h1 : G.edist x z ≤ (q.length : ℕ∞) := le_add_self.trans h2
        exact h1.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ _))
      · right; right
        have h1 : G.edist y z ≤ (q.length : ℕ∞) := le_add_self.trans h3
        simp only [SimpleGraph.edist_self, zero_add, SimpleGraph.Walk.length_cons]
        calc (1 : ℕ∞) + G.edist y z ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Core contradiction step for Proposition 2: if `G.edist u p + 1 + G.edist q v ≤ α` and
`x₀` satisfies `min (G.edist x₀ p) (G.edist x₀ q) ≤ min (G.edist u p) (G.edist v q)`, then either
`G.edist u x₀ ≤ α` or `G.edist v x₀ ≤ α` (strictly `< α`). -/
private theorem frati_contradiction {G : SimpleGraph V} {u v x₀ p q : V} {α : ℕ}
    (hbound : G.edist u p + 1 + G.edist q v ≤ (α : ℕ∞))
    (hmin_u : min (G.edist x₀ p) (G.edist x₀ q) ≤ G.edist u p)
    (hmin_v : min (G.edist x₀ p) (G.edist x₀ q) ≤ G.edist v q)
    (hgt_u : (α : ℕ∞) < G.edist u x₀) (hgt_v : (α : ℕ∞) < G.edist v x₀) : False := by
  have succ_le : ∀ {d : ℕ∞}, (α : ℕ∞) < d → (α : ℕ∞) + 1 ≤ d := by
    intro d hlt
    cases hd : d with
    | top => simp
    | coe m =>
      rw [hd] at hlt
      have : α < m := ENat.natCast_lt_natCast.mp hlt
      exact_mod_cast (show α + 1 ≤ m by omega)
  rcases le_total (G.edist x₀ p) (G.edist x₀ q) with hle | hle
  · rw [min_eq_left hle] at hmin_v
    have hux : G.edist u x₀ + 1 ≤ (α : ℕ∞) := by
      calc G.edist u x₀ + 1
          ≤ (G.edist u p + G.edist p x₀) + 1 :=
            add_le_add (SimpleGraph.edist_triangle (u := u) (v := p) (w := x₀)) le_rfl
        _ = G.edist u p + 1 + G.edist x₀ p := by
            rw [SimpleGraph.edist_comm (u := p) (v := x₀)]; ring
        _ ≤ G.edist u p + 1 + G.edist v q := add_le_add le_rfl hmin_v
        _ = G.edist u p + 1 + G.edist q v := by
            rw [SimpleGraph.edist_comm (u := v) (v := q)]
        _ ≤ (α : ℕ∞) := hbound
    have hcontra : (α : ℕ∞) + 2 ≤ (α : ℕ∞) := by
      calc (α : ℕ∞) + 2 = ((α : ℕ∞) + 1) + 1 := by ring
        _ ≤ G.edist u x₀ + 1 := add_le_add (succ_le hgt_u) le_rfl
        _ ≤ (α : ℕ∞) := hux
    have : α + 2 ≤ α := by exact_mod_cast hcontra
    omega
  · rw [min_eq_right hle] at hmin_u
    have hvx : G.edist v x₀ + 1 ≤ (α : ℕ∞) := by
      calc G.edist v x₀ + 1
          ≤ (G.edist v q + G.edist q x₀) + 1 :=
            add_le_add (SimpleGraph.edist_triangle (u := v) (v := q) (w := x₀)) le_rfl
        _ = G.edist x₀ q + 1 + G.edist q v := by
            rw [SimpleGraph.edist_comm (u := q) (v := x₀),
              SimpleGraph.edist_comm (u := v) (v := q)]; ring
        _ ≤ G.edist u p + 1 + G.edist q v := add_le_add (add_le_add hmin_u le_rfl) le_rfl
        _ ≤ (α : ℕ∞) := hbound
    have hcontra : (α : ℕ∞) + 2 ≤ (α : ℕ∞) := by
      calc (α : ℕ∞) + 2 = ((α : ℕ∞) + 1) + 1 := by ring
        _ ≤ G.edist v x₀ + 1 := add_le_add (succ_le hgt_v) le_rfl
        _ ≤ (α : ℕ∞) := hvx
    have : α + 2 ≤ α := by exact_mod_cast hcontra
    omega

/-- **Proposition 2 (`propFrati`, Frati et al. Claim 1, `main.tex:575–583`)**: Let `X ⊆ V` be a
finite nonempty set of vertices with `d_G(u, v) > α` for all distinct `u, v ∈ X` (stated in `ℕ∞`,
holding even for disconnected graphs and any `|X| ≥ 1`, hence in particular `|X| ≥ 3, α > 0`).
Then after adding any single edge `{a, b}`, there exists `X' ⊆ X` with `|X'| = |X| - 1` such that
`d_{G ∪ {a, b}}(u, v) > α` for all distinct `u, v ∈ X'`. -/
theorem exists_subset_edist_gt_of_add_edge {G : SimpleGraph V} {X : Finset V}
    (hXne : X.Nonempty) {α : ℕ}
    (hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (α : ℕ∞) < G.edist u v) (a b : V) :
    ∃ X' : Finset V, X' ⊆ X ∧ X'.card = X.card - 1 ∧
      ∀ u ∈ X', ∀ v ∈ X', u ≠ v →
        (α : ℕ∞) < (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edist u v := by
  classical
  let f : V → ℕ∞ := fun x => min (G.edist x a) (G.edist x b)
  obtain ⟨x₀, hx₀X, hx₀min⟩ := Finset.exists_min_image X f hXne
  refine ⟨X.erase x₀, Finset.erase_subset x₀ X, Finset.card_erase_of_mem hx₀X, ?_⟩
  intro u hu v hv huv
  have huX : u ∈ X := Finset.mem_of_mem_erase hu
  have hvX : v ∈ X := Finset.mem_of_mem_erase hv
  have hux₀ : u ≠ x₀ := (Finset.mem_erase.mp hu).1
  have hvx₀ : v ≠ x₀ := (Finset.mem_erase.mp hv).1
  by_contra hle
  push Not at hle
  have hne_top : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edist u v ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hw_le : (w.length : ℕ∞) ≤ (α : ℕ∞) := hw ▸ hle
  rcases edist_sup_edge_trichotomy w with hG | hAB | hBA
  · exact not_lt_of_ge (hG.trans hw_le) (hsep u huX v hvX huv)
  · exact frati_contradiction (hAB.trans hw_le)
      ((hx₀min u huX).trans (min_le_left _ _))
      ((hx₀min v hvX).trans (min_le_right _ _))
      (hsep u huX x₀ hx₀X hux₀) (hsep v hvX x₀ hx₀X hvx₀)
  · exact frati_contradiction (hBA.trans hw_le)
      (by rw [min_comm]; exact (hx₀min u huX).trans (min_le_right _ _))
      (by rw [min_comm]; exact (hx₀min v hvX).trans (min_le_left _ _))
      (hsep u huX x₀ hx₀X hux₀) (hsep v hvX x₀ hx₀X hvx₀)

/-- Iterated application of Proposition 2 (`propFrati`): if `X` contains at least `k + 2`
vertices at pairwise distance `> α` in `G`, then after adding any `M` with at most `k` edges,
`(G ⊔ M).ediam > α`. -/
theorem lt_ediam_sup_of_separated_set [Finite V] {G M : SimpleGraph V}
    {X : Finset V} {k α : ℕ} (hcard : k + 2 ≤ X.card) (hM : M.edgeSet.ncard ≤ k)
    (hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (α : ℕ∞) < G.edist u v) :
    (α : ℕ∞) < (G ⊔ M).ediam := by
  classical
  induction k generalizing G M X with
  | zero =>
    have hMbot : M = ⊥ := by
      have hemp : M.edgeSet = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hM)
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ M.edgeSet := hadj
      rw [hemp] at hmem
      exact Set.notMem_empty _ hmem
    rw [hMbot, sup_bot_eq]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    exact lt_of_lt_of_le (hsep u hu v hv huv) SimpleGraph.edist_le_ediam
  | succ m ih =>
    rcases (M.edgeSet).eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · have hM0 : M.edgeSet.ncard ≤ m := by simp [hemp]
      exact ih (by omega) hM0 hsep
    · induction e using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := he
        let M' : SimpleGraph V := M.deleteEdges {s(a, b)}
        have hM_eq : G ⊔ M = (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ⊔ M' := by
          ext u v
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            M', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          constructor
          · rintro (hG | hMuv)
            · exact Or.inl (Or.inl hG)
            · by_cases heq : s(u, v) = s(a, b)
              · exact Or.inl (Or.inr ⟨heq, M.ne_of_adj hMuv⟩)
              · exact Or.inr ⟨hMuv, heq⟩
          · rintro ((hG | ⟨heq, _⟩) | ⟨hMuv, _⟩)
            · exact Or.inl hG
            · right
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hab
              · exact hab.symm
            · exact Or.inr hMuv
        have hM'card : M'.edgeSet.ncard ≤ m := by
          have hset : M'.edgeSet = M.edgeSet \ {s(a, b)} := by
            ext x; simp [M', SimpleGraph.edgeSet_deleteEdges]
          have hadd : (M.edgeSet \ {s(a, b)}).ncard + 1 = M.edgeSet.ncard := by
            have hins : insert s(a, b) (M.edgeSet \ {s(a, b)}) = M.edgeSet := by
              rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
            have hnot : s(a, b) ∉ M.edgeSet \ {s(a, b)} := by simp
            conv_rhs => rw [← hins]
            rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
          rw [hset]
          omega
        obtain ⟨X', _, hX'card, hX'sep⟩ :=
          exists_subset_edist_gt_of_add_edge (Finset.card_pos.mp (by omega)) hsep a b
        rw [hM_eq]
        exact ih (by omega) hM'card hX'sep

/-- Lower bound on `optEdiam G k`: if `k + 2` vertices have pairwise distance `> α`, then
`α < optEdiam G k`. -/
theorem lt_optEdiam_of_separated_set [Finite V] {G : SimpleGraph V}
    {X : Finset V} {k α : ℕ} (hcard : k + 2 ≤ X.card)
    (hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (α : ℕ∞) < G.edist u v) :
    (α : ℕ∞) < optEdiam G k := by
  obtain ⟨M, hM, heq⟩ := exists_isValidUnconstrainedShortcut_ediam_eq G k
  rw [← heq]
  exact lt_ediam_sup_of_separated_set hcard hM.card_le hsep

end FratiClaim

/-! ## Algorithm 1 (`algo:segmentcenter`), Lemma 1, Corollary 1, Theorem 3 & Corollary 2 -/

section Algorithm1

variable {V : Type*}

/-- Greedy `k`-center selection of `r = min (k + 1) |𝒞|` segments from a family `𝒞`
(Lines 1–6 of Algorithm 1, `algo:segmentcenter`, `main.tex:532–548`). -/
structure IsGreedySegmentCenter [DecidableEq V] (G : SimpleGraph V) (𝒞 : Finset (Finset V))
    (k : ℕ) {r : ℕ} (seq : Fin r → Finset V) : Prop where
  /-- Exact number of selected segments is `min (k + 1) 𝒞.card`. -/
  len_eq : r = min (k + 1) 𝒞.card
  /-- Every selected segment belongs to `𝒞`. -/
  mem_family : ∀ i : Fin r, seq i ∈ 𝒞
  /-- Selected segments are pairwise distinct. -/
  injective : Function.Injective seq
  /-- Greedy maximality: at each step `i > 0`, `seq i` maximizes distance to the previously
  selected segments `{seq 0, …, seq (i - 1)}` over all unselected segments in `𝒞`. -/
  greedy : ∀ (i : Fin r), 0 < i.val → ∀ (C : Finset V), C ∈ 𝒞 →
    (∀ j : Fin r, j.val < i.val → C ≠ seq j) →
    edistBetweenSets G (C : Set V)
      (familyUnion (Finset.univ.filter (fun j : Fin r => j.val < i.val) |>.image seq) : Set V) ≤
    edistBetweenSets G (seq i : Set V)
      (familyUnion (Finset.univ.filter (fun j : Fin r => j.val < i.val) |>.image seq) : Set V)

/-- Constructive existence of a greedy segment selection (Lines 1–6 of Algorithm 1). -/
theorem exists_isGreedySegmentCenter [DecidableEq V] (G : SimpleGraph V)
    (𝒞 : Finset (Finset V)) (k : ℕ) :
    ∃ seq : Fin (min (k + 1) 𝒞.card) → Finset V, IsGreedySegmentCenter G 𝒞 k seq := by
  classical
  suffices h : ∀ m : ℕ, m ≤ 𝒞.card →
      ∃ seq : Fin m → Finset V,
        (∀ i : Fin m, seq i ∈ 𝒞) ∧ Function.Injective seq ∧
        ∀ (i : Fin m), 0 < i.val → ∀ C ∈ 𝒞, (∀ j : Fin m, j.val < i.val → C ≠ seq j) →
          edistBetweenSets G (C : Set V)
            (familyUnion ((Finset.univ.filter fun j : Fin m => j.val < i.val).image seq) : Set V) ≤
          edistBetweenSets G (seq i : Set V)
            (familyUnion ((Finset.univ.filter fun j : Fin m => j.val < i.val).image seq) : Set V) by
    obtain ⟨seq, hmem, hinj, hgr⟩ := h (min (k + 1) 𝒞.card) (min_le_right _ _)
    exact ⟨seq, rfl, hmem, hinj, hgr⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨prev, hmem, hinj, hgr⟩ := ih (by omega)
    let chosen : Finset (Finset V) := Finset.univ.image prev
    have hchosen_card : chosen.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hrem_ne : (𝒞 \ chosen).Nonempty := by
      have hsub : chosen ⊆ 𝒞 := by
        intro C hC
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hC
        exact hmem j
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      exact Finset.card_pos.mp (by omega)
    obtain ⟨Cstar, hCstar_rem, hCstar_max⟩ :=
      Finset.exists_max_image (𝒞 \ chosen)
        (fun C => edistBetweenSets G (C : Set V) (familyUnion chosen : Set V)) hrem_ne
    have hCstar_𝒞 : Cstar ∈ 𝒞 := (Finset.mem_sdiff.mp hCstar_rem).1
    have hCstar_not : Cstar ∉ chosen := (Finset.mem_sdiff.mp hCstar_rem).2
    let seq : Fin (m + 1) → Finset V := Fin.snoc prev Cstar
    have hseq_cast : ∀ j : Fin m, seq j.castSucc = prev j := fun j => by
      simp [seq]
    have hseq_last : seq (Fin.last m) = Cstar := by
      simp [seq]
    refine ⟨seq, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hseq_last]; exact hCstar_𝒞
      · rw [hseq_cast]; exact hmem j
    · intro i₁ i₂
      refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;>
        intro heq
      · rfl
      · rw [hseq_last, hseq_cast] at heq
        exact absurd (heq ▸ Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩) hCstar_not
      · rw [hseq_cast, hseq_last] at heq
        exact absurd (heq ▸ Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩) hCstar_not
      · rw [hseq_cast, hseq_cast] at heq
        exact congrArg Fin.castSucc (hinj heq)
    · intro i
      have hprefix_eq : ∀ (j : Fin m),
          (Finset.univ.filter fun t : Fin (m + 1) => t.val < j.castSucc.val).image seq =
          (Finset.univ.filter fun t : Fin m => t.val < j.val).image prev := by
        intro j
        ext X
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have htlt : t.val < m := lt_trans ht j.isLt
          refine ⟨⟨t.val, htlt⟩, ht, ?_⟩
          exact (hseq_cast ⟨t.val, htlt⟩).symm.trans (congrArg seq (Fin.ext rfl))
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.castSucc, ht, hseq_cast t⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi C hC hnot
        have hpref : (Finset.univ.filter fun t : Fin (m + 1) => t.val < (Fin.last m).val).image
            seq = chosen := by
          ext X
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, chosen,
            Fin.val_last]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨⟨t.val, ht⟩, (hseq_cast ⟨t.val, ht⟩).symm.trans (congrArg seq (Fin.ext rfl))⟩
          · rintro ⟨t, rfl⟩
            exact ⟨t.castSucc, t.isLt, hseq_cast t⟩
        rw [hpref, hseq_last]
        have hCnot : C ∉ chosen := by
          intro hmem'
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hmem'
          exact hnot t.castSucc (by simp) (hseq_cast t).symm
        exact hCstar_max C (Finset.mem_sdiff.mpr ⟨hC, hCnot⟩)
      · intro hi C hC hnot
        rw [hprefix_eq j, hseq_cast j]
        exact hgr j hi C hC (fun t ht => by
          have := hnot t.castSucc ht
          rwa [hseq_cast t] at this)

/-- **Lemma 1 (`lem:dkopt`, `main.tex:558–561`)**: After running Algorithm 1 (Lines 1–6) on a
disjoint family `𝒞` of `β`-segments (`1 ≤ β`), every remaining segment `C ∈ 𝒞 \ 𝒳` satisfies
`d_G(C, 𝒳) ≤ D*_k ≤ D*_{k, δ}`. -/
theorem edistBetweenSets_le_optEdiam [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {β k : ℕ} (hβ : 1 ≤ β) {𝒞 : Finset (Finset V)} (hdisj : IsDisjointSegmentFamily G β 𝒞)
    {r : ℕ} {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq)
    {C : Finset V} (hC : C ∈ 𝒞) (hnot : C ∉ Finset.univ.image seq) :
    edistBetweenSets G (C : Set V) (familyUnion (Finset.univ.image seq) : Set V) ≤
      optEdiam G k := by
  classical
  have hr : r = k + 1 := by
    have hlt : r < 𝒞.card := by
      have hcard : (Finset.univ.image seq).card = r := by
        rw [Finset.card_image_of_injective _ hgr.injective, Finset.card_univ, Fintype.card_fin]
      have hssub : Finset.univ.image seq ⊂ 𝒞 := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨C, hC, hnot⟩
        · intro X hX
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
          exact hgr.mem_family i
      have := Finset.card_lt_card hssub
      omega
    have := hgr.len_eq
    omega
  by_contra hgt
  push Not at hgt
  have hne_top : optEdiam G k ≠ ⊤ := ne_top_of_lt hgt
  set α : ℕ := (optEdiam G k).toNat
  have hα : (α : ℕ∞) = optEdiam G k := ENat.natCast_toNat hne_top
  rw [← hα] at hgt
  have hpick : ∀ X ∈ 𝒞, ∃ v : V, v ∈ X := fun X hX => by
    have hcard := (hdisj.mem_segment X hX).card_eq
    exact Finset.card_pos.mp (by omega)
  let rep : Fin (r + 1) → V := fun i =>
    if hi : i.val < r then
      Classical.choose (hpick (seq ⟨i.val, hi⟩) (hgr.mem_family ⟨i.val, hi⟩))
    else
      Classical.choose (hpick C hC)
  let segOf : Fin (r + 1) → Finset V := fun i =>
    if hi : i.val < r then seq ⟨i.val, hi⟩ else C
  have hrep_mem : ∀ i : Fin (r + 1), rep i ∈ segOf i := fun i => by
    unfold rep segOf
    split_ifs with hi
    · exact Classical.choose_spec (hpick (seq ⟨i.val, hi⟩) (hgr.mem_family ⟨i.val, hi⟩))
    · exact Classical.choose_spec (hpick C hC)
  have hseg_pair : ∀ i j : Fin (r + 1), i.val < j.val →
      (α : ℕ∞) < edistBetweenSets G (segOf j : Set V) (segOf i : Set V) := by
    intro i j hij
    have hilt : i.val < r := by omega
    by_cases hjlt : j.val < r
    · have hjpos : 0 < j.val := by omega
      have hCnot : ∀ t : Fin r, t.val < j.val → C ≠ seq t := fun t _ heq =>
        hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq.symm⟩)
      have h1 := hgr.greedy ⟨j.val, hjlt⟩ hjpos C hC hCnot
      have hsub : (Finset.univ.filter fun t : Fin r => t.val < j.val).image seq ⊆
          Finset.univ.image seq := Finset.image_subset_image (Finset.filter_subset _ _)
      have h2 : edistBetweenSets G (C : Set V) (familyUnion (Finset.univ.image seq) : Set V) ≤
          edistBetweenSets G (C : Set V)
            (familyUnion ((Finset.univ.filter fun t : Fin r => t.val < j.val).image seq) : Set V) :=
        edistBetweenSets_anti_right (Finset.coe_subset.mpr (familyUnion_subset_familyUnion hsub))
      have h3 : (segOf i : Set V) ⊆
          (familyUnion ((Finset.univ.filter fun t : Fin r => t.val < j.val).image seq) : Set V) :=
        by
        intro x hx
        simp only [segOf, hilt, ↓reduceDIte, Finset.mem_coe] at hx
        exact Finset.mem_coe.mpr (mem_familyUnion.mpr
          ⟨seq ⟨i.val, hilt⟩,
            Finset.mem_image.mpr
              ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩,
            hx⟩)
      have h4 : edistBetweenSets G (seq ⟨j.val, hjlt⟩ : Set V)
            (familyUnion ((Finset.univ.filter fun t : Fin r => t.val < j.val).image seq) : Set V) ≤
          edistBetweenSets G (seq ⟨j.val, hjlt⟩ : Set V) (segOf i : Set V) :=
        edistBetweenSets_anti_right h3
      have hsegj : segOf j = seq ⟨j.val, hjlt⟩ := by simp [segOf, hjlt]
      rw [hsegj]
      exact lt_of_lt_of_le hgt (h2.trans (h1.trans h4))
    · have hsegj : segOf j = C := by simp [segOf, hjlt]
      have hsub : (segOf i : Set V) ⊆ (familyUnion (Finset.univ.image seq) : Set V) := by
        intro x hx
        simp only [segOf, hilt, ↓reduceDIte, Finset.mem_coe] at hx
        exact Finset.mem_coe.mpr (mem_familyUnion.mpr
          ⟨seq ⟨i.val, hilt⟩, Finset.mem_image.mpr ⟨⟨i.val, hilt⟩, Finset.mem_univ _, rfl⟩, hx⟩)
      rw [hsegj]
      exact lt_of_lt_of_le hgt (edistBetweenSets_anti_right hsub)
  have hrep_dist : ∀ i j : Fin (r + 1), i ≠ j → (α : ℕ∞) < G.edist (rep i) (rep j) := by
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
    · rw [SimpleGraph.edist_comm]
      have hle : edistBetweenSets G (segOf j : Set V) (segOf i : Set V) ≤
          G.edist (rep j) (rep i) :=
        edistBetweenSets_le (Finset.mem_coe.mpr (hrep_mem j)) (Finset.mem_coe.mpr (hrep_mem i))
      exact lt_of_lt_of_le (hseg_pair i j hlt) hle
    · have hle : edistBetweenSets G (segOf i : Set V) (segOf j : Set V) ≤
          G.edist (rep i) (rep j) :=
        edistBetweenSets_le (Finset.mem_coe.mpr (hrep_mem i)) (Finset.mem_coe.mpr (hrep_mem j))
      exact lt_of_lt_of_le (hseg_pair j i hgt') hle
  have hrep_inj : Function.Injective rep := by
    intro i j heq
    by_contra hne
    have hlt := hrep_dist i j hne
    rw [heq, SimpleGraph.edist_self] at hlt
    simp at hlt
  let X : Finset V := Finset.univ.image rep
  have hXcard : k + 2 ≤ X.card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hXsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (α : ℕ∞) < G.edist u v := by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hrep_dist i j (fun h => huv (congrArg rep h))
  have hcontra := lt_optEdiam_of_separated_set hXcard hXsep
  rw [← hα] at hcontra
  exact lt_irrefl _ hcontra

/-- **Lemma 1 (`lem:dkopt`, `main.tex:558–561`)**, degree-constrained form:
`d_G(C, 𝒳) ≤ D*_{k, δ}` for every remaining segment `C ∈ 𝒞 \ 𝒳`. -/
theorem edistBetweenSets_le_optEdiamDeg [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {β k δ : ℕ} (hβ : 1 ≤ β) {𝒞 : Finset (Finset V)} (hdisj : IsDisjointSegmentFamily G β 𝒞)
    {r : ℕ} {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq)
    {C : Finset V} (hC : C ∈ 𝒞) (hnot : C ∉ Finset.univ.image seq) :
    edistBetweenSets G (C : Set V) (familyUnion (Finset.univ.image seq) : Set V) ≤
      optEdiamDeg G k δ :=
  (edistBetweenSets_le_optEdiam hβ hdisj hgr hC hnot).trans (optEdiam_le_optEdiamDeg G k δ)

/-- **Corollary 1 (repaired sharp bound; cf. `cor:dtotal`, `main.tex:602–605`)**:
Assume `G` is connected and `1 ≤ β ≤ |V|`. For any maximal disjoint family `𝒞` of `β`-segments
and greedy selection `𝒳 = range seq`, every vertex `v ∈ V` satisfies
`d_G(v, 𝒳) ≤ 2(β - 1) + D*_{k, δ}`. (See `cor_dtotal_literal_false` in
`SegmentCounterexamples.lean` for the compiling disproof of the paper's literal
`β - 1 + D*_{k, δ}`.) -/
theorem edistToSet_selected_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {β k δ : ℕ} (hβ1 : 1 ≤ β) (hβn : β ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G β 𝒞)
    {r : ℕ} {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq) (v : V) :
    edistToSet G v (familyUnion (Finset.univ.image seq) : Set V) ≤
      ((2 * (β - 1) : ℕ) : ℕ∞) + optEdiamDeg G k δ := by
  have h𝒞ne : 𝒞.Nonempty := isMaximalSegmentFamily_nonempty hconn hβ1 hβn hmax
  have hUne : (familyUnion 𝒞).Nonempty := by
    obtain ⟨C, hC𝒞⟩ := h𝒞ne
    obtain ⟨x, hxC⟩ := Finset.card_pos.mp (by
      have := (hmax.isDisjoint.mem_segment C hC𝒞).card_eq; omega : 0 < C.card)
    exact ⟨x, mem_familyUnion.mpr ⟨C, hC𝒞, hxC⟩⟩
  obtain ⟨u, huU, hu_eq⟩ := exists_mem_edist_eq_edistToSet (G := G) (v := v) hUne
  have hvu : G.edist v u ≤ ((β - 1 : ℕ) : ℕ∞) := by
    rw [hu_eq]
    exact edistToSet_le_of_isMaximalSegmentFamily hconn hβ1 hβn hmax v
  obtain ⟨C, hC𝒞, huC⟩ := mem_familyUnion.mp huU
  by_cases hC𝒳 : C ∈ Finset.univ.image seq
  · have hu𝒳 : u ∈ familyUnion (Finset.univ.image seq) := mem_familyUnion.mpr ⟨C, hC𝒳, huC⟩
    calc edistToSet G v (familyUnion (Finset.univ.image seq) : Set V)
        ≤ G.edist v u := edistToSet_le (Finset.mem_coe.mpr hu𝒳)
      _ ≤ ((β - 1 : ℕ) : ℕ∞) := hvu
      _ ≤ ((2 * (β - 1) : ℕ) : ℕ∞) + optEdiamDeg G k δ := by
          have : ((β - 1 : ℕ) : ℕ∞) ≤ ((2 * (β - 1) : ℕ) : ℕ∞) :=
            ENat.natCast_le_natCast.mpr (by omega)
          exact this.trans le_self_add
  · have hCne : C.Nonempty := ⟨u, huC⟩
    have h𝒳ne : (familyUnion (Finset.univ.image seq)).Nonempty := by
      have hrpos : 0 < r := by
        have h1 : 0 < 𝒞.card := Finset.card_pos.mpr h𝒞ne
        have := hgr.len_eq
        omega
      let C₀ := seq ⟨0, hrpos⟩
      have hC₀card := (hmax.isDisjoint.mem_segment C₀ (hgr.mem_family ⟨0, hrpos⟩)).card_eq
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
      exact ⟨x₀, mem_familyUnion.mpr
        ⟨C₀, Finset.mem_image.mpr ⟨⟨0, hrpos⟩, Finset.mem_univ _, rfl⟩, hx₀⟩⟩
    obtain ⟨w, hwC, x, hx𝒳, hwx_eq⟩ :=
      exists_mem_edist_eq_edistBetweenSets (G := G) hCne h𝒳ne
    have hwx : G.edist w x ≤ optEdiamDeg G k δ := by
      rw [hwx_eq]
      exact edistBetweenSets_le_optEdiamDeg hβ1 hmax.isDisjoint hgr hC𝒞 hC𝒳
    have huw : G.edist u w ≤ ((β - 1 : ℕ) : ℕ∞) :=
      edist_le_sub_one_of_isBetaSegment (hmax.isDisjoint.mem_segment C hC𝒞) huC hwC
    calc edistToSet G v (familyUnion (Finset.univ.image seq) : Set V)
        ≤ G.edist v x := edistToSet_le (Finset.mem_coe.mpr hx𝒳)
      _ ≤ G.edist v u + G.edist u x := SimpleGraph.edist_triangle
      _ ≤ G.edist v u + (G.edist u w + G.edist w x) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ ((β - 1 : ℕ) : ℕ∞) + (((β - 1 : ℕ) : ℕ∞) + optEdiamDeg G k δ) :=
          add_le_add hvu (add_le_add huw hwx)
      _ = ((2 * (β - 1) : ℕ) : ℕ∞) + optEdiamDeg G k δ := by
          push_cast; ring

/-- Specification of Line 7 of Algorithm 1 (`algo:segmentcenter`): `M` is a valid `(k, δ)`-shortcut
that connects the selected segments `seq 0, …, seq (r - 1)` into a full `(β * δ)`-tree, i.e., for
every non-root segment `seq i` (`i > 0`), some vertex of `seq (mooreParent (β * δ) i)` is adjacent
in `G ⊔ M` to some vertex of `seq i`. -/
structure IsSegmentTreeShortcut (G : SimpleGraph V) (β k δ : ℕ)
    {r : ℕ} (seq : Fin r → Finset V) (M : SimpleGraph V) : Prop where
  /-- `M` is a valid `(k, δ)`-shortcut for `G`. -/
  valid : IsValidShortcut G k δ M
  /-- Every non-root segment is joined to its Moore-tree parent segment by an edge in `G ⊔ M`. -/
  tree_edges : ∀ (i : Fin r) (hi : 0 < i.val),
    ∃ u ∈ seq ⟨mooreParent (β * δ) i.val, lt_trans (mooreParent_lt hi) i.isLt⟩,
      ∃ v ∈ seq i, (G ⊔ M).Adj u v

/-- Constructive realization of Line 7 of Algorithm 1: any pairwise disjoint collection of
`r ≤ k + 1` `β`-segments (`β ≥ 3, δ ≥ 1`) can be connected into a full `(β * δ)`-tree by a valid
`(k, δ)`-shortcut `M`. -/
theorem exists_segmentTreeShortcut (G : SimpleGraph V) {β k δ r : ℕ}
    (hβ : 3 ≤ β) (hδ : 1 ≤ δ) (hr : r ≤ k + 1)
    {seq : Fin r → Finset V}
    (hseg : ∀ i : Fin r, IsBetaSegment G β (seq i))
    (hdisj : Pairwise (fun i j : Fin r => Disjoint (seq i) (seq j))) :
    ∃ M : SimpleGraph V, IsSegmentTreeShortcut G β k δ seq M := by
  classical
  set d := β * δ
  have hd3 : 3 ≤ d := by
    have : 3 * 1 ≤ β * δ := Nat.mul_le_mul hβ hδ
    omega
  have hd2 : 2 ≤ d := by omega
  have hequiv : ∀ i : Fin r, Nonempty (Fin β ≃ {x : V // x ∈ seq i}) := fun i => by
    have hcard : Fintype.card {x : V // x ∈ seq i} = β := by
      rw [Fintype.card_coe, (hseg i).card_eq]
    exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  let vert : (i : Fin r) → Fin β → V := fun i t => (Classical.choice (hequiv i) t).1
  have hvert_mem : ∀ i t, vert i t ∈ seq i := fun i t => (Classical.choice (hequiv i) t).2
  have hvert_inj : ∀ i, Function.Injective (vert i) := fun i t₁ t₂ h =>
    (Classical.choice (hequiv i)).injective (Subtype.ext h)
  let src : Fin (r - 1) → V := fun j =>
    let i := j.val + 1
    let p := mooreParent d i
    let s := mooreSlot d i
    let hp : p < r := lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)
    if hp0 : p = 0 then
      vert ⟨0, by omega⟩ ⟨s / δ, by
        have hs : s < d := mooreSlot_lt_of_parent_zero hd2 (Nat.succ_pos j.val) hp0
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [d] using hs)⟩
    else
      vert ⟨p, hp⟩ ⟨(s + 1) / δ, by
        have hs : s < d - 1 := mooreSlot_lt_sub_one_of_parent_pos hd2 (Nat.pos_of_ne_zero hp0)
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [d] at hs ⊢; omega)⟩
  let dst : Fin (r - 1) → V := fun j =>
    vert ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩
  have hsrc_mem : ∀ j : Fin (r - 1),
      src j ∈ seq ⟨mooreParent d (j.val + 1),
        lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩ := fun j => by
    dsimp only [src]
    split
    · rename_i hp0
      have hj := j.isLt
      have : (⟨0, by omega⟩ : Fin r) = ⟨mooreParent d (j.val + 1),
          lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩ := Fin.ext hp0.symm
      rw [← this]
      exact hvert_mem _ _
    · exact hvert_mem _ _
  have hdst_mem : ∀ j : Fin (r - 1), dst j ∈ seq ⟨j.val + 1, by omega⟩ := fun j =>
    hvert_mem _ _
  have hsrc_ne_dst_same : ∀ j : Fin (r - 1), src j ≠ dst j := by
    intro j heq
    have hne : (⟨mooreParent d (j.val + 1),
        lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩ : Fin r) ≠
        ⟨j.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (ne_of_lt (mooreParent_lt (Nat.succ_pos j.val)))
    exact Finset.disjoint_left.mp (hdisj hne) (hsrc_mem j) (heq ▸ hdst_mem j)
  let M : SimpleGraph V :=
    { Adj := fun u v => ¬ G.Adj u v ∧
        ∃ j : Fin (r - 1), (u = src j ∧ v = dst j) ∨ (u = dst j ∧ v = src j)
      symm := ⟨fun _ _ ⟨hn, j, hj⟩ => ⟨fun h => hn h.symm, j, by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩⟩⟩
      loopless := ⟨fun u ⟨_, j, hj⟩ => by
        rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hsrc_ne_dst_same j h
        · exact hsrc_ne_dst_same j h.symm⟩ }
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hG, hM⟩
    exact hM.1 hG
  · let ef : Fin (r - 1) → Sym2 V := fun j => s(src j, dst j)
    have hsub : M.edgeSet ⊆ Set.range ef := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨_, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨j, rfl⟩
        · exact ⟨j, Sym2.eq_swap⟩
    have hfin_range : (Set.range ef).Finite := Set.finite_range ef
    have hrange : (Set.range ef).ncard ≤ r - 1 := by
      rw [← Set.image_univ]
      calc (ef '' Set.univ).ncard
          ≤ (Set.univ : Set (Fin (r - 1))).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = r - 1 := by simp [Set.ncard_univ]
    exact ((Set.ncard_le_ncard hsub hfin_range).trans hrange).trans (by omega)
  · intro v
    by_cases hv : ∃ i : Fin r, v ∈ seq i
    · obtain ⟨i, hvi⟩ := hv
      let t : Fin β := (Classical.choice (hequiv i)).symm ⟨v, hvi⟩
      have hvt : vert i t = v := by simp [vert, t]
      let outSet : Set V := {w : V | ∃ j : Fin (r - 1), src j = v ∧ dst j = w}
      let inSet : Set V := {w : V | ∃ j : Fin (r - 1), dst j = v ∧ src j = w}
      have hfin_union : (outSet ∪ inSet).Finite := by
        refine ((Set.finite_range dst).union (Set.finite_range src)).subset ?_
        rintro w (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩)
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      have hsub : M.neighborSet v ⊆ outSet ∪ inSet := by
        intro w ⟨_, j, hj⟩
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j, rfl, rfl⟩
        · exact Or.inr ⟨j, rfl, rfl⟩
      have hsrc_info : ∀ j : Fin (r - 1), src j = v →
          mooreParent d (j.val + 1) = i.val ∧
          (if i.val = 0 then mooreSlot d (j.val + 1) / δ = t.val
           else (mooreSlot d (j.val + 1) + 1) / δ = t.val) := by
        intro j hj
        have hmem1 := hsrc_mem j
        rw [hj] at hmem1
        have hpeq : (⟨mooreParent d (j.val + 1),
            lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩ : Fin r) = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hmem1 hvi
        have hpval : mooreParent d (j.val + 1) = i.val := congrArg Fin.val hpeq
        refine ⟨hpval, ?_⟩
        dsimp only [src] at hj
        by_cases hi0 : i.val = 0
        · have hp0 : mooreParent d (j.val + 1) = 0 := hpval.trans hi0
          simp only [hp0, ↓reduceDIte, hi0, ↓reduceIte] at hj ⊢
          have hi_eq : (⟨0, by omega⟩ : Fin r) = i := Fin.ext hi0.symm
          rw [← hvt, ← hi_eq] at hj
          exact congrArg Fin.val (hvert_inj _ hj)
        · have hpne : mooreParent d (j.val + 1) ≠ 0 := by omega
          simp only [hpne, ↓reduceDIte, hi0, ↓reduceIte] at hj ⊢
          rw [← hvt, hpeq] at hj
          exact congrArg Fin.val (hvert_inj _ hj)
      have hdst_info : ∀ j : Fin (r - 1), dst j = v → j.val + 1 = i.val ∧ t.val = 0 := by
        intro j hj
        have hmem1 := hdst_mem j
        rw [hj] at hmem1
        have hieq : (⟨j.val + 1, by omega⟩ : Fin r) = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hmem1 hvi
        have hival : j.val + 1 = i.val := congrArg Fin.val hieq
        refine ⟨hival, ?_⟩
        dsimp only [dst] at hj
        rw [← hvt, hieq] at hj
        exact (congrArg Fin.val (hvert_inj _ hj)).symm
      let slotOf : V → ℕ := fun w =>
        if h : ∃ j : Fin (r - 1), src j = v ∧ dst j = w then
          let j := Classical.choose h
          if i.val = 0 then mooreSlot d (j.val + 1) % δ
          else (mooreSlot d (j.val + 1) + 1) % δ
        else 0
      have hslot_lt : ∀ w ∈ outSet ∪ inSet, slotOf w < δ := by
        intro w _
        dsimp only [slotOf]
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact Nat.mod_lt _ (by omega)
        · omega
      have hslot_inj : Set.InjOn slotOf (outSet ∪ inSet) := by
        intro w₁ hw₁ w₂ hw₂ heq
        by_cases h1 : ∃ j : Fin (r - 1), src j = v ∧ dst j = w₁ <;>
        by_cases h2 : ∃ j : Fin (r - 1), src j = v ∧ dst j = w₂
        · let j₁ := Classical.choose h1
          let j₂ := Classical.choose h2
          have hj₁ := Classical.choose_spec h1
          have hj₂ := Classical.choose_spec h2
          have hi₁ := hsrc_info j₁ hj₁.1
          have hi₂ := hsrc_info j₂ hj₂.1
          simp only [slotOf, h1, h2, ↓reduceDIte] at heq
          have hslot_eq : mooreSlot d (j₁.val + 1) = mooreSlot d (j₂.val + 1) := by
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceIte] at hi₁ hi₂ heq
              have hdiv₁ := Nat.div_add_mod (mooreSlot d (j₁.val + 1)) δ
              have hdiv₂ := Nat.div_add_mod (mooreSlot d (j₂.val + 1)) δ
              have hq : mooreSlot d (j₁.val + 1) / δ = mooreSlot d (j₂.val + 1) / δ :=
                hi₁.2.trans hi₂.2.symm
              rw [hq, heq] at hdiv₁
              exact hdiv₁.symm.trans hdiv₂
            · simp only [hi0, ↓reduceIte] at hi₁ hi₂ heq
              have hdiv₁ := Nat.div_add_mod (mooreSlot d (j₁.val + 1) + 1) δ
              have hdiv₂ := Nat.div_add_mod (mooreSlot d (j₂.val + 1) + 1) δ
              have hq : (mooreSlot d (j₁.val + 1) + 1) / δ = (mooreSlot d (j₂.val + 1) + 1) / δ :=
                hi₁.2.trans hi₂.2.symm
              rw [hq, heq] at hdiv₁
              have hadd := hdiv₁.symm.trans hdiv₂
              omega
          have hjeq := eq_of_mooreParent_eq_of_mooreSlot_eq hd2
            (Nat.succ_pos _) (Nat.succ_pos _) (hi₁.1.trans hi₂.1.symm) hslot_eq
          have hj_fin : j₁ = j₂ := Fin.ext (by omega)
          exact hj₁.2.symm.trans ((congrArg dst hj_fin).trans hj₂.2)
        · have hw₂in : w₂ ∈ inSet := hw₂.resolve_left h2
          obtain ⟨j₂, hj₂d, _⟩ := hw₂in
          have ⟨hi2, ht0⟩ := hdst_info j₂ hj₂d
          let j₁ := Classical.choose h1
          have hj₁ := Classical.choose_spec h1
          have hi₁ := hsrc_info j₁ hj₁.1
          have hine0 : i.val ≠ 0 := by omega
          simp only [slotOf, h1, h2, ↓reduceDIte, hine0, ↓reduceIte] at heq
          simp only [hine0, ↓reduceIte, ht0] at hi₁
          have hdiv := Nat.div_add_mod (mooreSlot d (j₁.val + 1) + 1) δ
          rw [hi₁.2, heq] at hdiv
          omega
        · have hw₁in : w₁ ∈ inSet := hw₁.resolve_left h1
          obtain ⟨j₁, hj₁d, _⟩ := hw₁in
          have ⟨hi1, ht0⟩ := hdst_info j₁ hj₁d
          let j₂ := Classical.choose h2
          have hj₂ := Classical.choose_spec h2
          have hi₂ := hsrc_info j₂ hj₂.1
          have hine0 : i.val ≠ 0 := by omega
          simp only [slotOf, h1, h2, ↓reduceDIte, hine0, ↓reduceIte] at heq
          simp only [hine0, ↓reduceIte, ht0] at hi₂
          have hdiv := Nat.div_add_mod (mooreSlot d (j₂.val + 1) + 1) δ
          rw [hi₂.2, ← heq] at hdiv
          omega
        · obtain ⟨j₁, hj₁d, hj₁s⟩ := hw₁.resolve_left h1
          obtain ⟨j₂, hj₂d, hj₂s⟩ := hw₂.resolve_left h2
          have h1' := (hdst_info j₁ hj₁d).1
          have h2' := (hdst_info j₂ hj₂d).1
          have hj_fin : j₁ = j₂ := Fin.ext (by omega)
          exact hj₁s.symm.trans ((congrArg src hj_fin).trans hj₂s)
      have himg : slotOf '' (outSet ∪ inSet) ⊆ (Finset.range δ : Set ℕ) := by
        rintro _ ⟨w, hw, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hslot_lt w hw))
      calc (M.neighborSet v).ncard
          ≤ (outSet ∪ inSet).ncard := Set.ncard_le_ncard hsub hfin_union
        _ = (slotOf '' (outSet ∪ inSet)).ncard := hslot_inj.ncard_image.symm
        _ ≤ (Finset.range δ : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = δ := by rw [Set.ncard_coe_finset, Finset.card_range]
    · have hemp : M.neighborSet v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hv ⟨_, hsrc_mem j⟩
        · exact hv ⟨_, hdst_mem j⟩
      simp [hemp]
  · intro i hi
    let j : Fin (r - 1) := ⟨i.val - 1, by omega⟩
    have hjval : j.val + 1 = i.val := Nat.sub_add_cancel hi
    have hsrc_m : src j ∈ seq ⟨mooreParent d i.val, lt_trans (mooreParent_lt hi) i.isLt⟩ := by
      have h1 := hsrc_mem j
      have hfin : (⟨mooreParent d (j.val + 1),
          lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩ : Fin r) =
          ⟨mooreParent d i.val, lt_trans (mooreParent_lt hi) i.isLt⟩ := Fin.ext (by simp [hjval])
      rwa [hfin] at h1
    have hdst_m : dst j ∈ seq i := by
      have h1 := hdst_mem j
      have hfin : (⟨j.val + 1, by omega⟩ : Fin r) = i := Fin.ext hjval
      rwa [hfin] at h1
    refine ⟨src j, hsrc_m, dst j, hdst_m, ?_⟩
    by_cases hGadj : G.Adj (src j) (dst j)
    · exact Or.inl hGadj
    · exact Or.inr ⟨hGadj, j, Or.inl ⟨rfl, rfl⟩⟩

/-- **Theorem 3 (repaired sharp bound; cf. `thm:appratio`, `main.tex:639–643`)**:
Assume `G` is connected, `1 ≤ k`, `1 ≤ δ`, and `3 ≤ β ≤ |V|`. For any maximal disjoint family `𝒞`
of `β`-segments, greedy selection `seq`, and full `(β * δ)`-tree shortcut `M` produced by
Algorithm 1 (`algo:segmentcenter`), the augmented graph `G ⊔ M` satisfies
`diam(G ⊔ M) ≤ 2 * (2 * (β - 1) + D*_{k, δ} + β * (log_{βδ - 1}(k + 1) + 1)) + (β - 1)`.
(See `thm_appratio_literal_false` in `SegmentCounterexamples.lean` for the compiling disproof of
the paper's literal bound.) -/
theorem algo1_diam_le [Fintype V] [DecidableEq V] {G M : SimpleGraph V} (hconn : G.Connected)
    {β k δ r : ℕ} (hk : 1 ≤ k) (hδ : 1 ≤ δ) (hβ3 : 3 ≤ β) (hβn : β ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G β 𝒞)
    {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq)
    (htree : IsSegmentTreeShortcut G β k δ seq M) :
    ((G ⊔ M).diam : ℝ) ≤
      2 * (2 * ((β : ℝ) - 1) + (optDiamDeg G k δ : ℝ) +
        (β : ℝ) * (Real.logb ((β : ℝ) * (δ : ℝ) - 1) ((k : ℝ) + 1) + 1)) +
        ((β : ℝ) - 1) := by
  have hβ1 : 1 ≤ β := by omega
  have h𝒞ne : 𝒞.Nonempty := isMaximalSegmentFamily_nonempty hconn hβ1 hβn hmax
  have hrpos : 0 < r := by
    have h1 : 0 < 𝒞.card := Finset.card_pos.mpr h𝒞ne
    have := hgr.len_eq
    omega
  have hrle : r ≤ k + 1 := by
    have := hgr.len_eq
    omega
  set d := β * δ
  have hd3 : 3 ≤ d := by
    have : 3 * 1 ≤ β * δ := Nat.mul_le_mul hβ3 hδ
    omega
  have hseg_to_root : ∀ (i : Fin r) (u : V), u ∈ seq i →
      ∃ w ∈ seq ⟨0, hrpos⟩, (G ⊔ M).edist u w ≤ ((β * mooreLevel d i.val : ℕ) : ℕ∞) := by
    intro i
    induction hm : i.val using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      intro u hu
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hi0 : i = ⟨0, hrpos⟩ := Fin.ext hm
        subst hi0
        exact ⟨u, hu, by simp⟩
      · have hipos : 0 < i.val := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := htree.tree_edges i hipos
        set p : Fin r := ⟨mooreParent d i.val, lt_trans (mooreParent_lt hipos) i.isLt⟩
        have hplt : p.val < m := by rw [← hm]; exact mooreParent_lt hipos
        obtain ⟨w, hw, hih⟩ := ih p.val hplt p rfl a ha
        have hub : (G ⊔ M).edist u b ≤ ((β - 1 : ℕ) : ℕ∞) :=
          (SimpleGraph.edist_anti le_sup_left).trans
            (edist_le_sub_one_of_isBetaSegment (hmax.isDisjoint.mem_segment _ (hgr.mem_family i))
              hu hb)
        have hba : (G ⊔ M).edist b a ≤ 1 := by
          simpa using (SimpleGraph.Walk.cons hab.symm SimpleGraph.Walk.nil).edist_le
        have hlev : mooreLevel d i.val = mooreLevel d p.val + 1 :=
          mooreLevel_of_pos (by omega) hipos
        refine ⟨w, hw, ?_⟩
        calc (G ⊔ M).edist u w
            ≤ (G ⊔ M).edist u b + (G ⊔ M).edist b w := SimpleGraph.edist_triangle
          _ ≤ (G ⊔ M).edist u b + ((G ⊔ M).edist b a + (G ⊔ M).edist a w) :=
              add_le_add le_rfl SimpleGraph.edist_triangle
          _ ≤ ((β - 1 : ℕ) : ℕ∞) + (1 + ((β * mooreLevel d p.val : ℕ) : ℕ∞)) :=
              add_le_add hub (add_le_add hba hih)
          _ = ((β * mooreLevel d m : ℕ) : ℕ∞) := by
              rw [← hm, hlev, mul_add, mul_one]
              have hcast : ((β - 1 : ℕ) : ℕ∞) + 1 = (β : ℕ∞) := by
                exact_mod_cast Nat.sub_add_cancel hβ1
              push_cast
              calc ((β - 1 : ℕ) : ℕ∞) + (1 + (β : ℕ∞) * (mooreLevel d p.val : ℕ∞))
                  = (((β - 1 : ℕ) : ℕ∞) + 1) + (β : ℕ∞) * (mooreLevel d p.val : ℕ∞) := by ring
                _ = (β : ℕ∞) + (β : ℕ∞) * (mooreLevel d p.val : ℕ∞) := by rw [hcast]
                _ = (β : ℕ∞) * (mooreLevel d p.val : ℕ∞) + (β : ℕ∞) := by ring
  have hconnM : (G ⊔ M).Connected := hconn.mono le_sup_left
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, y, hxy⟩ := SimpleGraph.exists_dist_eq_diam (G := G ⊔ M)
  have h𝒳ne : (familyUnion (Finset.univ.image seq)).Nonempty := by
    have hcard := (hmax.isDisjoint.mem_segment _ (hgr.mem_family ⟨0, hrpos⟩)).card_eq
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (seq ⟨0, hrpos⟩).card)
    exact ⟨v₀, mem_familyUnion.mpr
      ⟨seq ⟨0, hrpos⟩, Finset.mem_image.mpr ⟨⟨0, hrpos⟩, Finset.mem_univ _, rfl⟩, hv₀⟩⟩
  obtain ⟨ux, hux𝒳, hux_eq⟩ := exists_mem_edist_eq_edistToSet (G := G) (v := x) h𝒳ne
  obtain ⟨uy, huy𝒳, huy_eq⟩ := exists_mem_edist_eq_edistToSet (G := G) (v := y) h𝒳ne
  obtain ⟨Cx, hCx_img, huxCx⟩ := mem_familyUnion.mp hux𝒳
  obtain ⟨Cy, hCy_img, huyCy⟩ := mem_familyUnion.mp huy𝒳
  obtain ⟨ix, -, rfl⟩ := Finset.mem_image.mp hCx_img
  obtain ⟨iy, -, rfl⟩ := Finset.mem_image.mp hCy_img
  obtain ⟨wx, hwx0, hwx_dist⟩ := hseg_to_root ix ux huxCx
  obtain ⟨wy, hwy0, hwy_dist⟩ := hseg_to_root iy uy huyCy
  have hroot_dist : (G ⊔ M).edist wx wy ≤ ((β - 1 : ℕ) : ℕ∞) :=
    (SimpleGraph.edist_anti le_sup_left).trans
      (edist_le_sub_one_of_isBetaSegment
        (hmax.isDisjoint.mem_segment _ (hgr.mem_family ⟨0, hrpos⟩)) hwx0 hwy0)
  have hx_ux : (G ⊔ M).edist x ux ≤ ((2 * (β - 1) : ℕ) : ℕ∞) + optEdiamDeg G k δ :=
    (SimpleGraph.edist_anti le_sup_left).trans
      (hux_eq ▸ edistToSet_selected_le hconn hβ1 hβn hmax hgr x)
  have hy_uy : (G ⊔ M).edist uy y ≤ ((2 * (β - 1) : ℕ) : ℕ∞) + optEdiamDeg G k δ := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_anti le_sup_left).trans
      (huy_eq ▸ edistToSet_selected_le hconn hβ1 hβn hmax hgr y)
  have hwy_uy : (G ⊔ M).edist wy uy ≤ ((β * mooreLevel d iy.val : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm]; exact hwy_dist
  have hopt_cast : (optDiamDeg G k δ : ℕ∞) = optEdiamDeg G k δ :=
    natCast_optDiamDeg_eq_optEdiamDeg hconn k δ
  have hdiam_enat : ((G ⊔ M).diam : ℕ∞) ≤
      ((2 * (2 * (β - 1) + optDiamDeg G k δ) +
        β * mooreLevel d ix.val + β * mooreLevel d iy.val + (β - 1) : ℕ) : ℕ∞) := by
    rw [← hxy, (hconnM x y).coe_dist_eq_edist]
    calc (G ⊔ M).edist x y
        ≤ (G ⊔ M).edist x ux + (G ⊔ M).edist ux y := SimpleGraph.edist_triangle
      _ ≤ (G ⊔ M).edist x ux + ((G ⊔ M).edist ux wx + (G ⊔ M).edist wx y) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ (G ⊔ M).edist x ux + ((G ⊔ M).edist ux wx + ((G ⊔ M).edist wx wy + (G ⊔ M).edist wy y)) :=
          add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle)
      _ ≤ (G ⊔ M).edist x ux + ((G ⊔ M).edist ux wx + ((G ⊔ M).edist wx wy +
            ((G ⊔ M).edist wy uy + (G ⊔ M).edist uy y))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle))
      _ ≤ (((2 * (β - 1) : ℕ) : ℕ∞) + (optDiamDeg G k δ : ℕ∞)) +
            (((β * mooreLevel d ix.val : ℕ) : ℕ∞) + (((β - 1 : ℕ) : ℕ∞) +
              (((β * mooreLevel d iy.val : ℕ) : ℕ∞) +
                (((2 * (β - 1) : ℕ) : ℕ∞) + (optDiamDeg G k δ : ℕ∞))))) := by
          rw [hopt_cast]
          exact add_le_add hx_ux (add_le_add hwx_dist (add_le_add hroot_dist
            (add_le_add hwy_uy hy_uy)))
      _ = ((2 * (2 * (β - 1) + optDiamDeg G k δ) +
            β * mooreLevel d ix.val + β * mooreLevel d iy.val + (β - 1) : ℕ) : ℕ∞) := by
          push_cast; ring
  have hdiam_nat : (G ⊔ M).diam ≤ 2 * (2 * (β - 1) + optDiamDeg G k δ) +
      β * mooreLevel d ix.val + β * mooreLevel d iy.val + (β - 1) :=
    ENat.natCast_le_natCast.mp hdiam_enat
  have hlev_x : (mooreLevel d ix.val : ℝ) ≤
      Real.logb ((β : ℝ) * (δ : ℝ) - 1) ((k : ℝ) + 1) + 1 := by
    have h1 := mooreLevel_le_logb_add_one hd3 (by omega : 1 ≤ k + 1) (lt_of_lt_of_le ix.isLt hrle)
    have hdcast : (d : ℝ) = (β : ℝ) * (δ : ℝ) := by simp [d]
    have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rwa [hdcast, hkcast] at h1
  have hlev_y : (mooreLevel d iy.val : ℝ) ≤
      Real.logb ((β : ℝ) * (δ : ℝ) - 1) ((k : ℝ) + 1) + 1 := by
    have h1 := mooreLevel_le_logb_add_one hd3 (by omega : 1 ≤ k + 1) (lt_of_lt_of_le iy.isLt hrle)
    have hdcast : (d : ℝ) = (β : ℝ) * (δ : ℝ) := by simp [d]
    have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rwa [hdcast, hkcast] at h1
  have hβ_sub : ((β - 1 : ℕ) : ℝ) = (β : ℝ) - 1 := by
    rw [Nat.cast_sub hβ1, Nat.cast_one]
  have hreal : ((G ⊔ M).diam : ℝ) ≤
      2 * (2 * ((β : ℝ) - 1) + (optDiamDeg G k δ : ℝ)) +
      (β : ℝ) * (mooreLevel d ix.val : ℝ) + (β : ℝ) * (mooreLevel d iy.val : ℝ) +
      ((β : ℝ) - 1) := by
    have hcast : ((G ⊔ M).diam : ℝ) ≤
        ((2 * (2 * (β - 1) + optDiamDeg G k δ) +
          β * mooreLevel d ix.val + β * mooreLevel d iy.val + (β - 1) : ℕ) : ℝ) := by
      exact_mod_cast hdiam_nat
    push_cast at hcast
    rwa [hβ_sub] at hcast
  have hβpos : (0 : ℝ) ≤ (β : ℝ) := Nat.cast_nonneg β
  nlinarith

/-- End-to-end constructive existence theorem for Algorithm 1 (`algo:segmentcenter`): given any
connected finite graph `G` with `3 ≤ β ≤ |V|` and `k, δ ≥ 1`, there exists a valid `(k, δ)`-shortcut
`M` produced by Algorithm 1 achieving the repaired Theorem 3 bound. -/
theorem exists_algo1_diam_le [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {β k δ : ℕ} (hk : 1 ≤ k) (hδ : 1 ≤ δ) (hβ3 : 3 ≤ β) (hβn : β ≤ Fintype.card V) :
    ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧
      ((G ⊔ M).diam : ℝ) ≤
        2 * (2 * ((β : ℝ) - 1) + (optDiamDeg G k δ : ℝ) +
          (β : ℝ) * (Real.logb ((β : ℝ) * (δ : ℝ) - 1) ((k : ℝ) + 1) + 1)) +
          ((β : ℝ) - 1) := by
  classical
  obtain ⟨𝒞, hmax⟩ := exists_isMaximalSegmentFamily G β
  obtain ⟨seq, hgr⟩ := exists_isGreedySegmentCenter G 𝒞 k
  have hseg : ∀ i, IsBetaSegment G β (seq i) := fun i =>
    hmax.isDisjoint.mem_segment _ (hgr.mem_family i)
  have hdisj : Pairwise (fun i j => Disjoint (seq i) (seq j)) := fun i j hij =>
    hmax.isDisjoint.pairwise_disjoint (hgr.mem_family i) (hgr.mem_family j)
      (fun h => hij (hgr.injective h))
  obtain ⟨M, htree⟩ := exists_segmentTreeShortcut G hβ3 hδ (min_le_left _ _) hseg hdisj
  exact ⟨M, htree.valid, algo1_diam_le hconn hk hδ hβ3 hβn hmax hgr htree⟩

/-- **Corollary 2 (`cor:appratio`, `main.tex:657–661`)**: Uniform bound for `β = 3`:
on every connected finite graph with `3 ≤ |V|` and `k, δ ≥ 1`, Algorithm 1 returns a valid
`(k, δ)`-shortcut `M` with
`diam(G ⊔ M) ≤ (18 + 6 * log_{δ + 1}(k + 1)) * D*_{k, δ}`. -/
theorem algo1_log_approx [Fintype V] [DecidableEq V] {G M : SimpleGraph V} (hconn : G.Connected)
    {k δ r : ℕ} (hk : 1 ≤ k) (hδ : 1 ≤ δ) (hn : 3 ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G 3 𝒞)
    {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq)
    (htree : IsSegmentTreeShortcut G 3 k δ seq M) :
    ((G ⊔ M).diam : ℝ) ≤
      (18 + 6 * Real.logb ((δ : ℝ) + 1) ((k : ℝ) + 1)) * (optDiamDeg G k δ : ℝ) := by
  have h3 := algo1_diam_le hconn hk hδ (by omega) hn hmax hgr htree
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hopt1 : (1 : ℝ) ≤ (optDiamDeg G k δ : ℝ) := by
    exact_mod_cast one_le_optDiamDeg (optEdiamDeg_ne_top_of_connected hconn k δ)
  have hlog_le : Real.logb ((3 : ℝ) * (δ : ℝ) - 1) ((k : ℝ) + 1) ≤
      Real.logb ((δ : ℝ) + 1) ((k : ℝ) + 1) := by
    rw [Real.logb, Real.logb]
    have hδr : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hkr : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hnum : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg hkr
    have hden1 : 0 < Real.log ((δ : ℝ) + 1) := Real.log_pos (by linarith)
    have hden_le : Real.log ((δ : ℝ) + 1) ≤ Real.log ((3 : ℝ) * (δ : ℝ) - 1) :=
      Real.log_le_log (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left hnum hden1 hden_le
  have hlog_nonneg : 0 ≤ Real.logb ((δ : ℝ) + 1) ((k : ℝ) + 1) := by
    have hδr : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hkr : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact Real.logb_nonneg (by linarith) hkr
  norm_num at h3
  nlinarith

/-- **Corollary 2 (`cor:appratio`, `main.tex:657–661`)**, pure multiplicative `O(log_{δ + 1} k)`
form for `k ≥ δ + 1`:
`diam(G ⊔ M) ≤ (30 * log_{δ + 1} k) * D*_{k, δ}`. -/
theorem algo1_log_approx_large_k [Fintype V] [DecidableEq V] {G M : SimpleGraph V}
    (hconn : G.Connected) {k δ r : ℕ} (hδ : 1 ≤ δ) (hkδ : δ + 1 ≤ k) (hn : 3 ≤ Fintype.card V)
    {𝒞 : Finset (Finset V)} (hmax : IsMaximalSegmentFamily G 3 𝒞)
    {seq : Fin r → Finset V} (hgr : IsGreedySegmentCenter G 𝒞 k seq)
    (htree : IsSegmentTreeShortcut G 3 k δ seq M) :
    ((G ⊔ M).diam : ℝ) ≤
      (30 * Real.logb ((δ : ℝ) + 1) (k : ℝ)) * (optDiamDeg G k δ : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hunif := algo1_log_approx hconn hk1 hδ hn hmax hgr htree
  have hδr : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hkr : (δ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkδ
  have hbase : (1 : ℝ) < (δ : ℝ) + 1 := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb ((δ : ℝ) + 1) (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le hbase (by linarith), Real.rpow_one]
    exact hkr
  have hlog_k1 : Real.logb ((δ : ℝ) + 1) ((k : ℝ) + 1) ≤
      2 * Real.logb ((δ : ℝ) + 1) (k : ℝ) := by
    have hk2 : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    calc Real.logb ((δ : ℝ) + 1) ((k : ℝ) + 1)
        ≤ Real.logb ((δ : ℝ) + 1) ((k : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le hbase (by linarith) hk2
      _ = 2 * Real.logb ((δ : ℝ) + 1) (k : ℝ) := by
          rw [Real.logb_pow]; norm_num
  have hopt_nn : (0 : ℝ) ≤ (optDiamDeg G k δ : ℝ) := Nat.cast_nonneg _
  nlinarith

end Algorithm1

end Papers.arxiv_2209_00370
