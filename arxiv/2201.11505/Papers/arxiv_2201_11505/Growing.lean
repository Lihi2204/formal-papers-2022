module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.WalkPaths
public import Papers.arxiv_2201_11505.PetersenModels

/-!
# Growing Subgraphs and Small Petersen Extensions in Pentagraphs

Formalization of the growing lemma and the small Petersen-subgraph characterizations (`growing`,
`Petersen`, `P-0`, `P-1`) from Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of Plummer
and Zha* (`arXiv:2201.11505`, lines 226–275, 339–349, 421–432 of
`main.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11505.IsPentagraph.growing`: extending a proper induced subgraph
  `G.induce V_H` with `3 ≤ V_H.ncard` in a pentagraph with no clique cutset (`growing`).
- `Papers.arxiv_2201_11505.IsPentagraph.iso_petersenGraph_or_hasCliqueCutset`: any pentagraph
  containing `SimpleGraph.petersenGraph` as an induced subgraph is isomorphic to it or admits a
  clique cutset (`Petersen`).
- `Papers.arxiv_2201_11505.IsPentagraph.iso_petersenZero_or_hasCliqueCutset`: any pentagraph
  containing `petersenZero` as an induced subgraph is isomorphic to it or admits a clique cutset
  (`P-0`).
- `Papers.arxiv_2201_11505.IsPentagraph.iso_petersen_le_one_or_hasCliqueCutset`: any pentagraph
  containing `petersenOne` as an induced subgraph is isomorphic to `SimpleGraph.petersenGraph`,
  `petersenZero`, or `petersenOne`, or admits a clique cutset (`P-1`).

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 226–265: `IsPentagraph.growing` (correcting the `V(G) \ V(G)` typos at
  lines 231 and 234 to `V(G) \ V(H)`, and reading "every vertex of `H`" at line 239 as
  `v ∈ V_H \ {s, t}`, consistent with line 454).
- Lines 268–275: `IsPentagraph.iso_petersenGraph_or_hasCliqueCutset`.
- Lines 339–349: `IsPentagraph.iso_petersenZero_or_hasCliqueCutset` (proved using
  `not_three_pairwise_far_petersenZero`, `isOddLinked_of_two_lt_edist_petersenZero`, and
  `isLinked_petersenZero` without asserting uniqueness of `(9, 10)`).
- Lines 421–432: `IsPentagraph.iso_petersen_le_one_or_hasCliqueCutset`.

## Formalization Notes

See `README.md#formalization-notes` for the `V(G) \ V(G)` typo in `growing` and the uniqueness
slip in `P-0`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Distance, Walk-Lifting, and Cutset Helpers for `growing` -/

section GrowingHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma two_lt_edist_induce_of_common_not_mem (hG : IsPentagraph G) {V_H : Set V}
    {v : V} (hv : v ∉ V_H) {x y : V} (hx : x ∈ V_H) (hy : y ∈ V_H)
    (hne : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    2 < (G.induce V_H).edist ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [two_lt_edist_iff]
  refine ⟨fun h ↦ hne (congrArg Subtype.val h),
    hG.not_adj_of_commonNeighbor hvx.symm hvy, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨z, hz⟩ hzc
  rw [mem_commonNeighbors] at hzc
  exact hv ((hG.eq_of_two_commonNeighbors hne hvx hvy hzc.1.symm hzc.2.symm) ▸ hz)

private lemma isInducedPath_two_of_not_adj {u a v : V} (hua : G.Adj u a) (hav : G.Adj a v)
    (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    IsInducedPath (Walk.cons hua (Walk.cons hav Walk.nil)) := by
  rw [isInducedPath_iff]
  refine ⟨by simp [hua.ne, hav.ne, hne],
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (try exact absurd rfl hadj.ne) <;> (try exact absurd hadj hnuv) <;>
    (try exact absurd hadj.symm hnuv) <;> simp

private lemma not_isOddLinked_of_unique_two_neighbors (hG : IsPentagraph G) {V_H : Set V}
    {v s t : V} (hv : v ∉ V_H) (hs : s ∈ V_H) (ht : t ∈ V_H) (hne : s ≠ t)
    (hnadj : ¬ G.Adj s t) (huniq : {u ∈ V_H | G.Adj v u} = {s, t}) :
    ¬ IsOddLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩ := by
  rw [isOddLinked_iff]
  rintro ⟨_, _, Q, hQ, hQ5, hQodd⟩
  have hvs : G.Adj v s := by
    have : s ∈ ({u ∈ V_H | G.Adj v u} : Set V) := by rw [huniq]; exact Set.mem_insert _ _
    exact this.2
  have hvt : G.Adj v t := by
    have : t ∈ ({u ∈ V_H | G.Adj v u} : Set V) := by
      rw [huniq]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  let P : G.Walk s t := Walk.cons hvs.symm (Walk.cons hvt Walk.nil)
  have hP : IsInducedPath P := isInducedPath_two_of_not_adj hvs.symm hvt hne hnadj
  have hPint : interiorVerts P = {v} := by
    ext z; simp [P, mem_interiorVerts_iff]
  let Q' : G.Walk s t := Q.map (Embedding.induce V_H).toHom
  have hQ' : IsInducedPath Q' := isInducedPath_map_embedding (Embedding.induce V_H) hQ
  have hQ'_len : Q'.length = Q.length := Walk.length_map _ _
  have hQ'int : interiorVerts Q' ⊆ V_H := by
    intro y hy
    have hys : y ∈ Q.support.map (Embedding.induce (G := G) V_H).toHom := by
      have h1 : Q'.support = Q.support.map (Embedding.induce (G := G) V_H).toHom :=
        Walk.support_map _ _
      exact h1 ▸ mem_support_of_mem_interiorVerts hy
    rw [List.mem_map] at hys
    rcases hys with ⟨w, _, rfl⟩
    exact w.2
  have hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q') := by
    rw [isAnticomplete_iff]
    refine ⟨Set.disjoint_left.mpr fun x hxP hxQ ↦ ?_, fun x hxP y hyQ hadj ↦ ?_⟩
    · rw [hPint, Set.mem_singleton_iff] at hxP
      exact hv (hxP ▸ hQ'int hxQ)
    · rw [hPint, Set.mem_singleton_iff] at hxP
      subst hxP
      obtain ⟨_, hys, hyt⟩ :=
        (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hQ').1).mp hyQ
      have hy_in : y ∈ ({u ∈ V_H | G.Adj x u} : Set V) := ⟨hQ'int hyQ, hadj⟩
      rw [huniq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_in
      exact hy_in.elim hys hyt
  have hev := hG.even_length_add_of_isInducedPath hP hQ' (by simp [P]) (by omega)
    (by simp [P]; omega) hanti
  have hodd : Odd (P.length + Q'.length) := by
    rw [show P.length = 2 from rfl, hQ'_len]
    obtain ⟨k, hk⟩ := hQodd
    exact ⟨k + 1, by omega⟩
  exact (Nat.not_odd_iff_even.mpr hev) hodd

private lemma ncard_le_two_of_isClique [Finite V] (hG : IsPentagraph G) {N : Set V}
    (hN : G.IsClique N) : N.ncard ≤ 2 := by
  by_cases hpair : ∀ a ∈ N, ∀ b ∈ N, a = b
  · rcases Set.eq_empty_or_nonempty N with rfl | ⟨a, ha⟩
    · simp
    · have hsub : N ⊆ ({a} : Set V) := fun b hb ↦ Set.mem_singleton_iff.mpr (hpair b hb a ha)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · push Not at hpair
    rcases hpair with ⟨a, ha, b, hb, hab⟩
    have hsub : N ⊆ ({a, b} : Set V) := by
      intro z hz
      rcases hG.eq_or_eq_or_eq_of_isClique hN ha hb hz with h1 | h2 | h3
      · exact absurd h1 hab
      · simp [h2]
      · simp [h3]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_pair hab).le)

private lemma exists_step_out_of_walk {S : Set V} {a b : V} (q : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v : V, u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧ u ∈ q.support ∧ v ∈ q.support := by
  induction q with
  | nil => exact absurd ha hb
  | @cons x y z hxy r ih =>
    by_cases hy : y ∈ S
    · obtain ⟨u, v, hu, hv, huv, hus, hvs⟩ := ih hy hb
      exact ⟨u, v, hu, hv, huv, List.mem_cons_of_mem _ hus, List.mem_cons_of_mem _ hvs⟩
    · exact ⟨x, y, ha, hy, hxy, Walk.start_mem_support _,
        List.mem_cons_of_mem _ r.start_mem_support⟩

private lemma exists_not_adj_neighbors_of_component [Finite V] (hG : IsPentagraph G)
    (hno : ¬ HasCliqueCutset G) {V_H : Set V} (hne : V_H ≠ Set.univ) (hcard : 3 ≤ V_H.ncard) :
    ∃ w₀ : V, ∃ hw₀ : w₀ ∉ V_H, ∃ s₀ t₀ : V,
      s₀ ∈ V_H ∧ t₀ ∈ V_H ∧ s₀ ≠ t₀ ∧ ¬ G.Adj s₀ t₀ ∧
      (∃ a ∈ Subtype.val '' ((G.induce V_Hᶜ).connectedComponentMk ⟨w₀, hw₀⟩).supp,
        G.Adj s₀ a) ∧
      (∃ b ∈ Subtype.val '' ((G.induce V_Hᶜ).connectedComponentMk ⟨w₀, hw₀⟩).supp,
        G.Adj t₀ b) := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ V_H := by
    by_contra! h
    apply hne
    ext x
    simp [h x]
  let C := (G.induce V_Hᶜ).connectedComponentMk ⟨w₀, hw₀⟩
  let S : Set V := Subtype.val '' C.supp
  let N : Set V := {u ∈ V_H | ∃ c ∈ S, G.Adj u c}
  have hnot_cl : ¬ G.IsClique N := by
    intro hN
    have hN2 : N.ncard ≤ 2 := ncard_le_two_of_isClique hG hN
    have hdiff : (V_H \ N).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      have hsub : V_H ⊆ N := Set.sdiff_eq_empty.mp h0
      have hle := Set.ncard_le_ncard hsub N.toFinite
      omega
    obtain ⟨y, hyV, hyN⟩ := hdiff
    obtain ⟨hSsub, hantiS⟩ := isAnticomplete_connectedComponent_compl C
    have hw₀S : w₀ ∈ S := ⟨⟨w₀, hw₀⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    have hw₀N : w₀ ∈ Nᶜ := fun hw ↦ hw₀ hw.1
    have hyN' : y ∈ Nᶜ := hyN
    have hnreach : ¬ (G.induce Nᶜ).Reachable ⟨w₀, hw₀N⟩ ⟨y, hyN'⟩ := by
      rintro ⟨q⟩
      let q' : G.Walk w₀ y := q.map (Embedding.induce Nᶜ).toHom
      have hy_notS : y ∉ S := fun hyS ↦ (hSsub hyS) hyV
      obtain ⟨u, v, huS, hvS, huv, _, hvq⟩ := exists_step_out_of_walk q' hw₀S hy_notS
      have hv_N : v ∈ Nᶜ := by
        have h1 : q'.support = q.support.map (Embedding.induce Nᶜ).toHom := Walk.support_map _ _
        have hvq' : v ∈ q.support.map (Embedding.induce Nᶜ).toHom := h1 ▸ hvq
        rw [List.mem_map] at hvq'
        rcases hvq' with ⟨z, _, rfl⟩
        exact z.2
      by_cases hvV : v ∈ V_H
      · exact hv_N ⟨hvV, u, huS, huv.symm⟩
      · exact (isAnticomplete_iff.mp hantiS).2 huS ⟨hvV, hvS⟩ huv
    have hdisc : ¬ (G.induce Nᶜ).Preconnected := fun hpre ↦
      hnreach (hpre ⟨w₀, hw₀N⟩ ⟨y, hyN'⟩)
    exact hno (hasCliqueCutset_iff.mpr ⟨N, isCliqueCutset_iff.mpr ⟨hN, hdisc⟩⟩)
  rw [SimpleGraph.isClique_iff] at hnot_cl
  unfold Set.Pairwise at hnot_cl
  push Not at hnot_cl
  rcases hnot_cl with ⟨s₀, hs₀, t₀, ht₀, hne₀, hnadj₀⟩
  exact ⟨w₀, hw₀, s₀, t₀, hs₀.1, ht₀.1, hne₀, hnadj₀, hs₀.2, ht₀.2⟩

private lemma adj_start_of_minimal_walk (hG : IsPentagraph G) {V_H : Set V}
    {s t v : V} (hs : s ∈ V_H) (ht : t ∈ V_H) (hv : v ∈ V_H) (hvs_ne : v ≠ s) (hvt_ne : v ≠ t)
    {P : G.Walk s t} (hP : P.IsPath) (hlen : 3 ≤ P.length) (hint : interiorVerts P ⊆ V_Hᶜ)
    (hmin : ∀ (s' t' : V) (P' : G.Walk s' t'),
      s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
      interiorVerts P' ⊆ V_Hᶜ → P.length ≤ P'.length)
    {x : V} (hx : x ∈ interiorVerts P) (hvx : G.Adj v x) : G.Adj v s := by
  classical
  by_contra hvs
  obtain ⟨hxsupp, hxs, hxt⟩ := (mem_interiorVerts_iff_of_isPath hP).mp hx
  let q₁ := P.takeUntil x hxsupp
  let q₂ := P.dropUntil x hxsupp
  have hspec : q₁.append q₂ = P := P.take_spec hxsupp
  have hsum : q₁.length + q₂.length = P.length := by rw [← Walk.length_append, hspec]
  have hq₂pos : 1 ≤ q₂.length := by
    by_contra! h0
    exact hxt (Walk.eq_of_length_eq_zero (by omega : q₂.length = 0))
  let W₁ : G.Walk s v := q₁.concat hvx.symm
  have hW₁int : interiorVerts W₁ ⊆ V_Hᶜ := by
    intro y hy
    rw [mem_interiorVerts_iff, Walk.support_concat, List.tail_append_of_ne_nil
      (Walk.support_ne_nil q₁), List.dropLast_concat] at hy
    have hyq₁ : y ∈ q₁.support := List.mem_of_mem_tail hy
    have hys : y ≠ s := fun heq ↦
      (hP.takeUntil hxsupp).start_notMem_tail_support (by simpa [q₁, heq] using hy)
    have hyt : y ≠ t := by
      intro heq
      have hqt_mem : t ∈ q₂.support.tail := by
        cases hq₂c : q₂ with
        | nil => simp [hq₂c] at hq₂pos
        | cons _ r => simp [Walk.support_cons]
      have hnd := (hspec ▸ hP).support_nodup
      rw [Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 t (heq ▸ hyq₁) t hqt_mem rfl
    exact hint (mem_interiorVerts_of_mem_support_ne hP
      (Walk.support_takeUntil_subset_support P hxsupp hyq₁) hys hyt)
  have hmin₁ := hmin s v W₁ hs hv hvs_ne.symm (fun h ↦ hvs h.symm) hW₁int
  rw [Walk.length_concat] at hmin₁
  have hq₂1 : q₂.length = 1 := by omega
  have hxt_adj : G.Adj x t := Walk.adj_of_length_eq_one hq₂1
  have hnvt : ¬ G.Adj v t := hG.not_adj_of_commonNeighbor hvx hxt_adj
  let W₂ : G.Walk v t := Walk.cons hvx q₂
  have hW₂int : interiorVerts W₂ ⊆ V_Hᶜ := by
    intro y hy
    have hq₂eq : q₂ = Walk.cons hxt_adj Walk.nil := by
      cases hq₂c : q₂ with
      | nil => simp [hq₂c] at hq₂1
      | cons _ r =>
        cases r with
        | nil => rfl
        | cons _ _ => simp [hq₂c] at hq₂1
    have hyx : y = x := by
      simpa [W₂, hq₂eq, mem_interiorVerts_iff] using hy
    exact hyx ▸ hint hx
  have hmin₂ := hmin v t W₂ hv ht hvt_ne hnvt hW₂int
  rw [Walk.length_cons, hq₂1] at hmin₂
  omega

private lemma not_adj_both_ends_of_isInducedPath {s t v : V} {Q : G.Walk s t}
    (hQ : IsInducedPath Q) (hQ3 : 3 ≤ Q.length) (hv : v ∈ interiorVerts Q) :
    ¬ (G.Adj v s ∧ G.Adj v t) := by
  rintro ⟨hvs, hvt⟩
  rw [isInducedPath_iff] at hQ
  obtain ⟨hvsupp, hvs_ne, hvt_ne⟩ := (mem_interiorVerts_iff_of_isPath hQ.1).mp hv
  have hst : s ≠ t := by
    rintro rfl
    cases Q with
    | nil => simp at hQ3
    | cons _ q => exact (List.nodup_cons.mp hQ.1.support_nodup).1 q.end_mem_support
  cases Q with
  | nil => simp at hQ3
  | @cons _ w₁ _ h₁ q =>
    have hed1 : s(s, v) ∈ (Walk.cons h₁ q).edges :=
      hQ.2.mem_edges (Walk.start_mem_support _) hvsupp hvs.symm
    have hvw₁ : v = w₁ := by
      simpa using hQ.1.eq_snd_of_mem_edges hed1
    subst hvw₁
    have hed2 : s(v, t) ∈ (Walk.cons h₁ q).edges :=
      hQ.2.mem_edges hvsupp (Walk.end_mem_support _) hvt
    rw [Walk.edges_cons, List.mem_cons] at hed2
    have hed2_q : s(v, t) ∈ q.edges := hed2.resolve_left fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨hvs', _⟩ | ⟨_, hts⟩
      · exact hvs_ne hvs'
      · exact hst hts.symm
    cases q with
    | nil => simp at hQ3
    | @cons _ w₂ _ h₂ r =>
      have htw₂ : t = w₂ := by
        simpa using hQ.1.of_cons.eq_snd_of_mem_edges hed2_q
      subst htw₂
      cases r with
      | nil => simp at hQ3
      | @cons _ w₃ _ h₃ r' =>
        have hnd := hQ.1.of_cons.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 r'.end_mem_support

end GrowingHelpers

/-! ### 2. The Growing Theorem (`growing`) -/

section GrowingTheorem

/-- **Growing theorem** (`arXiv:2201.11505`, Theorem `growing`, lines 226–265):
If `G` is a finite pentagraph with no clique cutset, and `V_H` is a proper vertex subset of
cardinality at least $3$, then one of three extension configurations holds. -/
theorem IsPentagraph.growing {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPentagraph G) (hno : ¬ HasCliqueCutset G) {V_H : Set V}
    (hne : V_H ≠ Set.univ) (hcard : 3 ≤ V_H.ncard) :
    (∃ v ∉ V_H, 3 ≤ {u ∈ V_H | G.Adj v u}.ncard ∧
      ∀ ⦃x y : V⦄ (hx : x ∈ V_H) (hy : y ∈ V_H), x ≠ y → G.Adj v x → G.Adj v y →
        2 < (G.induce V_H).edist ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (∃ s, ∃ (hs : s ∈ V_H), ∃ t, ∃ (ht : t ∈ V_H), s ≠ t ∧ ¬ G.Adj s t ∧
      ∃ v ∉ V_H, {u ∈ V_H | G.Adj v u} = {s, t} ∧
        2 < (G.induce V_H).edist ⟨s, hs⟩ ⟨t, ht⟩ ∧
        ¬ IsOddLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩) ∨
    ((∀ v ∉ V_H, {u ∈ V_H | G.Adj v u}.ncard ≤ 1) ∧
      ∃ s, ∃ (hs : s ∈ V_H), ∃ t, ∃ (ht : t ∈ V_H),
        s ≠ t ∧ ¬ G.Adj s t ∧ ¬ IsLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩ ∧
        ∃ P : G.Walk s t, IsInducedPath P ∧ 3 ≤ P.length ∧ interiorVerts P ⊆ V_Hᶜ ∧
          ∀ v ∈ V_H, v ≠ s → v ≠ t → (∃ x ∈ interiorVerts P, G.Adj v x) →
            G.Adj v s ∧ G.Adj v t) := by
  classical
  by_cases h3 : ∃ v ∉ V_H, 3 ≤ {u ∈ V_H | G.Adj v u}.ncard
  · rcases h3 with ⟨v, hv, hvc⟩
    exact Or.inl ⟨v, hv, hvc, fun x y hx hy hne' hvx hvy ↦
      two_lt_edist_induce_of_common_not_mem hG hv hx hy hne' hvx hvy⟩
  · push Not at h3
    by_cases h2 : ∃ v ∉ V_H, 2 ≤ {u ∈ V_H | G.Adj v u}.ncard
    · rcases h2 with ⟨v, hv, hvc⟩
      have hcard2 : {u ∈ V_H | G.Adj v u}.ncard = 2 := by
        have := h3 v hv; omega
      obtain ⟨s, t, hst, heq⟩ := Set.ncard_eq_two.mp hcard2
      have hs_mem : s ∈ ({u ∈ V_H | G.Adj v u} : Set V) := by rw [heq]; simp
      have ht_mem : t ∈ ({u ∈ V_H | G.Adj v u} : Set V) := by rw [heq]; simp
      refine Or.inr (Or.inl ⟨s, hs_mem.1, t, ht_mem.1, hst,
        hG.not_adj_of_commonNeighbor hs_mem.2.symm ht_mem.2, v, hv, heq,
        two_lt_edist_induce_of_common_not_mem hG hv hs_mem.1 ht_mem.1 hst hs_mem.2 ht_mem.2,
        not_isOddLinked_of_unique_two_neighbors hG hv hs_mem.1 ht_mem.1 hst
          (hG.not_adj_of_commonNeighbor hs_mem.2.symm ht_mem.2) heq⟩)
    · push Not at h2
      have h1 : ∀ v ∉ V_H, {u ∈ V_H | G.Adj v u}.ncard ≤ 1 := fun v hv ↦
        Nat.lt_succ_iff.mp (h2 v hv)
      obtain ⟨w₀, hw₀, s₀, t₀, hs₀, ht₀, hne₀, hnadj₀, ⟨a, ha, hsa⟩, ⟨b, hb, hbt⟩⟩ :=
        exists_not_adj_neighbors_of_component hG hno hne hcard
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      have hreach : (G.induce V_Hᶜ).Reachable a' b' :=
        ConnectedComponent.exact (ha'.trans hb'.symm)
      obtain ⟨P₀, _, _, hP₀int⟩ := exists_isInducedPath_interior_subset V_Hᶜ hne₀ hnadj₀
        a'.2 b'.2 hsa hbt.symm hreach
      let L : Set ℕ := {n : ℕ | ∃ (s' t' : V) (P' : G.Walk s' t'),
        s' ∈ V_H ∧ t' ∈ V_H ∧ s' ≠ t' ∧ ¬ G.Adj s' t' ∧
        interiorVerts P' ⊆ V_Hᶜ ∧ P'.length = n}
      have hL : L.Nonempty := ⟨P₀.length, s₀, t₀, P₀, hs₀, ht₀, hne₀, hnadj₀, hP₀int, rfl⟩
      obtain ⟨s, t, P₁, hs, ht, hst, hnadj, hP₁int, hlen₁⟩ := Nat.sInf_mem hL
      obtain ⟨P, hP_ind, hP_le, _, hP_sub⟩ := exists_isInducedPath_of_walk P₁
      have hP_int : interiorVerts P ⊆ V_Hᶜ := hP_sub.trans hP₁int
      have hP_min : ∀ (s' t' : V) (P' : G.Walk s' t'),
          s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
          interiorVerts P' ⊆ V_Hᶜ → P.length ≤ P'.length := fun s' t' P' hs' ht' hn' ha' hi' ↦
        (hP_le.trans hlen₁.le).trans (Nat.sInf_le ⟨s', t', P', hs', ht', hn', ha', hi', rfl⟩)
      have hP3 : 3 ≤ P.length := by
        have hP2 := two_le_length_of_isInducedPath_of_not_adj P hst hnadj
        by_contra! hlt
        obtain ⟨x, hxint, hsx, hxt⟩ := interiorVerts_length_two (by omega : P.length = 2)
        have hx_not : x ∉ V_H := hP_int (hxint ▸ Set.mem_singleton x)
        have hsub : ({s, t} : Set V) ⊆ {u ∈ V_H | G.Adj x u} := by
          rintro u (rfl | rfl)
          · exact ⟨hs, hsx.symm⟩
          · exact ⟨ht, hxt⟩
        have h2le : 2 ≤ {u ∈ V_H | G.Adj x u}.ncard :=
          (Set.ncard_pair hst).symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
        have := h1 x hx_not
        omega
      have hP_path : P.IsPath := (isInducedPath_iff.mp hP_ind).1
      have hnbr : ∀ v ∈ V_H, v ≠ s → v ≠ t → (∃ x ∈ interiorVerts P, G.Adj v x) →
          G.Adj v s ∧ G.Adj v t := by
        rintro v hv hvs hvt ⟨x, hx, hvx⟩
        refine ⟨adj_start_of_minimal_walk hG hs ht hv hvs hvt hP_path hP3 hP_int hP_min hx hvx, ?_⟩
        have hPrev_min : ∀ (s' t' : V) (P' : G.Walk s' t'),
            s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
            interiorVerts P' ⊆ V_Hᶜ → P.reverse.length ≤ P'.length := by
          intro s' t' P' hs' ht' hn' ha' hi'
          rw [Walk.length_reverse]
          exact hP_min s' t' P' hs' ht' hn' ha' hi'
        exact adj_start_of_minimal_walk hG ht hs hv hvt hvs hP_path.reverse
          (by simpa using hP3) (by simpa using hP_int) hPrev_min (by simpa using hx) hvx
      have hnlink : ¬ IsLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩ := by
        rw [isLinked_iff]
        rintro ⟨_, _, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
        have hglue : ∀ Q : (G.induce V_H).Walk ⟨s, hs⟩ ⟨t, ht⟩,
            IsInducedPath Q → 3 ≤ Q.length → Even (P.length + Q.length) := by
          intro Q hQ hQ3
          let Q' : G.Walk s t := Q.map (Embedding.induce V_H).toHom
          have hQ' : IsInducedPath Q' := isInducedPath_map_embedding (Embedding.induce V_H) hQ
          have hQ'_len : Q'.length = Q.length := Walk.length_map _ _
          have hQ'3 : 3 ≤ Q'.length := hQ'_len ▸ hQ3
          have hQ'int : interiorVerts Q' ⊆ V_H := by
            intro y hy
            have h1 : Q'.support = Q.support.map (Embedding.induce (G := G) V_H).toHom :=
              Walk.support_map _ _
            have hys : y ∈ Q.support.map (Embedding.induce (G := G) V_H).toHom :=
              h1 ▸ mem_support_of_mem_interiorVerts hy
            rw [List.mem_map] at hys
            rcases hys with ⟨w, _, rfl⟩
            exact w.2
          have hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q') := by
            rw [isAnticomplete_iff]
            refine ⟨Set.disjoint_left.mpr fun z hzP hzQ ↦ hP_int hzP (hQ'int hzQ),
              fun x hxP y hyQ hxy ↦ ?_⟩
            obtain ⟨_, hys, hyt⟩ :=
              (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hQ').1).mp hyQ
            exact not_adj_both_ends_of_isInducedPath hQ' hQ'3 hyQ
              (hnbr y (hQ'int hyQ) hys hyt ⟨x, hxP, hxy.symm⟩)
          have hevQ := hG.even_length_add_of_isInducedPath hP_ind hQ' (by omega)
            (by omega) (by omega) hanti
          rwa [hQ'_len] at hevQ
        have h1e := hglue Q₁ hQ₁ hl₁
        have h2e := hglue Q₂ hQ₂ hl₂
        rw [Nat.even_add] at h1e h2e
        exact (Nat.not_odd_iff_even.mpr (h2e.mp (h1e.mpr hev))) hodd
      exact Or.inr (Or.inr ⟨h1, s, hs, t, ht, hst, hnadj, hnlink, P, hP_ind, hP3, hP_int, hnbr⟩)

end GrowingTheorem

/-! ### 3. Petersen, $\mathcal{P}^0$, and $\mathcal{P}^1$ Characterizations -/

section SmallPetersenTheorems

private lemma iso_of_range_eq_univ' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (huniv : Set.range f = Set.univ) : Nonempty (G ≃g H) := by
  let e : H ≃g G.induce (Set.range f) := f.isoInduceRange
  have hu : (G.induce (Set.range f)) ≃g G := by
    refine ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  exact ⟨(e.trans hu).symm⟩

private lemma isLinked_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} (h : IsLinked G u v) : IsLinked H (e u) (e v) := by
  rw [isLinked_iff] at h ⊢
  rcases h with ⟨hne, hnadj, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
  exact ⟨e.injective.ne hne, fun hadj ↦ hnadj (e.map_adj_iff.mp hadj),
    Q₁.map e.toHom, Q₂.map e.toHom,
    isInducedPath_map_embedding e.toEmbedding hQ₁,
    isInducedPath_map_embedding e.toEmbedding hQ₂,
    by simpa using hl₁, by simpa using hl₂, by simpa using hev, by simpa using hodd⟩

private lemma isOddLinked_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} (h : IsOddLinked G u v) : IsOddLinked H (e u) (e v) := by
  rw [isOddLinked_iff] at h ⊢
  rcases h with ⟨hne, hnadj, Q, hQ, hl, hodd⟩
  exact ⟨e.injective.ne hne, fun hadj ↦ hnadj (e.map_adj_iff.mp hadj), Q.map e.toHom,
    isInducedPath_map_embedding e.toEmbedding hQ, by simpa using hl, by simpa using hodd⟩

private lemma three_le_ncard_range_of_three {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) {a b c : W} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    3 ≤ (Set.range f).ncard := by
  have hsub : ({f a, f b, f c} : Set V) ⊆ Set.range f := by
    rintro x (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  have h3 : ({f a, f b, f c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · exact f.injective.ne hbc
    · simp [f.injective.eq_iff, hab, hac]
  exact h3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma exists_three_of_three_le_ncard {V : Type*} {S : Set V}
    (h : 3 ≤ S.ncard) :
    ∃ x₁ x₂ x₃ : V, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧ x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃ := by
  have hS : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h
  obtain ⟨x₁, hx₁⟩ := hS
  have h2 : 2 ≤ (S \ {x₁}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hx₁]; omega
  have hS2 : (S \ {x₁}).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h2
  obtain ⟨x₂, hx₂, h21⟩ := hS2
  have h21' : x₂ ≠ x₁ := by simpa using h21
  have hx₂' : x₂ ∈ S \ {x₁} := ⟨hx₂, h21⟩
  have h1 : 1 ≤ ((S \ {x₁}) \ {x₂}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hx₂']; omega
  have hS3 : ((S \ {x₁}) \ {x₂}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h1
  obtain ⟨x₃, ⟨hx₃, h31⟩, h32⟩ := hS3
  have h31' : x₃ ≠ x₁ := by simpa using h31
  have h32' : x₃ ≠ x₂ := by simpa using h32
  exact ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h21'.symm, h32'.symm, h31'.symm⟩

private lemma exists_two_of_three_le_ncard {V : Type*} {S : Set V}
    (h : 3 ≤ S.ncard) : ∃ x₁ x₂ : V, x₁ ∈ S ∧ x₂ ∈ S ∧ x₁ ≠ x₂ := by
  obtain ⟨x₁, x₂, _, hx₁, hx₂, _, h12, _⟩ := exists_three_of_three_le_ncard h
  exact ⟨x₁, x₂, hx₁, hx₂, h12⟩

/-- **Theorem `Petersen`** (`arXiv:2201.11505`, lines 268–275):
Every finite pentagraph containing an induced subgraph isomorphic to the Petersen graph is either
isomorphic to the Petersen graph or admits a clique cutset. -/
theorem IsPentagraph.iso_petersenGraph_or_hasCliqueCutset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hsub : Nonempty (petersenGraph ↪g G)) :
    Nonempty (G ≃g petersenGraph) ∨ HasCliqueCutset G := by
  by_cases hcut : HasCliqueCutset G
  · exact Or.inr hcut
  · obtain ⟨f⟩ := hsub
    by_cases huniv : Set.range f = Set.univ
    · exact Or.inl (iso_of_range_eq_univ' f huniv)
    · exfalso
      have hcard : 3 ≤ (Set.range f).ncard := three_le_ncard_range_of_three f
        (by decide : ((0 : Fin 5), false) ≠ ((1 : Fin 5), false))
        (by decide : ((1 : Fin 5), false) ≠ ((2 : Fin 5), false))
        (by decide : ((0 : Fin 5), false) ≠ ((2 : Fin 5), false))
      let e : petersenGraph ≃g G.induce (Set.range f) := f.isoInduceRange
      rcases hG.growing hcut huniv hcard with
        ⟨v, hv, h3, hdist⟩ |
        ⟨s, hs, t, ht, _, _, _, _, _, hdist, _⟩ |
        ⟨_, s, hs, t, ht, _, _, hnlink, _⟩
      · obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_of_three_le_ncard h3
        have hed := hdist hx.1 hy.1 hxy hx.2 hy.2
        rw [← e.symm.edist_eq] at hed
        exact absurd (edist_le_two_petersenGraph _ _) (not_le_of_gt hed)
      · rw [← e.symm.edist_eq] at hdist
        exact absurd (edist_le_two_petersenGraph _ _) (not_le_of_gt hdist)
      · have hne : e.symm ⟨s, hs⟩ ≠ e.symm ⟨t, ht⟩ := by
          intro heq
          have : (⟨s, hs⟩ : Set.range f) = ⟨t, ht⟩ := e.symm.injective heq
          exact ‹s ≠ t› (congrArg Subtype.val this)
        have hnadj : ¬ petersenGraph.Adj (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩) := fun hadj ↦
          ‹¬ G.Adj s t› (e.symm.map_adj_iff.mp hadj)
        have hlink := isLinked_map_iso e (isLinked_petersenGraph hne hnadj)
        simp only [RelIso.apply_symm_apply] at hlink
        exact hnlink hlink

/-- **Theorem `P-0`** (`arXiv:2201.11505`, lines 339–349):
Every finite pentagraph containing an induced subgraph isomorphic to $\mathcal{P}^0$
(`petersenZero`) is either isomorphic to $\mathcal{P}^0$ or admits a clique cutset. -/
theorem IsPentagraph.iso_petersenZero_or_hasCliqueCutset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hsub : Nonempty (petersenZero ↪g G)) :
    Nonempty (G ≃g petersenZero) ∨ HasCliqueCutset G := by
  by_cases hcut : HasCliqueCutset G
  · exact Or.inr hcut
  · obtain ⟨f⟩ := hsub
    by_cases huniv : Set.range f = Set.univ
    · exact Or.inl (iso_of_range_eq_univ' f huniv)
    · exfalso
      have hcard : 3 ≤ (Set.range f).ncard := three_le_ncard_range_of_three f
        (by decide : ((0 : Fin 5), false) ≠ ((1 : Fin 5), false))
        (by decide : ((1 : Fin 5), false) ≠ ((2 : Fin 5), false))
        (by decide : ((0 : Fin 5), false) ≠ ((2 : Fin 5), false))
      let e : petersenZero ≃g G.induce (Set.range f) := f.isoInduceRange
      rcases hG.growing hcut huniv hcard with
        ⟨v, hv, h3, hdist⟩ |
        ⟨s, hs, t, ht, _, _, _, _, _, hdist, hnodd⟩ |
        ⟨_, s, hs, t, ht, _, _, hnlink, _⟩
      · obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23, h13⟩ := exists_three_of_three_le_ncard h3
        have hd12 : 2 < petersenZero.edist (e.symm ⟨x₁, hx₁.1⟩) (e.symm ⟨x₂, hx₂.1⟩) := by
          rw [e.symm.edist_eq]; exact hdist hx₁.1 hx₂.1 h12 hx₁.2 hx₂.2
        have hd23 : 2 < petersenZero.edist (e.symm ⟨x₂, hx₂.1⟩) (e.symm ⟨x₃, hx₃.1⟩) := by
          rw [e.symm.edist_eq]; exact hdist hx₂.1 hx₃.1 h23 hx₂.2 hx₃.2
        have hd31 : 2 < petersenZero.edist (e.symm ⟨x₃, hx₃.1⟩) (e.symm ⟨x₁, hx₁.1⟩) := by
          rw [e.symm.edist_eq]; exact hdist hx₃.1 hx₁.1 h13.symm hx₃.2 hx₁.2
        exact not_three_pairwise_far_petersenZero
          (e.symm ⟨x₁, hx₁.1⟩) (e.symm ⟨x₂, hx₂.1⟩) (e.symm ⟨x₃, hx₃.1⟩)
          (e.symm.injective.ne fun h ↦ h12 (congrArg Subtype.val h))
          (e.symm.injective.ne fun h ↦ h23 (congrArg Subtype.val h))
          (e.symm.injective.ne fun h ↦ h13.symm (congrArg Subtype.val h))
          hd12 hd23 hd31
      · have hed : 2 < petersenZero.edist (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩) := by
          rw [e.symm.edist_eq]; exact hdist
        have hodd := isOddLinked_map_iso e (isOddLinked_of_two_lt_edist_petersenZero hed)
        simp only [RelIso.apply_symm_apply] at hodd
        exact hnodd hodd
      · have hne : e.symm ⟨s, hs⟩ ≠ e.symm ⟨t, ht⟩ :=
          e.symm.injective.ne fun h ↦ ‹s ≠ t› (congrArg Subtype.val h)
        have hnadj : ¬ petersenZero.Adj (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩) := fun hadj ↦
          ‹¬ G.Adj s t› (e.symm.map_adj_iff.mp hadj)
        have hlink := isLinked_map_iso e (isLinked_petersenZero hne hnadj)
        simp only [RelIso.apply_symm_apply] at hlink
        exact hnlink hlink

/-- **Theorem `P-1`** (`arXiv:2201.11505`, lines 421–432):
Every finite pentagraph containing an induced subgraph isomorphic to $\mathcal{P}^1$
(`petersenOne`) is isomorphic to `SimpleGraph.petersenGraph`, `petersenZero`, or `petersenOne`,
or admits a clique cutset. -/
theorem IsPentagraph.iso_petersen_le_one_or_hasCliqueCutset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hsub : Nonempty (petersenOne ↪g G)) :
    Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g petersenZero) ∨
      Nonempty (G ≃g petersenOne) ∨ HasCliqueCutset G := by
  by_cases hcut : HasCliqueCutset G
  · exact Or.inr (Or.inr (Or.inr hcut))
  · obtain ⟨f⟩ := hsub
    by_cases huniv : Set.range f = Set.univ
    · exact Or.inr (Or.inr (Or.inl (iso_of_range_eq_univ' f huniv)))
    · have hcard : 3 ≤ (Set.range f).ncard := three_le_ncard_range_of_three f
        (by decide : (⟨((0 : Fin 5), false), by decide⟩ :
          {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) ≠ ⟨((1 : Fin 5), false), by decide⟩)
        (by decide : (⟨((1 : Fin 5), false), by decide⟩ :
          {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) ≠ ⟨((2 : Fin 5), false), by decide⟩)
        (by decide : (⟨((0 : Fin 5), false), by decide⟩ :
          {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) ≠ ⟨((2 : Fin 5), false), by decide⟩)
      let e : petersenOne ≃g G.induce (Set.range f) := f.isoInduceRange
      have he_val : ∀ x, (e x).1 = f x := fun _ ↦ rfl
      rcases hG.growing hcut huniv hcard with
        ⟨v, hv, h3, hdist⟩ |
        ⟨s, hs, t, ht, _, _, v, hv, hun, hdist, _⟩ |
        ⟨_, s, hs, t, ht, _, _, hnlink, _⟩
      · obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h12, h23, h13⟩ := exists_three_of_three_le_ncard h3
        let x₁ := e.symm ⟨y₁, hy₁.1⟩
        let x₂ := e.symm ⟨y₂, hy₂.1⟩
        let x₃ := e.symm ⟨y₃, hy₃.1⟩
        have hfx₁ : f x₁ = y₁ := by rw [← he_val]; simp [x₁]
        have hfx₂ : f x₂ = y₂ := by rw [← he_val]; simp [x₂]
        have hfx₃ : f x₃ = y₃ := by rw [← he_val]; simp [x₃]
        have h3' : ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
            G.Adj v (f a) ∧ G.Adj v (f b) ∧ G.Adj v (f c) :=
          ⟨x₁, x₂, x₃,
            e.symm.injective.ne fun h ↦ h12 (congrArg Subtype.val h),
            e.symm.injective.ne fun h ↦ h23 (congrArg Subtype.val h),
            e.symm.injective.ne fun h ↦ h13 (congrArg Subtype.val h),
            hfx₁ ▸ hy₁.2, hfx₂ ▸ hy₂.2, hfx₃ ▸ hy₃.2⟩
        have hdist' : ∀ ⦃a b⦄, G.Adj v (f a) → G.Adj v (f b) → a ≠ b →
            2 < petersenOne.edist a b := by
          intro a b hva hvb hab
          rw [← e.edist_eq a b]
          exact hdist (Set.mem_range_self a) (Set.mem_range_self b) (f.injective.ne hab) hva hvb
        rcases hG.iso_petersenGraph_or_hasCliqueCutset
            (embedding_petersenGraph_of_extend_petersenOne f hv h3' hdist') with hP | hc
        · exact Or.inl hP
        · exact absurd hc hcut
      · let s' := e.symm ⟨s, hs⟩
        let t' := e.symm ⟨t, ht⟩
        have hfs : f s' = s := by rw [← he_val]; simp [s']
        have hft : f t' = t := by rw [← he_val]; simp [t']
        have hvs : G.Adj v (f s') := by
          rw [hfs]; have : s ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := by rw [hun]; simp
          exact this.2
        have hvt : G.Adj v (f t') := by
          rw [hft]; have : t ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := by rw [hun]; simp
          exact this.2
        have honly : ∀ x, G.Adj v (f x) → x = s' ∨ x = t' := fun x hx ↦ by
          have hmem : f x ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := ⟨Set.mem_range_self x, hx⟩
          rw [hun, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h
          · exact Or.inl (f.injective (h.trans hfs.symm))
          · exact Or.inr (f.injective (h.trans hft.symm))
        have hdist' : 2 < petersenOne.edist s' t' := by
          rw [← e.edist_eq s' t']
          simpa [s', t'] using hdist
        rcases hG.iso_petersenZero_or_hasCliqueCutset
            (embedding_petersenZero_of_extend_petersenOne f hv hvs hvt honly hdist') with
            hP0 | hc
        · exact Or.inr (Or.inl hP0)
        · exact absurd hc hcut
      · exfalso
        have hne : e.symm ⟨s, hs⟩ ≠ e.symm ⟨t, ht⟩ :=
          e.symm.injective.ne fun h ↦ ‹s ≠ t› (congrArg Subtype.val h)
        have hnadj : ¬ petersenOne.Adj (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩) := fun hadj ↦
          ‹¬ G.Adj s t› (e.symm.map_adj_iff.mp hadj)
        have hlink := isLinked_map_iso e (isLinked_petersenOne hne hnadj)
        simp only [RelIso.apply_symm_apply] at hlink
        exact hnlink hlink

end SmallPetersenTheorems

end Papers.arxiv_2201_11505
