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

public import Papers.arxiv_2207_03623.Corollaries
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Counterexamples and Sharpness Witnesses for Euler Dynamic $H$-Trails

This module formalizes under standard Lean axioms the explicit counterexamples and sharpness
constructions for Euler dynamic `H`-trails, auxiliary graphs `L_n^H(G)` and `L_n(G)`, and vertex
transition graphs `G_u`:

1. **Closed Euler dynamic `H`-trail without closed Euler `H`-trail** (`fig1Graph`, `fig1H`,
   `fig1Color`, `fig1_hasClosedEulerDynamicHTrail`, `fig1_not_exists_isClosedEulerHTrail`): an
   `H`-colored loopless multigraph on four vertices and six edges admitting a closed Euler dynamic
   `H`-trail via parallel lane changes while having odd vertex degrees (`deg(v₁) = 3`) and hence no
   closed Euler `H`-trail.
2. **Hamiltonian `L₂^H(G)` without closed Euler dynamic `H`-trail** (`fig2Graph`, `fig2Color`,
   `fig2_l2H_isHamiltonian`, `fig2_not_hasClosedEulerDynamicHTrail`): an `H`-colored loopless
   multigraph on six vertices and eight edges showing that `n ≥ 3` in the Hamiltonian
   characterization of `L_n^H(G)` cannot be relaxed to `n ≥ 2`.
3. **Insufficiency of spanning complete `k`-partite subgraphs** (`fig4Graph`, `fig4H`, `fig4Color`,
   `fig4_connected`, `fig4_completeKPartite_ne_x4`, `fig4_not_completeMultipartite_x4`,
   `fig4_spanning_completeBipartite_at_x4`, `fig4_exists_matching_criterion`,
   `fig4_not_hasClosedEulerDynamicHTrail`): a connected `H`-colored loopless multigraph where `G_u`
   is complete `k_u`-partite (`k_u ≥ 2`) for all `u ≠ x₄`, `G_{x₄}` is not complete multipartite
   but contains a spanning `K_{1,5}`, and `L₂^H(G)` satisfies `C_{xy}^M = E_{xy}` everywhere, yet
   no closed Euler dynamic `H`-trail exists.
4. **Harary--Nash-Williams isolated-vertex counterexample** (`hnwIsolatedGraph`,
   `hnwIsolatedGraph_l2Graph_isHamiltonian`, `hnwIsolatedGraph_lnGraph_three_isHamiltonian`,
   `hnwIsolatedGraph_not_isSupereulerian`, `hnwIsolatedGraph_not_isSpanningEulerian`): the simple
   graph `K₃ ⊔ K₁` for which `L₂(G)` and `L₃(G)` are Hamiltonian while `G` admits neither a
   spanning circuit nor a spanning Eulerian trail because of its isolated vertex.
5. **Single-vertex edgeless boundary counterexample** (`k1Graph`,
   `k1Graph_not_lnGraph_isHamiltonian`, `k1Graph_partition_and_no_nonempty_matching`,
   `k1Graph_zeroPartite_matching_without_trail`,
   `k1Graph_completeZeroPartite_without_closedEulerHTrail`,
   `k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail`): `K₁` exhibits why `E(G) ≠ ∅`
   (or `2 ≤ k_u`) is needed in HNW (1), matching nonemptiness, complete `k_u`-partite criteria, and
   Kotzig's theorem.

## Main declarations

* `fig1Graph`, `fig1H`, `fig1Color`, `fig1_hasClosedEulerDynamicHTrail`,
  `fig1_not_exists_isClosedEulerHTrail`.
* `fig2Graph`, `fig2Color`, `fig2_l2H_isHamiltonian`, `fig2_not_hasClosedEulerDynamicHTrail`.
* `fig4Graph`, `fig4H`, `fig4Color`, `fig4_connected`, `fig4_completeKPartite_ne_x4`,
  `fig4_not_completeMultipartite_x4`, `fig4_not_completeKPartite_x4`,
  `fig4_spanning_completeBipartite_at_x4`, `fig4_exists_matching_criterion`,
  `fig4_not_hasClosedEulerDynamicHTrail`.
* `hnwIsolatedGraph`, `hnwIsolatedGraph_l2Graph_isHamiltonian`,
  `hnwIsolatedGraph_lnGraph_three_isHamiltonian`, `hnwIsolatedGraph_not_isSupereulerian`,
  `hnwIsolatedGraph_not_isSpanningEulerian`.
* `k1Graph`, `k1Graph_connected`, `k1Graph_hasEulerianCircuit`, `k1Graph_isSpanningEulerian`,
  `k1Graph_not_lnGraph_isHamiltonian`, `k1Graph_not_l2Graph_isHamiltonian`,
  `k1Graph_partition_and_no_nonempty_matching`, `k1Graph_zeroPartite_matching_without_trail`,
  `k1Graph_completeZeroPartite_without_closedEulerHTrail`,
  `k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail`.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`):

* Section 1 (`main.tex:52, 56–63`): `hnwIsolatedGraph`,
  `hnwIsolatedGraph_l2Graph_isHamiltonian`, `hnwIsolatedGraph_lnGraph_three_isHamiltonian`,
  `hnwIsolatedGraph_not_isSupereulerian`, `hnwIsolatedGraph_not_isSpanningEulerian`, and
  `k1Graph_not_lnGraph_isHamiltonian`.
* Section 1 and Section 3 boundary conditions (`main.tex:69–71, 83–85, 546–548, 695–697,
  911–946`): `k1Graph_partition_and_no_nonempty_matching`,
  `k1Graph_zeroPartite_matching_without_trail`,
  `k1Graph_completeZeroPartite_without_closedEulerHTrail`,
  `k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail`.
* Section 2, Figure 1 (, `main.tex:120–235`): `fig1Graph`, `fig1H`,
  `fig1Color`, `fig1_hasClosedEulerDynamicHTrail`, `fig1_not_exists_isClosedEulerHTrail`.
* Section 3, Figure 2 (, `main.tex:432–538`): `fig2Graph`, `fig2Color`,
  `fig2_l2H_isHamiltonian`, `fig2_not_hasClosedEulerDynamicHTrail`.
* Section 3, Figure 4 (, `main.tex:738–888`): `fig4Graph`, `fig4H`,
  `fig4Color`, `fig4_connected`, `fig4_completeKPartite_ne_x4`,
  `fig4_not_completeMultipartite_x4`, `fig4_not_completeKPartite_x4`,
  `fig4_spanning_completeBipartite_at_x4`, `fig4_exists_matching_criterion`,
  `fig4_not_hasClosedEulerDynamicHTrail`.

## Formalization Notes

This module supplies the verified finite witnesses (`hnwIsolatedGraph` and `k1Graph`)
demonstrating the omitted no-isolated-vertex, nonempty-edge-set, and `2 ≤ k_u` boundary
hypotheses recorded in `HararyNashWilliams.lean`, `MatchingCriteria.lean`,
`MultipartiteTrails.lean`, `Corollaries.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph Sym2

/-! ### Finite Multigraph, Cycle, Partition, and Bottleneck Helpers -/

section Helpers

private def mkFinGraph (n m : ℕ) (ends : Fin m → Fin n × Fin n) : Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm _ _ :=
    { symm _ _ h := h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩) }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h2 with ⟨hz, hw⟩ | ⟨hz, hw⟩
    exacts [.inl (hx.trans hz.symm), .inr (hx.trans hw.symm),
      .inr (hx.trans hw.symm), .inl (hx.trans hz.symm)]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(ends e).1, (ends e).2, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private theorem mkFinGraph_loopless {n m : ℕ} {ends : Fin m → Fin n × Fin n}
    (h : ∀ e : Fin m, (ends e).1 ≠ (ends e).2) : (mkFinGraph n m ends).Loopless where
  not_isLoopAt e _ hloop :=
    hloop.elim (fun ⟨hx, hy⟩ ↦ h e (hx.symm.trans hy)) (fun ⟨hx, hy⟩ ↦ h e (hy.symm.trans hx))

private theorem mkFinGraph_inc_iff {n m : ℕ} {ends : Fin m → Fin n × Fin n}
    (e : Fin m) (x : Fin n) :
    (mkFinGraph n m ends).Inc e x ↔ x = (ends e).1 ∨ x = (ends e).2 :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (.inl ∘ And.left) (.inr ∘ And.left),
   fun h ↦ h.elim (fun hx ↦ ⟨(ends e).2, .inl ⟨hx, rfl⟩⟩) (fun hx ↦ ⟨(ends e).1, .inr ⟨hx, rfl⟩⟩)⟩

private theorem isHamiltonian_of_cycleMap {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (k : ℕ) (hcard : Fintype.card V = k + 3) (f : Fin (k + 3) → V)
    (hinj : Function.Injective f) (hadj : ∀ i : Fin (k + 3), G.Adj (f i) (f (i + 1))) :
    G.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  refine ⟨{ toHom := ⟨f, fun {u v} huv ↦ ?_⟩, injective' := hinj }⟩
  rcases SimpleGraph.cycleGraph_adj.mp huv with huv | hvu
  · rw [show u = v + 1 by rw [← huv, add_sub_cancel]]; exact (hadj v).symm
  · rw [show v = u + 1 by rw [← hvu, add_sub_cancel]]; exact hadj u

private theorem exists_step_of_not_zero {Q : ℕ → Prop} :
    ∀ (m : ℕ), ¬ Q 0 → Q m → ∃ t < m, ¬ Q t ∧ Q (t + 1)
  | 0, h0, hm => (h0 hm).elim
  | m + 1, h0, hm => by
    by_cases hqm : Q m
    · obtain ⟨t, ht, hnt, hts⟩ := exists_step_of_not_zero m h0 hqm
      exact ⟨t, Nat.lt_succ_of_lt ht, hnt, hts⟩
    · exact ⟨m, Nat.lt_succ_self m, hqm, hm⟩

private theorem not_nodup_of_cyclic_bottleneck {β : Type*} {l : List β} (hnd : l.Nodup)
    (S : Set β) (b : β)
    (hexit : ∀ (i : ℕ) (hi : i < l.length) (hn : 0 < l.length),
      l[i]'hi ∈ S → l[(i + 1) % l.length]'(Nat.mod_lt _ hn) ∉ S → l[i]'hi = b)
    (henter : ∀ (j : ℕ) (hj : j < l.length) (hn : 0 < l.length),
      l[j]'hj ∉ S → l[(j + 1) % l.length]'(Nat.mod_lt _ hn) ∈ S →
        l[(j + 1) % l.length]'(Nat.mod_lt _ hn) = b)
    {a c : β} (ha : a ∈ l) (haS : a ∈ S) (hab : a ≠ b) (hc : c ∈ l) (hcS : c ∉ S) :
    False := by
  obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha
  obtain ⟨ic, hic, hc_eq⟩ := List.getElem_of_mem hc
  have hn : 0 < l.length := Nat.zero_lt_of_lt hia
  have hne_ac : ia ≠ ic := fun h ↦ hcS (hc_eq ▸ h ▸ ha_eq.symm ▸ haS)
  let m₁ : ℕ := if ic < ia then ia - ic else ia + l.length - ic
  let m₂ : ℕ := if ic < ia then ic + l.length - ia else ic - ia
  have hmod_m₁ : (ic + m₁) % l.length = ia := by
    dsimp [m₁]; split_ifs
    · rw [show ic + (ia - ic) = ia by omega, Nat.mod_eq_of_lt hia]
    · rw [show ic + (ia + l.length - ic) = ia + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hia]
  have hmod_m₂ : (ia + m₂) % l.length = ic := by
    dsimp [m₂]; split_ifs
    · rw [show ia + (ic + l.length - ia) = ic + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hic]
    · rw [show ia + (ic - ia) = ic by omega, Nat.mod_eq_of_lt hic]
  obtain ⟨t₁, ht₁, ht₁_out, ht₁_in⟩ :=
    exists_step_of_not_zero (Q := fun t ↦ l[(ic + t) % l.length]'(Nat.mod_lt _ hn) ∈ S) m₁
      (by simpa [Nat.mod_eq_of_lt hic, hc_eq] using hcS) (by simpa [hmod_m₁, ha_eq] using haS)
  obtain ⟨t₂, ht₂, ht₂_in, ht₂_out⟩ :=
    exists_step_of_not_zero (Q := fun t ↦ l[(ia + t) % l.length]'(Nat.mod_lt _ hn) ∉ S) m₂
      (by simpa [Nat.mod_eq_of_lt hia, ha_eq] using haS) (by simpa [hmod_m₂, hc_eq] using hcS)
  have hj1_eq : ((ic + t₁) % l.length + 1) % l.length = (ic + (t₁ + 1)) % l.length := by
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hb₁ : l[(ic + (t₁ + 1)) % l.length]'(Nat.mod_lt _ hn) = b := by
    simpa [hj1_eq] using henter ((ic + t₁) % l.length) (Nat.mod_lt _ hn) hn ht₁_out
      (by simpa [hj1_eq] using ht₁_in)
  have ht₁_lt : t₁ + 1 < m₁ :=
    lt_of_le_of_ne (Nat.succ_le_of_lt ht₁) fun heq ↦
      hab (ha_eq.symm.trans (by simpa [heq, hmod_m₁] using hb₁))
  have hi1_eq : ((ia + t₂) % l.length + 1) % l.length = (ia + (t₂ + 1)) % l.length := by
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hb₂ : l[(ia + t₂) % l.length]'(Nat.mod_lt _ hn) = b :=
    hexit ((ia + t₂) % l.length) (Nat.mod_lt _ hn) hn
      (not_not.mp ht₂_in) (by simpa [hi1_eq] using ht₂_out)
  have hidx : (ic + (t₁ + 1)) % l.length = (ia + t₂) % l.length :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨(ic + (t₁ + 1)) % l.length, Nat.mod_lt _ hn⟩)
      (a₂ := ⟨(ia + t₂) % l.length, Nat.mod_lt _ hn⟩) (hb₁.trans hb₂.symm))
  change t₁ + 1 < (if ic < ia then ia - ic else ia + l.length - ic) at ht₁_lt
  change t₂ < (if ic < ia then ic + l.length - ia else ic - ia) at ht₂
  split_ifs at ht₁_lt ht₂
  · have h1 : (ic + (t₁ + 1)) % l.length = ic + (t₁ + 1) := Nat.mod_eq_of_lt (by omega)
    by_cases h2lt : ia + t₂ < l.length
    · rw [h1, Nat.mod_eq_of_lt h2lt] at hidx; omega
    · have h2 : (ia + t₂) % l.length = ia + t₂ - l.length := by
        conv_lhs => rw [show ia + t₂ = (ia + t₂ - l.length) + l.length by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hidx; omega
  · have h2 : (ia + t₂) % l.length = ia + t₂ := Nat.mod_eq_of_lt (by omega)
    by_cases h1lt : ic + (t₁ + 1) < l.length
    · rw [Nat.mod_eq_of_lt h1lt, h2] at hidx; omega
    · have h1 : (ic + (t₁ + 1)) % l.length = ic + (t₁ + 1) - l.length := by
        conv_lhs => rw [show ic + (t₁ + 1) = (ic + (t₁ + 1) - l.length) + l.length by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hidx; omega

private theorem dartSeq_dynamicStep_mod {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ}
    {c : E(G) → V(H)} (D : DynamicDartSeq G H c) (i : ℕ) (hi : i < D.darts.length) :
    DynamicStep G H c (D.darts[i]'hi)
      (D.darts[(i + 1) % D.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
  by_cases hlt : i + 1 < D.darts.length
  · have hstep := List.isChain_iff_getElem.mp D.valid.2.2.2.1 i hlt
    have heq : D.darts[i + 1]'hlt =
        D.darts[(i + 1) % D.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    rwa [heq] at hstep
  · have hne : D.darts ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
    have hlast := D.valid.2.2.2.2 hne
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hlast
    have h1 : D.darts[D.darts.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hi) Nat.one_pos) =
        D.darts[i]'hi := by congr 1; omega
    have h2 : D.darts[0]'(Nat.zero_lt_of_lt hi) =
        D.darts[(i + 1) % D.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
      congr 1; rw [show i + 1 = D.darts.length by omega, Nat.mod_self]
    rwa [h1, h2] at hlast

private theorem not_hasClosedEulerDynamicHTrail_of_bottleneck {α β γ δ : Type*}
    {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)} (S : Set β) (b a eOut : β)
    (haE : a ∈ E(G)) (haS : a ∈ S) (hab : a ≠ b) (heE : eOut ∈ E(G)) (heS : eOut ∉ S)
    (hstep_bot : ∀ {e₁ e₂ : β} (h₁ : e₁ ∈ E(G)) (h₂ : e₂ ∈ E(G)),
      ((∃ u v : α, G.IsLink e₁ u v ∧ G.IsLink e₂ u v) ∨
        ∃ u : α, G.Inc e₁ u ∧ G.Inc e₂ u ∧ H.Adj (c ⟨e₁, h₁⟩).1 (c ⟨e₂, h₂⟩).1) →
      (e₁ ∈ S → e₂ ∉ S → e₁ = b) ∧ (e₁ ∉ S → e₂ ∈ S → e₂ = b)) :
    ¬ HasClosedEulerDynamicHTrail G H c := by
  rintro ⟨W, hWeu, hWcl⟩
  let D := toDartSeq W hWeu.1 hWcl
  have hDeu := (toDartSeq_isEuler_iff W hWeu.1 hWcl).mpr hWeu
  have hlen : D.edges.length = D.darts.length := by simp [DynamicDartSeq.edges_def]
  have hrel_at (k : ℕ) (hk : k < D.darts.length) :
      let hk1 := Nat.mod_lt (k + 1) (Nat.zero_lt_of_lt hk)
      let hl₁ := D.valid.2.2.1 _ (List.getElem_mem hk)
      let hl₂ := D.valid.2.2.1 _ (List.getElem_mem hk1)
      ((D.darts[k]'hk).2.2 ∈ S → (D.darts[(k + 1) % D.darts.length]'hk1).2.2 ∉ S →
        (D.darts[k]'hk).2.2 = b) ∧
      ((D.darts[k]'hk).2.2 ∉ S → (D.darts[(k + 1) % D.darts.length]'hk1).2.2 ∈ S →
        (D.darts[(k + 1) % D.darts.length]'hk1).2.2 = b) := by
    have hk1 := Nat.mod_lt (k + 1) (Nat.zero_lt_of_lt hk)
    have hl₁ := D.valid.2.2.1 _ (List.getElem_mem hk)
    have hl₂ := D.valid.2.2.1 _ (List.getElem_mem hk1)
    refine hstep_bot hl₁.edge_mem hl₂.edge_mem ?_
    rcases (dynamicStep_def _ _).mp (dartSeq_dynamicStep_mod D k hk) with ⟨h1, h2⟩ | ⟨h1, hadj⟩
    · exact .inl ⟨_, _, hl₁, h1 ▸ h2 ▸ hl₂⟩
    · exact .inr ⟨_, h1 ▸ hl₁.inc_right, hl₂.inc_left, hadj hl₁.edge_mem hl₂.edge_mem⟩
  refine not_nodup_of_cyclic_bottleneck (l := D.edges) D.valid.2.1 S b
    (fun i hi hn hiS hiOut ↦ ?_) (fun j hj hn hjOut hjS ↦ ?_)
    (hDeu a haE) haS hab (hDeu eOut heE) heS
  · have hi' : i < D.darts.length := hlen ▸ hi
    have he₁ : D.edges[i]'hi = (D.darts[i]'hi').2.2 := by simp [DynamicDartSeq.edges_def]
    have he₂ : D.edges[(i + 1) % D.edges.length]'(Nat.mod_lt _ hn) =
        (D.darts[(i + 1) % D.darts.length]'(Nat.mod_lt _ (hlen ▸ hn))).2.2 := by
      simp [DynamicDartSeq.edges_def]
    rw [he₁] at hiS ⊢; rw [he₂] at hiOut
    exact (hrel_at i hi').1 hiS hiOut
  · have hj' : j < D.darts.length := hlen ▸ hj
    have he₁ : D.edges[j]'hj = (D.darts[j]'hj').2.2 := by simp [DynamicDartSeq.edges_def]
    have he₂ : D.edges[(j + 1) % D.edges.length]'(Nat.mod_lt _ hn) =
        (D.darts[(j + 1) % D.darts.length]'(Nat.mod_lt _ (hlen ▸ hn))).2.2 := by
      simp [DynamicDartSeq.edges_def]
    rw [he₁] at hjOut; rw [he₂] at hjS ⊢
    exact (hrel_at j hj').2 hjOut hjS

private theorem isCompleteKPartite_of_fiber {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (idx : V → Fin k) (hsurj : ∀ i : Fin k, ∃ v : V, idx v = i)
    (hadj : ∀ u v : V, G.Adj u v ↔ idx u ≠ idx v) :
    IsCompleteKPartite G k :=
  ⟨fun i ↦ {v : V | idx v = i}, hsurj,
   fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hvi hvj ↦ hij (hvi.symm.trans hvj),
   Set.ext fun _ ↦ by simp,
   fun u v ↦ (hadj u v).trans ⟨fun hne ↦ ⟨idx u, idx v, hne, rfl, rfl⟩,
     fun ⟨_, _, hne, hu, hv⟩ ↦ hu.symm ▸ hv.symm ▸ hne⟩⟩

end Helpers

/-! ### Closed Euler Dynamic `H`-Trail Without Closed Euler `H`-Trail (Figure 1) -/

section Figure1

private def fig1Ends : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 2) | 3 => (2, 3) | 4 => (1, 3) | 5 => (1, 3)

/-- Loopless multigraph on four vertices `Fin 4` and six edges `Fin 6` with parallel edge pairs
on `{0, 2}` and `{1, 3}` and single edges on `{0, 1}` and `{2, 3}`. -/
def fig1Graph : Graph (Fin 4) (Fin 6) := mkFinGraph 4 6 fig1Ends

/-- The vertex set of `fig1Graph` is `Set.univ`. -/
@[simp] theorem vertexSet_fig1Graph : V(fig1Graph) = Set.univ := by rfl

/-- The edge set of `fig1Graph` is `Set.univ`. -/
@[simp] theorem edgeSet_fig1Graph : E(fig1Graph) = Set.univ := by rfl

/-- Edge-link characterization for `fig1Graph`. -/
@[simp] theorem fig1Graph_isLink (e : Fin 6) (x y : Fin 4) :
    fig1Graph.IsLink e x y ↔ s(x, y) = match e with
      | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 2)
      | 3 => s(2, 3) | 4 => s(1, 3) | 5 => s(1, 3) := by
  change ((x = (fig1Ends e).1 ∧ y = (fig1Ends e).2) ∨
    (x = (fig1Ends e).2 ∧ y = (fig1Ends e).1)) ↔ _
  revert e x y; decide

/-- `fig1Graph` is loopless. -/
instance instLooplessFig1Graph : fig1Graph.Loopless := by exact mkFinGraph_loopless (by decide)

/-- Computable `Fintype` instance on `E(fig1Graph)`. -/
instance instFintypeEdgeSetFig1Graph : Fintype E(fig1Graph) :=
  Fintype.ofEquiv (Fin 6) ⟨fun e ↦ ⟨e, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩

private def fig1HEnds : Fin 2 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (1, 1)

/-- Two-color pattern graph on `Fin 2` consisting of two disjoint loops (`0` blue, `1` red). -/
def fig1H : Graph (Fin 2) (Fin 2) := mkFinGraph 2 2 fig1HEnds

/-- The vertex set of `fig1H` is `Set.univ`. -/
@[simp] theorem vertexSet_fig1H : V(fig1H) = Set.univ := by rfl

/-- The edge set of `fig1H` is `Set.univ`. -/
@[simp] theorem edgeSet_fig1H : E(fig1H) = Set.univ := by rfl

/-- Edge-link characterization for `fig1H`. -/
@[simp] theorem fig1H_isLink (e x y : Fin 2) :
    fig1H.IsLink e x y ↔ x = e ∧ y = e := by
  change ((x = (fig1HEnds e).1 ∧ y = (fig1HEnds e).2) ∨
    (x = (fig1HEnds e).2 ∧ y = (fig1HEnds e).1)) ↔ _
  revert e x y; decide

/-- Two colors in `fig1H` are adjacent if and only if they are equal. -/
@[simp] theorem fig1H_adj (a b : Fin 2) : fig1H.Adj a b ↔ a = b := by
  refine ⟨fun ⟨e, h⟩ ↦ ?_, fun h ↦ ⟨a, by rw [fig1H_isLink]; exact ⟨rfl, h.symm⟩⟩⟩
  rw [fig1H_isLink] at h; exact h.1.trans h.2.symm

private def fig1ColorRaw : Fin 6 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0

/-- Edge coloring of `fig1Graph` by `fig1H`, assigning blue (`0`) to edges `0, 1, 5` and red (`1`)
to edges `2, 3, 4`. -/
def fig1Color (e : E(fig1Graph)) : V(fig1H) := ⟨fig1ColorRaw e.1, trivial⟩

/-- Color value assigned by `fig1Color` to each edge of `fig1Graph`. -/
@[simp] theorem fig1Color_val (e : E(fig1Graph)) :
    (fig1Color e).1 = match e.1 with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 := by
  change fig1ColorRaw e.1 = _; generalize e.1 = k; revert k; decide

/-- `fig1Graph` admits a closed Euler dynamic `fig1H`-trail with respect to `fig1Color`, realized
by the four-block sequence `([0], [5, 4], [3], [2, 1])`. -/
theorem fig1_hasClosedEulerDynamicHTrail :
    HasClosedEulerDynamicHTrail fig1Graph fig1H fig1Color := by
  let b₀ : ParallelBlock fig1Graph :=
    { fst := 0, snd := 1, edges := [0], edges_ne_nil := by simp
      isLink_mem := fun e he ↦ by rw [fig1Graph_isLink]; revert e he; decide }
  let b₁ : ParallelBlock fig1Graph :=
    { fst := 1, snd := 3, edges := [5, 4], edges_ne_nil := by simp
      isLink_mem := fun e he ↦ by rw [fig1Graph_isLink]; revert e he; decide }
  let b₂ : ParallelBlock fig1Graph :=
    { fst := 3, snd := 2, edges := [3], edges_ne_nil := by simp
      isLink_mem := fun e he ↦ by rw [fig1Graph_isLink]; revert e he; decide }
  let b₃ : ParallelBlock fig1Graph :=
    { fst := 2, snd := 0, edges := [2, 1], edges_ne_nil := by simp
      isLink_mem := fun e he ↦ by rw [fig1Graph_isLink]; revert e he; decide }
  let P : DynamicHWalk fig1Graph fig1H fig1Color :=
    { blocks := [b₀, b₁, b₂, b₃], blocks_ne_nil := by simp
      chain_adj := by
        simp [b₀, b₁, b₂, b₃, ParallelBlock.headEdge_def, ParallelBlock.lastEdge_def] }
  have hP_edges : P.edges = [0, 5, 4, 3, 2, 1] := rfl
  refine ⟨P, ?_, ?_⟩
  · rw [DynamicHWalk.isEuler_def, DynamicHWalk.isTrail_def, hP_edges]
    refine ⟨by decide, fun e he ↦ ?_⟩
    clear P b₀ b₁ b₂ b₃ hP_edges he; revert e; decide
  · rw [DynamicHWalk.isClosed_def, hP_edges]
    refine ⟨by decide, Or.inl ⟨rfl, fun _ _ ↦ ?_⟩⟩
    simp [P, b₀, b₃, DynamicHWalk.lastEdge_def, DynamicHWalk.firstEdge_def,
      DynamicHWalk.lastBlock_def, DynamicHWalk.headBlock_def,
      ParallelBlock.lastEdge_def, ParallelBlock.headEdge_def]

/-- `fig1Graph` admits no closed Euler `fig1H`-trail, because vertex `0` has odd degree `3`. -/
theorem fig1_not_exists_isClosedEulerHTrail :
    ¬ ∃ u ∈ V(fig1Graph), ∃ p : fig1Graph.Walk u u,
      IsClosedEulerHTrail fig1Graph fig1H fig1Color p := by
  rintro ⟨u, hu, p, hp⟩
  have _ : Finite V(fig1Graph) := Set.toFinite _
  have heul : fig1Graph.HasEulerianCircuit :=
    fig1Graph.hasEulerianCircuit_def.mpr ⟨u, hu, p, ((isClosedEulerHTrail_def p).mp hp).1⟩
  have heven : Even (fig1Graph.degree 0) :=
    (fig1Graph.isEven_def.mp (fig1Graph.hasEulerianCircuit_iff.mp heul).2.2 0 trivial).2
  have hdeg0 : fig1Graph.degree 0 = 3 := by
    rw [fig1Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : fig1Graph.incidenceSet 0 = ({0, 1, 2} : Finset (Fin 6)) := by
      ext e; simp only [Graph.mem_incidenceSet, fig1Graph, mkFinGraph_inc_iff, Finset.mem_coe]
      revert e; decide
    rw [hinc, Set.ncard_coe_finset]; decide
  rw [hdeg0] at heven
  exact absurd heven (by decide)

end Figure1

/-! ### Hamiltonian `L₂^H(G)` Without Closed Euler Dynamic `H`-Trail (Figure 2) -/

section Figure2

private def fig2Ends : Fin 8 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 3) | 2 => (3, 4) | 3 => (1, 4)
  | 4 => (1, 4) | 5 => (1, 2) | 6 => (2, 5) | 7 => (4, 5)

/-- Loopless multigraph on six vertices `Fin 6` and eight edges `Fin 8` with a single parallel
pair `{3, 4}` between vertices `1` and `4`. -/
def fig2Graph : Graph (Fin 6) (Fin 8) := mkFinGraph 6 8 fig2Ends

/-- The vertex set of `fig2Graph` is `Set.univ`. -/
@[simp] theorem vertexSet_fig2Graph : V(fig2Graph) = Set.univ := by rfl

/-- The edge set of `fig2Graph` is `Set.univ`. -/
@[simp] theorem edgeSet_fig2Graph : E(fig2Graph) = Set.univ := by rfl

/-- Edge-link characterization for `fig2Graph`. -/
@[simp] theorem fig2Graph_isLink (e : Fin 8) (x y : Fin 6) :
    fig2Graph.IsLink e x y ↔ s(x, y) = match e with
      | 0 => s(0, 1) | 1 => s(0, 3) | 2 => s(3, 4) | 3 => s(1, 4)
      | 4 => s(1, 4) | 5 => s(1, 2) | 6 => s(2, 5) | 7 => s(4, 5) := by
  change ((x = (fig2Ends e).1 ∧ y = (fig2Ends e).2) ∨
    (x = (fig2Ends e).2 ∧ y = (fig2Ends e).1)) ↔ _
  revert e x y; decide

/-- `fig2Graph` is loopless. -/
instance instLooplessFig2Graph : fig2Graph.Loopless := by exact mkFinGraph_loopless (by decide)

/-- Computable `Fintype` instance on `E(fig2Graph)`. -/
instance instFintypeEdgeSetFig2Graph : Fintype E(fig2Graph) :=
  Fintype.ofEquiv (Fin 8) ⟨fun e ↦ ⟨e, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩

private def fig2ColorRaw : Fin 8 → Fin 2
  | 0 | 1 | 2 | 3 => 1
  | 4 | 5 | 6 | 7 => 0

/-- Edge coloring of `fig2Graph` by `fig1H`, assigning red (`1`) to edges `0, 1, 2, 3` and blue
(`0`) to edges `4, 5, 6, 7`. -/
def fig2Color (e : E(fig2Graph)) : V(fig1H) := ⟨fig2ColorRaw e.1, trivial⟩

/-- Color value assigned by `fig2Color` to each edge of `fig2Graph`. -/
@[simp] theorem fig2Color_val (e : E(fig2Graph)) :
    (fig2Color e).1 = match e.1 with
      | 0 | 1 | 2 | 3 => 1
      | 4 | 5 | 6 | 7 => 0 := by
  change fig2ColorRaw e.1 = _; generalize e.1 = k; revert k; decide

private def fig2CyclePairs (i : Fin 16) : Fin 6 × Fin 8 :=
  match i.1 with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (3, 1) | 3 => (3, 2)
  | 4 => (4, 2) | 5 => (4, 3) | 6 => (1, 4) | 7 => (1, 5)
  | 8 => (2, 5) | 9 => (2, 6) | 10 => (5, 6) | 11 => (5, 7)
  | 12 => (4, 7) | 13 => (4, 4) | 14 => (1, 3) | _ => (1, 0)

private theorem fig2CyclePairs_inc (i : Fin 16) :
    fig2Graph.Inc (fig2CyclePairs i).2 (fig2CyclePairs i).1 := by
  rw [fig2Graph, mkFinGraph_inc_iff]; revert i; decide

/-- The auxiliary simple graph `L₂^H(G)` of `fig2Graph` is Hamiltonian. -/
theorem fig2_l2H_isHamiltonian : (L2H fig2Graph fig1H fig2Color).IsHamiltonian := by
  have hcardE : Nat.card E(fig2Graph) = 8 := by
    rw [Nat.card_eq_fintype_card, instFintypeEdgeSetFig2Graph, Fintype.ofEquiv_card,
      Fintype.card_fin]
  have hcard : Fintype.card (L2Vert fig2Graph) = 16 := by
    rw [← Nat.card_eq_fintype_card, card_l2Vert, hcardE]
  let f : Fin 16 → L2Vert fig2Graph :=
    fun i ↦ ⟨(fig2CyclePairs i).1, (fig2CyclePairs i).2, fig2CyclePairs_inc i⟩
  have hinj : Function.Injective f := by
    refine Function.Injective.of_comp (f := fun v : L2Vert fig2Graph ↦ (v.fst, v.edge)) ?_
    intro i j hij; change fig2CyclePairs i = fig2CyclePairs j at hij; revert i j hij; decide
  refine isHamiltonian_of_cycleMap 13 hcard f hinj fun i ↦ ?_
  rw [l2H_adj]
  have hstep : ((fig2CyclePairs i).1 = (fig2CyclePairs (i + 1)).1 ∧
      (fig2CyclePairs i).2 ≠ (fig2CyclePairs (i + 1)).2 ∧
      fig2ColorRaw (fig2CyclePairs i).2 = fig2ColorRaw (fig2CyclePairs (i + 1)).2) ∨
      ((fig2CyclePairs i).1 ≠ (fig2CyclePairs (i + 1)).1 ∧
        fig2Ends (fig2CyclePairs i).2 = fig2Ends (fig2CyclePairs (i + 1)).2) := by
    revert i; decide
  rcases hstep with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2, fig1H_adj _ _ |>.mpr h3⟩
  · exact .inr ⟨h1, (fig2Ends (fig2CyclePairs i).2).1, (fig2Ends (fig2CyclePairs i).2).2,
      .inl ⟨rfl, rfl⟩, .inl ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩⟩

/-- Despite `L₂^H(G)` being Hamiltonian, `fig2Graph` admits no closed Euler dynamic `fig1H`-trail
with respect to `fig2Color`. -/
theorem fig2_not_hasClosedEulerDynamicHTrail :
    ¬ HasClosedEulerDynamicHTrail fig2Graph fig1H fig2Color := by
  refine not_hasClosedEulerDynamicHTrail_of_bottleneck
    (↑({0, 1, 2, 3} : Finset (Fin 8))) 3 0 4 trivial (by simp) (by decide) trivial (by simp)
    fun {e₁ e₂} h₁ h₂ hrel ↦ ?_
  simp only [fig2Graph, mkFinGraph_inc_iff, fig1H_adj, Finset.mem_coe] at hrel ⊢
  dsimp [mkFinGraph, fig2Color] at hrel
  clear h₁ h₂; revert e₁ e₂ hrel; decide

end Figure2

/-! ### Spanning Complete `k`-Partite Subgraph Counterexample (Figure 4) -/

section Figure4

private def fig4Ends : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 3) | 2 => (0, 3) | 3 => (0, 2) | 4 => (2, 3)
  | 5 => (1, 3) | 6 => (3, 4) | 7 => (3, 5) | 8 => (4, 5)

/-- Connected loopless multigraph on six vertices `Fin 6` and nine edges `Fin 9` with a parallel
edge pair `{1, 2}` between vertices `0` and `3`. -/
def fig4Graph : Graph (Fin 6) (Fin 9) := mkFinGraph 6 9 fig4Ends

/-- The vertex set of `fig4Graph` is `Set.univ`. -/
@[simp] theorem vertexSet_fig4Graph : V(fig4Graph) = Set.univ := by rfl

/-- The edge set of `fig4Graph` is `Set.univ`. -/
@[simp] theorem edgeSet_fig4Graph : E(fig4Graph) = Set.univ := by rfl

/-- Edge-link characterization for `fig4Graph`. -/
@[simp] theorem fig4Graph_isLink (e : Fin 9) (x y : Fin 6) :
    fig4Graph.IsLink e x y ↔ s(x, y) = match e with
      | 0 => s(0, 1) | 1 => s(0, 3) | 2 => s(0, 3) | 3 => s(0, 2) | 4 => s(2, 3)
      | 5 => s(1, 3) | 6 => s(3, 4) | 7 => s(3, 5) | 8 => s(4, 5) := by
  change ((x = (fig4Ends e).1 ∧ y = (fig4Ends e).2) ∨
    (x = (fig4Ends e).2 ∧ y = (fig4Ends e).1)) ↔ _
  revert e x y; decide

/-- `fig4Graph` is loopless. -/
instance instLooplessFig4Graph : fig4Graph.Loopless := by exact mkFinGraph_loopless (by decide)

/-- Computable `Fintype` instance on `E(fig4Graph)`. -/
instance instFintypeEdgeSetFig4Graph : Fintype E(fig4Graph) :=
  Fintype.ofEquiv (Fin 9) ⟨fun e ↦ ⟨e, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩

private def fig4HEnds : Fin 6 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2) | 5 => (3, 4)

/-- Five-color loopless pattern graph on `Fin 5` formed by two triangles `{0, 1, 2}` and
`{0, 3, 4}` sharing universal color `0`. -/
def fig4H : Graph (Fin 5) (Fin 6) := mkFinGraph 5 6 fig4HEnds

/-- The vertex set of `fig4H` is `Set.univ`. -/
@[simp] theorem vertexSet_fig4H : V(fig4H) = Set.univ := by rfl

/-- The edge set of `fig4H` is `Set.univ`. -/
@[simp] theorem edgeSet_fig4H : E(fig4H) = Set.univ := by rfl

/-- Edge-link characterization for `fig4H`. -/
@[simp] theorem fig4H_isLink (e : Fin 6) (x y : Fin 5) :
    fig4H.IsLink e x y ↔ s(x, y) = match e with
      | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 3)
      | 3 => s(0, 4) | 4 => s(1, 2) | 5 => s(3, 4) := by
  change ((x = (fig4HEnds e).1 ∧ y = (fig4HEnds e).2) ∨
    (x = (fig4HEnds e).2 ∧ y = (fig4HEnds e).1)) ↔ _
  revert e x y; decide

/-- `fig4H` is loopless. -/
instance instLooplessFig4H : fig4H.Loopless := by exact mkFinGraph_loopless (by decide)

private theorem fig4H_adj_iff_decide (a b : Fin 5) :
    fig4H.Adj a b ↔ ∃ e : Fin 6,
      (a = (fig4HEnds e).1 ∧ b = (fig4HEnds e).2) ∨
        (a = (fig4HEnds e).2 ∧ b = (fig4HEnds e).1) := Iff.rfl

private def fig4ColorRaw : Fin 9 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 2
  | 5 => 0 | 6 => 4 | 7 => 3 | 8 => 0

/-- Edge coloring of `fig4Graph` by the five colors of `fig4H`. -/
def fig4Color (e : E(fig4Graph)) : V(fig4H) := ⟨fig4ColorRaw e.1, trivial⟩

/-- Color value assigned by `fig4Color` to each edge of `fig4Graph`. -/
@[simp] theorem fig4Color_val (e : E(fig4Graph)) :
    (fig4Color e).1 = match e.1 with
      | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 2
      | 5 => 0 | 6 => 4 | 7 => 3 | 8 => 0 := by
  change fig4ColorRaw e.1 = _; generalize e.1 = k; revert k; decide

/-- `fig4Graph` is connected. -/
theorem fig4_connected : fig4Graph.Connected := by
  rw [connected_iff_forall_reachable]
  have h03 : fig4Graph.Reachable 0 3 := IsLink.reachable (e := 1) (.inl ⟨rfl, rfl⟩)
  have hreach0 : ∀ z : Fin 6, fig4Graph.Reachable 0 z
    | ⟨0, _⟩ => Reachable.refl trivial
    | ⟨1, _⟩ => IsLink.reachable (e := 0) (.inl ⟨rfl, rfl⟩)
    | ⟨2, _⟩ => IsLink.reachable (e := 3) (.inl ⟨rfl, rfl⟩)
    | ⟨3, _⟩ => h03
    | ⟨4, _⟩ => h03.trans (IsLink.reachable (e := 6) (.inl ⟨rfl, rfl⟩))
    | ⟨5, _⟩ => h03.trans (IsLink.reachable (e := 7) (.inl ⟨rfl, rfl⟩))
  exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

private theorem fig4_inc_iff (u : Fin 6) (e : Fin 9) :
    e ∈ fig4Graph.incidenceSet u ↔ u = (fig4Ends e).1 ∨ u = (fig4Ends e).2 :=
  mkFinGraph_inc_iff e u

private theorem fig4_transitionGraph_adj_iff (u : Fin 6) (e g : fig4Graph.incidenceSet u) :
    (transitionGraph fig4Graph fig4H fig4Color u).Adj e g ↔
      e.1 ≠ g.1 ∧ ∃ d : Fin 6,
        (fig4ColorRaw e.1 = (fig4HEnds d).1 ∧ fig4ColorRaw g.1 = (fig4HEnds d).2) ∨
          (fig4ColorRaw e.1 = (fig4HEnds d).2 ∧ fig4ColorRaw g.1 = (fig4HEnds d).1) := by
  rw [transitionGraph_adj, fig4H_adj_iff_decide]
  exact and_congr_left' (not_congr Subtype.ext_iff)

private theorem fig4_completeKPartite_at (u : Fin 6) (k : ℕ) (f : Fin 9 → Fin k)
    (hsurj : ∀ i : Fin k, ∃ e : fig4Graph.incidenceSet u, f e.1 = i)
    (hadj : ∀ e g : Fin 9, (u = (fig4Ends e).1 ∨ u = (fig4Ends e).2) →
      (u = (fig4Ends g).1 ∨ u = (fig4Ends g).2) →
      ((e ≠ g ∧ ∃ d : Fin 6,
        (fig4ColorRaw e = (fig4HEnds d).1 ∧ fig4ColorRaw g = (fig4HEnds d).2) ∨
          (fig4ColorRaw e = (fig4HEnds d).2 ∧ fig4ColorRaw g = (fig4HEnds d).1)) ↔ f e ≠ f g)) :
    IsCompleteKPartite (transitionGraph fig4Graph fig4H fig4Color u) k :=
  isCompleteKPartite_of_fiber (fun e ↦ f e.1) hsurj fun ⟨e, he⟩ ⟨g, hg⟩ ↦
    (fig4_transitionGraph_adj_iff u ⟨e, he⟩ ⟨g, hg⟩).trans
      (hadj e g ((fig4_inc_iff u e).mp he) ((fig4_inc_iff u g).mp hg))

/-- Every vertex transition graph `G_u` of `fig4Graph` with `u ≠ 3` is complete `k_u`-partite for
some `k_u ≥ 2` (`K_{1,2,1}` at `u = 0` and `K_{1,1}` at `u ∈ {1, 2, 4, 5}`). -/
theorem fig4_completeKPartite_ne_x4 :
    ∀ u ∈ V(fig4Graph), u ≠ 3 →
      ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph fig4Graph fig4H fig4Color u) k := by
  intro u _ hu3
  fin_cases u
  · refine ⟨3, by decide, fig4_completeKPartite_at 0 3
      (fun | 3 => 0 | 0 | 2 => 1 | _ => 2) ?_ (by decide)⟩
    intro i; fin_cases i
    · exact ⟨⟨3, 2, .inl ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨0, 1, .inl ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨1, 3, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · refine ⟨2, by decide, fig4_completeKPartite_at 1 2
      (fun e ↦ if e = 0 then 0 else 1) ?_ (by decide)⟩
    intro i; fin_cases i
    · exact ⟨⟨0, 0, .inr ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨5, 3, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · refine ⟨2, by decide, fig4_completeKPartite_at 2 2
      (fun e ↦ if e = 3 then 0 else 1) ?_ (by decide)⟩
    intro i; fin_cases i
    · exact ⟨⟨3, 0, .inr ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨4, 3, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · exact (hu3 rfl).elim
  · refine ⟨2, by decide, fig4_completeKPartite_at 4 2
      (fun e ↦ if e = 6 then 0 else 1) ?_ (by decide)⟩
    intro i; fin_cases i
    · exact ⟨⟨6, 3, .inr ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨8, 5, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · refine ⟨2, by decide, fig4_completeKPartite_at 5 2
      (fun e ↦ if e = 7 then 0 else 1) ?_ (by decide)⟩
    intro i; fin_cases i
    · exact ⟨⟨7, 3, .inr ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨8, 4, .inr ⟨rfl, rfl⟩⟩, rfl⟩

/-- The transition graph `G₃` of `fig4Graph` at vertex `3` is not complete multipartite, because
edge `6` is non-adjacent to both adjacent incident edges `1` and `2`. -/
theorem fig4_not_completeMultipartite_x4 :
    ¬ (transitionGraph fig4Graph fig4H fig4Color 3).IsCompleteMultipartite := by
  rw [SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
  refine ⟨⟨6, 4, .inl ⟨rfl, rfl⟩⟩, ⟨1, 0, .inr ⟨rfl, rfl⟩⟩, ⟨2, 0, .inr ⟨rfl, rfl⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [fig4_transitionGraph_adj_iff]; decide
  · rw [fig4_transitionGraph_adj_iff]; decide
  · rw [fig4_transitionGraph_adj_iff]; decide

/-- For every `k : ℕ`, the transition graph `G₃` of `fig4Graph` at vertex `3` is not complete
`k`-partite. -/
theorem fig4_not_completeKPartite_x4 (k : ℕ) :
    ¬ IsCompleteKPartite (transitionGraph fig4Graph fig4H fig4Color 3) k := by
  exact fun h ↦ fig4_not_completeMultipartite_x4 h.isCompleteMultipartite

/-- The transition graph `G₃` of `fig4Graph` at vertex `3` contains a spanning complete bipartite
subgraph `K_{1,5}` centered at incident edge `5`. -/
theorem fig4_spanning_completeBipartite_at_x4 :
    ∃ Hsub ≤ transitionGraph fig4Graph fig4H fig4Color 3, IsCompleteKPartite Hsub 2 := by
  let idx : fig4Graph.incidenceSet 3 → Fin 2 := fun e ↦ if e.1 = 5 then 0 else 1
  let Hsub : SimpleGraph (fig4Graph.incidenceSet 3) :=
    { Adj := fun e g ↦ idx e ≠ idx g, symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ }
  refine ⟨Hsub, ?_, isCompleteKPartite_of_fiber idx ?_ fun _ _ ↦ Iff.rfl⟩
  · rintro ⟨e, he⟩ ⟨g, hg⟩ hne
    have he' := (fig4_inc_iff 3 e).mp he
    have hg' := (fig4_inc_iff 3 g).mp hg
    rw [fig4_transitionGraph_adj_iff]
    change (if e = 5 then (0 : Fin 2) else 1) ≠ (if g = 5 then 0 else 1) at hne
    dsimp only; clear idx Hsub he hg
    revert e g he' hg' hne; decide
  · intro i; fin_cases i
    · exact ⟨⟨5, 1, .inr ⟨rfl, rfl⟩⟩, rfl⟩
    · exact ⟨⟨1, 0, .inr ⟨rfl, rfl⟩⟩, rfl⟩

private def fig4MateEdge : Fin 6 → Fin 9 → Fin 9
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 5 | 1, 5 => 0
  | 2, 3 => 4 | 2, 4 => 3
  | 3, 5 => 1 | 3, 1 => 5 | 3, 2 => 4 | 3, 4 => 2 | 3, 6 => 7 | 3, 7 => 6
  | 4, 6 => 8 | 4, 8 => 6
  | 5, 7 => 8 | 5, 8 => 7
  | _, e => e

private theorem fig4MateEdge_props {x : Fin 6} {e : Fin 9} (hinc : fig4Graph.Inc e x) :
    fig4Graph.Inc (fig4MateEdge x e) x ∧
      fig4MateEdge x (fig4MateEdge x e) = e ∧
      e ≠ fig4MateEdge x e ∧
      fig4H.Adj (fig4Color ⟨e, trivial⟩).1 (fig4Color ⟨fig4MateEdge x e, trivial⟩).1 := by
  simp only [fig4Graph, mkFinGraph_inc_iff, fig4H_adj_iff_decide] at hinc ⊢
  dsimp only [fig4Color]; revert x e hinc; decide

/-- `L₂^H(G)` for `fig4Graph` admits a matching `M` (formed by the union of perfect matchings of
every transition graph `G_x`) satisfying `C_{xy}^M = E_{xy}` for every nonempty parallel class. -/
theorem fig4_exists_matching_criterion :
    ∃ M : (L2H fig4Graph fig4H fig4Color).Subgraph,
      M.IsMatching ∧
        ∀ x y : Fin 6, (parallelEdges fig4Graph x y).Nonempty →
          matchingSetC fig4Graph fig4H fig4Color M x y = parallelEdges fig4Graph x y := by
  let M : (L2H fig4Graph fig4H fig4Color).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ u.fst = v.fst ∧ v.edge = fig4MateEdge u.fst u.edge
      adj_sub := fun {u v} ⟨hfst, hedge⟩ ↦ by
        obtain ⟨_, _, hne, hadj⟩ := fig4MateEdge_props u.inc
        exact Or.inl ⟨hfst, hedge ▸ hne, by simpa [hedge] using hadj⟩
      edge_vert := fun _ ↦ trivial
      symm := ⟨fun u v ⟨hfst, hedge⟩ ↦ by
        obtain ⟨_, hinv, _, _⟩ := fig4MateEdge_props u.inc
        exact ⟨hfst.symm, by rw [← hfst, hedge, hinv]⟩⟩ }
  refine ⟨M, ?_, fun x y _ ↦ Subset.antisymm
    (matchingSetC_subset_parallelEdges fig4Graph fig4H fig4Color M x y) fun e he ↦ ?_⟩
  · intro u _
    obtain ⟨hinc, _, _, _⟩ := fig4MateEdge_props u.inc
    exact ⟨⟨u.fst, fig4MateEdge u.fst u.edge, hinc⟩, ⟨rfl, rfl⟩,
      fun _ ⟨hfst, hedge⟩ ↦ L2Vert.ext hfst.symm hedge⟩
  · rw [mem_parallelEdges_iff] at he
    rw [mem_matchingSetC_iff]
    exact ⟨he, (mem_matchingAt_support_iff _ _ _ _ _ _).mpr
      ⟨⟨fig4MateEdge x e, (fig4MateEdge_props he.inc_left).1⟩, ⟨rfl, rfl⟩⟩,
      (mem_matchingAt_support_iff _ _ _ _ _ _).mpr
        ⟨⟨fig4MateEdge y e, (fig4MateEdge_props he.inc_right).1⟩, ⟨rfl, rfl⟩⟩⟩

/-- `fig4Graph` admits no closed Euler dynamic `fig4H`-trail with respect to `fig4Color`, because
every cyclic transition between `{6, 7, 8}` and `{0, 1, 2, 3, 4, 5}` must pass through edge `5`. -/
theorem fig4_not_hasClosedEulerDynamicHTrail :
    ¬ HasClosedEulerDynamicHTrail fig4Graph fig4H fig4Color := by
  refine not_hasClosedEulerDynamicHTrail_of_bottleneck
    (↑({0, 1, 2, 3, 4, 5} : Finset (Fin 9))) 5 0 6 trivial (by simp) (by decide) trivial (by simp)
    fun {e₁ e₂} h₁ h₂ hrel ↦ ?_
  simp only [fig4Graph, mkFinGraph_inc_iff, fig4H_adj_iff_decide, Finset.mem_coe] at hrel ⊢
  dsimp [mkFinGraph, fig4Color] at hrel
  clear h₁ h₂; revert e₁ e₂ hrel; decide

end Figure4

/-! ### Harary--Nash-Williams Isolated-Vertex Counterexample -/

section HararyNashWilliamsIsolated

private def hnwIsolatedEnds : Fin 3 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 0)

/-- The simple graph `K₃ ⊔ K₁` on four vertices `Fin 4` and three edges `Fin 3`, consisting of a
triangle on `{0, 1, 2}` together with an isolated vertex `3`. -/
def hnwIsolatedGraph : Graph (Fin 4) (Fin 3) := mkFinGraph 4 3 hnwIsolatedEnds

/-- The vertex set of `hnwIsolatedGraph` is `Set.univ`. -/
@[simp] theorem vertexSet_hnwIsolatedGraph : V(hnwIsolatedGraph) = Set.univ := by rfl

/-- The edge set of `hnwIsolatedGraph` is `Set.univ`. -/
@[simp] theorem edgeSet_hnwIsolatedGraph : E(hnwIsolatedGraph) = Set.univ := by rfl

/-- Edge-link characterization for `hnwIsolatedGraph`. -/
@[simp] theorem hnwIsolatedGraph_isLink (e : Fin 3) (x y : Fin 4) :
    hnwIsolatedGraph.IsLink e x y ↔ s(x, y) = match e with
      | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(2, 0) := by
  change ((x = (hnwIsolatedEnds e).1 ∧ y = (hnwIsolatedEnds e).2) ∨
    (x = (hnwIsolatedEnds e).2 ∧ y = (hnwIsolatedEnds e).1)) ↔ _
  revert e x y; decide

/-- `hnwIsolatedGraph` is a simple graph (loopless and without parallel edges). -/
instance instSimpleHnwIsolatedGraph : hnwIsolatedGraph.Simple := by
  refine { not_isLoopAt := (mkFinGraph_loopless (ends := hnwIsolatedEnds) (by decide)).not_isLoopAt
           eq_of_isLink := fun {e f x y} he hf ↦ ?_ }
  rw [hnwIsolatedGraph_isLink] at he hf
  have h := he.symm.trans hf; clear he hf x y; revert e f h; decide

/-- Computable `Fintype` instance on `E(hnwIsolatedGraph)`. -/
instance instFintypeEdgeSetHnwIsolatedGraph : Fintype E(hnwIsolatedGraph) :=
  Fintype.ofEquiv (Fin 3) ⟨fun e ↦ ⟨e, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩

private def hnwL2CyclePairs : Fin 6 → Fin 4 × Fin 3
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (2, 1) | 4 => (2, 2) | 5 => (0, 2)

private theorem hnwL2CyclePairs_inc (i : Fin 6) :
    hnwIsolatedGraph.Inc (hnwL2CyclePairs i).2 (hnwL2CyclePairs i).1 := by
  rw [hnwIsolatedGraph, mkFinGraph_inc_iff]; revert i; decide

/-- The Harary--Nash-Williams auxiliary graph `L₂(K₃ ⊔ K₁)` is Hamiltonian. -/
theorem hnwIsolatedGraph_l2Graph_isHamiltonian : (L2Graph hnwIsolatedGraph).IsHamiltonian := by
  have hcardE : Nat.card E(hnwIsolatedGraph) = 3 := by
    rw [Nat.card_eq_fintype_card, instFintypeEdgeSetHnwIsolatedGraph, Fintype.ofEquiv_card,
      Fintype.card_fin]
  have hcard : Fintype.card (L2Vert hnwIsolatedGraph) = 6 := by
    rw [← Nat.card_eq_fintype_card, card_l2Vert, hcardE]
  let f : Fin 6 → L2Vert hnwIsolatedGraph :=
    fun i ↦ ⟨(hnwL2CyclePairs i).1, (hnwL2CyclePairs i).2, hnwL2CyclePairs_inc i⟩
  have hinj : Function.Injective f := by
    refine Function.Injective.of_comp (f := fun v : L2Vert hnwIsolatedGraph ↦ (v.fst, v.edge)) ?_
    intro i j hij; change hnwL2CyclePairs i = hnwL2CyclePairs j at hij; revert i j hij; decide
  refine isHamiltonian_of_cycleMap 3 hcard f hinj fun i ↦ ?_
  rw [l2Graph_adj]
  change ((hnwL2CyclePairs i).1 = (hnwL2CyclePairs (i + 1)).1 ∧
      (hnwL2CyclePairs i).2 ≠ (hnwL2CyclePairs (i + 1)).2) ∨
    ((hnwL2CyclePairs i).1 ≠ (hnwL2CyclePairs (i + 1)).1 ∧
      (hnwL2CyclePairs i).2 = (hnwL2CyclePairs (i + 1)).2)
  revert i; decide

private def hnwL3Vert : Fin 9 → LnVert hnwIsolatedGraph 3
  | 0 => .inl ⟨0, 0, 1, .inl ⟨rfl, rfl⟩⟩
  | 1 => .inr (⟨0, trivial⟩, ⟨0, by decide⟩)
  | 2 => .inl ⟨1, 0, 0, .inr ⟨rfl, rfl⟩⟩
  | 3 => .inl ⟨1, 1, 2, .inl ⟨rfl, rfl⟩⟩
  | 4 => .inr (⟨1, trivial⟩, ⟨0, by decide⟩)
  | 5 => .inl ⟨2, 1, 1, .inr ⟨rfl, rfl⟩⟩
  | 6 => .inl ⟨2, 2, 0, .inl ⟨rfl, rfl⟩⟩
  | 7 => .inr (⟨2, trivial⟩, ⟨0, by decide⟩)
  | 8 => .inl ⟨0, 2, 2, .inr ⟨rfl, rfl⟩⟩

private theorem lnGraph_three_adj_inl_inr_of_eq {u : L2Vert hnwIsolatedGraph}
    {e : E(hnwIsolatedGraph)} (he : u.edge = e.1) (j : Fin (3 - 2)) :
    (LnGraph hnwIsolatedGraph 3).Adj (.inl u) (.inr (e, j)) := by
  rw [lnGraph_adj_inl_inr]
  have heq : (⟨u.edge, u.edge_mem⟩ : E(hnwIsolatedGraph)) = e := Subtype.ext he
  refine ⟨he, ?_⟩
  rcases heq ▸ edgeEndsPair_eq_or_eq u with h1 | h2
  · exact .inl ⟨h1, by omega⟩
  · exact .inr ⟨h2, by omega⟩

/-- The subdivided Harary--Nash-Williams auxiliary graph `L₃(K₃ ⊔ K₁)` is Hamiltonian. -/
theorem hnwIsolatedGraph_lnGraph_three_isHamiltonian :
    (LnGraph hnwIsolatedGraph 3).IsHamiltonian := by
  have hcardE : Nat.card E(hnwIsolatedGraph) = 3 := by
    rw [Nat.card_eq_fintype_card, instFintypeEdgeSetHnwIsolatedGraph, Fintype.ofEquiv_card,
      Fintype.card_fin]
  have hcard : Fintype.card (LnVert hnwIsolatedGraph 3) = 9 := by
    rw [← Nat.card_eq_fintype_card, card_lnVert hnwIsolatedGraph (by decide), hcardE]
  have hinj : Function.Injective hnwL3Vert := by
    let proj : LnVert hnwIsolatedGraph 3 → Option (Fin 4) × Fin 3 := fun
      | .inl v => (some v.fst, v.edge)
      | .inr (e, _) => (none, e.1)
    refine Function.Injective.of_comp (f := proj) ?_
    intro i j hij; revert i j hij; decide
  refine isHamiltonian_of_cycleMap 6 hcard hnwL3Vert hinj fun i ↦ ?_
  fin_cases i
  · exact lnGraph_three_adj_inl_inr_of_eq rfl _
  · exact (lnGraph_three_adj_inl_inr_of_eq rfl _).symm
  · dsimp [hnwL3Vert]; rw [lnGraph_adj_inl_inl]; exact .inl ⟨rfl, by decide⟩
  · exact lnGraph_three_adj_inl_inr_of_eq rfl _
  · exact (lnGraph_three_adj_inl_inr_of_eq rfl _).symm
  · dsimp [hnwL3Vert]; rw [lnGraph_adj_inl_inl]; exact .inl ⟨rfl, by decide⟩
  · exact lnGraph_three_adj_inl_inr_of_eq rfl _
  · exact (lnGraph_three_adj_inl_inr_of_eq rfl _).symm
  · dsimp [hnwL3Vert]; rw [lnGraph_adj_inl_inl]; exact .inl ⟨rfl, by decide⟩

private theorem hnwIsolatedGraph_not_inc_three (e : Fin 3) : ¬ hnwIsolatedGraph.Inc e 3 := by
  rw [hnwIsolatedGraph, mkFinGraph_inc_iff]; revert e; decide

private theorem hnwIsolatedGraph_not_mem_support_three {x y : Fin 4}
    (p : hnwIsolatedGraph.Walk x y) (hx : x ≠ 3) : (3 : Fin 4) ∉ p.support := by
  induction p with
  | nil => rw [Walk.support_nil, List.mem_singleton]; exact hx.symm
  | @cons u v _ e h _ ih =>
    rw [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hx.symm, ih fun hv3 ↦ hnwIsolatedGraph_not_inc_three e (hv3 ▸ h.inc_right)⟩

/-- `hnwIsolatedGraph` is not supereulerian, since isolated vertex `3` cannot belong to the same
walk support as vertex `0`. -/
theorem hnwIsolatedGraph_not_isSupereulerian : ¬ IsSupereulerian hnwIsolatedGraph := by
  rintro ⟨u, _, p, _, hsupp⟩
  by_cases hu3 : u = 3
  · subst hu3
    cases p with
    | nil =>
      have h0 := hsupp 0 trivial
      rw [Walk.support_nil, List.mem_singleton] at h0
      exact absurd h0 (by decide)
    | cons e h _ => exact hnwIsolatedGraph_not_inc_three e h.inc_left
  · exact hnwIsolatedGraph_not_mem_support_three p hu3 (hsupp 3 trivial)

/-- `hnwIsolatedGraph` is not spanning Eulerian. -/
theorem hnwIsolatedGraph_not_isSpanningEulerian : ¬ IsSpanningEulerian hnwIsolatedGraph := by
  exact fun h ↦ hnwIsolatedGraph_not_isSupereulerian (isSupereulerian_of_isSpanningEulerian h)

end HararyNashWilliamsIsolated

/-! ### Single-Vertex Edgeless Graph (`K₁`) Boundary Counterexamples -/

section EmptyEdgeBoundary

/-- The single-vertex edgeless simple graph `K₁` on vertex type `Fin 1` and edge type
`Fin 0`. -/
def k1Graph : Graph (Fin 1) (Fin 0) := mkFinGraph 1 0 Fin.elim0

/-- The vertex set of `k1Graph` is `Set.univ`. -/
@[simp] theorem vertexSet_k1Graph : V(k1Graph) = Set.univ := by rfl

/-- The edge set of `k1Graph` is empty. -/
@[simp] theorem edgeSet_k1Graph : E(k1Graph) = ∅ :=
  Set.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e

/-- `k1Graph` is a simple graph. -/
instance instSimpleK1Graph : k1Graph.Simple where
  not_isLoopAt e _ _ := Fin.elim0 e
  eq_of_isLink {e} := Fin.elim0 e

/-- `k1Graph` is connected. -/
theorem k1Graph_connected : k1Graph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  rw [Fin.eq_zero x, Fin.eq_zero y]
  exact Graph.Reachable.refl trivial

/-- Computable `Fintype` instance on `E(k1Graph)`. -/
instance instFintypeEdgeSetK1Graph : Fintype E(k1Graph) :=
  Fintype.ofEquiv (Fin 0) ⟨fun e ↦ Fin.elim0 e, Subtype.val,
    fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e.1⟩

/-- `k1Graph` admits an Eulerian circuit (the trivial closed walk at `0`). -/
theorem k1Graph_hasEulerianCircuit : k1Graph.HasEulerianCircuit := by
  rw [k1Graph.hasEulerianCircuit_def]
  refine ⟨0, trivial, .nil, ?_⟩
  rw [Walk.isEulerianTrail_def, Walk.isTrail_def]
  exact ⟨by simp, fun e ↦ Fin.elim0 e⟩

/-- `k1Graph` is spanning Eulerian (every vertex lies on the trivial Eulerian walk at `0`). -/
theorem k1Graph_isSpanningEulerian : IsSpanningEulerian k1Graph := by
  rw [isSpanningEulerian_def]
  refine ⟨0, trivial, .nil, ?_, fun v _ ↦ by rw [Fin.eq_zero v]; simp⟩
  rw [Walk.isEulerianTrail_def, Walk.isTrail_def]
  exact ⟨by simp, fun e ↦ Fin.elim0 e⟩

/-- `L_n(K₁)` has no vertices and hence is not Hamiltonian for any `n`, showing why
`(hE : E(G).Nonempty)` is needed in the forward Harary--Nash-Williams implication. -/
theorem k1Graph_not_lnGraph_isHamiltonian (n : ℕ) :
    ¬ (LnGraph k1Graph n).IsHamiltonian := by
  have hempty : IsEmpty (LnVert k1Graph n) :=
    ⟨fun | .inl v => Fin.elim0 v.edge | .inr (e, _) => Fin.elim0 e.1⟩
  intro hHam
  have hcard : Fintype.card (LnVert k1Graph n) = 0 := Fintype.card_eq_zero
  obtain ⟨a, _⟩ := hHam (by rw [hcard]; decide)
  exact IsEmpty.false a

/-- `L₂(K₁)` is not Hamiltonian. -/
theorem k1Graph_not_l2Graph_isHamiltonian :
    ¬ (L2Graph k1Graph).IsHamiltonian := by
  have hempty : IsEmpty (L2Vert k1Graph) := ⟨fun v ↦ Fin.elim0 v.edge⟩
  intro hHam
  have hcard : Fintype.card (L2Vert k1Graph) = 0 := Fintype.card_eq_zero
  obtain ⟨a, _⟩ := hHam (by rw [hcard]; decide)
  exact IsEmpty.false a

/-- `k1Graph` admits a trivial `0`-part partition of `E(K₁) = ∅` into non-single-block closed
dynamic `H`-trails, while `L₂^H(K₁)` has no nonempty matching. -/
theorem k1Graph_partition_and_no_nonempty_matching {γ δ : Type*} (H : Graph γ δ)
    (c : E(k1Graph) → V(H)) :
    (∃ (k : ℕ) (W : Fin k → DynamicHWalk k1Graph H c),
      (∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock) ∧
      Pairwise (fun i j ↦ List.Disjoint (W i).edges (W j).edges) ∧
      (∀ e ∈ E(k1Graph), ∃ i, e ∈ (W i).edges)) ∧
    ¬ ∃ M : (L2H k1Graph H c).Subgraph, M.IsMatching ∧ M.edgeSet.Nonempty := by
  refine ⟨⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun e ↦ Fin.elim0 e⟩, ?_⟩
  rintro ⟨_, _, e, _⟩
  induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u.edge

/-- `k1Graph` is connected with `0`-partite (`0 ∈ ℕ \ {1}`) transition graph at `0` and admits
a matching `⊥` in `L₂^H(K₁)` satisfying the parallel-class condition vacuously, yet admits no
closed Euler dynamic `H`-trail. -/
theorem k1Graph_zeroPartite_matching_without_trail {γ δ : Type*} (H : Graph γ δ)
    (c : E(k1Graph) → V(H)) :
    (∀ u ∈ V(k1Graph),
      ∃ k : ℕ, k ≠ 1 ∧ IsCompleteKPartite (transitionGraph k1Graph H c u) k) ∧
    (∃ M : (L2H k1Graph H c).Subgraph, M.IsMatching ∧
      ∀ x y : Fin 1, (parallelEdges k1Graph x y).Nonempty →
        matchingSetC k1Graph H c M x y = parallelEdges k1Graph x y ∨
          ((matchingSetC k1Graph H c M x y).ncard < (parallelEdges k1Graph x y).ncard ∧
            1 ≤ (matchingSetA k1Graph H c M x y).ncard ∧
            (matchingSetA k1Graph H c M x y).ncard =
              (matchingSetB k1Graph H c M x y).ncard)) ∧
    ¬ HasClosedEulerDynamicHTrail k1Graph H c := by
  refine ⟨fun u _ ↦ ⟨0, by decide, ?_⟩,
    ⟨⊥, fun u hu ↦ (Set.notMem_empty _ hu).elim, fun x y ⟨e, _⟩ ↦ Fin.elim0 e⟩,
    fun htr ↦ ?_⟩
  · rw [isCompleteKPartite_def]
    refine ⟨Fin.elim0, ?_⟩
    rw [isCompleteKPartitePartition_def]
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, fun a _ ↦ Fin.elim0 a.1⟩
    ext ⟨e, _⟩; exact Fin.elim0 e
  · rw [hasClosedEulerDynamicHTrail_def] at htr
    obtain ⟨W, _⟩ := htr
    exact Fin.elim0 W.firstEdge

/-- Every transition graph of `k1Graph` is complete `0`-partite and vacuously satisfies the
part-size inequalities, yet `k1Graph` has no closed Euler `H`-trail. -/
theorem k1Graph_completeZeroPartite_without_closedEulerHTrail {γ δ : Type*} (H : Graph γ δ)
    (c : E(k1Graph) → V(H)) :
    (∀ u ∈ V(k1Graph),
      IsCompleteKPartitePartition (transitionGraph k1Graph H c u)
        (Fin.elim0 : Fin 0 → Set (k1Graph.incidenceSet u))) ∧
    (∀ u ∈ V(k1Graph), ∀ i : Fin 0,
      (Fin.elim0 i : Set (k1Graph.incidenceSet u)).ncard ≤
        ∑ j ∈ Finset.univ.erase i, (Fin.elim0 j : Set (k1Graph.incidenceSet u)).ncard) ∧
    ¬ ∃ u ∈ V(k1Graph), ∃ p : k1Graph.Walk u u, IsClosedEulerHTrail k1Graph H c p := by
  refine ⟨fun u _ ↦ ?_, fun _ _ i ↦ i.elim0, ?_⟩
  · rw [isCompleteKPartitePartition_def]
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, fun a _ ↦ Fin.elim0 a.1⟩
    ext ⟨e, _⟩; exact Fin.elim0 e
  · rintro ⟨u, _, p, hp⟩
    rw [isClosedEulerHTrail_def, isClosedHWalk_def] at hp
    cases p with
    | nil => exact hp.2.1 rfl
    | cons e _ _ => exact Fin.elim0 e

/-- Every color degree at vertex `0` of `k1Graph` is `0` (hence satisfies Kotzig's inequality),
yet `k1Graph` admits no nonempty properly colored closed Eulerian trail. -/
theorem k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail {C : Type*}
    (c : E(k1Graph) → C) :
    (∀ x ∈ V(k1Graph), ∀ i : C,
      colorDegree k1Graph c x i ≤ ∑ᶠ j ∈ {j : C | j ≠ i}, colorDegree k1Graph c x j) ∧
    ¬ ∃ u ∈ V(k1Graph), ∃ p : k1Graph.Walk u u,
      p.IsEulerianTrail ∧ IsClosedProperlyColoredWalk k1Graph c p := by
  refine ⟨fun x _ i ↦ ?_, ?_⟩
  · have hzero : ∀ k, colorDegree k1Graph c x k = 0 := fun k ↦ by
      rw [colorDegree_def]
      have hemp : {e : k1Graph.incidenceSet x | c ⟨e.1, e.2.edge_mem⟩ = k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e.1
      rw [hemp, Set.ncard_empty]
    simp [hzero]
  · rintro ⟨u, _, p, _, hpc⟩
    rw [isClosedProperlyColoredWalk_def] at hpc
    cases p with
    | nil => exact hpc.1 rfl
    | cons e _ _ => exact Fin.elim0 e

end EmptyEdgeBoundary

end Papers.arxiv_2207_03623
