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

public import Papers.arxiv_2201_11505.Decomp
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Cubic Uniqueness of the Petersen Graph and Parity Star-Cutset Reversibility

Formalization of Section 4 of Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of Plummer
and Zha* (`arXiv:2201.11505`):
1. Theorem `cubic` (Nelson–Plummer–Robertson–Zha, `main.tex` lines 1012–1018): the Petersen graph
   is the unique finite cubic non-bipartite $3$-connected pentagraph (proved directly from
   `IsPentagraph.decomp`, together with the intended-domain witness on
   `SimpleGraph.petersenGraph`).
2. Reversibility of parity star-cutsets without finiteness hypotheses
   (`isPentagraph_of_parityStarCutset_pieces`, `main.tex` lines 1022–1032).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_11505`:
- `not_hasP3Cutset_of_isVertexConnected_three_of_degree_le_three`
- `hasP3Cutset_of_hasStrongParityStarCutset_of_isPentagraph_of_cubic_threeConnected`
- `ncard_neighborSet_petersenGraph`
- `petersenGraph_isPentagraph_cubic_threeConnected_nonBipartite`
- `IsPentagraph.iso_petersenGraph_of_cubic_threeConnected`
- `IsPentagraph.iso_petersenGraph_of_isRegularOfDegree_three`
- `isPentagraph_cubic_threeConnected_nonBipartite_iff_iso_petersenGraph`
- `isPentagraph_of_parityStarCutset_pieces`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Reduction of `cubic` (`arXiv:2201.11505`, lines 1012–1018) -/

section CubicReduction

private lemma exists_adj_of_walk_cross_component {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} {T : Set V}
    (hTiso : ∀ a ∈ T, ∀ b ∈ ({v₁, v₂, v₃} : Set V)ᶜ \ T, ¬ G.Adj a b)
    {u v : V} (hu : u ∈ T) (hv : v ∈ ({v₁, v₂, v₃} : Set V)ᶜ \ T)
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ≠ v₁ ∧ z ≠ v₃) :
    ∃ a ∈ T, G.Adj v₂ a := by
  induction w with
  | nil => exact absurd hu hv.2
  | @cons x y z hadj _ ih =>
    have hy : y ≠ v₁ ∧ y ≠ v₃ := hw y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    by_cases hyv₂ : y = v₂
    · subst hyv₂; exact ⟨x, hu, hadj.symm⟩
    · have hy_compl : y ∈ ({v₁, v₂, v₃} : Set V)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hy.1, hyv₂, hy.2⟩
      have hyT : y ∈ T := by
        by_contra hy_notT
        exact hTiso x hu y ⟨hy_compl, hy_notT⟩ hadj
      exact ih hyT hv fun s hs ↦ hw s (List.mem_cons_of_mem _ hs)

private lemma not_hasP3Cutset_of_isVertexConnected_three_of_encard_le_three
    {V : Type*} {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 3) : ¬ HasP3Cutset G := by
  intro hcut
  obtain ⟨v₁, v₂, v₃, hne13, h12, h23, _, hdisc⟩ := hasP3Cutset_iff_exists_triple.mp hcut
  obtain ⟨A₁, A₂, _, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hdisj₁, hdisj₂, hdisj₁₂, hanti₁⟩ :=
    exists_two_components_of_not_preconnected hdisc
  let S₁ := Subtype.val '' A₁.supp
  let S₂ := Subtype.val '' A₂.supp
  have hS₁sub : S₁ ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := Disjoint.subset_compl_right hdisj₁
  have hS₂sub : S₂ ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := Disjoint.subset_compl_right hdisj₂
  have ha₂_diff : a₂ ∈ ({v₁, v₂, v₃} : Set V)ᶜ \ S₁ :=
    ⟨hS₂sub ha₂, fun h ↦ Set.disjoint_left.mp hdisj₁₂ h ha₂⟩
  have ha₁_diff : a₁ ∈ ({v₁, v₂, v₃} : Set V)ᶜ \ S₂ :=
    ⟨hS₁sub ha₁, fun h ↦ Set.disjoint_left.mp hdisj₁₂ ha₁ h⟩
  have hpair_card : ({v₁, v₃} : Set V).encard < 3 := by
    have hle : ({v₁, v₃} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {v₃} v₁).trans (by rw [Set.encard_singleton]; norm_num)
    exact lt_of_le_of_lt hle (by decide)
  have hpre : (G.induce ({v₁, v₃} : Set V)ᶜ).Preconnected :=
    (isVertexConnected_iff.mp hconn).2 hpair_card
  have ha₁' : a₁ ∈ ({v₁, v₃} : Set V)ᶜ := fun h ↦ by
    have := hS₁sub ha₁
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this h
    tauto
  have ha₂' : a₂ ∈ ({v₁, v₃} : Set V)ᶜ := fun h ↦ by
    have := hS₂sub ha₂
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this h
    tauto
  obtain ⟨q⟩ := hpre ⟨a₁, ha₁'⟩ ⟨a₂, ha₂'⟩
  let f : G.induce ({v₁, v₃} : Set V)ᶜ →g G := (Embedding.induce ({v₁, v₃} : Set V)ᶜ).toHom
  let w : G.Walk a₁ a₂ := q.map f
  have hw_supp : w.support = q.support.map f := Walk.support_map f q
  have hw_avoid : ∀ z ∈ w.support, z ≠ v₁ ∧ z ≠ v₃ := by
    intro z hz
    rw [hw_supp, List.mem_map] at hz
    rcases hz with ⟨⟨z', hz'⟩, _, rfl⟩
    simpa [f, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hz'
  obtain ⟨b₁, hb₁, hv₂b₁⟩ := exists_adj_of_walk_cross_component
    (isAnticomplete_iff.mp hanti₁).2 ha₁ ha₂_diff w hw_avoid
  obtain ⟨b₂, hb₂, hv₂b₂⟩ := exists_adj_of_walk_cross_component
    (isAnticomplete_iff.mp (isAnticomplete_connectedComponent_compl A₂).2).2
    ha₂ ha₁_diff w.reverse fun z hz ↦
      hw_avoid z (List.mem_reverse.mp (Walk.support_reverse w ▸ hz))
  have hsubN : ({v₁, v₃, b₁, b₂} : Set V) ⊆ G.neighborSet v₂ := by
    intro z hz
    rcases (by simpa using hz : z = v₁ ∨ z = v₃ ∨ z = b₁ ∨ z = b₂) with rfl | rfl | rfl | rfl
    · exact h12.symm
    · exact h23
    · exact hv₂b₁
    · exact hv₂b₂
  have hb₁_ne₁ : b₁ ≠ v₁ := fun h ↦ Set.disjoint_left.mp hdisj₁ hb₁ (h ▸ Set.mem_insert _ _)
  have hb₁_ne₃ : b₁ ≠ v₃ := fun h ↦ Set.disjoint_left.mp hdisj₁ hb₁
    (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hb₂_ne₁ : b₂ ≠ v₁ := fun h ↦ Set.disjoint_left.mp hdisj₂ hb₂ (h ▸ Set.mem_insert _ _)
  have hb₂_ne₃ : b₂ ≠ v₃ := fun h ↦ Set.disjoint_left.mp hdisj₂ hb₂
    (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj₁₂ hb₁ (h ▸ hb₂)
  have h4 : (4 : ℕ∞) ≤ (G.neighborSet v₂).encard := by
    have hcard : ({v₁, v₃, b₁, b₂} : Set V).encard = 4 := by
      have hv₃_not : v₃ ∉ ({b₁, b₂} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hb₁_ne₃.symm, hb₂_ne₃.symm⟩
      have hv₁_not : v₁ ∉ ({v₃, b₁, b₂} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne13, hb₁_ne₁.symm, hb₂_ne₁.symm⟩
      rw [Set.encard_insert_of_notMem hv₁_not, Set.encard_insert_of_notMem hv₃_not,
        Set.encard_pair hb₁₂]
      norm_num
    exact hcard ▸ Set.encard_le_encard hsubN
  have hle3 := hdeg v₂
  exact absurd (h4.trans hle3) (by decide)

/-- A $3$-vertex-connected graph of maximum degree at most $3$ cannot admit a $P_3$-cutset
(`arXiv:2201.11505`, lines 1015–1016). -/
theorem not_hasP3Cutset_of_isVertexConnected_three_of_degree_le_three
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) : ¬ HasP3Cutset G :=
  not_hasP3Cutset_of_isVertexConnected_three_of_encard_le_three hconn fun v ↦ by
    rw [← (G.neighborSet v).toFinite.cast_ncard_eq]; exact Nat.cast_le.mpr (hdeg v)

/-- In a cubic $3$-vertex-connected pentagraph, every strong parity star-cutset yields a
$P_3$-cutset (`arXiv:2201.11505`, lines 1017–1018). -/
theorem hasP3Cutset_of_hasStrongParityStarCutset_of_isPentagraph_of_cubic_threeConnected
    {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G)
    (hconn : G.IsVertexConnected 3) (hdeg : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hcut : HasStrongParityStarCutset G) : HasP3Cutset G := by
  obtain ⟨X, hX⟩ := hasStrongParityStarCutset_iff.mp hcut
  obtain ⟨hdisc, x, hx, hstar, A, ⟨a, haA, hxa⟩, _⟩ := isStrongParityStarCutset_iff.mp hX
  have ha_notX : a ∉ X := (isAnticomplete_connectedComponent_compl A).1 haA
  have hdeg_en : (G.neighborSet x).encard = 3 := by
    have hfin := Set.finite_of_ncard_pos (by rw [hdeg x]; omega)
    rw [← hfin.cast_ncard_eq, hdeg x]; rfl
  have hsub : insert a (X \ {x}) ⊆ G.neighborSet x := by
    intro z hz
    rcases hz with rfl | ⟨hzX, hzx⟩
    · exact hxa
    · exact hstar z hzX hzx
  have ha_not_diff : a ∉ X \ {x} := fun h ↦ ha_notX h.1
  have hdiff_le : (X \ {x}).encard ≤ 2 := by
    have h1 : (X \ {x}).encard + 1 ≤ 3 := by
      rw [← Set.encard_insert_of_notMem ha_not_diff, ← hdeg_en]
      exact Set.encard_le_encard hsub
    exact (ENat.add_le_add_iff_right (by simp)).mp h1
  have hX_ge : 3 ≤ X.encard := by
    by_contra! hlt
    exact hdisc ((isVertexConnected_iff.mp hconn).2 hlt)
  have hX_eq_ins : insert x (X \ {x}) = X := Set.insert_sdiff_self_of_mem hx
  have hdiff_ge : 2 ≤ (X \ {x}).encard := by
    have h1 : (2 : ℕ∞) + 1 ≤ (X \ {x}).encard + 1 := by
      rw [← Set.encard_insert_of_notMem (a := x) (s := X \ {x}) (fun h ↦ h.2 rfl), hX_eq_ins]
      exact hX_ge
    exact (ENat.add_le_add_iff_right (by simp)).mp h1
  have hdiff_eq2 : (X \ {x}).encard = 2 := le_antisymm hdiff_le hdiff_ge
  obtain ⟨y, z, hyz, hdiff_eq⟩ := Set.encard_eq_two.mp hdiff_eq2
  have hy_diff : y ∈ X \ {x} := hdiff_eq ▸ Set.mem_insert _ _
  have hz_diff : z ∈ X \ {x} := hdiff_eq ▸ Set.mem_insert_of_mem _ rfl
  have hxy : G.Adj y x := (hstar y hy_diff.1 hy_diff.2).symm
  have hxz : G.Adj x z := hstar z hz_diff.1 hz_diff.2
  have hnyz : ¬ G.Adj y z := hG.not_adj_of_commonNeighbor hxy hxz
  have hX_eq3 : X = {y, x, z} := by
    rw [← hX_eq_ins, hdiff_eq, Set.insert_comm x y {z}]
  exact hasP3Cutset_iff_exists_triple.mpr ⟨y, x, z, hyz, hxy, hxz, hnyz, hX_eq3 ▸ hdisc⟩

/-- The Petersen graph is $3$-regular (`∀ v, (petersenGraph.neighborSet v).ncard = 3`). -/
theorem ncard_neighborSet_petersenGraph (v : Fin 5 × Bool) :
    (petersenGraph.neighborSet v).ncard = 3 := by
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  revert v
  decide

/-- Intended-domain witness: `SimpleGraph.petersenGraph` is a finite cubic, $3$-vertex-connected,
non-bipartite pentagraph. -/
theorem petersenGraph_isPentagraph_cubic_threeConnected_nonBipartite :
    IsPentagraph petersenGraph ∧ ¬ petersenGraph.IsBipartite ∧
      petersenGraph.IsVertexConnected 3 ∧
      (∀ v : Fin 5 × Bool, (petersenGraph.neighborSet v).ncard = 3) :=
  ⟨isPentagraph_petersenGraph, not_isBipartite_petersenGraph,
    isVertexConnected_three_petersenGraph, ncard_neighborSet_petersenGraph⟩

/-- **Theorem `cubic`** (`arXiv:2201.11505`, lines 1012–1018; Nelson–Plummer–Robertson–Zha):
Every finite cubic non-bipartite $3$-vertex-connected pentagraph is isomorphic to the Petersen
graph. -/
theorem IsPentagraph.iso_petersenGraph_of_cubic_threeConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hnb : ¬ G.IsBipartite)
    (hconn : G.IsVertexConnected 3) (hdeg : ∀ v : V, (G.neighborSet v).ncard = 3) :
    Nonempty (G ≃g petersenGraph) := by
  have hdeg_en : ∀ v : V, (G.neighborSet v).encard ≤ 3 := fun v ↦ by
    have hfin := Set.finite_of_ncard_pos (by rw [hdeg v]; omega)
    rw [← hfin.cast_ncard_eq, hdeg v]; exact le_rfl
  have hnp3 : ¬ HasP3Cutset G :=
    not_hasP3Cutset_of_isVertexConnected_three_of_encard_le_three hconn hdeg_en
  rcases hG.decomp with hbip | hiso | ⟨v, hv⟩ | hp3 | hstar
  · exact absurd hbip hnb
  · exact hiso
  · have := hdeg v; omega
  · exact absurd hp3 hnp3
  · exact absurd (hasP3Cutset_of_hasStrongParityStarCutset_of_isPentagraph_of_cubic_threeConnected
      hG hconn hdeg hstar) hnp3

/-- `IsRegularOfDegree 3` formulation of Theorem `cubic` for finite decidable graphs. -/
theorem IsPentagraph.iso_petersenGraph_of_isRegularOfDegree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPentagraph G) (hnb : ¬ G.IsBipartite)
    (hconn : G.IsVertexConnected 3) (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G ≃g petersenGraph) :=
  hG.iso_petersenGraph_of_cubic_threeConnected hnb hconn fun v ↦ by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hreg v]

/-- Full biconditional characterization of Theorem `cubic` (`arXiv:2201.11505`, lines 1012–1018):
a finite graph `G` is a cubic, non-bipartite, $3$-vertex-connected pentagraph if and only if `G` is
isomorphic to `SimpleGraph.petersenGraph`. -/
theorem isPentagraph_cubic_threeConnected_nonBipartite_iff_iso_petersenGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (IsPentagraph G ∧ ¬ G.IsBipartite ∧ G.IsVertexConnected 3 ∧
      ∀ v : V, (G.neighborSet v).ncard = 3) ↔ Nonempty (G ≃g petersenGraph) := by
  constructor
  · rintro ⟨hG, hnb, hconn, hcubic⟩
    exact hG.iso_petersenGraph_of_cubic_threeConnected hnb hconn hcubic
  · rintro ⟨e⟩
    refine ⟨(isPentagraph_iff_of_iso e).mpr isPentagraph_petersenGraph, ?_, ?_, ?_⟩
    · intro hbip
      exact not_isBipartite_petersenGraph (hbip.of_hom e.symm.toHom)
    · exact e.isVertexConnected_iff.mp isVertexConnected_three_petersenGraph
    · intro v
      rw [ncard_neighborSet_eq_of_iso e v]
      exact ncard_neighborSet_petersenGraph (e v)

end CubicReduction

/-! ### 2. Reversibility of Parity Star-Cutsets (Section 4) -/

section Reversibility

private lemma cycle_getVert_eq_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {r s : ℕ} (hr : r ≤ c.length) (hs : s ≤ c.length)
    (heq : c.getVert r = c.getVert s) :
    r = s ∨ (r = 0 ∧ s = c.length) ∨ (r = c.length ∧ s = 0) := by
  have hpos := hc.three_le_length
  by_cases hr_end : r = c.length <;> by_cases hs_end : s = c.length
  · exact Or.inl (hr_end.trans hs_end.symm)
  · have hr0 : c.getVert 0 = c.getVert s :=
      (c.getVert_zero.trans c.getVert_length.symm).trans (hr_end ▸ heq)
    have hs0 := hc.getVert_injOn' (by omega : (0 : ℕ) ≤ c.length - 1)
      (by omega : s ≤ c.length - 1) hr0
    exact Or.inr (Or.inr ⟨hr_end, hs0.symm⟩)
  · have hs0 : c.getVert r = c.getVert 0 :=
      (hs_end ▸ heq).trans (c.getVert_length.trans c.getVert_zero.symm)
    have hr0 := hc.getVert_injOn' (by omega : r ≤ c.length - 1)
      (by omega : (0 : ℕ) ≤ c.length - 1) hs0
    exact Or.inr (Or.inl ⟨hr0, hs_end⟩)
  · exact Or.inl (hc.getVert_injOn' (by omega : r ≤ c.length - 1)
      (by omega : s ≤ c.length - 1) heq)

private lemma isInducedPath_drop_take_of_isInducedCycle {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : IsInducedCycle c) {a b : ℕ}
    (hab : a < b) (hb : b ≤ c.length) (hlt : b - a < c.length)
    (hnadj : ¬ G.Adj (c.getVert a) (c.getVert b)) :
    IsInducedPath ((c.drop a).take (b - a)) := by
  obtain ⟨hcyc, hchord⟩ := isInducedCycle_iff.mp hc
  let p := (c.drop a).take (b - a)
  have hp_len : p.length = b - a := by
    dsimp [p]; rw [Walk.take_length, Walk.drop_length]; omega
  have hp_get : ∀ i, p.getVert i = c.getVert (a + min (b - a) i) := fun i ↦ by
    dsimp [p]; rw [Walk.take_getVert, Walk.drop_getVert]
  have hp_path : p.IsPath := (Walk.IsPath.getVert_injOn_iff p).mp fun i hi j hj hvi ↦ by
    simp only [Set.mem_ofPred_eq, hp_len] at hi hj
    rw [hp_get, hp_get, min_eq_right hi, min_eq_right hj] at hvi
    rcases cycle_getVert_eq_iff hcyc (by omega) (by omega) hvi with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      omega
  refine isInducedPath_iff.mpr ⟨hp_path, Walk.isChordless_iff_forall_mem_edges.mpr ?_⟩
  intro x y hx hy hadj
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  change i ≤ p.length at hi
  change j ≤ p.length at hj
  rw [hp_len] at hi hj
  rw [hp_get i, hp_get j, min_eq_right hi, min_eq_right hj] at hadj ⊢
  have hedge : s(c.getVert (a + i), c.getVert (a + j)) ∈ c.edges :=
    hchord.mem_edges (c.getVert_mem_support _) (c.getVert_mem_support _) hadj
  obtain ⟨k, hk, he⟩ := (Walk.mk_mem_edges_iff_exists c).mp hedge
  have hcyc3 := hcyc.three_le_length
  have hadj_0_last : G.Adj (c.getVert 0) (c.getVert (c.length - 1)) := by
    have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
    rw [show c.length - 1 + 1 = c.length by omega] at h
    exact ((c.getVert_length.trans c.getVert_zero.symm) ▸ h).symm
  have hadj_1_len : G.Adj (c.getVert 1) (c.getVert c.length) :=
    (c.getVert_zero.trans c.getVert_length.symm) ▸ (c.adj_getVert_succ (i := 0) (by omega)).symm
  have h_in_range : a ≤ k ∧ k < b := by
    rcases Sym2.eq_iff.mp he with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · have h1 := cycle_getVert_eq_iff hcyc (by omega) (by omega) hk1
      have h2 := cycle_getVert_eq_iff hcyc (by omega) (by omega) hk2
      rcases h1 with hk_eq | ⟨rfl, haib⟩ | ⟨hkL, _⟩
      · rcases h2 with hk2_eq | ⟨h0, _⟩ | ⟨hk1L, ha0⟩
        · exact ⟨by omega, by omega⟩
        · omega
        · have ha0' : a = 0 := by omega
          have hb_eq : b = c.length - 1 := by omega
          exact absurd hadj_0_last (by rwa [ha0', hb_eq] at hnadj)
      · exfalso
        rcases h2 with h1j | ⟨_, _⟩ | ⟨h1L, _⟩
        · have ha_eq : a = 1 := by omega
          have hb_eq : b = c.length := by omega
          exact absurd hadj_1_len (by rwa [ha_eq, hb_eq] at hnadj)
        · omega
        · omega
      · omega
    · have h1 := cycle_getVert_eq_iff hcyc (by omega) (by omega) hk1
      have h2 := cycle_getVert_eq_iff hcyc (by omega) (by omega) hk2
      rcases h1 with hk_eq | ⟨rfl, hajb⟩ | ⟨hkL, _⟩
      · rcases h2 with hk2_eq | ⟨h0, _⟩ | ⟨hk1L, ha0⟩
        · exact ⟨by omega, by omega⟩
        · omega
        · have ha0' : a = 0 := by omega
          have hb_eq : b = c.length - 1 := by omega
          exact absurd hadj_0_last (by rwa [ha0', hb_eq] at hnadj)
      · exfalso
        rcases h2 with h1i | ⟨_, _⟩ | ⟨h1L, _⟩
        · have ha_eq : a = 1 := by omega
          have hb_eq : b = c.length := by omega
          exact absurd hadj_1_len (by rwa [ha_eq, hb_eq] at hnadj)
        · omega
        · omega
      · omega
  rw [Walk.mk_mem_edges_iff_exists]
  refine ⟨k - a, by rw [hp_len]; omega, ?_⟩
  rw [hp_get (k - a), hp_get (k - a + 1), min_eq_right (by omega), min_eq_right (by omega),
    show a + (k - a) = k by omega, show a + (k - a + 1) = k + 1 by omega]
  exact he

private lemma reachable_compl_of_walk_getVert {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u : V} (c : G.Walk u u) {i j : ℕ} (hij : i ≤ j)
    (hmem : ∀ k, i ≤ k → k ≤ j → c.getVert k ∈ Sᶜ) :
    (G.induce Sᶜ).Reachable ⟨c.getVert i, hmem i le_rfl hij⟩
      ⟨c.getVert j, hmem j hij le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Reachable.refl _
  | succ d ih =>
    have hd : ∀ k, i ≤ k → k ≤ i + d → c.getVert k ∈ Sᶜ := fun k hki hkd ↦
      hmem k hki (by omega)
    by_cases hlt : i + d < c.length
    · exact (ih (by omega) hd).trans (Adj.reachable (G := G.induce Sᶜ)
        (u := ⟨c.getVert (i + d), hmem (i + d) (by omega) (by omega)⟩)
        (v := ⟨c.getVert (i + (d + 1)), hmem (i + (d + 1)) (by omega) le_rfl⟩)
        (c.adj_getVert_succ hlt))
    · have hnil : c.getVert (i + d) = c.getVert (i + (d + 1)) :=
        (c.getVert_of_length_le (by omega)).trans (c.getVert_of_length_le (by omega)).symm
      have heq : (⟨c.getVert (i + d), hmem (i + d) (by omega) (by omega)⟩ : ↥Sᶜ) =
          ⟨c.getVert (i + (d + 1)), hmem (i + (d + 1)) (by omega) le_rfl⟩ := Subtype.ext hnil
      exact heq ▸ ih (by omega) hd

/-- Reversibility of parity star-cutsets (`arXiv:2201.11505`, Section 4, lines 1030–1032):
if `insert x X` (`x ∉ X`) disconnects `G` such that `x` is adjacent to every vertex of `X`, every
induced path between distinct vertices of `X` with interior in `(insert x X)ᶜ` has even length,
and every piece `G[V(A) ∪ X ∪ {x}]` is a pentagraph, then `G` itself is a pentagraph. -/
theorem isPentagraph_of_parityStarCutset_pieces {V : Type*} {G : SimpleGraph V}
    {X : Set V} {x : V} (_hx : x ∉ X) (hstar : ∀ y ∈ X, G.Adj x y)
    (hdisc : ¬ (G.induce (insert x X)ᶜ).Preconnected)
    (heven : ∀ ⦃y z : V⦄, y ∈ X → z ∈ X → y ≠ z →
      ∀ p : G.Walk y z, IsInducedPath p → interiorVerts p ⊆ (insert x X)ᶜ → Even p.length)
    (hpieces : ∀ A : (G.induce (insert x X)ᶜ).ConnectedComponent,
      IsPentagraph (G.induce (Subtype.val '' A.supp ∪ insert x X))) :
    IsPentagraph G := by
  classical
  let S := insert x X
  obtain ⟨A₀, _, _, _, _, _, _, _, _⟩ := exists_two_components_of_not_preconnected hdisc
  have hX_indep : ∀ ⦃y z : V⦄, y ∈ X → z ∈ X → ¬ G.Adj y z := fun y z hy hz hyz ↦ by
    have hxy : (G.induce (Subtype.val '' A₀.supp ∪ S)).Adj
        ⟨y, Or.inr (Set.mem_insert_of_mem _ hy)⟩ ⟨x, Or.inr (Set.mem_insert _ _)⟩ :=
      (hstar y hy).symm
    have hxz : (G.induce (Subtype.val '' A₀.supp ∪ S)).Adj
        ⟨x, Or.inr (Set.mem_insert _ _)⟩ ⟨z, Or.inr (Set.mem_insert_of_mem _ hz)⟩ :=
      hstar z hz
    exact (hpieces A₀).not_adj_of_commonNeighbor hxy hxz hyz
  have hcycle_in_piece : ∀ {u : V} (c : G.Walk u u) (A : (G.induce Sᶜ).ConnectedComponent),
      (∀ z ∈ c.support, z ∈ Subtype.val '' A.supp ∪ S) → c.IsCycle → 5 ≤ c.length := by
    intro u c A hsub hc
    let c' := c.induce (Subtype.val '' A.supp ∪ S) hsub
    have hmap : c'.map (Embedding.induce _).toHom = c := Walk.map_induce c hsub
    have hc' : c'.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rwa [hmap])
    have hlen : c'.length = c.length := (Walk.length_map _ _).symm.trans (congrArg Walk.length hmap)
    exact hlen ▸ (isPentagraph_iff.mp (hpieces A)).1 c' hc'
  have hgirth : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → 5 ≤ c.length := by
    intro u c hc
    have h3 := hc.three_le_length
    by_contra! hlt
    rcases (by omega : c.length = 3 ∨ c.length = 4) with hlen3 | hlen4
    · have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
      have h20 : G.Adj (c.getVert 2) (c.getVert 0) := by
        have h := c.adj_getVert_succ (i := 2) (by omega)
        rw [show 2 + 1 = c.length by omega] at h
        exact (c.getVert_length.trans c.getVert_zero.symm) ▸ h
      have hall_piece : ∃ A : (G.induce Sᶜ).ConnectedComponent,
          ∀ z ∈ c.support, z ∈ Subtype.val '' A.supp ∪ S := by
        by_cases hex : ∃ w ∈ c.support, w ∈ Sᶜ
        · obtain ⟨w, hw, hwS⟩ := hex
          refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨w, hwS⟩, fun z hz ↦ ?_⟩
          by_cases hzS : z ∈ S
          · exact Or.inr hzS
          · refine Or.inl ⟨⟨z, hzS⟩, ?_, rfl⟩
            rw [ConnectedComponent.mem_supp_iff]
            have hmem3 : ∀ s ∈ c.support,
                s = c.getVert 0 ∨ s = c.getVert 1 ∨ s = c.getVert 2 := by
              intro s hs
              obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl (by rw [← hlen3, Walk.getVert_length, Walk.getVert_zero])
            have hadj_wz : w = z ∨ G.Adj w z := by
              rcases hmem3 w hw with rfl | rfl | rfl <;>
                rcases hmem3 z hz with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr h01
              · exact Or.inr h20.symm
              · exact Or.inr h01.symm
              · exact Or.inl rfl
              · exact Or.inr h12
              · exact Or.inr h20
              · exact Or.inr h12.symm
              · exact Or.inl rfl
            rcases hadj_wz with rfl | hadj
            · rfl
            · exact (ConnectedComponent.sound
                (Adj.reachable (G := G.induce Sᶜ) (u := ⟨w, hwS⟩) (v := ⟨z, hzS⟩) hadj)).symm
        · push Not at hex
          exact ⟨A₀, fun z hz ↦ Or.inr (by simpa using hex z hz)⟩
      obtain ⟨A, hA⟩ := hall_piece
      exact absurd (hcycle_in_piece c A hA hc) (by omega)
    · by_cases hex : ∃ A₁ A₂ : (G.induce Sᶜ).ConnectedComponent, A₁ ≠ A₂ ∧
          (∃ a₁ ∈ c.support, a₁ ∈ Subtype.val '' A₁.supp) ∧
          (∃ a₂ ∈ c.support, a₂ ∈ Subtype.val '' A₂.supp)
      · rcases hex with ⟨A₁, A₂, hneA, ⟨a₁, ha₁, ha₁A⟩, ⟨a₂, ha₂, ha₂A⟩⟩
        let d := c.rotate a₁ ha₁
        have hd_cyc : d.IsCycle := hc.rotate ha₁
        have hd_len : d.length = 4 := (Walk.length_rotate c a₁ ha₁).trans hlen4
        have ha₂d : a₂ ∈ d.support := (c.mem_support_rotate_iff a₁ ha₁).mpr ha₂
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha₂d
        have hi0 : i ≠ 0 := by
          rintro rfl
          rw [Walk.getVert_zero] at hi_eq
          obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
          obtain ⟨u₂, hu₂, heq⟩ := ha₂A
          exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₁).mp hu₁ |>.symm.trans
            ((ConnectedComponent.mem_supp_iff A₂ u₁).mp
              (Subtype.ext (heq.trans hi_eq.symm) ▸ hu₂)))
        have hd01 : G.Adj a₁ (d.getVert 1) := by
          simpa using d.adj_getVert_succ (i := 0) (by omega)
        have hd12 : G.Adj (d.getVert 1) (d.getVert 2) := d.adj_getVert_succ (i := 1) (by omega)
        have hd23 : G.Adj (d.getVert 2) (d.getVert 3) := d.adj_getVert_succ (i := 2) (by omega)
        have hd30 : G.Adj (d.getVert 3) a₁ := by
          have h := d.adj_getVert_succ (i := 3) (by omega)
          rwa [show 3 + 1 = d.length by omega, Walk.getVert_length] at h
        have hi2 : i = 2 := by
          rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
          · exfalso
            obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
            obtain ⟨u₂, hu₂, heq⟩ := ha₂A
            have hadj : (G.induce Sᶜ).Adj u₁ u₂ := by
              change G.Adj u₁.1 u₂.1
              rw [← hi_eq.trans heq.symm]
              exact hd01
            have hu₂A₁ : u₂ ∈ A₁.supp := A₁.mem_supp_of_adj_mem_supp hu₁ hadj
            exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₂).mp hu₂A₁ |>.symm.trans
              ((ConnectedComponent.mem_supp_iff A₂ u₂).mp hu₂))
          · rfl
          · exfalso
            obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
            obtain ⟨u₂, hu₂, heq⟩ := ha₂A
            have hadj : (G.induce Sᶜ).Adj u₁ u₂ := by
              change G.Adj u₁.1 u₂.1
              rw [← hi_eq.trans heq.symm]
              exact hd30.symm
            have hu₂A₁ : u₂ ∈ A₁.supp := A₁.mem_supp_of_adj_mem_supp hu₁ hadj
            exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₂).mp hu₂A₁ |>.symm.trans
              ((ConnectedComponent.mem_supp_iff A₂ u₂).mp hu₂))
          · exfalso
            rw [show 4 = d.length from hd_len.symm, Walk.getVert_length] at hi_eq
            obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
            obtain ⟨u₂, hu₂, heq⟩ := ha₂A
            exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₁).mp hu₁ |>.symm.trans
              ((ConnectedComponent.mem_supp_iff A₂ u₁).mp
                (Subtype.ext (heq.trans hi_eq.symm) ▸ hu₂)))
        have hd2 : d.getVert 2 = a₂ := hi2 ▸ hi_eq
        have hd1S : d.getVert 1 ∈ S := by
          by_contra hd1_notS
          obtain ⟨u₂, hu₂, heq⟩ := ha₂A
          have hadj : (G.induce Sᶜ).Adj ⟨d.getVert 1, hd1_notS⟩ u₂ := by
            simpa [hd2, ← heq] using hd12
          have hd1_A₂ : ⟨d.getVert 1, hd1_notS⟩ ∈ A₂.supp :=
            A₂.mem_supp_of_adj_mem_supp hu₂ hadj.symm
          obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
          have hadj1 : (G.induce Sᶜ).Adj u₁ ⟨d.getVert 1, hd1_notS⟩ := hd01
          have hd1_A₁ : ⟨d.getVert 1, hd1_notS⟩ ∈ A₁.supp :=
            A₁.mem_supp_of_adj_mem_supp hu₁ hadj1
          exact hneA ((ConnectedComponent.mem_supp_iff A₁ _).mp hd1_A₁ |>.symm.trans
            ((ConnectedComponent.mem_supp_iff A₂ _).mp hd1_A₂))
        have hd3S : d.getVert 3 ∈ S := by
          by_contra hd3_notS
          obtain ⟨u₂, hu₂, heq⟩ := ha₂A
          have hadj : (G.induce Sᶜ).Adj ⟨d.getVert 3, hd3_notS⟩ u₂ := by
            simpa [hd2, ← heq] using hd23.symm
          have hd3_A₂ : ⟨d.getVert 3, hd3_notS⟩ ∈ A₂.supp :=
            A₂.mem_supp_of_adj_mem_supp hu₂ hadj.symm
          obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
          have hadj1 : (G.induce Sᶜ).Adj u₁ ⟨d.getVert 3, hd3_notS⟩ := hd30.symm
          have hd3_A₁ : ⟨d.getVert 3, hd3_notS⟩ ∈ A₁.supp :=
            A₁.mem_supp_of_adj_mem_supp hu₁ hadj1
          exact hneA ((ConnectedComponent.mem_supp_iff A₁ _).mp hd3_A₁ |>.symm.trans
            ((ConnectedComponent.mem_supp_iff A₂ _).mp hd3_A₂))
        have hne13 : d.getVert 1 ≠ d.getVert 3 := fun heq ↦ by
          have := hd_cyc.getVert_injOn' (by omega : (1 : ℕ) ≤ d.length - 1)
            (by omega : (3 : ℕ) ≤ d.length - 1) heq
          omega
        have ha₁_notS : a₁ ∉ S := by
          obtain ⟨u₁, _, rfl⟩ := ha₁A; exact u₁.2
        have hne0x : a₁ ≠ x := fun h ↦ ha₁_notS (h ▸ Set.mem_insert _ _)
        by_cases h1x : d.getVert 1 = x
        · have hd3X : d.getVert 3 ∈ X :=
            (by simpa [S] using hd3S : d.getVert 3 = x ∨ d.getVert 3 ∈ X).resolve_left
              (fun h ↦ hne13 (h1x.trans h.symm))
          have hadj13 : G.Adj (d.getVert 1) (d.getVert 3) := h1x ▸ hstar _ hd3X
          let w3 : G.Walk a₁ a₁ := Walk.cons hd01 (.cons hadj13 (.cons hd30 .nil))
          have hw3_cyc : w3.IsCycle := by
            rw [Walk.cons_isCycle_iff]
            exact ⟨by simp [hd01.ne.symm, hadj13.ne, hd30.ne],
              by simp [hd01.ne.symm, hadj13.ne, hd30.ne.symm]⟩
          have hw3_sub : ∀ z ∈ w3.support, z ∈ Subtype.val '' A₁.supp ∪ S := by
            intro z hz
            simp only [w3, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inl ha₁A
            · exact Or.inr hd1S
            · exact Or.inr hd3S
            · exact Or.inl ha₁A
          exact absurd (hcycle_in_piece w3 A₁ hw3_sub hw3_cyc) (by simp [w3])
        · by_cases h3x : d.getVert 3 = x
          · have hd1X : d.getVert 1 ∈ X :=
              (by simpa [S] using hd1S : d.getVert 1 = x ∨ d.getVert 1 ∈ X).resolve_left h1x
            have hadj31 : G.Adj (d.getVert 3) (d.getVert 1) := h3x ▸ hstar _ hd1X
            let w3 : G.Walk a₁ a₁ := Walk.cons hd01 (.cons hadj31.symm (.cons hd30 .nil))
            have hw3_cyc : w3.IsCycle := by
              rw [Walk.cons_isCycle_iff]
              exact ⟨by simp [hd01.ne.symm, hadj31.ne.symm, hd30.ne],
                by simp [hd01.ne.symm, hadj31.ne.symm, hd30.ne.symm]⟩
            have hw3_sub : ∀ z ∈ w3.support, z ∈ Subtype.val '' A₁.supp ∪ S := by
              intro z hz
              simp only [w3, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact Or.inl ha₁A
              · exact Or.inr hd1S
              · exact Or.inr hd3S
              · exact Or.inl ha₁A
            exact absurd (hcycle_in_piece w3 A₁ hw3_sub hw3_cyc) (by simp [w3])
          · have hd1X : d.getVert 1 ∈ X :=
              (by simpa [S] using hd1S : d.getVert 1 = x ∨ d.getVert 1 ∈ X).resolve_left h1x
            have hd3X : d.getVert 3 ∈ X :=
              (by simpa [S] using hd3S : d.getVert 3 = x ∨ d.getVert 3 ∈ X).resolve_left h3x
            let w4 : G.Walk a₁ a₁ :=
              Walk.cons hd01 (.cons (hstar _ hd1X).symm (.cons (hstar _ hd3X) (.cons hd30 .nil)))
            have hw4_cyc : w4.IsCycle := by
              rw [Walk.isCycle_def, Walk.isTrail_def]
              refine ⟨?_, by simp [w4], ?_⟩
              · simp [w4, hd01.ne, hd01.ne.symm, hd30.ne, hd30.ne.symm,
                  hne0x, hne0x.symm, hne13, h1x, Ne.symm h3x]
              · simp [w4, hd01.ne.symm, hd30.ne, hne0x.symm, hne13, h1x, Ne.symm h3x]
            have hw4_sub : ∀ z ∈ w4.support, z ∈ Subtype.val '' A₁.supp ∪ S := by
              intro z hz
              simp only [w4, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl ha₁A
              · exact Or.inr hd1S
              · exact Or.inr (Set.mem_insert _ _)
              · exact Or.inr hd3S
              · exact Or.inl ha₁A
            exact absurd (hcycle_in_piece w4 A₁ hw4_sub hw4_cyc) (by simp [w4])
      · push Not at hex
        have hall_piece : ∃ A : (G.induce Sᶜ).ConnectedComponent,
            ∀ z ∈ c.support, z ∈ Subtype.val '' A.supp ∪ S := by
          by_cases hcomp : ∃ w ∈ c.support, w ∈ Sᶜ
          · obtain ⟨w, hw, hwS⟩ := hcomp
            let A := (G.induce Sᶜ).connectedComponentMk ⟨w, hwS⟩
            refine ⟨A, fun z hz ↦ ?_⟩
            by_cases hzS : z ∈ S
            · exact Or.inr hzS
            · let Az := (G.induce Sᶜ).connectedComponentMk ⟨z, hzS⟩
              have hAeq : A = Az := by
                by_contra hne
                exact hex A Az hne
                  ⟨w, hw, ⟨⟨w, hwS⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
                  z hz ⟨⟨z, hzS⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
              exact Or.inl ⟨⟨z, hzS⟩, hAeq ▸ ConnectedComponent.connectedComponentMk_mem, rfl⟩
          · push Not at hcomp
            exact ⟨A₀, fun z hz ↦ Or.inr (by simpa using hcomp z hz)⟩
        obtain ⟨A, hA⟩ := hall_piece
        exact absurd (hcycle_in_piece c A hA hc) (by omega)
  refine isPentagraph_iff.mpr ⟨hgirth, fun u c hc hodd ↦ ?_⟩
  have h5le : 5 ≤ c.length := hgirth c (isInducedCycle_iff.mp hc).1
  by_cases hpiece : ∃ A : (G.induce Sᶜ).ConnectedComponent,
      ∀ z ∈ c.support, z ∈ Subtype.val '' A.supp ∪ S
  · obtain ⟨A, hA⟩ := hpiece
    let c' := c.induce (Subtype.val '' A.supp ∪ S) hA
    have hmap : c'.map (Embedding.induce _).toHom = c := Walk.map_induce c hA
    have hlen : c'.length = c.length := (Walk.length_map _ _).symm.trans (congrArg Walk.length hmap)
    have hc' : IsInducedCycle c' :=
      isInducedCycle_of_map_embedding (Embedding.induce _) (by rwa [hmap])
    exact hlen ▸ (isPentagraph_iff.mp (hpieces A)).2 c' hc' (hlen.symm ▸ hodd)
  · have hcomp_diff : ∃ A₁ A₂ : (G.induce Sᶜ).ConnectedComponent, A₁ ≠ A₂ ∧
        (∃ a₁ ∈ c.support, a₁ ∈ Subtype.val '' A₁.supp) ∧
        (∃ a₂ ∈ c.support, a₂ ∈ Subtype.val '' A₂.supp) := by
      by_contra! hno
      apply hpiece
      by_cases hcomp : ∃ w ∈ c.support, w ∈ Sᶜ
      · obtain ⟨w, hw, hwS⟩ := hcomp
        let A := (G.induce Sᶜ).connectedComponentMk ⟨w, hwS⟩
        refine ⟨A, fun z hz ↦ ?_⟩
        by_cases hzS : z ∈ S
        · exact Or.inr hzS
        · let Az := (G.induce Sᶜ).connectedComponentMk ⟨z, hzS⟩
          have hAeq : A = Az := by
            by_contra hne
            exact hno A Az hne
              ⟨w, hw, ⟨⟨w, hwS⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
              z hz ⟨⟨z, hzS⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
          exact Or.inl ⟨⟨z, hzS⟩, hAeq ▸ ConnectedComponent.connectedComponentMk_mem, rfl⟩
      · push Not at hcomp
        exact ⟨A₀, fun z hz ↦ Or.inr (by simpa using hcomp z hz)⟩
    have hx_not_c : x ∉ c.support := by
      intro hxc
      rcases hcomp_diff with ⟨A₁, A₂, hneA, ⟨a₁, ha₁, ha₁A⟩, ⟨a₂, ha₂, ha₂A⟩⟩
      let d := c.rotate x hxc
      have hd_cyc : IsInducedCycle d := by
        obtain ⟨hcyc, hch⟩ := isInducedCycle_iff.mp hc
        refine isInducedCycle_iff.mpr ⟨hcyc.rotate hxc, ?_⟩
        rw [Walk.isChordless_iff_forall_mem_edges]
        intro p q hp hq hadj
        rw [c.mem_support_rotate_iff x hxc] at hp hq
        rw [(c.rotate_edges x hxc).mem_iff]
        exact hch.mem_edges hp hq hadj
      have hd_len : d.length = c.length := Walk.length_rotate c x hxc
      have ha₁d : a₁ ∈ d.support := (c.mem_support_rotate_iff x hxc).mpr ha₁
      have ha₂d : a₂ ∈ d.support := (c.mem_support_rotate_iff x hxc).mpr ha₂
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha₁d
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha₂d
      have ha₁S : a₁ ∈ Sᶜ := by obtain ⟨u₁, _, rfl⟩ := ha₁A; exact u₁.2
      have ha₂S : a₂ ∈ Sᶜ := by obtain ⟨u₂, _, rfl⟩ := ha₂A; exact u₂.2
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact ha₁S (by rw [← hi_eq, Walk.getVert_zero]; exact Set.mem_insert _ _)
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact ha₂S (by rw [← hj_eq, Walk.getVert_zero]; exact Set.mem_insert _ _)
      have hiL : i < d.length := by
        by_contra! hge
        have heq : i = d.length := by omega
        exact ha₁S (by rw [← hi_eq, heq, Walk.getVert_length]; exact Set.mem_insert _ _)
      have hjL : j < d.length := by
        by_contra! hge
        have heq : j = d.length := by omega
        exact ha₂S (by rw [← hj_eq, heq, Walk.getVert_length]; exact Set.mem_insert _ _)
      have hij_ne : i ≠ j := by
        rintro rfl
        obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
        obtain ⟨u₂, hu₂, heq⟩ := ha₂A
        exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₁).mp hu₁ |>.symm.trans
          ((ConnectedComponent.mem_supp_iff A₂ u₁).mp
            (Subtype.ext (heq.trans (hj_eq.symm.trans hi_eq)) ▸ hu₂)))
      wlog hij : i < j generalizing i j a₁ a₂ A₁ A₂
      · exact this A₂ A₁ hneA.symm a₂ ha₂ ha₂A a₁ ha₁ ha₁A ha₂d ha₁d j hj_eq hj_le i hi_eq hi_le
          ha₂S ha₁S hj0 hi0 hjL hiL hij_ne.symm (by omega)
      have hnot_all : ¬ ∀ k, i ≤ k → k ≤ j → d.getVert k ∈ Sᶜ := by
        intro hall
        have hr := reachable_compl_of_walk_getVert d (le_of_lt hij) hall
        obtain ⟨u₁, hu₁, heq₁⟩ := ha₁A
        obtain ⟨u₂, hu₂, heq₂⟩ := ha₂A
        have hcomp_eq :
            (G.induce Sᶜ).connectedComponentMk ⟨d.getVert i, hall i le_rfl (le_of_lt hij)⟩ =
            (G.induce Sᶜ).connectedComponentMk ⟨d.getVert j, hall j (le_of_lt hij) le_rfl⟩ :=
          ConnectedComponent.sound hr
        have hu₁_eq : (⟨d.getVert i, hall i le_rfl (le_of_lt hij)⟩ : ↥Sᶜ) = u₁ :=
          Subtype.ext (hi_eq.trans heq₁.symm)
        have hu₂_eq : (⟨d.getVert j, hall j (le_of_lt hij) le_rfl⟩ : ↥Sᶜ) = u₂ :=
          Subtype.ext (hj_eq.trans heq₂.symm)
        rw [hu₁_eq, hu₂_eq] at hcomp_eq
        exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₁).mp hu₁ |>.symm.trans
          (hcomp_eq.trans ((ConnectedComponent.mem_supp_iff A₂ u₂).mp hu₂)))
      push Not at hnot_all
      rcases hnot_all with ⟨k, hik, hkj, hkS⟩
      have hk_mem : d.getVert k ∈ S := by simpa using hkS
      have hki : i < k := by
        by_contra! hle
        have : k = i := by omega
        subst this; exact ha₁S (hi_eq ▸ hk_mem)
      have hkj' : k < j := by
        by_contra! hle
        have : k = j := by omega
        subst this; exact ha₂S (hj_eq ▸ hk_mem)
      have hk_ne_0 : k ≠ 0 := by omega
      have hk_ne_1 : k ≠ 1 := by omega
      have hk_ne_last : k ≠ d.length - 1 := by omega
      have hdk_nex : d.getVert k ≠ x := fun h ↦ by
        have := (isInducedCycle_iff.mp hd_cyc).1.getVert_injOn'
          (by omega : 0 ≤ d.length - 1) (by omega : k ≤ d.length - 1)
          (by rw [Walk.getVert_zero]; exact h.symm)
        omega
      have hdkX : d.getVert k ∈ X := hk_mem.resolve_left hdk_nex
      have hadj_xk : G.Adj x (d.getVert k) := hstar _ hdkX
      have hedge : s(x, d.getVert k) ∈ d.edges :=
        (isInducedCycle_iff.mp hd_cyc).2.mem_edges d.start_mem_support
          (d.getVert_mem_support k) hadj_xk
      obtain ⟨m, hm, hm_eq⟩ := (Walk.mk_mem_edges_iff_exists d).mp hedge
      rcases Sym2.eq_iff.mp hm_eq with ⟨hm0, hmk⟩ | ⟨hm0, hmk⟩
      · have h0 := cycle_getVert_eq_iff (isInducedCycle_iff.mp hd_cyc).1
          (by omega) (by omega) (hm0.trans d.getVert_zero.symm)
        have h1 := cycle_getVert_eq_iff (isInducedCycle_iff.mp hd_cyc).1
          (by omega) (by omega) hmk
        rcases h0 with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h1 with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have h0 := cycle_getVert_eq_iff (isInducedCycle_iff.mp hd_cyc).1
          (by omega) (by omega) hm0
        have h1 := cycle_getVert_eq_iff (isInducedCycle_iff.mp hd_cyc).1
          (by omega) (by omega) (hmk.trans d.getVert_zero.symm)
        rcases h0 with h | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h1 with h' | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hx_cX : ∃ y ∈ c.support, y ∈ X := by
      rcases hcomp_diff with ⟨A₁, A₂, hneA, ⟨a₁, ha₁, ha₁A⟩, ⟨a₂, ha₂, ha₂A⟩⟩
      let d := c.rotate a₁ ha₁
      have ha₂d : a₂ ∈ d.support := (c.mem_support_rotate_iff a₁ ha₁).mpr ha₂
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha₂d
      have hnot_all : ¬ ∀ k, 0 ≤ k → k ≤ j → d.getVert k ∈ Sᶜ := by
        intro hall
        have hr := reachable_compl_of_walk_getVert d (Nat.zero_le j) hall
        obtain ⟨u₁, hu₁, rfl⟩ := ha₁A
        obtain ⟨u₂, hu₂, heq⟩ := ha₂A
        have hd0 : d.getVert 0 = u₁.1 := Walk.getVert_zero d
        have hcomp_eq := ConnectedComponent.sound hr
        have h1 : (⟨d.getVert 0, hall 0 le_rfl (Nat.zero_le j)⟩ : ↥Sᶜ) = u₁ := Subtype.ext hd0
        have h2 : (⟨d.getVert j, hall j (Nat.zero_le j) le_rfl⟩ : ↥Sᶜ) = u₂ :=
          Subtype.ext (hj_eq.trans heq.symm)
        rw [h1, h2] at hcomp_eq
        exact hneA ((ConnectedComponent.mem_supp_iff A₁ u₁).mp hu₁ |>.symm.trans
          (hcomp_eq.trans ((ConnectedComponent.mem_supp_iff A₂ u₂).mp hu₂)))
      push Not at hnot_all
      rcases hnot_all with ⟨k, _, hkj, hkS⟩
      have hk_mem : d.getVert k ∈ S := by simpa using hkS
      have hdk_mem_c : d.getVert k ∈ c.support :=
        (c.mem_support_rotate_iff a₁ ha₁).mp (d.getVert_mem_support k)
      have hdk_nex : d.getVert k ≠ x := fun h ↦ hx_not_c (h ▸ hdk_mem_c)
      exact ⟨d.getVert k, hdk_mem_c, hk_mem.resolve_left hdk_nex⟩
    obtain ⟨y₀, hy₀, hy₀X⟩ := hx_cX
    let c' := c.rotate y₀ hy₀
    have hc'_ind : IsInducedCycle c' := by
      obtain ⟨hcyc, hch⟩ := isInducedCycle_iff.mp hc
      refine isInducedCycle_iff.mpr ⟨hcyc.rotate hy₀, ?_⟩
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro p q hp hq hadj
      rw [c.mem_support_rotate_iff y₀ hy₀] at hp hq
      rw [(c.rotate_edges y₀ hy₀).mem_iff]
      exact hch.mem_edges hp hq hadj
    have hx_not_c' : x ∉ c'.support := fun hx' ↦
      hx_not_c ((c.mem_support_rotate_iff y₀ hy₀).mp hx')
    have hc'_len : c'.length = c.length := Walk.length_rotate c y₀ hy₀
    have h_two_X : ∃ m : ℕ, 0 < m ∧ m < c'.length ∧ c'.getVert m ∈ X := by
      by_contra! hno
      have hall_compl : ∀ k, 1 ≤ k → k ≤ c'.length - 1 → c'.getVert k ∈ Sᶜ := by
        intro k hk1 hkL hmem
        have hmemS : c'.getVert k ∈ S := by simpa using hmem
        have hne : c'.getVert k ≠ x := fun h ↦ hx_not_c' (h ▸ c'.getVert_mem_support k)
        exact hno k (by omega) (by omega) (hmemS.resolve_left hne)
      have hc'1_compl : c'.getVert 1 ∈ Sᶜ := hall_compl 1 le_rfl (by omega)
      let A := (G.induce Sᶜ).connectedComponentMk ⟨c'.getVert 1, hc'1_compl⟩
      apply hpiece
      refine ⟨A, fun z hz ↦ ?_⟩
      have hzd : z ∈ c'.support := (c.mem_support_rotate_iff y₀ hy₀).mpr hz
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hzd
      by_cases hk0 : k = 0 ∨ k = c'.length
      · rcases hk0 with rfl | rfl
        · exact Or.inr (Set.mem_insert_of_mem _ (by simpa using hy₀X))
        · exact Or.inr (Set.mem_insert_of_mem _ (by simpa [Walk.getVert_length] using hy₀X))
      · have hr := reachable_compl_of_walk_getVert c' (by omega : 1 ≤ k) fun t ht1 htk ↦
          hall_compl t ht1 (by omega)
        refine Or.inl ⟨⟨c'.getVert k, hall_compl k (by omega) (by omega)⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound hr).symm
    obtain ⟨m, hm0, hmL, hmX⟩ := h_two_X
    have heven_tail : ∀ n a : ℕ, a ≤ c'.length → c'.getVert a ∈ X →
        (a = 0 → ∃ m', a < m' ∧ m' < c'.length ∧ c'.getVert m' ∈ X) →
        c'.length - a = n → Even (c'.length - a) := by
      intro n
      induction n using Nat.strong_induction_on with | ind n ih =>
      intro a ha_le haX hm_a hn
      by_cases ha_end : a = c'.length
      · rw [ha_end, Nat.sub_self]; exact Even.zero
      · have hex_next : ∃ b : ℕ, a < b ∧ b ≤ c'.length ∧ c'.getVert b ∈ X := by
          by_cases ha0 : a = 0
          · obtain ⟨m', hm1, hm2, hm3⟩ := hm_a ha0
            exact ⟨m', hm1, le_of_lt hm2, hm3⟩
          · exact ⟨c'.length, by omega, le_rfl, by simpa [Walk.getVert_length] using hy₀X⟩
        let B : Set ℕ := {b : ℕ | a < b ∧ b ≤ c'.length ∧ c'.getVert b ∈ X}
        have hB : B.Nonempty := hex_next
        let b := sInf B
        obtain ⟨hab, hb_le, hbX⟩ : a < b ∧ b ≤ c'.length ∧ c'.getVert b ∈ X := Nat.sInf_mem hB
        have hb_min : ∀ k, a < k → k < b → c'.getVert k ∉ X := by
          intro k hak hkb hkX
          have hle : b ≤ k := Nat.sInf_le (s := B) ⟨hak, by omega, hkX⟩
          omega
        have hlt_len : b - a < c'.length := by
          by_cases ha0 : a = 0
          · obtain ⟨m', hm1, hm2, hm3⟩ := hm_a ha0
            have hle : b ≤ m' := Nat.sInf_le (s := B) ⟨hm1, le_of_lt hm2, hm3⟩
            omega
          · omega
        have hne_ab : c'.getVert a ≠ c'.getVert b := by
          intro heq
          rcases cycle_getVert_eq_iff (isInducedCycle_iff.mp hc'_ind).1 ha_le hb_le heq
            with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hp_ind := isInducedPath_drop_take_of_isInducedCycle hc'_ind hab hb_le hlt_len
          (hX_indep haX hbX)
        have h_end : (c'.drop a).getVert (b - a) = c'.getVert b := by
          rw [Walk.drop_getVert, show a + (b - a) = b by omega]
        have hp_int : interiorVerts ((c'.drop a).take (b - a)) ⊆ Sᶜ := by
          intro z hz
          obtain ⟨hzsupp, hza, hzb⟩ :=
            (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hp_ind).1).mp hz
          obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hzsupp
          rw [Walk.take_getVert, Walk.drop_getVert]
          have hilen : ((c'.drop a).take (b - a)).length = b - a := by
            rw [Walk.take_length, Walk.drop_length]; omega
          have hi_lt : min (b - a) i < b - a := by
            by_contra! hge
            have hieq : min (b - a) i = b - a := by omega
            apply hzb
            rw [Walk.take_getVert, Walk.drop_getVert, hieq, show a + (b - a) = b by omega, h_end]
          have hi_pos : 0 < min (b - a) i := by
            by_contra! h0
            have hieq : min (b - a) i = 0 := by omega
            apply hza
            rw [Walk.take_getVert, Walk.drop_getVert, hieq, Nat.add_zero]
          have hk_notX := hb_min (a + min (b - a) i) (by omega) (by omega)
          have hk_nex : c'.getVert (a + min (b - a) i) ≠ x := fun h ↦
            hx_not_c' (h ▸ c'.getVert_mem_support _)
          intro hmemS
          exact (hmemS.elim hk_nex hk_notX)
        have hev_p := heven haX (h_end.symm ▸ hbX) (h_end.symm ▸ hne_ab) _ hp_ind hp_int
        rw [Walk.take_length, Walk.drop_length, min_eq_left (by omega)] at hev_p
        have hev_rem := ih (c'.length - b) (by omega) b hb_le hbX (fun h ↦ by omega) rfl
        rw [show c'.length - a = (b - a) + (c'.length - b) by omega]
        exact hev_p.add hev_rem
    have hev_c' := heven_tail c'.length 0 (Nat.zero_le _) (by simpa using hy₀X)
      (fun _ ↦ ⟨m, hm0, hmL, hmX⟩) (Nat.sub_zero _)
    rw [hc'_len] at hev_c'
    exact absurd hodd (Nat.not_odd_iff_even.mpr hev_c')

end Reversibility

end Papers.arxiv_2201_11505
