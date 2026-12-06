module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898v1, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03898.Defs
public import PaperLib.Combinatorics.Hypergraph.HighGirthMulticolor
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import PaperLib.Combinatorics.Ramsey.CliqueFreeRamsey
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Ramsey Pillars and Tree Gadgets

Formalization of the external Ramsey and hypergraph pillars together with the Section 4 tree
gadgets in Boyadzhiyska, Clemens, Gupta, and Rollin,
*Ramsey equivalence for asymmetric pairs of graphs* (`arXiv:2206.03898v1`,
DOI `10.1137/23m1558239`, CC BY 4.0):

## Main declarations

- `Papers.arxiv_2206_03898.nr_cliqueNumber`, `Papers.arxiv_2206_03898.nr_cliqueFree`,
  `Papers.arxiv_2206_03898.max_cliqueNum_eq_of_areRamseyEquiv`: Nešetřil–Rödl clique-number
  theorem and clique-number invariance under asymmetric Ramsey equivalence.
- `Papers.arxiv_2206_03898.erdos_hajnal_high_girth_minDegree`,
  `Papers.arxiv_2206_03898.folkman_vertex_ramsey_cliqueFree`: Erdős–Hajnal high-girth
  minimum-degree uniform hypergraphs and Folkman's clique-free vertex-Ramsey graphs.
- `Papers.arxiv_2206_03898.kAryTree`,
  `Papers.arxiv_2206_03898.rootedTree_isContained_kAryTree`,
  `Papers.arxiv_2206_03898.tree_branch_isContained_kAryTree`: `k`-ary rooted trees `U_{k, i}`.
- `Papers.arxiv_2206_03898.lambdaGadget`, `Papers.arxiv_2206_03898.obs_lambdaRamsey`,
  `Papers.arxiv_2206_03898.lambdaPhi_free`: `Λ_i(T, Γ)` gadget and Claim 4.2.
- `Papers.arxiv_2206_03898.cGadget`, `Papers.arxiv_2206_03898.obs_cRamsey`,
  `Papers.arxiv_2206_03898.cGadgetPhi`: `C` gadget and Claim 4.3.

## Source correspondence

- `paper.tex:179-183` (Theorem 1.4): `nr_cliqueNumber`,
  `max_cliqueNum_eq_of_areRamseyEquiv`.
- `paper.tex:708-728` (Claim 4.2): `kAryTree`, `lambdaGadget`,
  `obs_lambdaRamsey`, `lambdaPhi_free`.
- `paper.tex:761-776` (Claim 4.3): `folkman_vertex_ramsey_cliqueFree`, `cGadget`,
  `obs_cRamsey`, `cGadgetPhi`.
- `paper.tex:814` (Erdős–Hajnal 1966): `erdos_hajnal_high_girth_minDegree`.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph
open scoped Hypergraph

/-! ### 1. Nešetřil–Rödl Clique Number and Diameter Containment -/

section CliqueAndDiam

private lemma fin2_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by fin_cases x <;> simp_all

private lemma labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {k : K} {x y : V} : (C.labelGraph k).Adj x y ↔ ∃ H : G.Adj x y, C.get x y H = k :=
  EdgeLabeling.labelGraph_adj x y

private lemma exists_top_isContained_of_pred_and_adj {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (f : Fin (t - 1) → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b : Fin (t - 1)}, a ≠ b → G.Adj (f a) (f b))
    (z : V) (hz : ∀ k : Fin (t - 1), G.Adj (f k) z) : (⊤ : SimpleGraph (Fin t)) ⊑ G := by
  let K : Fin t → V := fun m ↦ if hm : m.1 < t - 1 then f ⟨m.1, hm⟩ else z
  have hK_inj : Function.Injective K := fun m₁ m₂ hm ↦ by
    by_cases h₁ : m₁.1 < t - 1 <;> by_cases h₂ : m₂.1 < t - 1
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm
      exact Fin.ext (congrArg (@Fin.val (t - 1)) (hf_inj hm))
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm; exact absurd hm (hz _).ne
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm; exact absurd hm.symm (hz _).ne
    · exact Fin.ext (by omega)
  refine ⟨⟨⟨K, fun {m₁ m₂} hmm ↦ ?_⟩, hK_inj⟩⟩
  by_cases h₁ : m₁.1 < t - 1 <;> by_cases h₂ : m₂.1 < t - 1
  · simp only [K, h₁, h₂, ↓reduceDIte]
    exact hf_adj (fun h ↦ hmm (Fin.ext (congrArg (@Fin.val (t - 1)) h)))
  · simp only [K, h₁, h₂, ↓reduceDIte]; exact hz ⟨m₁.1, h₁⟩
  · simp only [K, h₁, h₂, ↓reduceDIte]; exact (hz ⟨m₂.1, h₂⟩).symm
  · exact absurd (Fin.ext (by omega) : m₁ = m₂) hmm

private lemma cliqueFree_of_forall_mem_range {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {t : ℕ} (emb : G ↪g H) (hG : G.CliqueFree t)
    {S : Finset W} (hS : H.IsNClique t S) (hall : ∀ z ∈ S, ∃ x, z = emb x) : False := by
  classical
  let S' := S.preimage emb emb.injective.injOn
  have hmap : S'.image emb = S := by
    ext z; simp only [S', Finset.mem_image, Finset.mem_preimage]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ let ⟨x, hx⟩ := hall z hz; ⟨x, hx ▸ hz, hx.symm⟩⟩
  refine hG S' ⟨fun x₁ hx₁ x₂ hx₂ hne ↦ emb.map_rel_iff.mp (hS.isClique
    (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂) (emb.injective.ne hne)),
    by rw [← hS.card_eq, ← hmap, Finset.card_image_of_injective S' emb.injective]⟩

/-- **Nešetřil–Rödl clique-number theorem** (Theorem 1.4, `paper.tex:179-181`). -/
theorem nr_cliqueNumber {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.cliqueNum = max G.cliqueNum H.cliqueNum ∧ F.IsEdgeRamsey₂ G H :=
  exists_cliqueNum_eq_isEdgeRamsey₂ G H

/-- Clique-free two-color Nešetřil–Rödl edge-Ramsey theorem. -/
theorem nr_cliqueFree {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {k : ℕ}
    (hG : G.CliqueFree k) (hH : H.CliqueFree k) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.CliqueFree k ∧ F.IsEdgeRamsey₂ G H :=
  exists_cliqueFree_isEdgeRamsey₂ hG hH

/-- Graph containment `G ⊑ H` implies `G.cliqueNum ≤ H.cliqueNum` when `H` is finite. -/
theorem cliqueNum_le_of_isContained {W₀ W₁ : Type*} [Finite W₁]
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} (h : G ⊑ H) : G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨f⟩ := h; have : Finite W₀ := Finite.of_injective f f.injective
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hs' : H.IsClique (s.map f.toEmbedding) := fun a ha b hb hab ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact f.toHom.map_adj (hs.isClique hx hy (fun hxy ↦ hab (congrArg f hxy)))
  simpa [hs.card_eq] using hs'.card_le_cliqueNum

private lemma not_bot_isEdgeRamsey₂ {A W₀ W₁ : Type*} {G : SimpleGraph W₀}
    {H : SimpleGraph W₁} (hG : G ≠ ⊥) (hH : H ≠ ⊥) :
    ¬ (⊥ : SimpleGraph A).IsEdgeRamsey₂ G H := fun hRam ↦ by
  rcases isEdgeRamsey₂_iff.mp hRam (fun _ ↦ 0) with h0 | h1
  · exact free_bot hG (h0.mono_right (EdgeLabeling.labelGraph_le _))
  · exact free_bot hH (h1.mono_right (EdgeLabeling.labelGraph_le _))

/-- If `(G, H) ~ (G', H')` with `G ≠ ⊥` and `H ≠ ⊥`, then `G' ≠ ⊥` and `H' ≠ ⊥`. -/
theorem ne_bot_of_areRamseyEquiv {W₀ W₁ W₀' W₁' : Type*} [Finite W₀'] [Finite W₁']
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'}
    (hG : G ≠ ⊥) (hH : H ≠ ⊥) (h : AreRamseyEquiv G H G' H') : G' ≠ ⊥ ∧ H' ≠ ⊥ := by
  refine ⟨fun hG' ↦ not_bot_isEdgeRamsey₂ (A := W₀') hG hH ?_,
    fun hH' ↦ not_bot_isEdgeRamsey₂ (A := W₁') hG hH ?_⟩
  · exact (h.isEdgeRamsey₂_iff (⊥ : SimpleGraph W₀')).mpr (isEdgeRamsey₂_iff.mpr fun _ ↦
      Or.inl ⟨⟨⟨id, fun hadj ↦ False.elim (by rw [hG'] at hadj; exact hadj)⟩,
        Function.injective_id⟩⟩)
  · exact (h.isEdgeRamsey₂_iff (⊥ : SimpleGraph W₁')).mpr (isEdgeRamsey₂_iff.mpr fun _ ↦
      Or.inr ⟨⟨⟨id, fun hadj ↦ False.elim (by rw [hH'] at hadj; exact hadj)⟩,
        Function.injective_id⟩⟩)

private lemma max_cliqueNum_le_of_areRamseyEquiv {A₀ A₁ B₀ B₁ : Type*}
    [Finite A₀] [Finite A₁]
    {G₀ : SimpleGraph A₀} {H₀ : SimpleGraph A₁} {G₁ : SimpleGraph B₀} {H₁ : SimpleGraph B₁}
    (hG₁ : G₁ ≠ ⊥) (hH₁ : H₁ ≠ ⊥) (heq : AreRamseyEquiv G₀ H₀ G₁ H₁) :
    max G₁.cliqueNum H₁.cliqueNum ≤ max G₀.cliqueNum H₀.cliqueNum := by
  obtain ⟨V, _, F, hFω, hFR⟩ := nr_cliqueNumber G₀ H₀
  have hFR₁ : F.IsEdgeRamsey₂ G₁ H₁ := (heq.isEdgeRamsey₂_iff F).mp hFR
  have hG₁F : G₁ ⊑ F := (isEdgeRamsey₂_iff.mp hFR₁ (fun _ ↦ 0)).elim
    (fun h0 ↦ h0.mono_right (EdgeLabeling.labelGraph_le _))
    (fun h1 ↦ False.elim (free_bot hH₁ (h1.mono_right fun {_ _} hxy ↦
      False.elim (one_ne_zero (labelGraph_adj_iff_get.mp hxy).2.symm))))
  have hH₁F : H₁ ⊑ F := (isEdgeRamsey₂_iff.mp hFR₁ (fun _ ↦ 1)).elim
    (fun h0 ↦ False.elim (free_bot hG₁ (h0.mono_right fun {_ _} hxy ↦
      False.elim (zero_ne_one (labelGraph_adj_iff_get.mp hxy).2.symm))))
    (fun h1 ↦ h1.mono_right (EdgeLabeling.labelGraph_le _))
  rw [← hFω]; exact max_le (cliqueNum_le_of_isContained hG₁F) (cliqueNum_le_of_isContained hH₁F)

/-- **Clique-number invariance under Ramsey equivalence** (`paper.tex:183`). -/
theorem max_cliqueNum_eq_of_areRamseyEquiv {W₀ W₁ W₀' W₁' : Type*}
    [Finite W₀] [Finite W₁] [Finite W₀'] [Finite W₁']
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'}
    (hG : G ≠ ⊥) (hH : H ≠ ⊥) (h : AreRamseyEquiv G H G' H') :
    max G.cliqueNum H.cliqueNum = max G'.cliqueNum H'.cliqueNum := by
  obtain ⟨hG', hH'⟩ := ne_bot_of_areRamseyEquiv hG hH h
  exact le_antisymm (max_cliqueNum_le_of_areRamseyEquiv hG hH h.symm)
    (max_cliqueNum_le_of_areRamseyEquiv hG' hH' h)

/-- Any copy of a tree `T` in a graph `R` yields a simple path in `R` of length `T.diam`. -/
theorem IsTree.exists_isPath_length_eq_diam_of_isContained {W V : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) {R : SimpleGraph V} (hTR : T ⊑ R) :
    ∃ (x y : V) (q : R.Walk x y), q.IsPath ∧ q.length = T.diam := by
  have := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam; obtain ⟨f⟩ := hTR
  let p := hT.uniquePath a b
  have hlen : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  refine ⟨f a, f b, p.map f.toHom, ?_, by simp [hlen]⟩
  rw [Walk.isPath_def, Walk.support_map]
  exact (hT.uniquePath_isPath a b).support_nodup.map f.injective

/-- Any copy of a tree `T` in an acyclic graph `R` realizes distance `T.diam` in `R`. -/
theorem IsTree.exists_dist_eq_diam_of_isContained_isAcyclic {W V : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) {R : SimpleGraph V} (hR : R.IsAcyclic) (hTR : T ⊑ R) :
    ∃ x y : V, R.Reachable x y ∧ R.dist x y = T.diam := by
  obtain ⟨x, y, q, hq, hlen⟩ := IsTree.exists_isPath_length_eq_diam_of_isContained hT hTR
  obtain ⟨r, hr, hrlen⟩ := q.reachable.exists_path_of_dist
  have hreq : r = q := Subtype.ext_iff.mp ((hR.subsingleton_path x y).elim ⟨r, hr⟩ ⟨q, hq⟩)
  exact ⟨x, y, q.reachable, hrlen.symm.trans (hreq ▸ hlen)⟩

/-- If a tree `T` is contained in a finite tree `R`, then `T.diam ≤ R.diam`. -/
theorem IsTree.diam_le_of_isContained_isTree {W V : Type*} [Finite V]
    {T : SimpleGraph W} (hT : T.IsTree) {R : SimpleGraph V} (hR : R.IsTree) (hTR : T ⊑ R) :
    T.diam ≤ R.diam := by
  have := hR.connected.nonempty
  obtain ⟨x, y, _, hdist⟩ :=
    IsTree.exists_dist_eq_diam_of_isContained_isAcyclic hT hR.isAcyclic hTR
  rw [← hdist]; exact R.dist_le_diam (R.connected_iff_ediam_ne_top.mp hR.connected)

end CliqueAndDiam

/-! ### 2. High-Girth High-Minimum-Degree Hypergraphs and Folkman's Theorem -/

section HypergraphAndFolkman

private lemma iso_degree_eq {V W : Type*} {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) (x : V(G)) : H.degree (φ.toEquiv x).1 = G.degree x.1 := by
  classical
  have himg : Hypergraph.mapSet φ.toEquiv '' G.incEdges x.1 = H.incEdges (φ.toEquiv x).1 := by
    ext e'; simp only [Set.mem_image, Hypergraph.mem_incEdges_iff]; constructor
    · rintro ⟨e, ⟨heE, hxe⟩, rfl⟩
      exact ⟨(φ.mapSet_mem_edgeSet_iff (G.subset_vertexSet_of_mem_edgeSet heE)).mpr heE,
        (Hypergraph.val_mem_mapSet_iff φ.toEquiv x).mpr hxe⟩
    · rintro ⟨he'E, hxe'⟩; let e := Hypergraph.mapSet φ.toEquiv.symm e'
      have hm : Hypergraph.mapSet φ.toEquiv e = e' :=
        Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet he'E)
      exact ⟨e, ⟨(φ.mapSet_mem_edgeSet_iff
          (Hypergraph.mapSet_subset_vertexSet φ.toEquiv.symm e')).mp (by rw [hm]; exact he'E),
        (Hypergraph.val_mem_mapSet_iff φ.toEquiv x).mp (by rw [hm]; exact hxe')⟩, hm⟩
  have hinj : Set.InjOn (Hypergraph.mapSet φ.toEquiv) (G.incEdges x.1) := fun _ h₁ _ h₂ h ↦ by
    rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet h₁.1),
      ← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet h₂.1), h]
  rw [Hypergraph.degree_def, Hypergraph.degree_def, ← himg, hinj.ncard_image]

private lemma empty_isKColorable {n t kt : ℕ} (ht : 2 ≤ t) (hkt : 1 ≤ kt)
    {H : Hypergraph (Fin n)} (hUnif : H.IsUniform t) :
    (H.induce ((∅ : Finset (Fin n)) : Set (Fin n))).IsKColorable kt := by
  refine Hypergraph.isKColorable_of_empty_edges hkt (Set.eq_empty_iff_forall_notMem.mpr ?_)
  rintro e ⟨he, hesub⟩; rw [Finset.coe_empty, Set.subset_empty_iff] at hesub
  have hcard := hUnif.ncard_eq he; rw [hesub, Set.ncard_empty] at hcard; omega

private lemma exists_nonempty_minDegree_induce {n t kt : ℕ} (ht : 2 ≤ t) (hkt : 1 ≤ kt)
    {H : Hypergraph (Fin n)} (hV : V(H) = Set.univ) (hUnif : H.IsUniform t) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      ¬ (H.induce (S : Set (Fin n))).IsKColorable kt →
      ∃ S₀ : Finset (Fin n), S₀.Nonempty ∧ ¬ (H.induce (S₀ : Set (Fin n))).IsKColorable kt ∧
        ∀ v ∈ S₀, kt ≤ (H.induce (S₀ : Set (Fin n))).degree v := by
  intro m; induction m with
  | zero =>
    intro S hm hnot; obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    exact (hnot (empty_isKColorable ht hkt hUnif)).elim
  | succ m ih =>
    intro S hm hnot
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hnot (h ▸ empty_isKColorable ht hkt hUnif)
    by_cases hdeg : ∀ v ∈ S, kt ≤ (H.induce (S : Set (Fin n))).degree v
    · exact ⟨S, hSne, hnot, hdeg⟩
    · push Not at hdeg; obtain ⟨v, hvS, hvdeg⟩ := hdeg
      let G := H.induce (S : Set (Fin n))
      refine ih (S.erase v) (by rw [Finset.card_erase_of_mem hvS]; omega) fun ⟨c, hc⟩ ↦ hnot ?_
      have hI_fin : (G.incEdges v).Finite :=
        (H.finite_incEdges (by rw [hV]; exact Set.finite_univ) v).subset fun _ he ↦ ⟨he.1.1, he.2⟩
      have hI_card : hI_fin.toFinset.card < kt := by
        rw [← Set.ncard_eq_toFinset_card _ hI_fin]; exact hvdeg
      have hw_ex : ∀ e : hI_fin.toFinset, ∃ w : Fin n, w ∈ e.1 ∧ w ≠ v := fun e ↦ by
        have heG := hI_fin.mem_toFinset.mp e.2
        have hne : (e.1 \ {v}).Nonempty := by
          rw [← Set.ncard_pos ((hUnif.finite_of_mem heG.1.1).subset Set.sdiff_subset),
            Set.ncard_sdiff_singleton_of_mem heG.2, hUnif.ncard_eq heG.1.1]; omega
        obtain ⟨w, hw⟩ := hne; exact ⟨w, hw.1, hw.2⟩
      have hbad : (Finset.univ.image (fun e : hI_fin.toFinset ↦ c (hw_ex e).choose)).card <
          (Finset.univ : Finset (Fin kt)).card := by
        calc _ ≤ (Finset.univ : Finset hI_fin.toFinset).card := Finset.card_image_le
          _ = hI_fin.toFinset.card := Fintype.card_coe _
          _ < kt := hI_card
          _ = (Finset.univ : Finset (Fin kt)).card := (Fintype.card_fin kt).symm
      obtain ⟨a, _, ha_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
      let c' : Fin n → Fin kt := Function.update c v a
      refine ⟨c', (Hypergraph.isProperColoring_def G c').mpr fun e heG ↦ ?_⟩
      obtain ⟨heH, heS⟩ := Hypergraph.mem_induce_edgeSet_iff.mp heG
      by_cases hve : v ∈ e
      · let e₀ : hI_fin.toFinset := ⟨e, hI_fin.mem_toFinset.mpr ⟨heG, hve⟩⟩
        have hws := (hw_ex e₀).choose_spec
        refine ⟨v, hve, (hw_ex e₀).choose, hws.1, fun heq ↦ ha_bad (Finset.mem_image.mpr
          ⟨e₀, Finset.mem_univ _, ((Function.update_of_ne hws.2 a c).symm.trans heq.symm).trans
            (Function.update_self v a c)⟩)⟩
      · have heS' : e ⊆ ((S.erase v : Finset (Fin n)) : Set (Fin n)) := fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hve (h ▸ hx), heS hx⟩)
        obtain ⟨x, hx, y, hy, hxy⟩ := (Hypergraph.isProperColoring_def _ c).mp hc e
          (Hypergraph.mem_induce_edgeSet_iff.mpr ⟨heH, heS'⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        dsimp only [c']; rw [Function.update_of_ne (fun h : x = v ↦ hve (h ▸ hx)),
          Function.update_of_ne (fun h : y = v ↦ hve (h ▸ hy))]; exact hxy

/-- **Erdős–Hajnal high-girth minimum-degree uniform hypergraph theorem** (`V(H) = Set.univ`). -/
theorem erdos_hajnal_high_girth_minDegree_univ {t kt g : ℕ} (ht : 2 ≤ t) (hkt : 1 ≤ kt) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      1 ≤ n ∧ V(H) = Set.univ ∧ E(H).Nonempty ∧ H.IsUniform t ∧ (g : ℕ∞) < H.egirth ∧
        ∀ v ∈ V(H), kt ≤ H.degree v := by
  classical
  obtain ⟨n', H', -, hV', hUnif', hGirth', hNotK'⟩ :=
    Hypergraph.exists_uniform_egirth_gt_and_not_isKColorable ht hkt g
  have hnot_univ :
      ¬ (H'.induce ((Finset.univ : Finset (Fin n')) : Set (Fin n'))).IsKColorable kt := fun hc ↦
    hNotK' (hc.of_isSubhypergraph (Hypergraph.isSubhypergraph_iff.mpr
      ⟨by simp [hV'], fun e he ↦ Hypergraph.mem_induce_edgeSet_iff.mpr ⟨he, by simp⟩⟩))
  obtain ⟨S₀, ⟨x₀, hx₀⟩, hnotS₀, hdegS₀⟩ :=
    exists_nonempty_minDegree_induce ht hkt hV' hUnif' n' Finset.univ (by simp) hnot_univ
  let G := H'.induce (S₀ : Set (Fin n')); have hGV : V(G) = (S₀ : Set (Fin n')) := by simp [G, hV']
  have : Fintype V(G) := (Set.toFinite V(G)).fintype
  have : Nonempty V(G) := ⟨⟨x₀, hGV ▸ hx₀⟩⟩
  let eV : V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)
  let H := G.transportToUniv eV; let φ : G.Iso H := G.transportToUnivIso eV
  have hG_Ene : E(G).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hE ↦ hnotS₀ (Hypergraph.isKColorable_of_empty_edges hkt hE)
  refine ⟨Fintype.card V(G), H, Fintype.card_pos, rfl, ?_, φ.isUniform fun _ he ↦ hUnif' _ he.1,
    φ.egirth_eq ▸ lt_of_lt_of_le hGirth'
      (Hypergraph.egirth_anti_of_isSubhypergraph (H'.isSubhypergraph_induce _)), fun v _ ↦ ?_⟩
  · obtain ⟨e, he⟩ := hG_Ene
    exact ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he⟩
  · let x : V(G) := φ.toEquiv.symm ⟨v, Set.mem_univ v⟩
    have hxv : (φ.toEquiv x).1 = v :=
      congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨v, Set.mem_univ v⟩)
    rw [← hxv, iso_degree_eq φ x]; exact hdegS₀ x.1 (Finset.mem_coe.mp (hGV ▸ x.2))

/-- **Erdős–Hajnal high-girth minimum-degree uniform hypergraph theorem**
(`erdos_chromatic_1966`, `paper.tex:814`). -/
theorem erdos_hajnal_high_girth_minDegree {t kt g : ℕ} (ht : 2 ≤ t) (hkt : 1 ≤ kt) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      1 ≤ n ∧ V(H).Nonempty ∧ E(H).Nonempty ∧ H.IsUniform t ∧ (g : ℕ∞) < H.egirth ∧
        ∀ v ∈ V(H), kt ≤ H.degree v := by
  obtain ⟨n, H, hn, hV, hE, hU, hG, hdeg⟩ :=
    erdos_hajnal_high_girth_minDegree_univ ht hkt (g := g)
  exact ⟨n, H, hn, hV ▸ ⟨⟨0, hn⟩, Set.mem_univ _⟩, hE, hU, hG, hdeg⟩

/-- **Folkman's theorem** (`folkman1970graphs`, `paper.tex:761-762`): for `t ≥ 3`, there exists
a finite `K_t`-free simple graph `J` that is vertex-Ramsey for two copies of `K_{t - 1}`. -/
theorem folkman_vertex_ramsey_cliqueFree {t : ℕ} (ht : 3 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V),
      J.CliqueFree t ∧
        J.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin (t - 1)))) := by
  classical
  obtain ⟨n, H, -, -, hUnif, hGirth, hNotK⟩ :=
    Hypergraph.exists_uniform_egirth_gt_and_not_isKColorable (r := t - 1) (k := 2)
      (by omega) (by omega) 3
  let J := H.primalGraph
  have hJfree : J.CliqueFree t := fun K hK ↦ by
    have hK_card : K.card = t := hK.card_eq
    obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨b, hbK⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem haK, hK_card]; omega : 0 < (K.erase a).card)
    have hab : a ≠ b := (Finset.ne_of_mem_erase hbK).symm
    have hbK' : b ∈ K := Finset.mem_of_mem_erase hbK
    obtain ⟨-, e₁, he₁, ha₁, hb₁⟩ := Hypergraph.primalGraph_adj.mp (hK.isClique haK hbK' hab)
    have hex_c : ∃ c ∈ K, c ∉ e₁ := by
      by_contra! hsub
      have hle : (K : Set (Fin n)).ncard ≤ e₁.ncard :=
        Set.ncard_le_ncard hsub (hUnif.finite_of_mem he₁)
      rw [Set.ncard_coe_finset, hK_card, hUnif.ncard_eq he₁] at hle; omega
    obtain ⟨c, hcK, hc₁⟩ := hex_c
    have hac : a ≠ c := fun h ↦ hc₁ (h ▸ ha₁); have hbc : b ≠ c := fun h ↦ hc₁ (h ▸ hb₁)
    obtain ⟨-, e₂, he₂, ha₂, hc₂⟩ := Hypergraph.primalGraph_adj.mp (hK.isClique haK hcK hac)
    obtain ⟨-, e₃, he₃, hb₃, hc₃⟩ := Hypergraph.primalGraph_adj.mp (hK.isClique hbK' hcK hbc)
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ hc₁ (h ▸ hc₂); have he₁₃ : e₁ ≠ e₃ := fun h ↦ hc₁ (h ▸ hc₃)
    have he₂₃ : e₂ ≠ e₃ := fun h ↦ by
      subst h; exact hab ((Hypergraph.three_le_egirth_iff_isLinear.mp
        (le_of_lt hGirth)).inter_subsingleton he₁ he₂ he₁₂ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₃⟩)
    let w : H.Walk a a := .cons e₁ he₁ ha₁ hb₁ hab (.cons e₃ he₃ hb₃ hc₃ hbc
      (.cons e₂ he₂ hc₂ ha₂ hac.symm (.nil (H.mem_vertexSet_of_mem_edgeSet he₁ ha₁))))
    have hw : w.IsCycle := Hypergraph.Walk.isCycle_iff.mpr
      ⟨by simp [w], by simp [w, hbc, hab.symm, hac.symm], by simp [w, he₁₃, he₁₂, he₂₃.symm]⟩
    have hlt := Hypergraph.lt_egirth.mp hGirth a w hw; simp [w] at hlt
  have hJram : J.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin (t - 1)))) := by
    rw [isVertexRamsey_iff]; intro c
    have hnot : ¬ H.IsProperColoring c := fun hp ↦ hNotK ⟨c, hp⟩
    rw [Hypergraph.isProperColoring_def] at hnot; push Not at hnot; obtain ⟨e, he, hmono⟩ := hnot
    have he_fin : e.Finite := hUnif.finite_of_mem he
    have he_card : he_fin.toFinset.card = t - 1 := by
      rw [← Set.ncard_eq_toFinset_card e he_fin, hUnif.ncard_eq he]
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < he_fin.toFinset.card)
    let eqv : Fin (t - 1) ≃ he_fin.toFinset := (he_fin.toFinset.equivFinOfCardEq he_card).symm
    let f : Fin (t - 1) → Fin n := fun i ↦ (eqv i).1
    have hf_inj : Function.Injective f := fun _ _ h ↦ eqv.injective (Subtype.ext h)
    refine ⟨c x₀, ⟨⟨f, fun {i j} hij ↦ Hypergraph.primalGraph_adj.mpr ⟨hf_inj.ne hij, e, he,
      he_fin.mem_toFinset.mp (eqv i).2, he_fin.mem_toFinset.mp (eqv j).2⟩⟩, hf_inj⟩,
      fun i ↦ hmono (f i) (he_fin.mem_toFinset.mp (eqv i).2) x₀ (he_fin.mem_toFinset.mp hx₀)⟩
  exact ⟨Fin n, inferInstance, J, hJfree, hJram⟩

end HypergraphAndFolkman

/-! ### 3. `k`-ary Rooted Trees `U_{k, i}` and Tree Embeddings -/

section KAryTree

/-- Vertex type of the complete `k`-ary rooted tree `U_{k, i}` of depth `i` (`paper.tex:708`). -/
@[expose, nolint defsWithUnderscore]
def kAryTreeV (k : ℕ) : ℕ → Type
  | 0 => Unit
  | i + 1 => Option (Fin k × kAryTreeV k i)

/-- The root vertex of `kAryTreeV k i`. -/
@[nolint defsWithUnderscore]
def kAryTreeRoot (k : ℕ) : (i : ℕ) → kAryTreeV k i
  | 0 => ()
  | _ + 1 => none

/-- Child `j : Fin k` with subtree vertex `x` inside `kAryTreeV k (i + 1)`. -/
@[nolint defsWithUnderscore]
def kAryTreeChild {k i : ℕ} (j : Fin k) (x : kAryTreeV k i) : kAryTreeV k (i + 1) :=
  some (j, x)

@[nolint defsWithUnderscore]
instance instFintypeKAryTreeV (k : ℕ) : (i : ℕ) → Fintype (kAryTreeV k i)
  | 0 => inferInstanceAs (Fintype Unit)
  | i + 1 => let := instFintypeKAryTreeV k i
    inferInstanceAs (Fintype (Option (Fin k × kAryTreeV k i)))

@[nolint defsWithUnderscore]
instance instDecidableEqKAryTreeV (k : ℕ) : (i : ℕ) → DecidableEq (kAryTreeV k i)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | i + 1 => let := instDecidableEqKAryTreeV k i
    inferInstanceAs (DecidableEq (Option (Fin k × kAryTreeV k i)))

instance instNonemptyKAryTreeV (k i : ℕ) : Nonempty (kAryTreeV k i) := ⟨kAryTreeRoot k i⟩
instance instSubsingletonKAryTreeVZero (k : ℕ) : Subsingleton (kAryTreeV k 0) :=
  inferInstanceAs (Subsingleton Unit)

/-- Case eliminator on `kAryTreeV k (i + 1)` separating the root from child subtrees. -/
@[nolint defsWithUnderscore]
def kAryTreeV.succCases {k i : ℕ} {α : Sort*} (rootVal : α)
    (childVal : Fin k → kAryTreeV k i → α) : kAryTreeV k (i + 1) → α
  | none => rootVal
  | some (j, x) => childVal j x

@[simp] lemma kAryTreeV.succCases_root {k i : ℕ} {α : Sort*} (rootVal : α)
    (childVal : Fin k → kAryTreeV k i → α) :
    kAryTreeV.succCases rootVal childVal (kAryTreeRoot k (i + 1)) = rootVal := by rfl

@[simp] lemma kAryTreeV.succCases_child {k i : ℕ} {α : Sort*} (rootVal : α)
    (childVal : Fin k → kAryTreeV k i → α) (j : Fin k) (x : kAryTreeV k i) :
    kAryTreeV.succCases rootVal childVal (kAryTreeChild j x) = childVal j x := by rfl

lemma kAryTreeV.eq_root_of_zero {k : ℕ} (x : kAryTreeV k 0) : x = kAryTreeRoot k 0 :=
  Subsingleton.elim _ _

lemma kAryTreeV.eq_root_or_exists_child {k i : ℕ} (x : kAryTreeV k (i + 1)) :
    x = kAryTreeRoot k (i + 1) ∨ ∃ (j : Fin k) (y : kAryTreeV k i), x = kAryTreeChild j y := by
  cases x with
  | none => exact Or.inl (by rfl)
  | some p => exact Or.inr ⟨p.1, p.2, by rfl⟩

@[simp] lemma kAryTreeRoot_ne_child {k i : ℕ} (j : Fin k) (x : kAryTreeV k i) :
    kAryTreeRoot k (i + 1) ≠ kAryTreeChild j x := by
  intro h; simp [kAryTreeRoot, kAryTreeChild] at h

@[simp] lemma kAryTreeChild_ne_root {k i : ℕ} (j : Fin k) (x : kAryTreeV k i) :
    kAryTreeChild j x ≠ kAryTreeRoot k (i + 1) := by
  intro h; simp [kAryTreeRoot, kAryTreeChild] at h

@[simp] lemma kAryTreeChild_inj {k i : ℕ} {j₁ j₂ : Fin k} {x₁ x₂ : kAryTreeV k i} :
    kAryTreeChild j₁ x₁ = kAryTreeChild j₂ x₂ ↔ j₁ = j₂ ∧ x₁ = x₂ :=
  ⟨fun h ↦ by unfold kAryTreeChild at h; exact Prod.mk.inj (Option.some.inj h),
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-- The complete `k`-ary rooted tree `U_{k, i}` of depth `i`. -/
@[nolint defsWithUnderscore]
def kAryTree (k : ℕ) : (i : ℕ) → SimpleGraph (kAryTreeV k i)
  | 0 => ⊥
  | i + 1 =>
    { Adj := fun u v ↦ match u, v with
        | none, some (_, x) => x = kAryTreeRoot k i
        | some (_, x), none => x = kAryTreeRoot k i
        | some (j₁, x₁), some (j₂, x₂) => j₁ = j₂ ∧ (kAryTree k i).Adj x₁ x₂
        | none, none => False
      symm := ⟨fun {u v} h ↦ by
        rcases u with _ | ⟨j₁, x₁⟩ <;> rcases v with _ | ⟨j₂, x₂⟩ <;>
          first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ by
        rcases u with _ | ⟨j, x⟩; exacts [h, (kAryTree k i).loopless.irrefl x h.2]⟩ }

@[simp] lemma kAryTree_zero_eq_bot (k : ℕ) : kAryTree k 0 = ⊥ := by rfl
lemma not_kAryTree_adj_root_root (k i : ℕ) :
    ¬ (kAryTree k i).Adj (kAryTreeRoot k i) (kAryTreeRoot k i) := (kAryTree k i).loopless.irrefl _
@[simp] lemma kAryTree_adj_root_child {k i : ℕ} {j : Fin k} {x : kAryTreeV k i} :
    (kAryTree k (i + 1)).Adj (kAryTreeRoot k (i + 1)) (kAryTreeChild j x) ↔
      x = kAryTreeRoot k i := by rfl
@[simp] lemma kAryTree_adj_child_root {k i : ℕ} {j : Fin k} {x : kAryTreeV k i} :
    (kAryTree k (i + 1)).Adj (kAryTreeChild j x) (kAryTreeRoot k (i + 1)) ↔
      x = kAryTreeRoot k i := by rfl
@[simp] lemma kAryTree_adj_child_child {k i : ℕ} {j₁ j₂ : Fin k} {x₁ x₂ : kAryTreeV k i} :
    (kAryTree k (i + 1)).Adj (kAryTreeChild j₁ x₁) (kAryTreeChild j₂ x₂) ↔
      j₁ = j₂ ∧ (kAryTree k i).Adj x₁ x₂ := by rfl

@[nolint defsWithUnderscore]
instance instDecidableRelKAryTreeAdj (k : ℕ) : (i : ℕ) → DecidableRel (kAryTree k i).Adj
  | 0 => fun _ _ ↦ decidable_of_iff False (by simp)
  | i + 1 => fun u v ↦
    let := instDecidableRelKAryTreeAdj k i; let := instDecidableEqKAryTreeV k i
    match u, v with
    | none, none => decidable_of_iff False (by rfl)
    | none, some (_, x₂) => decidable_of_iff (x₂ = kAryTreeRoot k i) (by rfl)
    | some (_, x₁), none => decidable_of_iff (x₁ = kAryTreeRoot k i) (by rfl)
    | some (j₁, x₁), some (j₂, x₂) => decidable_of_iff (j₁ = j₂ ∧ (kAryTree k i).Adj x₁ x₂)
        (by rfl)

lemma kAryTree_adj_iff {k i : ℕ} {u v : kAryTreeV k (i + 1)} :
    (kAryTree k (i + 1)).Adj u v ↔
      (u = kAryTreeRoot k (i + 1) ∧ ∃ j, v = kAryTreeChild j (kAryTreeRoot k i)) ∨
      (v = kAryTreeRoot k (i + 1) ∧ ∃ j, u = kAryTreeChild j (kAryTreeRoot k i)) ∨
      ∃ (j : Fin k) (x₁ x₂ : kAryTreeV k i),
        u = kAryTreeChild j x₁ ∧ v = kAryTreeChild j x₂ ∧ (kAryTree k i).Adj x₁ x₂ := by
  rcases kAryTreeV.eq_root_or_exists_child u with rfl | ⟨j₁, x₁, rfl⟩ <;>
    rcases kAryTreeV.eq_root_or_exists_child v with rfl | ⟨j₂, x₂, rfl⟩
  · simp
  · simp [eq_comm]
  · simp [eq_comm]
  · simp only [kAryTree_adj_child_child, kAryTreeChild_ne_root, false_and, kAryTreeChild_inj,
      false_or]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨j₁, x₁, x₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨j, y₁, y₂, h1, h2, h⟩
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, h⟩

/-- Induced embedding of `kAryTree k i` as the `j`-th child subtree of `kAryTree k (i + 1)`. -/
@[nolint defsWithUnderscore]
def kAryTreeChildEmb (k i : ℕ) (j : Fin k) : kAryTree k i ↪g kAryTree k (i + 1) where
  toFun := kAryTreeChild j
  inj' _ _ h := (kAryTreeChild_inj.mp h).2
  map_rel_iff' := by
    intro x₁ x₂
    change (kAryTree k (i + 1)).Adj (kAryTreeChild j x₁) (kAryTreeChild j x₂) ↔ _
    simp

@[simp] lemma kAryTreeChildEmb_apply (k i : ℕ) (j : Fin k) (x : kAryTreeV k i) :
    kAryTreeChildEmb k i j x = kAryTreeChild j x := by rfl

/-- `kAryTree k i` is a tree for every `k` and `i`. -/
theorem isTree_kAryTree (k : ℕ) : ∀ i : ℕ, (kAryTree k i).IsTree
  | 0 => IsTree.of_subsingleton
  | i + 1 => by
    have ih := isTree_kAryTree k i
    have hconn : (kAryTree k (i + 1)).Connected := Connected.mk fun u v ↦ by
      have hr : ∀ w, (kAryTree k (i + 1)).Reachable (kAryTreeRoot k (i + 1)) w := fun w ↦ by
        rcases kAryTreeV.eq_root_or_exists_child w with rfl | ⟨j, x, rfl⟩
        · exact Reachable.refl _
        · exact (kAryTree_adj_root_child.mpr rfl).reachable.trans
            ((ih.connected (kAryTreeRoot k i) x).map (kAryTreeChildEmb k i j).toHom)
      exact (hr u).symm.trans (hr v)
    have hbr_root : ∀ j : Fin k, (kAryTree k (i + 1)).IsBridge
        s(kAryTreeChild j (kAryTreeRoot k i), kAryTreeRoot k (i + 1)) := fun j ↦
      IsBridgeCut.isBridge (S := {w | ∃ y, w = kAryTreeChild j y})
        ⟨kAryTree_adj_child_root.mpr rfl, ⟨_, rfl⟩,
          fun ⟨y, hy⟩ ↦ kAryTreeRoot_ne_child j y hy, fun a b hab ⟨y, hy⟩ hb ↦ by
          subst hy; rcases kAryTreeV.eq_root_or_exists_child b with rfl | ⟨j', y', rfl⟩
          · rw [kAryTree_adj_child_root.mp hab]; exact ⟨rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := kAryTree_adj_child_child.mp hab; exact (hb ⟨y', rfl⟩).elim⟩
    have hbr_sub : ∀ (j : Fin k) {a b : kAryTreeV k i}, (kAryTree k i).Adj a b →
        kAryTreeRoot k i ∉ (kAryTree k i).bridgeReachSet a b →
        (kAryTree k (i + 1)).IsBridge s(kAryTreeChild j a, kAryTreeChild j b) := by
      intro j a b hab hr
      have hcut :=
        (isAcyclic_iff_forall_adj_isBridge.mp ih.isAcyclic hab).isBridgeCut_bridgeReachSet hab
      refine IsBridgeCut.isBridge
        (S := {w | ∃ y ∈ (kAryTree k i).bridgeReachSet a b, w = kAryTreeChild j y})
        ⟨kAryTree_adj_child_child.mpr ⟨rfl, hab⟩, ⟨a, hcut.2.1, rfl⟩,
          fun ⟨y, hyT, hy⟩ ↦ by rw [← (kAryTreeChild_inj.mp hy).2] at hyT; exact hcut.2.2.1 hyT,
          fun u v huv ⟨y, hyT, hu⟩ hv ↦ ?_⟩
      subst hu; rcases kAryTreeV.eq_root_or_exists_child v with rfl | ⟨j', y', rfl⟩
      · rw [kAryTree_adj_child_root.mp huv] at hyT; exact (hr hyT).elim
      · obtain ⟨rfl, hvy⟩ := kAryTree_adj_child_child.mp huv
        obtain ⟨rfl, rfl⟩ := hcut.2.2.2 hvy hyT (fun h ↦ hv ⟨y', h, rfl⟩); exact ⟨rfl, rfl⟩
    refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
    rcases kAryTree_adj_iff.mp huv with
      ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩ | ⟨j, x₁, x₂, rfl, rfl, hx⟩
    · rw [Sym2.eq_swap]; exact hbr_root j
    · exact hbr_root j
    · have hbr := isAcyclic_iff_forall_adj_isBridge.mp ih.isAcyclic hx
      by_cases hr : kAryTreeRoot k i ∈ (kAryTree k i).bridgeReachSet x₁ x₂
      · rw [Sym2.eq_swap]
        exact hbr_sub j hx.symm (Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hr)
      · exact hbr_sub j hx hr

/-- Every vertex of `kAryTree k i` lies at distance at most `i` from `kAryTreeRoot k i`. -/
theorem dist_kAryTreeRoot_le (k : ℕ) :
    ∀ (i : ℕ) (x : kAryTreeV k i), (kAryTree k i).dist (kAryTreeRoot k i) x ≤ i
  | 0, x => by rw [kAryTreeV.eq_root_of_zero x, SimpleGraph.dist_self]
  | i + 1, x => by
    rcases kAryTreeV.eq_root_or_exists_child x with rfl | ⟨j, y, rfl⟩
    · rw [SimpleGraph.dist_self]; omega
    · obtain ⟨p, _, hlen⟩ :=
        ((isTree_kAryTree k i).connected (kAryTreeRoot k i) y).exists_path_of_dist
      have hle : (kAryTree k (i + 1)).dist (kAryTreeRoot k (i + 1)) (kAryTreeChild j y) ≤
          (p.map (kAryTreeChildEmb k i j).toHom).length + 1 :=
        SimpleGraph.dist_le (Walk.cons (kAryTree_adj_root_child.mpr rfl)
          (p.map (kAryTreeChildEmb k i j).toHom))
      rw [Walk.length_map, hlen] at hle
      have ih := dist_kAryTreeRoot_le k i y; omega

/-- Extended-distance bound from `kAryTreeRoot k i` in `kAryTree k i`. -/
theorem edist_kAryTreeRoot_le (k i : ℕ) (x : kAryTreeV k i) :
    (kAryTree k i).edist (kAryTreeRoot k i) x ≤ i := by
  rw [← ((isTree_kAryTree k i).connected (kAryTreeRoot k i) x).coe_dist_eq_edist]
  exact_mod_cast dist_kAryTreeRoot_le k i x

/-- Extended-diameter bound `(kAryTree k i).ediam ≤ 2 * i`. -/
theorem kAryTree_ediam_le (k i : ℕ) : (kAryTree k i).ediam ≤ 2 * i := by
  have hecc : (kAryTree k i).eccent (kAryTreeRoot k i) ≤ i :=
    (eccent_le_iff _ _).mpr (edist_kAryTreeRoot_le k i)
  exact (ediam_le_two_mul_eccent _).trans (mul_le_mul_right hecc 2)

/-- Diameter bound `(kAryTree k i).diam ≤ 2 * i`. -/
theorem diam_kAryTree_le (k i : ℕ) : (kAryTree k i).diam ≤ 2 * i := by
  rw [diam]
  have hle : (kAryTree k i).ediam ≤ ((2 * i : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using kAryTree_ediam_le k i
  exact ENat.toNat_le_of_le_natCast hle

private lemma degree_induce_le {V : Type*} (G : SimpleGraph V) (S : Set V) (x : S)
    [Fintype (G.neighborSet x.1)] [Fintype ((G.induce S).neighborSet x)] :
    (G.induce S).degree x ≤ G.degree x.1 := by
  have hinj : Function.Injective (fun w : (G.induce S).neighborSet x ↦
      (⟨w.1.1, w.2⟩ : G.neighborSet x.1)) := by
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; cases h; rfl
  simpa only [← card_neighborSet_eq_degree] using Fintype.card_le_of_injective _ hinj

private lemma degree_induce_le_sub_one_of_notMem {V : Type*} (G : SimpleGraph V) (S : Set V)
    {y : V} (hy : y ∉ S) (x : S) (hxy : G.Adj x.1 y)
    [Fintype (G.neighborSet x.1)] [Fintype ((G.induce S).neighborSet x)] :
    (G.induce S).degree x ≤ G.degree x.1 - 1 := by
  classical
  let f : (G.induce S).neighborSet x → (G.neighborFinset x.1).erase y := fun w ↦
    ⟨w.1.1, Finset.mem_erase.mpr ⟨fun h ↦ hy (h ▸ w.1.2), (mem_neighborFinset _ _ _).mpr w.2⟩⟩
  have hle := Fintype.card_le_of_injective f (by
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; cases h; rfl)
  rw [Fintype.card_coe, Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hxy),
    card_neighborFinset_eq_degree, card_neighborSet_eq_degree] at hle
  exact hle

/-- **Rooted tree embedding into `kAryTree k i`**. -/
theorem rootedTree_isContained_kAryTree :
    ∀ (i : ℕ) {V : Type*} [Fintype V] {R : SimpleGraph V},
      R.IsTree → (r₀ : V) → {k : ℕ} → [DecidableRel R.Adj] →
      R.degree r₀ ≤ k → (∀ v : V, v ≠ r₀ → R.degree v ≤ k + 1) → (∀ v : V, R.dist r₀ v ≤ i) →
      ∃ f : R.Copy (kAryTree k i), f r₀ = kAryTreeRoot k i := by
  intro i; induction i with
  | zero =>
    intro V _ R hR r₀ k _ _ _ hdist
    have : Subsingleton V := ⟨fun a b ↦
      (hR.connected.dist_eq_zero_iff.mp (Nat.le_zero.mp (hdist a))).symm.trans
        (hR.connected.dist_eq_zero_iff.mp (Nat.le_zero.mp (hdist b)))⟩
    exact ⟨⟨⟨fun _ ↦ kAryTreeRoot k 0, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
  | succ i ih =>
    intro V _ R hR r₀ k _ hdeg₀ hdeg hdist; classical
    let C := hR.childrenFinset r₀ r₀
    have hCcard : C.card ≤ k := (Finset.card_le_card fun c hc ↦
      (mem_neighborFinset _ _ _).mpr (hR.mem_childrenFinset_iff.mp hc).adj).trans
      (by rw [card_neighborFinset_eq_degree]; exact hdeg₀)
    let jOf : hR.children r₀ r₀ → Fin k := fun c ↦
      Fin.castLE hCcard (C.equivFin ⟨c.1, hR.mem_childrenFinset_iff.mpr c.2⟩)
    have hjOf_inj : Function.Injective jOf := fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : C → V) (C.equivFin.injective (Fin.castLE_injective hCcard h)))
    have hchild_cut : ∀ c : hR.children r₀ r₀, R.IsBridgeCut (hR.sector r₀ c.1) c.1 r₀ :=
      fun c ↦ ⟨c.2.adj.symm, hR.self_mem_sector r₀ c.1,
        hR.notMem_sector_of_isChild c.2, fun u v huv hu hv ↦ by
        rcases (hR.adj_iff_isChild_or_isChild (o := r₀)).mp huv with hcv | hcu
        · exact (hv (hR.isAncestor_trans hu hcv.isAncestor)).elim
        · have hne : u ≠ r₀ := fun h ↦ hR.notMem_sector_of_isChild c.2 (h ▸ (hu : _))
          have hv_par : hR.treeParent r₀ u = v := (hR.treeParent_eq_iff hne).mpr hcu
          rcases eq_or_ne u c.1 with rfl | huc
          · exact ⟨rfl, by rw [← hv_par, (hR.treeParent_eq_iff hne).mpr c.2]⟩
          · rcases (hR.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hu with rfl | hpar
            exacts [(huc rfl).elim, (hv (hv_par ▸ hpar)).elim]⟩
    have hbranch : ∀ c : hR.children r₀ r₀,
        ∃ f : (R.induce (hR.sector r₀ c.1)).Copy (kAryTree k i),
          f ⟨c.1, hR.self_mem_sector r₀ c.1⟩ = kAryTreeRoot k i := fun c ↦ by
      have hcut := hchild_cut c; have hbr := hcut.isBridge
      have hreach_eq : R.bridgeReachSet c.1 r₀ = hR.sector r₀ c.1 :=
        hcut.bridgeReachSet_eq hR.connected
      have hRc_conn : (R.induce (hR.sector r₀ c.1)).Connected := by
        rw [← hreach_eq]; exact R.connected_induce_bridgeReachSet c.1 r₀
      let c₀ : hR.sector r₀ c.1 := ⟨c.1, hR.self_mem_sector r₀ c.1⟩
      have hdeg_c₀ : (R.induce (hR.sector r₀ c.1)).degree c₀ ≤ k := by
        have hle : (R.induce (hR.sector r₀ c.1)).degree c₀ ≤ R.degree c.1 - 1 :=
          degree_induce_le_sub_one_of_notMem R _ (hR.notMem_sector_of_isChild c.2) c₀ c.2.adj.symm
        have hc_deg := hdeg c.1 c.2.ne_root; omega
      have hdeg_other : ∀ v : hR.sector r₀ c.1,
          v ≠ c₀ → (R.induce (hR.sector r₀ c.1)).degree v ≤ k + 1 := fun v _ ↦ by
        refine (degree_induce_le R _ v).trans (hdeg v.1 fun h ↦ ?_)
        have hv2 : v.1 ∈ hR.sector r₀ c.1 := v.2
        rw [h] at hv2; exact hR.notMem_sector_of_isChild c.2 hv2
      have hdist_c : ∀ v : hR.sector r₀ c.1,
          (R.induce (hR.sector r₀ c.1)).dist c₀ v ≤ i := fun v ↦ by
        let hiso : R.induce (hR.sector r₀ c.1) ≃g R.induce (R.bridgeReachSet c.1 r₀) :=
          ⟨⟨fun z ↦ ⟨z.1, hreach_eq.symm ▸ z.2⟩, fun z ↦ ⟨z.1, hreach_eq ▸ z.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
        have hdist_eq : (R.induce (hR.sector r₀ c.1)).dist c₀ v = R.dist c.1 v.1 :=
          (hiso.dist_eq c₀ v).symm.trans (hbr.dist_induce_bridgeReachSet
            ⟨c.1, R.self_mem_bridgeReachSet c.1 r₀⟩ ⟨v.1, hreach_eq.symm ▸ v.2⟩)
        rw [hdist_eq]; have hadd := hR.isAncestor_iff_dist_add_dist_eq.mp v.2
        have hrc : R.dist r₀ c.1 = 1 := dist_eq_one_iff_adj.mpr c.2.adj
        have hdv := hdist v.1; omega
      exact ih ⟨hRc_conn, hR.isAcyclic.induce _⟩ c₀ hdeg_c₀ hdeg_other hdist_c
    choose f_c hf_c_root using hbranch
    let childPt (v : V) (hv : v ≠ r₀) : Σ c : hR.children r₀ r₀, hR.sector r₀ c.1 :=
      (hR.sigmaChildrenSectorEquiv r₀ r₀).symm ⟨v, by simp, hv⟩
    let f : V → kAryTreeV k (i + 1) := fun v ↦
      if hv : v = r₀ then kAryTreeRoot k (i + 1)
      else kAryTreeChild (jOf (childPt v hv).1) (f_c (childPt v hv).1 (childPt v hv).2)
    have hf_root : f r₀ = kAryTreeRoot k (i + 1) := by simp [f]
    have hf_ne : ∀ {v : V} (hv : v ≠ r₀),
        f v = kAryTreeChild (jOf (childPt v hv).1) (f_c (childPt v hv).1 (childPt v hv).2) :=
      fun hv ↦ by simp [f, hv]
    have hinj_sub : ∀ {c₁ c₂ : hR.children r₀ r₀}, c₁ = c₂ →
        {y₁ : hR.sector r₀ c₁.1} → {y₂ : hR.sector r₀ c₂.1} →
        f_c c₁ y₁ = f_c c₂ y₂ → y₁.1 = y₂.1 := by
      rintro c₁ _ rfl y₁ y₂ h; exact congrArg Subtype.val ((f_c c₁).injective h)
    have hf_inj : Function.Injective f := fun u v huv ↦ by
      by_cases hu : u = r₀ <;> by_cases hv : v = r₀
      · exact hu.trans hv.symm
      · rw [hu, hf_root, hf_ne hv] at huv; exact (kAryTreeRoot_ne_child _ _ huv).elim
      · rw [hv, hf_ne hu, hf_root] at huv; exact (kAryTreeChild_ne_root _ _ huv).elim
      · rw [hf_ne hu, hf_ne hv, kAryTreeChild_inj] at huv
        exact (hR.sigmaChildrenSectorEquiv_symm_snd_val r₀ r₀ _).symm.trans
          ((hinj_sub (hjOf_inj huv.1) huv.2).trans
            (hR.sigmaChildrenSectorEquiv_symm_snd_val r₀ r₀ _))
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩, hf_root⟩
    have hadj_sub : ∀ {c₁ c₂ : hR.children r₀ r₀}, c₁ = c₂ →
        {y₁ : hR.sector r₀ c₁.1} → {y₂ : hR.sector r₀ c₂.1} → R.Adj y₁.1 y₂.1 →
        (kAryTree k (i + 1)).Adj (kAryTreeChild (jOf c₁) (f_c c₁ y₁))
          (kAryTreeChild (jOf c₂) (f_c c₂ y₂)) := by
      rintro c₁ _ rfl y₁ y₂ hadj
      exact kAryTree_adj_child_child.mpr ⟨rfl, (f_c c₁).toHom.map_adj hadj⟩
    have hstep : ∀ {a b : V}, hR.IsChild r₀ a b → (kAryTree k (i + 1)).Adj (f a) (f b) := by
      intro a b hab; by_cases ha : a = r₀
      · rw [ha, hf_root, hf_ne hab.ne_root, kAryTree_adj_root_child]
        have hy : (childPt b hab.ne_root).2.1 = (childPt b hab.ne_root).1.1 :=
          (hR.sigmaChildrenSectorEquiv_symm_snd_val r₀ r₀ _).trans
            (hR.sigmaChildrenSectorEquiv_symm_fst_val_eq r₀ r₀ _
              (ha ▸ hab) (hR.self_mem_sector r₀ b)).symm
        rw [show (childPt b hab.ne_root).2 = ⟨_, hR.self_mem_sector r₀ _⟩ from Subtype.ext hy,
          hf_c_root]
      · rw [hf_ne ha, hf_ne hab.ne_root]
        have ha_mem : a ∈ hR.sector r₀ (childPt a ha).1.1 := by
          simpa [childPt] using (childPt a ha).2.2
        have hc : (childPt a ha).1 = (childPt b hab.ne_root).1 := Subtype.ext
          (hR.sigmaChildrenSectorEquiv_symm_fst_val_eq r₀ r₀ _ (childPt a ha).1.2
            (hR.isAncestor_trans ha_mem hab.isAncestor)).symm
        refine hadj_sub hc ?_
        rw [hR.sigmaChildrenSectorEquiv_symm_snd_val, hR.sigmaChildrenSectorEquiv_symm_snd_val]
        exact hab.adj
    exact ((hR.adj_iff_isChild_or_isChild (o := r₀)).mp huv).elim hstep (fun h ↦ (hstep h).symm)

/-- **Tree-branch embedding into `kAryTree k i`**. -/
theorem tree_branch_isContained_kAryTree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) [DecidableRel T.Adj] {x y : W} (hxy : T.Adj x y) {k i : ℕ}
    (hdeg : ∀ z ∈ T.bridgeReachSet y x, T.degree z ≤ k + 1)
    (hdist : ∀ z ∈ T.bridgeReachSet y x, T.dist y z ≤ i) :
    ∃ f : (T.induce (T.bridgeReachSet y x)).Copy (kAryTree k i),
      f ⟨y, T.self_mem_bridgeReachSet y x⟩ = kAryTreeRoot k i := by
  classical
  have hbr : T.IsBridge s(y, x) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy.symm
  let S := T.bridgeReachSet y x; let r₀ : S := ⟨y, T.self_mem_bridgeReachSet y x⟩
  have hdeg₀ : (T.induce S).degree r₀ ≤ k := by
    have hle : (T.induce S).degree r₀ ≤ T.degree y - 1 :=
      degree_induce_le_sub_one_of_notMem T S hbr.notMem_bridgeReachSet r₀ hxy.symm
    have hdy := hdeg y (T.self_mem_bridgeReachSet y x); omega
  exact rootedTree_isContained_kAryTree i
    ⟨T.connected_induce_bridgeReachSet y x, hT.isAcyclic.induce S⟩ r₀ hdeg₀
    (fun v _ ↦ (degree_induce_le T S v).trans (hdeg v.1 v.2))
    (fun v ↦ by rw [hbr.dist_induce_bridgeReachSet r₀ v]; exact hdist v.1 v.2)

end KAryTree

/-! ### 4. The `Λ_i(T, Γ)` Gadget (Claim 4.2) and `Φ_i` Coloring -/

section LambdaGadget

/-- Partition of `Fin (d * Fintype.card U)` into `d` disjoint copies of `U`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaChildEquiv {U : Type*} [Fintype U] (d : ℕ) :
    Fin (d * Fintype.card U) ≃ Fin d × U :=
  (finProdFinEquiv (m := d) (n := Fintype.card U)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin U).symm)

/-- Root vertex of `lambdaGadget d Γ i`. -/
@[nolint defsWithUnderscore]
def lambdaRoot {U : Type*} [Fintype U] (d : ℕ) (_Γ : SimpleGraph U) (i : ℕ) :
    kAryTreeV (d * Fintype.card U) i :=
  kAryTreeRoot (d * Fintype.card U) i

lemma lambdaRoot_def {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ) :
    lambdaRoot d Γ i = kAryTreeRoot (d * Fintype.card U) i := by rfl

/-- The gadget `Λ_i(T, Γ)` (`paper.tex:715`). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaGadget {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) :
    (i : ℕ) → SimpleGraph (kAryTreeV (d * Fintype.card U) i)
  | 0 => ⊥
  | i + 1 =>
    { Adj := fun u v ↦ match u, v with
        | none, some (_, x) => x = kAryTreeRoot (d * Fintype.card U) i
        | some (_, x), none => x = kAryTreeRoot (d * Fintype.card U) i
        | some (j₁, x₁), some (j₂, x₂) =>
          (j₁ = j₂ ∧ (lambdaGadget d Γ i).Adj x₁ x₂) ∨
          (x₁ = kAryTreeRoot (d * Fintype.card U) i ∧
           x₂ = kAryTreeRoot (d * Fintype.card U) i ∧
           (lambdaChildEquiv d j₁).1 = (lambdaChildEquiv d j₂).1 ∧
           Γ.Adj (lambdaChildEquiv d j₁).2 (lambdaChildEquiv d j₂).2)
        | none, none => False
      symm := ⟨fun {u v} h ↦ by
        rcases u with _ | ⟨j₁, x₁⟩ <;> rcases v with _ | ⟨j₂, x₂⟩
        · exact h
        · exact h
        · exact h
        · rcases h with ⟨hj, ha⟩ | ⟨h1, h2, hb, hΓ⟩
          · exact Or.inl ⟨hj.symm, ha.symm⟩
          · exact Or.inr ⟨h2, h1, hb.symm, hΓ.symm⟩⟩
      loopless := ⟨fun u h ↦ by
        rcases u with _ | ⟨j, x⟩
        · exact h
        · rcases h with ⟨-, ha⟩ | ⟨-, -, -, hΓ⟩
          · exact (lambdaGadget d Γ i).loopless.irrefl x ha
          · exact Γ.loopless.irrefl _ hΓ⟩ }

@[nolint defsWithUnderscore]
noncomputable instance instDecidableRelLambdaGadgetAdj {U : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) : (i : ℕ) → DecidableRel (lambdaGadget d Γ i).Adj := fun _ _ _ ↦
  Classical.propDecidable _

@[simp] lemma lambdaGadget_zero_eq_bot {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) :
    lambdaGadget d Γ 0 = ⊥ := by rfl
lemma not_lambdaGadget_adj_root_root {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U)
    (i : ℕ) : ¬ (lambdaGadget d Γ i).Adj (lambdaRoot d Γ i) (lambdaRoot d Γ i) :=
  (lambdaGadget d Γ i).loopless.irrefl _
@[simp] lemma lambdaGadget_adj_root_child {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {j : Fin (d * Fintype.card U)} {x : kAryTreeV (d * Fintype.card U) i} :
    (lambdaGadget d Γ (i + 1)).Adj (lambdaRoot d Γ (i + 1)) (kAryTreeChild j x) ↔
      x = kAryTreeRoot (d * Fintype.card U) i := by rfl
@[simp] lemma lambdaGadget_adj_child_root {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {j : Fin (d * Fintype.card U)} {x : kAryTreeV (d * Fintype.card U) i} :
    (lambdaGadget d Γ (i + 1)).Adj (kAryTreeChild j x) (lambdaRoot d Γ (i + 1)) ↔
      x = kAryTreeRoot (d * Fintype.card U) i := by rfl
@[simp] lemma lambdaGadget_adj_child_child {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {j₁ j₂ : Fin (d * Fintype.card U)} {x₁ x₂ : kAryTreeV (d * Fintype.card U) i} :
    (lambdaGadget d Γ (i + 1)).Adj (kAryTreeChild j₁ x₁) (kAryTreeChild j₂ x₂) ↔
      (j₁ = j₂ ∧ (lambdaGadget d Γ i).Adj x₁ x₂) ∨
      (x₁ = kAryTreeRoot (d * Fintype.card U) i ∧
       x₂ = kAryTreeRoot (d * Fintype.card U) i ∧
       (lambdaChildEquiv d j₁).1 = (lambdaChildEquiv d j₂).1 ∧
       Γ.Adj (lambdaChildEquiv d j₁).2 (lambdaChildEquiv d j₂).2) := by rfl

lemma lambdaGadget_adj_iff {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {u v : kAryTreeV (d * Fintype.card U) (i + 1)} :
    (lambdaGadget d Γ (i + 1)).Adj u v ↔
      (u = lambdaRoot d Γ (i + 1) ∧
        ∃ j, v = kAryTreeChild j (kAryTreeRoot (d * Fintype.card U) i)) ∨
      (v = lambdaRoot d Γ (i + 1) ∧
        ∃ j, u = kAryTreeChild j (kAryTreeRoot (d * Fintype.card U) i)) ∨
      (∃ (j : Fin (d * Fintype.card U)) (x₁ x₂ : kAryTreeV (d * Fintype.card U) i),
        u = kAryTreeChild j x₁ ∧ v = kAryTreeChild j x₂ ∧ (lambdaGadget d Γ i).Adj x₁ x₂) ∨
      (∃ (j₁ j₂ : Fin (d * Fintype.card U)),
        u = kAryTreeChild j₁ (kAryTreeRoot (d * Fintype.card U) i) ∧
        v = kAryTreeChild j₂ (kAryTreeRoot (d * Fintype.card U) i) ∧
        (lambdaChildEquiv d j₁).1 = (lambdaChildEquiv d j₂).1 ∧
        Γ.Adj (lambdaChildEquiv d j₁).2 (lambdaChildEquiv d j₂).2) := by
  rcases kAryTreeV.eq_root_or_exists_child u with rfl | ⟨j₁, x₁, rfl⟩ <;>
    rcases kAryTreeV.eq_root_or_exists_child v with rfl | ⟨j₂, x₂, rfl⟩
  · simp [lambdaRoot_def]
  · rw [← lambdaRoot_def, lambdaGadget_adj_root_child]; simp [lambdaRoot_def, eq_comm]
  · rw [← lambdaRoot_def, lambdaGadget_adj_child_root]; simp [lambdaRoot_def, eq_comm]
  · simp only [lambdaGadget_adj_child_child, lambdaRoot_def, kAryTreeChild_ne_root, false_and,
      kAryTreeChild_inj, false_or]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, rfl, hb, hΓ⟩)
      exacts [Or.inl ⟨j₁, x₁, x₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩,
        Or.inr ⟨j₁, j₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hb, hΓ⟩]
    · rintro (⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩ | ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hb, hΓ⟩)
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, rfl, hb, hΓ⟩]

/-- The underlying `kAryTree` is a spanning subgraph of `lambdaGadget d Γ i`. -/
theorem kAryTree_le_lambdaGadget {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) :
    ∀ i : ℕ, kAryTree (d * Fintype.card U) i ≤ lambdaGadget d Γ i
  | 0 => le_rfl
  | i + 1 => fun _ _ huv ↦ by
    rcases kAryTree_adj_iff.mp huv with
      ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, _, _, rfl, rfl, hx⟩
    · exact lambdaGadget_adj_root_child.mpr rfl
    · exact lambdaGadget_adj_child_root.mpr rfl
    · exact lambdaGadget_adj_child_child.mpr (Or.inl ⟨rfl, kAryTree_le_lambdaGadget d Γ i hx⟩)

/-- Canonical spanning copy of `kAryTree (d * Fintype.card U) i` inside `lambdaGadget d Γ i`. -/
theorem lambdaGadget_isTreeCopy {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ) :
    ∃ f : (kAryTree (d * Fintype.card U) i).Copy (lambdaGadget d Γ i),
      f (kAryTreeRoot (d * Fintype.card U) i) = lambdaRoot d Γ i :=
  ⟨Copy.ofLE _ _ (kAryTree_le_lambdaGadget d Γ i), rfl⟩

/-- Induced graph embedding of `lambdaGadget d Γ i` as the `j`-th child branch. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaChildEmb {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ)
    (j : Fin (d * Fintype.card U)) : lambdaGadget d Γ i ↪g lambdaGadget d Γ (i + 1) where
  toFun := kAryTreeChild j
  inj' _ _ h := (kAryTreeChild_inj.mp h).2
  map_rel_iff' := by
    intro x₁ x₂
    change (lambdaGadget d Γ (i + 1)).Adj (kAryTreeChild j x₁) (kAryTreeChild j x₂) ↔ _
    rw [lambdaGadget_adj_child_child]
    exact ⟨fun h ↦ h.elim And.right fun ⟨_, _, _, hΓ⟩ ↦ (Γ.loopless.irrefl _ hΓ).elim,
      fun h ↦ Or.inl ⟨rfl, h⟩⟩

@[simp] lemma lambdaChildEmb_apply {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ)
    (j : Fin (d * Fintype.card U)) (x : kAryTreeV (d * Fintype.card U) i) :
    lambdaChildEmb d Γ i j x = kAryTreeChild j x := by rfl

/-- Induced graph embedding of `Γ` as the `b`-th child block (`b : Fin d`) of the root. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaGammaBlockEmb {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U)
    (i : ℕ) (b : Fin d) : Γ ↪g lambdaGadget d Γ (i + 1) where
  toFun u := kAryTreeChild ((lambdaChildEquiv d).symm (b, u)) (kAryTreeRoot _ i)
  inj' _ _ h := (Prod.mk.inj ((lambdaChildEquiv d).symm.injective (kAryTreeChild_inj.mp h).1)).2
  map_rel_iff' := by
    intro u₁ u₂
    change (lambdaGadget d Γ (i + 1)).Adj (kAryTreeChild _ _) (kAryTreeChild _ _) ↔ _
    rw [lambdaGadget_adj_child_child, (lambdaChildEquiv d).apply_symm_apply,
      (lambdaChildEquiv d).apply_symm_apply]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hl⟩ ↦ ((lambdaGadget d Γ i).loopless.irrefl _ hl).elim)
      fun ⟨_, _, _, hΓ⟩ ↦ hΓ, fun hΓ ↦ Or.inr ⟨rfl, rfl, rfl, hΓ⟩⟩

@[simp] lemma lambdaGammaBlockEmb_apply {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U)
    (i : ℕ) (b : Fin d) (u : U) :
    lambdaGammaBlockEmb d Γ i b u =
      kAryTreeChild ((lambdaChildEquiv d).symm (b, u)) (kAryTreeRoot _ i) := by rfl

/-- **Claim 4.2** (`paper.tex:720-723`). -/
theorem obs_lambdaRamsey {W U : Type*} [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {d t : ℕ}
    (hΓ : Γ.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin (t - 1)))) :
    ∀ (i : ℕ) (C : (lambdaGadget d Γ i).EdgeLabeling (Fin 2)),
      ¬ T ⊑ C.labelGraph 0 → ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1 →
      ∃ f : (kAryTree d i).Copy (C.labelGraph 0), f (kAryTreeRoot d i) = lambdaRoot d Γ i := by
  intro i; induction i with
  | zero =>
    intro C _ _
    exact ⟨⟨⟨fun _ ↦ lambdaRoot d Γ 0, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
  | succ i ih =>
    intro C hNoT hNoK
    by_cases ht0 : t = 0
    · subst ht0; exact (hNoK ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun {x} ↦ Fin.elim0 x⟩⟩).elim
    have hchild : ∀ j : Fin (d * Fintype.card U),
        ∃ fj : (kAryTree d i).Copy ((C.pullback (lambdaChildEmb d Γ i j).toHom).labelGraph 0),
          fj (kAryTreeRoot d i) = kAryTreeRoot (d * Fintype.card U) i := fun j ↦
      ih (C.pullback (lambdaChildEmb d Γ i j).toHom)
        (fun h ↦ hNoT (h.trans ((lambdaChildEmb d Γ i j).toCopy.isContained_labelGraph_pullback
          C 0)))
        (fun h ↦ hNoK (h.trans ((lambdaChildEmb d Γ i j).toCopy.isContained_labelGraph_pullback
          C 1)))
    choose fj hfj using hchild
    have hredEdge : ∀ b : Fin d, ∃ u : U,
        ∃ hadj : (lambdaGadget d Γ (i + 1)).Adj (lambdaRoot d Γ (i + 1))
          (lambdaGammaBlockEmb d Γ i b u),
        C.get (lambdaRoot d Γ (i + 1)) (lambdaGammaBlockEmb d Γ i b u) hadj = 0 := by
      intro b; let bEmb := lambdaGammaBlockEmb d Γ i b
      obtain ⟨κ⟩ := (isEdgeRamsey₂_iff.mp hΓ (C.pullback bEmb.toHom)).elim
        (fun h0 ↦ absurd (h0.trans (bEmb.toCopy.isContained_labelGraph_pullback C 0)) hNoT) id
      by_contra! hall
      refine hNoK (exists_top_isContained_of_pred_and_adj (by omega)
        (fun k ↦ bEmb (κ k)) (fun _ _ h ↦ κ.injective (bEmb.injective h))
        (fun {k₁ k₂} hne ↦ by
          obtain ⟨hΓadj, hcol⟩ := labelGraph_adj_iff_get.mp (κ.toHom.map_adj hne)
          exact labelGraph_adj_iff_get.mpr ⟨bEmb.toHom.map_adj hΓadj, hcol⟩)
        (lambdaRoot d Γ (i + 1)) fun k ↦ (labelGraph_adj_iff_get.mpr
          ⟨lambdaGadget_adj_root_child.mpr rfl,
           fin2_ne_zero (hall (κ k) (lambdaGadget_adj_root_child.mpr rfl))⟩).symm)
    choose uOf _ hredOf using hredEdge
    let jOf : Fin d → Fin (d * Fintype.card U) := fun b ↦ (lambdaChildEquiv d).symm (b, uOf b)
    have hjOf_inj : Function.Injective jOf := fun b₁ b₂ h ↦
      (Prod.mk.inj ((lambdaChildEquiv d).symm.injective h)).1
    let f : kAryTreeV d (i + 1) → kAryTreeV (d * Fintype.card U) (i + 1) :=
      kAryTreeV.succCases (lambdaRoot d Γ (i + 1))
        (fun b y ↦ kAryTreeChild (jOf b) (fj (jOf b) y))
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      rcases kAryTreeV.eq_root_or_exists_child x with rfl | ⟨b₁, x₁, rfl⟩ <;>
        rcases kAryTreeV.eq_root_or_exists_child y with rfl | ⟨b₂, x₂, rfl⟩
      · rfl
      · simp only [f, kAryTreeV.succCases_root, kAryTreeV.succCases_child, lambdaRoot_def] at hxy
        exact (kAryTreeRoot_ne_child _ _ hxy).elim
      · simp only [f, kAryTreeV.succCases_root, kAryTreeV.succCases_child, lambdaRoot_def] at hxy
        exact (kAryTreeChild_ne_root _ _ hxy).elim
      · simp only [f, kAryTreeV.succCases_child, kAryTreeChild_inj] at hxy
        obtain rfl : b₁ = b₂ := hjOf_inj hxy.1
        exact congrArg (kAryTreeChild b₁) ((fj (jOf b₁)).injective hxy.2)
    refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩, rfl⟩
    rcases kAryTree_adj_iff.mp hxy with
      ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ | ⟨b, x₁, x₂, rfl, rfl, hadj⟩
    · simp only [f, kAryTreeV.succCases_root, kAryTreeV.succCases_child, hfj (jOf b)]
      exact labelGraph_adj_iff_get.mpr ⟨lambdaGadget_adj_root_child.mpr rfl, hredOf b⟩
    · simp only [f, kAryTreeV.succCases_root, kAryTreeV.succCases_child, hfj (jOf b)]
      exact (labelGraph_adj_iff_get.mpr ⟨lambdaGadget_adj_root_child.mpr rfl, hredOf b⟩).symm
    · simp only [f, kAryTreeV.succCases_child]
      obtain ⟨hsub, hcol⟩ := labelGraph_adj_iff_get.mp ((fj (jOf b)).toHom.map_adj hadj)
      exact labelGraph_adj_iff_get.mpr
        ⟨(lambdaChildEmb d Γ i (jOf b)).toHom.map_adj hsub, hcol⟩

/-- Canonical `2`-edge-coloring `Φ_i(Λ_i)` (`paper.tex:717`). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaPhi {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ) :
    (lambdaGadget d Γ i).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if (kAryTree (d * Fintype.card U) i).Adj u v then 0 else 1)
    (fun _ _ _ ↦ by simp only [adj_comm])

lemma lambdaPhi_get_eq {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U) (i : ℕ)
    {u v : kAryTreeV (d * Fintype.card U) i} (huv : (lambdaGadget d Γ i).Adj u v) :
    (lambdaPhi d Γ i).get u v huv =
      if (kAryTree (d * Fintype.card U) i).Adj u v then 0 else 1 := by
  unfold lambdaPhi; exact EdgeLabeling.get_mk _ _ _ _ _

@[simp] lemma lambdaPhi_get_eq_zero_iff {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {u v : kAryTreeV (d * Fintype.card U) i} {huv : (lambdaGadget d Γ i).Adj u v} :
    (lambdaPhi d Γ i).get u v huv = 0 ↔ (kAryTree (d * Fintype.card U) i).Adj u v := by
  rw [lambdaPhi_get_eq]; split_ifs with h <;> simp [h]

@[simp] lemma lambdaPhi_get_eq_one_iff {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {u v : kAryTreeV (d * Fintype.card U) i} {huv : (lambdaGadget d Γ i).Adj u v} :
    (lambdaPhi d Γ i).get u v huv = 1 ↔ ¬ (kAryTree (d * Fintype.card U) i).Adj u v := by
  rw [lambdaPhi_get_eq]; split_ifs with h <;> simp [h]

@[simp] theorem lambdaPhi_labelGraph_zero {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U)
    (i : ℕ) : (lambdaPhi d Γ i).labelGraph 0 = kAryTree (d * Fintype.card U) i := by
  ext u v; rw [labelGraph_adj_iff_get]
  exact ⟨fun ⟨_, h0⟩ ↦ lambdaPhi_get_eq_zero_iff.mp h0,
    fun h ↦ ⟨kAryTree_le_lambdaGadget d Γ i h, lambdaPhi_get_eq_zero_iff.mpr h⟩⟩

theorem lambdaPhi_labelGraph_one_adj_iff {U : Type*} [Fintype U] {d i : ℕ} {Γ : SimpleGraph U}
    {u v : kAryTreeV (d * Fintype.card U) i} :
    ((lambdaPhi d Γ i).labelGraph 1).Adj u v ↔
      (lambdaGadget d Γ i).Adj u v ∧ ¬ (kAryTree (d * Fintype.card U) i).Adj u v := by
  rw [labelGraph_adj_iff_get]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lambdaPhi_get_eq_one_iff.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, lambdaPhi_get_eq_one_iff.mpr h2⟩⟩

/-- No blue edge of `lambdaPhi d Γ i` is incident to `lambdaRoot d Γ i`. -/
theorem lambdaPhi_labelGraph_one_not_adj_root {U : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (i : ℕ) (v : kAryTreeV (d * Fintype.card U) i) :
    ¬ ((lambdaPhi d Γ i).labelGraph 1).Adj (lambdaRoot d Γ i) v := by
  intro h; obtain ⟨hlam, hnot⟩ := lambdaPhi_labelGraph_one_adj_iff.mp h
  cases i with
  | zero => exact hlam
  | succ i =>
    rcases kAryTreeV.eq_root_or_exists_child v with rfl | ⟨j, x, rfl⟩
    · exact not_lambdaGadget_adj_root_root d Γ (i + 1) hlam
    · rw [lambdaGadget_adj_root_child] at hlam; exact hnot (kAryTree_adj_root_child.mpr hlam)

/-- If `Γ` is `K_t`-free (`2 ≤ t`), then `(lambdaPhi d Γ i).labelGraph 1` is `K_t`-free. -/
theorem lambdaPhi_labelGraph_one_cliqueFree {U : Type*} [Fintype U] (d : ℕ) (Γ : SimpleGraph U)
    {t : ℕ} (ht : 2 ≤ t) (hΓ : Γ.CliqueFree t) :
    ∀ i : ℕ, ((lambdaPhi d Γ i).labelGraph 1).CliqueFree t
  | 0 => fun S hS ↦ cliqueFree_bot ht S <| by
    have hbot : (lambdaPhi d Γ 0).labelGraph 1 = ⊥ := by
      ext u v; simp [lambdaPhi_labelGraph_one_adj_iff]
    rwa [hbot] at hS
  | i + 1 => by
    intro S hS; have ih := lambdaPhi_labelGraph_one_cliqueFree d Γ ht hΓ i
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hS.card_eq]; omega)
    rcases kAryTreeV.eq_root_or_exists_child z₀ with hroot | ⟨j₀, x₀, rfl⟩
    · obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hz₀, hS.card_eq]; omega : 0 < (S.erase z₀).card)
      have hadj := hS.isClique hz₀ (Finset.mem_of_mem_erase hz₁) (Finset.ne_of_mem_erase hz₁).symm
      rw [hroot] at hadj; exact lambdaPhi_labelGraph_one_not_adj_root d Γ (i + 1) z₁ hadj
    · have hall_child : ∀ z ∈ S, ∃ j y, z = kAryTreeChild j y := fun z hz ↦ by
        rcases kAryTreeV.eq_root_or_exists_child z with rfl | ⟨j, y, rfl⟩
        · exact (lambdaPhi_labelGraph_one_not_adj_root d Γ (i + 1) _
            (hS.isClique hz hz₀ (kAryTreeRoot_ne_child j₀ x₀))).elim
        · exact ⟨j, y, rfl⟩
      by_cases hsame : ∀ z ∈ S, ∃ y, z = kAryTreeChild j₀ y
      · have hrel : ∀ y₁ y₂, ((lambdaPhi d Γ (i + 1)).labelGraph 1).Adj
            (kAryTreeChild j₀ y₁) (kAryTreeChild j₀ y₂) ↔
            ((lambdaPhi d Γ i).labelGraph 1).Adj y₁ y₂ := fun y₁ y₂ ↦ by
          rw [lambdaPhi_labelGraph_one_adj_iff, lambdaPhi_labelGraph_one_adj_iff]
          change (lambdaGadget d Γ (i + 1)).Adj (lambdaChildEmb d Γ i j₀ y₁)
            (lambdaChildEmb d Γ i j₀ y₂) ∧ _ ↔ _
          rw [(lambdaChildEmb d Γ i j₀).map_rel_iff, kAryTree_adj_child_child]
          exact ⟨fun ⟨h, hnot⟩ ↦ ⟨h, fun h' ↦ hnot ⟨rfl, h'⟩⟩,
            fun ⟨h, hnot⟩ ↦ ⟨h, fun ⟨_, h'⟩ ↦ hnot h'⟩⟩
        exact cliqueFree_of_forall_mem_range
          ⟨⟨kAryTreeChild j₀, fun _ _ h ↦ (kAryTreeChild_inj.mp h).2⟩, fun {y₁ y₂} ↦ hrel y₁ y₂⟩
          ih hS fun z hz ↦ hsame z hz
      · push Not at hsame; obtain ⟨z₁, hz₁, hz₁_ne⟩ := hsame
        obtain ⟨j₁, x₁, rfl⟩ := hall_child z₁ hz₁
        have hj₀₁ : j₀ ≠ j₁ := fun h ↦ hz₁_ne x₁ (by rw [h])
        obtain ⟨hlam₀₁, _⟩ := lambdaPhi_labelGraph_one_adj_iff.mp
          (hS.isClique hz₀ hz₁ (fun h ↦ hj₀₁ (kAryTreeChild_inj.mp h).1))
        rw [lambdaGadget_adj_child_child] at hlam₀₁
        rcases hlam₀₁ with ⟨hj_eq, -⟩ | ⟨hx₀, -, -, _⟩
        · exact (hj₀₁ hj_eq).elim
        · subst hx₀; let b := (lambdaChildEquiv d j₀).1
          let bFn := lambdaGammaBlockEmb d Γ i b
          have hb_rel : ∀ u₁ u₂,
              ((lambdaPhi d Γ (i + 1)).labelGraph 1).Adj (bFn u₁) (bFn u₂) ↔ Γ.Adj u₁ u₂ :=
            fun u₁ u₂ ↦ by
            rw [lambdaPhi_labelGraph_one_adj_iff, (lambdaGammaBlockEmb d Γ i b).map_rel_iff]
            simp only [bFn, lambdaGammaBlockEmb_apply, kAryTree_adj_child_child]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, h0⟩ ↦ (kAryTree _ i).loopless.irrefl _ h0⟩⟩
          refine cliqueFree_of_forall_mem_range
            ⟨⟨bFn, bFn.injective⟩, fun {u₁ u₂} ↦ hb_rel u₁ u₂⟩ hΓ hS fun z hz ↦ ?_
          obtain ⟨j, y, rfl⟩ := hall_child z hz
          rcases eq_or_ne j j₀ with rfl | hj
          · obtain ⟨hlam, _⟩ := lambdaPhi_labelGraph_one_adj_iff.mp
              (hS.isClique hz hz₁ (fun h ↦ hj₀₁ (kAryTreeChild_inj.mp h).1))
            rw [lambdaGadget_adj_child_child] at hlam
            rcases hlam with ⟨heq, -⟩ | ⟨hy, -, -, -⟩
            · exact (hj₀₁ heq).elim
            · have heq' : kAryTreeChild j y = bFn (lambdaChildEquiv d j).2 := by
                dsimp only [bFn, b]
                rw [hy, lambdaGammaBlockEmb_apply, Equiv.symm_apply_apply]
              exact ⟨(lambdaChildEquiv d j).2, heq'⟩
          · obtain ⟨hlam, _⟩ := lambdaPhi_labelGraph_one_adj_iff.mp
              (hS.isClique hz₀ hz (fun h ↦ hj (kAryTreeChild_inj.mp h).1.symm))
            rw [lambdaGadget_adj_child_child] at hlam
            rcases hlam with ⟨heq, -⟩ | ⟨-, hy, hbj, -⟩
            · exact (hj heq.symm).elim
            · have heq' : kAryTreeChild j y = bFn (lambdaChildEquiv d j).2 := by
                dsimp only [bFn, b]
                rw [hy, lambdaGammaBlockEmb_apply, hbj, Equiv.symm_apply_apply]
              exact ⟨(lambdaChildEquiv d j).2, heq'⟩

/-- If `Γ` is `K_t`-free (`2 ≤ t`), `T` is a tree, and `2 * i < T.diam`, then `lambdaPhi d Γ i`
is a `(T, K_t)`-free `2`-edge-coloring of `lambdaGadget d Γ i` (`paper.tex:717-718`). -/
theorem lambdaPhi_free {W U : Type*} [Fintype U] {T : SimpleGraph W} {Γ : SimpleGraph U}
    {d t i : ℕ} (ht : 2 ≤ t) (hΓ : Γ.CliqueFree t) (hT : T.IsTree) (hdiam : 2 * i < T.diam) :
    ¬ T ⊑ (lambdaPhi d Γ i).labelGraph 0 ∧
      ¬ (⊤ : SimpleGraph (Fin t)) ⊑ (lambdaPhi d Γ i).labelGraph 1 := by
  refine ⟨fun hT0 ↦ ?_, fun hK1 ↦ ?_⟩
  · rw [lambdaPhi_labelGraph_zero] at hT0
    have hle := IsTree.diam_le_of_isContained_isTree hT (isTree_kAryTree _ i) hT0
    have hkd := diam_kAryTree_le (d * Fintype.card U) i; omega
  · exact (not_cliqueFree_iff_top_isContained t).mpr hK1
      (lambdaPhi_labelGraph_one_cliqueFree d Γ ht hΓ i)

end LambdaGadget

/-! ### 5. The `C` Gadget (Claim 4.3) and Coloring -/

section CGadget

/-- The gadget `C(Γ')` (`paper.tex:764`). -/
@[nolint defsWithUnderscore]
def cGadget {U : Type*} (Γ' : SimpleGraph U) : SimpleGraph (Bool ⊕ U) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => Γ'.Adj x y
    | .inl _, .inl _ => False
  symm := ⟨fun {u v} h ↦ by
    rcases u with _ | _ <;> rcases v with _ | _ <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | x; exacts [h, Γ'.loopless.irrefl x h]⟩

/-- The primary root `r` of `cGadget Γ'`. -/
@[nolint defsWithUnderscore]
def cGadgetRoot (U : Type*) : Bool ⊕ U := .inl false

/-- The secondary root `r'` of `cGadget Γ'`. -/
@[nolint defsWithUnderscore]
def cGadgetOtherRoot (U : Type*) : Bool ⊕ U := .inl true

@[simp] lemma cGadgetRoot_ne_otherRoot (U : Type*) : cGadgetRoot U ≠ cGadgetOtherRoot U := by
  intro h; simp [cGadgetRoot, cGadgetOtherRoot] at h
@[simp] lemma cGadget_adj_inl_inl {U : Type*} {Γ' : SimpleGraph U} {a b : Bool} :
    ¬ (cGadget Γ').Adj (.inl a) (.inl b) := fun h ↦ h
@[simp] lemma cGadget_adj_inl_inr {U : Type*} {Γ' : SimpleGraph U} {a : Bool} {y : U} :
    (cGadget Γ').Adj (.inl a) (.inr y) := trivial
@[simp] lemma cGadget_adj_inr_inl {U : Type*} {Γ' : SimpleGraph U} {x : U} {b : Bool} :
    (cGadget Γ').Adj (.inr x) (.inl b) := trivial
@[simp] lemma cGadget_adj_inr_inr {U : Type*} {Γ' : SimpleGraph U} {x y : U} :
    (cGadget Γ').Adj (.inr x) (.inr y) ↔ Γ'.Adj x y := by rfl

@[nolint defsWithUnderscore]
instance instDecidableRelCGadgetAdj {U : Type*} (Γ' : SimpleGraph U) [DecidableRel Γ'.Adj] :
    DecidableRel (cGadget Γ').Adj := fun u v ↦ by
  rcases u with a | x <;> rcases v with b | y
  · exact isFalse cGadget_adj_inl_inl
  · exact isTrue cGadget_adj_inl_inr
  · exact isTrue cGadget_adj_inr_inl
  · exact decidable_of_iff (Γ'.Adj x y) cGadget_adj_inr_inr.symm

lemma cGadget_adj_iff {U : Type*} {Γ' : SimpleGraph U} {u v : Bool ⊕ U} :
    (cGadget Γ').Adj u v ↔
      (∃ a y, u = .inl a ∧ v = .inr y) ∨ (∃ x b, u = .inr x ∧ v = .inl b) ∨
      (∃ x y, u = .inr x ∧ v = .inr y ∧ Γ'.Adj x y) := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp

/-- Induced graph embedding of `Γ'` into `cGadget Γ'` via `Sum.inr`. -/
@[nolint defsWithUnderscore]
def cGadgetEmb {U : Type*} (Γ' : SimpleGraph U) : Γ' ↪g cGadget Γ' where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by intro _ _; exact cGadget_adj_inr_inr

@[simp] lemma cGadgetEmb_apply {U : Type*} (Γ' : SimpleGraph U) (u : U) :
    cGadgetEmb Γ' u = .inr u := by rfl

/-- **Claim 4.3** (`paper.tex:768-770`). -/
theorem obs_cRamsey {W V_J U : Type*} {T : SimpleGraph W}
    {J : SimpleGraph V_J} {Γ' : SimpleGraph U} {t : ℕ} (ht : 3 ≤ t)
    (hΓ' : Γ'.IsEdgeRamsey₂ T J)
    (hJ : J.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin (t - 1)))))
    (C : (cGadget Γ').EdgeLabeling (Fin 2))
    (hNoT : ¬ T ⊑ C.labelGraph 0) (hNoK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1) :
    ∃ v : U,
      (C.labelGraph 0).Adj (cGadgetRoot U) (.inr v) ∧
      (C.labelGraph 0).Adj (.inr v) (cGadgetOtherRoot U) := by
  let emb := cGadgetEmb Γ'
  obtain ⟨g⟩ := (isEdgeRamsey₂_iff.mp hΓ' (C.pullback emb.toHom)).elim
    (fun h0 ↦ absurd (h0.trans (emb.toCopy.isContained_labelGraph_pullback C 0)) hNoT) id
  obtain ⟨c, f, hf⟩ := isVertexRamsey_iff.mp hJ
    (fun y ↦ C.get (cGadgetRoot U) (.inr (g y)) cGadget_adj_inl_inr)
  let κ : Fin (t - 1) → Bool ⊕ U := fun k ↦ .inr (g (f k))
  have hκ_inj : Function.Injective κ := fun _ _ h ↦ f.injective (g.injective (Sum.inr.inj h))
  have hκ_adj : ∀ {a b : Fin (t - 1)}, a ≠ b → (C.labelGraph 1).Adj (κ a) (κ b) := fun hab ↦ by
    obtain ⟨hadj, hcol⟩ := labelGraph_adj_iff_get.mp (g.toHom.map_adj (f.toHom.map_adj hab))
    exact labelGraph_adj_iff_get.mpr ⟨emb.toHom.map_adj hadj, hcol⟩
  have hc0 : c = 0 := by
    by_contra hc1
    exact hNoK (exists_top_isContained_of_pred_and_adj (by omega) κ hκ_inj hκ_adj
      (cGadgetRoot U) fun k ↦ (labelGraph_adj_iff_get.mpr
        ⟨cGadget_adj_inl_inr, (hf k).trans (fin2_ne_zero hc1)⟩).symm)
  have hex_other : ∃ k : Fin (t - 1),
      C.get (cGadgetOtherRoot U) (.inr (g (f k))) cGadget_adj_inl_inr = 0 := by
    by_contra! hno
    exact hNoK (exists_top_isContained_of_pred_and_adj (by omega) κ hκ_inj hκ_adj
      (cGadgetOtherRoot U) fun k ↦ (labelGraph_adj_iff_get.mpr
        ⟨cGadget_adj_inl_inr, fin2_ne_zero (hno k)⟩).symm)
  obtain ⟨k, hk⟩ := hex_other
  exact ⟨g (f k), labelGraph_adj_iff_get.mpr ⟨cGadget_adj_inl_inr, (hf k).trans hc0⟩,
    (labelGraph_adj_iff_get.mpr ⟨cGadget_adj_inl_inr, hk⟩).symm⟩

/-- Canonical `2`-edge-coloring of `cGadget Γ'` (`paper.tex:790`). -/
@[nolint defsWithUnderscore]
def cGadgetPhi {U : Type*} (Γ' : SimpleGraph U) : (cGadget Γ').EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ match u, v with | .inr _, .inr _ => 1 | _, _ => 0)
    (fun u v _ ↦ by rcases u <;> rcases v <;> rfl)

@[simp] lemma cGadgetPhi_get_inl_inr {U : Type*} {Γ' : SimpleGraph U} (a : Bool) (y : U)
    (h : (cGadget Γ').Adj (.inl a) (.inr y)) : (cGadgetPhi Γ').get (.inl a) (.inr y) h = 0 := by
  unfold cGadgetPhi; exact EdgeLabeling.get_mk _ _ _ _ _
@[simp] lemma cGadgetPhi_get_inr_inl {U : Type*} {Γ' : SimpleGraph U} (x : U) (b : Bool)
    (h : (cGadget Γ').Adj (.inr x) (.inl b)) : (cGadgetPhi Γ').get (.inr x) (.inl b) h = 0 := by
  unfold cGadgetPhi; exact EdgeLabeling.get_mk _ _ _ _ _
@[simp] lemma cGadgetPhi_get_inr_inr {U : Type*} {Γ' : SimpleGraph U} {x y : U}
    (h : (cGadget Γ').Adj (.inr x) (.inr y)) : (cGadgetPhi Γ').get (.inr x) (.inr y) h = 1 := by
  unfold cGadgetPhi; exact EdgeLabeling.get_mk _ _ _ _ _

theorem cGadgetPhi_labelGraph_zero_adj_iff {U : Type*} {Γ' : SimpleGraph U} {x y : Bool ⊕ U} :
    ((cGadgetPhi Γ').labelGraph 0).Adj x y ↔
      (∃ a u, x = .inl a ∧ y = .inr u) ∨ (∃ u b, x = .inr u ∧ y = .inl b) := by
  rw [labelGraph_adj_iff_get]; rcases x with _ | _ <;> rcases y with _ | _ <;> simp

theorem cGadgetPhi_labelGraph_one_adj_iff {U : Type*} {Γ' : SimpleGraph U} {x y : Bool ⊕ U} :
    ((cGadgetPhi Γ').labelGraph 1).Adj x y ↔ ∃ u v, x = .inr u ∧ y = .inr v ∧ Γ'.Adj u v := by
  rw [labelGraph_adj_iff_get]; rcases x with _ | _ <;> rcases y with _ | _ <;> simp

/-- Neither `cGadgetRoot U` nor `cGadgetOtherRoot U` has blue edges in `cGadgetPhi Γ'`. -/
theorem cGadgetPhi_labelGraph_one_not_adj_inl {U : Type*} (Γ' : SimpleGraph U) (a : Bool)
    (y : Bool ⊕ U) : ¬ ((cGadgetPhi Γ').labelGraph 1).Adj (.inl a) y := fun h ↦ by
  obtain ⟨_, _, hu, -⟩ := cGadgetPhi_labelGraph_one_adj_iff.mp h; cases hu

/-- In the red subgraph of `cGadgetPhi Γ'`, `.inr v` has neighborhood `{r, r'}`. -/
theorem cGadgetPhi_labelGraph_zero_neighborSet_inr {U : Type*} (Γ' : SimpleGraph U) (v : U) :
    ((cGadgetPhi Γ').labelGraph 0).neighborSet (.inr v) =
      {cGadgetRoot U, cGadgetOtherRoot U} := by
  ext z; simp only [mem_neighborSet, cGadgetPhi_labelGraph_zero_adj_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, cGadgetRoot, cGadgetOtherRoot]
  constructor
  · rintro (⟨_, _, h, -⟩ | ⟨_, b, -, rfl⟩)
    · cases h
    · cases b <;> simp
  · rintro (rfl | rfl)
    · exact Or.inr ⟨v, false, rfl, rfl⟩
    · exact Or.inr ⟨v, true, rfl, rfl⟩

/-- If `Γ'` is `K_t`-free (`2 ≤ t`), then `(cGadgetPhi Γ').labelGraph 1` is `K_t`-free. -/
theorem cGadgetPhi_labelGraph_one_cliqueFree {U : Type*} {Γ' : SimpleGraph U} {t : ℕ}
    (ht : 2 ≤ t) (hΓ' : Γ'.CliqueFree t) : ((cGadgetPhi Γ').labelGraph 1).CliqueFree t := by
  classical
  intro S hS
  have hall : ∀ z ∈ S, ∃ u : U, z = .inr u := fun z hz ↦ by
    rcases z with a | u
    · obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hz, hS.card_eq]; omega : 0 < (S.erase (.inl a)).card)
      exact (cGadgetPhi_labelGraph_one_not_adj_inl Γ' a z₁
        (hS.isClique hz (Finset.mem_of_mem_erase hz₁) (Finset.ne_of_mem_erase hz₁).symm)).elim
    · exact ⟨u, rfl⟩
  exact cliqueFree_of_forall_mem_range
    ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {_ _} ↦ by simp [cGadgetPhi_labelGraph_one_adj_iff]⟩
    hΓ' hS hall

end CGadget

end Papers.arxiv_2206_03898
