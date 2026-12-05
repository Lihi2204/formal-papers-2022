module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.PreviousResults

/-!
# Extremal Cluster $(n, k, t)$-Graphs and Independence-Number Uniqueness

Formalization of the Hoffman--Johnson--McDonald classification of minimum cluster $(n,k,t)$-graphs
(`\label{mincliquegraph}`) and uniqueness of the independence number among minimum cluster
$(n,k,t)$-graphs (`\label{uniqueindnum}`) from Section 2 of Baumann and Briggs,
*A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Minimum cluster $(n,k,t)$-graphs (Hoffman--Johnson--McDonald)**:
  `isNKTGraph_bot_sum_compl_turanGraph`, `indepNum_bot_sum_compl_turanGraph`,
  `eq_bot_of_min_cluster_one`, `exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph`.
- **Uniqueness of the independence number among minimum cluster $(n,k,t)$-graphs**:
  `nonempty_iso_of_indepNum_eq_of_min_cluster_isNKTGraph`,
  `indepNum_ne_of_isEmpty_iso_of_min_cluster_isNKTGraph`,
  `IsMinNKTGraph.indepNum_ne_of_isEmpty_iso`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 223--286):
- Classification of minimum cluster $(n, k, t)$-graphs ↔ `\label{mincliquegraph}` (`main.tex`
  lines 223--234, with `2 ≤ t` guarding the positive denominator `t - 1` in `(k - 1) / (t - 1)` and
  `eq_bot_of_min_cluster_one` covering `t = 1`).
- Uniqueness of independence number ↔ Observation 2.5 (`main.tex` lines 265--286; its proof
  writes positive integers `aᵢ, bᵢ` though `aᵢ = 0` occurs when `t - 1 ∣ k - 1`, such as
  `(6, 5, 3)`).
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

/-! ### 1. Minimum Cluster $(n, k, t)$-Graphs -/

section MinClusterGraph

/-- Feasibility of the Hoffman--Johnson--McDonald parameters: under `2 ≤ t`, `k ≤ n`,
`a + b * (t - 1) = k - 1`, and `1 ≤ b`, the graph
`(⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ` is an `(n, k, t)`-graph. -/
theorem isNKTGraph_bot_sum_compl_turanGraph {n k t a b : ℕ}
    (ht : 2 ≤ t) (hkn : k ≤ n) (hab : a + b * (t - 1) = k - 1) (hb : 1 ≤ b) :
    IsNKTGraph ((⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ) n k t := by
  have han : a ≤ n := by
    have : a ≤ k - 1 := by lia
    lia
  have hcard : Fintype.card (Fin a ⊕ Fin (n - a)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; lia
  refine isNKTGraph_iff.mpr ⟨hcard, fun s hs ↦ ?_⟩
  let sL : Finset (Fin a) := s.preimage Sum.inl Sum.inl_injective.injOn
  let sR : Finset (Fin (n - a)) := s.preimage Sum.inr Sum.inr_injective.injOn
  have hsplit : s = sL.disjSum sR := by
    ext (v | w) <;> simp [sL, sR]
  have hsL_le : #sL ≤ a := by simpa using sL.card_le_univ
  have hsR_gt : b * (t - 1) < #sR := by
    have hcard_s : #sL + #sR = k := by rw [← Finset.card_disjSum, ← hsplit, hs]
    have hbt : 1 ≤ b * (t - 1) := Nat.mul_pos hb (by lia)
    lia
  obtain ⟨c, hcsR, hc⟩ := compl_turanGraph_clique_of_mod_eq hb hsR_gt
  refine ⟨c.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ⟨?_, by simp [hc.card_eq]⟩⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨w, hw, rfl⟩
    rw [hsplit]
    exact Finset.mem_disjSum.mpr (.inr ⟨w, hcsR hw, rfl⟩)
  · rintro _ hx _ hy hne
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact sum_adj_inr.mpr (hc.isClique hu hv (fun h ↦ hne (congrArg Sum.inr h)))

/-- Independence number of `(⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ` under
`2 ≤ t`, `k ≤ n`, `a + b * (t - 1) = k - 1`, and `1 ≤ b`. -/
theorem indepNum_bot_sum_compl_turanGraph {n k t a b : ℕ}
    (ht : 2 ≤ t) (hkn : k ≤ n) (hab : a + b * (t - 1) = k - 1) (hb : 1 ≤ b) :
    ((⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ).indepNum = a + b := by
  have hb_mul : b ≤ b * (t - 1) := Nat.le_mul_of_pos_right b (by lia)
  have hba : b ≤ n - a := by
    have : a + b ≤ k - 1 := by lia
    have : k - 1 < n := by lia
    lia
  rw [indepNum_sum_eq_add, indepNum_bot, Nat.card_eq_fintype_card, Fintype.card_fin,
    compl_turanGraph_indepNum hb hba]

private lemma card_edgeFinset_bot_eq_zero {V : Type*} [Fintype (⊥ : SimpleGraph V).edgeSet] :
    #(⊥ : SimpleGraph V).edgeFinset = 0 := by
  rw [edgeFinset_card, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind; exact he⟩

/-- For `1 ≤ k`, any `(n, k, 1)`-graph minimizing edges among `(n, k, 1)`-cluster-graphs is
edgeless (`G = ⊥`). -/
theorem eq_bot_of_min_cluster_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hk : 1 ≤ k) (h : IsNKTGraph G n k 1)
    (hmin : ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k 1 → #G.edgeFinset ≤ #G'.edgeFinset) :
    G = ⊥ := by
  have hbot : (IsNKTGraph (⊥ : SimpleGraph V)) n k 1 := isNKTGraph_one_right.mpr ⟨h.card_eq, hk⟩
  have hle : #G.edgeFinset ≤ 0 := by
    simpa [card_edgeFinset_bot_eq_zero] using hmin isClusterGraph_bot hbot
  exact edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hle))

/-- **Hoffman--Johnson--McDonald (2015)**: for `2 ≤ t ≤ k ≤ n`, any `(n, k, t)`-cluster-graph `G`
with the minimum number of edges among all `(n, k, t)`-cluster-graphs on `V` is isomorphic to
`(⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ` for some `a, b : ℕ` satisfying
`a + b * (t - 1) = k - 1`, `1 ≤ b ≤ min ((k - 1) / (t - 1)) (n - k + 1)`, and `a ≤ n`. -/
theorem exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k t : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hclust : G.IsClusterGraph) (hnkt : IsNKTGraph G n k t)
    (hmin : ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k t → #G.edgeFinset ≤ #G'.edgeFinset) :
    ∃ a b : ℕ, a + b * (t - 1) = k - 1 ∧ 1 ≤ b ∧
      b ≤ min ((k - 1) / (t - 1)) (n - k + 1) ∧ a ≤ n ∧
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ) := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have ht1 : 1 ≤ t := by lia
  have hk1 : 1 ≤ k := by lia
  let a : ℕ := clusterSmallVertCount G t
  let b : ℕ := clusterLargeCompCount G t
  have hle_k : (t - 1) * b + a ≤ k - 1 :=
    largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph hclust hnkt ht1 hk1
  have hisol : ∀ x : V, Nat.card (G.connectedComponentMk x) < t → G.IsIsolated x := by
    intro x hx
    by_contra hnot_isol
    let G' := G.deleteIncidenceSet x
    have hG'_clust : G'.IsClusterGraph := isClusterGraph_deleteIncidenceSet hclust x
    have hG'_small : clusterSmallVertCount G' t = a :=
      clusterSmallVertCount_deleteIncidenceSet G hx
    have hG'_large : clusterLargeCompCount G' t = b :=
      clusterLargeCompCount_deleteIncidenceSet G hx
    have hG'_nkt : IsNKTGraph G' n k t := by
      rw [isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le hG'_clust hnkt.card_eq ht1 hk1,
        hG'_large, hG'_small]
      exact hle_k
    obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hnot_isol
    have hlt : #G'.edgeFinset < #G.edgeFinset := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (edgeFinset_mono (G.deleteIncidenceSet_le x))).mpr ⟨s(x, y), mem_edgeFinset.mpr hxy, ?_⟩)
      simp [mem_edgeFinset, deleteIncidenceSet_adj]
    have hle := hmin hG'_clust hG'_nkt
    lia
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hb_eq : b = 0 := by lia
    have ha_eq : a = Fintype.card V := by
      have hne : ∀ c : G.ConnectedComponent, Nat.card c < t := by
        intro c
        by_contra! hct
        have hpos : 0 < Nat.card {c : G.ConnectedComponent // t ≤ Nat.card c} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
          exact ⟨⟨c, hct⟩⟩
        have hbpos : 0 < b := by simpa [b, clusterLargeCompCount_def] using hpos
        lia
      dsimp only [a]
      rw [clusterSmallVertCount_def, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ⟨Subtype.val, fun v ↦ ⟨v, hne _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hn_eq := hnkt.card_eq
    rw [hb_eq, mul_zero, zero_add, ha_eq, hn_eq] at hle_k
    lia
  have hnot_pred : ¬ IsNKTGraph G n (k - 1) t := by
    intro hpred
    have hpos_large : 0 < Nat.card {c : G.ConnectedComponent // t ≤ Nat.card c} := by
      rw [← clusterLargeCompCount_def]; exact hb_pos
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos_large
    obtain ⟨c₀, hc₀⟩ := hpos_large
    obtain ⟨x, hx⟩ := c₀.exists_rep
    have hc₀_card : 2 ≤ Nat.card c₀ := ht.trans hc₀
    have hnot_isol : ¬ G.IsIsolated x := by
      have : Nontrivial c₀ := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← Nat.card_eq_fintype_card]; lia)
      obtain ⟨⟨y, hy⟩, hne⟩ := exists_ne (⟨x, hx⟩ : c₀)
      have hxy : y ≠ x := fun h ↦ hne (Subtype.ext h)
      have hadj : G.Adj x y :=
        (isClusterGraph_iff_forall_connectedComponent.mp hclust) c₀ hx hy hxy.symm
      exact fun his ↦ his y hadj
    let G' := G.deleteIncidenceSet x
    have hG'_clust : G'.IsClusterGraph := isClusterGraph_deleteIncidenceSet hclust x
    have hG'_nkt : IsNKTGraph G' n k t := by
      refine isNKTGraph_iff.mpr ⟨hnkt.card_eq, fun s hs ↦ ?_⟩
      by_cases hxs : x ∈ s
      · obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp hpred).2 (s.erase x)
          (by rw [Finset.card_erase_of_mem hxs, hs])
        refine ⟨c, hcs.trans (Finset.erase_subset x s), ⟨fun u hu v hv huv ↦ ?_, hc.card_eq⟩⟩
        have hu' : u ≠ x := fun h ↦ (Finset.notMem_erase x s) (h ▸ hcs hu)
        have hv' : v ≠ x := fun h ↦ (Finset.notMem_erase x s) (h ▸ hcs hv)
        exact deleteIncidenceSet_adj.mpr ⟨hc.isClique hu hv huv, hu', hv'⟩
      · obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp hnkt).2 s hs
        refine ⟨c, hcs, ⟨fun u hu v hv huv ↦ ?_, hc.card_eq⟩⟩
        have hu' : u ≠ x := fun h ↦ hxs (h ▸ hcs hu)
        have hv' : v ≠ x := fun h ↦ hxs (h ▸ hcs hv)
        exact deleteIncidenceSet_adj.mpr ⟨hc.isClique hu hv huv, hu', hv'⟩
    obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hnot_isol
    have hlt : #G'.edgeFinset < #G.edgeFinset := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (edgeFinset_mono (G.deleteIncidenceSet_le x))).mpr ⟨s(x, y), mem_edgeFinset.mpr hxy, ?_⟩)
      simp [mem_edgeFinset, deleteIncidenceSet_adj]
    have hle := hmin hG'_clust hG'_nkt
    lia
  have heq_k : a + b * (t - 1) = k - 1 := by
    have h := largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred
      hclust hnkt hnot_pred ht1 hk1
    lia
  let Vsmall : Set V := {v : V | Nat.card (G.connectedComponentMk v) < t}
  let Vlarge : Set V := {v : V | t ≤ Nat.card (G.connectedComponentMk v)}
  let eSplit : Vsmall ⊕ Vlarge ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if h : Nat.card (G.connectedComponentMk v) < t then .inl ⟨v, h⟩
        else .inr ⟨v, not_lt.mp h⟩
      left_inv := fun
        | .inl v => by
          dsimp
          split_ifs with h
          · rfl
          · exact absurd v.2 h
        | .inr v => by
          dsimp
          split_ifs with h
          · exact absurd v.2 (not_le.mpr h)
          · rfl
      right_inv := fun v ↦ by
        dsimp
        split_ifs <;> rfl }
  have hcard_small : Fintype.card Vsmall = a := by
    rw [← Nat.card_eq_fintype_card]
    exact (clusterSmallVertCount_def G t).symm
  have hcard_large : Fintype.card Vlarge = n - a := by
    have hsum : Fintype.card Vsmall + Fintype.card Vlarge = n := by
      simpa [hnkt.card_eq] using Fintype.card_congr eSplit
    lia
  have hlarge_ge_bt : b * t ≤ Fintype.card Vlarge := by
    let f : Vlarge → {c : G.ConnectedComponent // t ≤ Nat.card c} :=
      fun v ↦ ⟨G.connectedComponentMk v.1, v.2⟩
    have hfib : Fintype.card Vlarge =
        ∑ c : {c : G.ConnectedComponent // t ≤ Nat.card c},
          #{v : Vlarge | f v = c} := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset Vlarge))
        (t := (Finset.univ : Finset {c : G.ConnectedComponent // t ≤ Nat.card c}))
        (f := f) (fun _ _ ↦ Finset.mem_univ _)
    have hterm : ∀ c : {c : G.ConnectedComponent // t ≤ Nat.card c},
        t ≤ #{v : Vlarge | f v = c} := fun c ↦ by
      let e : {v : Vlarge // f v = c} ≃ c.1 :=
        { toFun := fun v ↦ ⟨v.1.1, congrArg Subtype.val v.2⟩
          invFun := fun v ↦
            ⟨⟨v.1, show t ≤ Nat.card (G.connectedComponentMk v.1) by
              have hv : G.connectedComponentMk v.1 = c.1 := v.2
              rw [hv]; exact c.2⟩,
             Subtype.ext v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hc_eq : #{v : Vlarge | f v = c} = Nat.card c.1 := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_subtype]
      exact hc_eq ▸ c.2
    have hb_def : b = Nat.card {c : G.ConnectedComponent // t ≤ Nat.card c} :=
      clusterLargeCompCount_def G t
    calc b * t = Nat.card {c : G.ConnectedComponent // t ≤ Nat.card c} * t := by rw [hb_def]
      _ = Fintype.card {c : G.ConnectedComponent // t ≤ Nat.card c} * t := by
          rw [Nat.card_eq_fintype_card]
      _ = ∑ _c : {c : G.ConnectedComponent // t ≤ Nat.card c}, t := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ c : {c : G.ConnectedComponent // t ≤ Nat.card c}, #{v : Vlarge | f v = c} :=
          Finset.sum_le_sum fun c _ ↦ hterm c
      _ = Fintype.card Vlarge := hfib.symm
  have han : a ≤ n := by
    have : Fintype.card Vsmall ≤ Fintype.card V :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    lia
  have hb_le_div : b ≤ (k - 1) / (t - 1) :=
    (Nat.le_div_iff_mul_le (by lia : 0 < t - 1)).mpr (by lia)
  have hb_le_nk : b ≤ n - k + 1 := by
    have hbt_n : a + b * t ≤ n := by lia
    have h1 : b * t = b * (t - 1) + b :=
      calc b * t = b * ((t - 1) + 1) := by congr 1; lia
        _ = b * (t - 1) + b := mul_add_one b (t - 1)
    rw [h1, ← add_assoc, heq_k] at hbt_n
    lia
  have hb_min : b ≤ min ((k - 1) / (t - 1)) (n - k + 1) := le_min hb_le_div hb_le_nk
  have isoSplit : (⊥ : SimpleGraph Vsmall) ⊕g (G.induce Vlarge) ≃g G :=
    { toEquiv := eSplit
      map_rel_iff' := fun {u v} ↦ by
        rcases u with u | u <;> rcases v with v | v
        · exact ⟨fun hadj ↦ hisol u.1 u.2 v.1 hadj, fun h ↦ by simp at h⟩
        · exact ⟨fun hadj ↦ (hisol u.1 u.2 v.1 hadj).elim,
            fun h ↦ (not_adj_sum_inl_inr u v h).elim⟩
        · exact ⟨fun hadj ↦ (hisol v.1 v.2 u.1 hadj.symm).elim,
            fun h ↦ (not_adj_sum_inl_inr v u h.symm).elim⟩
        · rfl }
  have hlarge_indep_free : (G.induce Vlarge).IndepSetFree (b + 1) := by
    intro s hs
    let f : s → {c : G.ConnectedComponent // t ≤ Nat.card c} :=
      fun v ↦ ⟨G.connectedComponentMk v.1.1, v.1.2⟩
    have hf : Function.Injective f := by
      intro u v huv
      by_contra hne
      have hne1 : u.1.1 ≠ v.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      have hreach : G.Reachable u.1.1 v.1.1 :=
        ConnectedComponent.exact (congrArg Subtype.val huv)
      have hadj : G.Adj u.1.1 v.1.1 :=
        (isClusterGraph_iff_forall_reachable.mp hclust) hreach hne1
      exact hs.isIndepSet u.2 v.2 (fun h ↦ hne (Subtype.ext h)) hadj
    have hcard_le : #s ≤ b := by
      simpa [b, clusterLargeCompCount_def, Nat.card_eq_fintype_card] using
        Fintype.card_le_of_injective f hf
    have hcard_eq := hs.card_eq
    lia
  let H : SimpleGraph (Fin a ⊕ Fin (n - a)) :=
    (⊥ : SimpleGraph (Fin a)) ⊕g (turanGraph (n - a) b)ᶜ
  have hH_nkt : IsNKTGraph H n k t :=
    isNKTGraph_bot_sum_compl_turanGraph ht hkn heq_k hb_pos
  have hH_clust : H.IsClusterGraph :=
    sum_isClusterGraph_iff.mpr ⟨isClusterGraph_bot, isClusterGraph_compl_turanGraph (n - a) b⟩
  have hcard_H : Fintype.card (Fin a ⊕ Fin (n - a)) = n := hH_nkt.card_eq
  let eVH := Fintype.equivOfCardEq (hnkt.card_eq.trans hcard_H.symm)
  have isoH : H.comap eVH ≃g H := Iso.comap eVH H
  have hG_le_H : #G.edgeFinset ≤ #H.edgeFinset := by
    rw [← isoH.card_edgeFinset_eq]
    exact hmin ((Iso.isClusterGraph_iff isoH).mpr hH_clust) ((Iso.isNKTGraph_iff isoH).mpr hH_nkt)
  have hlarge_edges_le :
      #(G.induce Vlarge).edgeFinset ≤ #(turanGraph (n - a) b)ᶜ.edgeFinset := by
    have hG_eq : #G.edgeFinset = #(G.induce Vlarge).edgeFinset := by
      rw [← isoSplit.card_edgeFinset_eq, card_edgeFinset_sum, edgeFinset_bot,
        Finset.card_empty, zero_add]
    have hH_eq : #H.edgeFinset = #(turanGraph (n - a) b)ᶜ.edgeFinset := by
      rw [card_edgeFinset_sum, edgeFinset_bot, Finset.card_empty, zero_add]
    lia
  have hlarge_min :
      (G.induce Vlarge).IndepSetFree (b + 1) ∧
        ∀ ⦃G' : SimpleGraph Vlarge⦄ [DecidableRel G'.Adj],
          G'.IndepSetFree (b + 1) → #(G.induce Vlarge).edgeFinset ≤ #G'.edgeFinset := by
    refine ⟨hlarge_indep_free, fun G' _ hG' ↦ ?_⟩
    have hturan := card_edgeFinset_compl_turanGraph_le hG'
    rw [hcard_large] at hturan
    exact hlarge_edges_le.trans hturan
  obtain ⟨eLarge⟩ :=
    (isMinEdge_indepSetFree_iff_iso_compl_turanGraph hcard_large hb_pos).mp hlarge_min
  let eSmall : (⊥ : SimpleGraph Vsmall) ≃g (⊥ : SimpleGraph (Fin a)) :=
    ⟨Fintype.equivFinOfCardEq hcard_small, by simp⟩
  exact ⟨a, b, heq_k, hb_pos, hb_min, han,
    ⟨isoSplit.symm.trans (Iso.sumCongr eSmall eLarge)⟩⟩

end MinClusterGraph

/-! ### 2. Uniqueness of Independence Number Among Minimum Cluster Graphs -/

section UniqueIndepNum

private lemma nonempty_iso_compl_turanGraph_of_min_cluster_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hk : 2 ≤ k)
    (h : IsNKTGraph G n k 2)
    (hmin : ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k 2 → #G.edgeFinset ≤ #G'.edgeFinset) :
    Nonempty (G ≃g (turanGraph n (k - 1))ᶜ) := by
  classical
  have hr : 1 ≤ k - 1 := by lia
  let T : SimpleGraph V := (turanGraph n (k - 1))ᶜ.comap
    (Fintype.equivOfCardEq (h.card_eq.trans (Fintype.card_fin n).symm))
  have isoT : T ≃g (turanGraph n (k - 1))ᶜ := Iso.comap _ _
  have hT_clust : T.IsClusterGraph :=
    (Iso.isClusterGraph_iff isoT).mpr (isClusterGraph_compl_turanGraph n (k - 1))
  have hT_nkt : IsNKTGraph T n k 2 :=
    (Iso.isNKTGraph_iff isoT).mpr (compl_turanGraph_isNKTGraph hr (by lia))
  have hG_le_T : #G.edgeFinset ≤ #(turanGraph n (k - 1))ᶜ.edgeFinset := by
    rw [← isoT.card_edgeFinset_eq]
    exact hmin hT_clust hT_nkt
  have hG_free : G.IndepSetFree ((k - 1) + 1) := by
    have hk1 : k - 1 + 1 = k := by lia
    exact hk1 ▸ (isNKTGraph_two_iff_indepSetFree.mp h).2
  refine (isMinEdge_indepSetFree_iff_iso_compl_turanGraph h.card_eq hr).mp ⟨hG_free, ?_⟩
  intro G' _ hG'
  have hturan := card_edgeFinset_compl_turanGraph_le hG'
  rw [h.card_eq] at hturan
  exact hG_le_T.trans hturan

/-- **Unique independence number (isomorphism form)**: for `1 ≤ t ≤ k ≤ n`, if `G₁` and `G₂` are
edge-minimum `(n, k, t)`-cluster-graphs with `G₁.indepNum = G₂.indepNum`, then `G₁` and `G₂` are
isomorphic. -/
theorem nonempty_iso_of_indepNum_eq_of_min_cluster_isNKTGraph
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hc₁ : G₁.IsClusterGraph) (h₁ : IsNKTGraph G₁ n k t)
    (hmin₁ : ∀ ⦃G' : SimpleGraph V₁⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k t → #G₁.edgeFinset ≤ #G'.edgeFinset)
    (hc₂ : G₂.IsClusterGraph) (h₂ : IsNKTGraph G₂ n k t)
    (hmin₂ : ∀ ⦃G' : SimpleGraph V₂⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k t → #G₂.edgeFinset ≤ #G'.edgeFinset)
    (hα : G₁.indepNum = G₂.indepNum) :
    Nonempty (G₁ ≃g G₂) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hb₁ := eq_bot_of_min_cluster_one htk h₁ hmin₁
    have hb₂ := eq_bot_of_min_cluster_one htk h₂ hmin₂
    subst hb₁ hb₂
    exact ⟨⟨Fintype.equivOfCardEq (h₁.card_eq.trans h₂.card_eq.symm), by simp⟩⟩
  · have ht2' : 2 ≤ t := ht2
    rcases eq_or_lt_of_le ht2' with rfl | ht3
    · obtain ⟨e₁⟩ := nonempty_iso_compl_turanGraph_of_min_cluster_two htk h₁ hmin₁
      obtain ⟨e₂⟩ := nonempty_iso_compl_turanGraph_of_min_cluster_two htk h₂ hmin₂
      exact ⟨e₁.trans e₂.symm⟩
    · obtain ⟨a₁, b₁, hab₁, hb₁, -, -, ⟨e₁⟩⟩ :=
        exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph ht2' htk hkn hc₁ h₁ hmin₁
      obtain ⟨a₂, b₂, hab₂, hb₂, -, -, ⟨e₂⟩⟩ :=
        exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph ht2' htk hkn hc₂ h₂ hmin₂
      have hα₁ : G₁.indepNum = a₁ + b₁ := (indepNum_eq_of_iso e₁).trans
        (indepNum_bot_sum_compl_turanGraph ht2' hkn hab₁ hb₁)
      have hα₂ : G₂.indepNum = a₂ + b₂ := (indepNum_eq_of_iso e₂).trans
        (indepNum_bot_sum_compl_turanGraph ht2' hkn hab₂ hb₂)
      have hsum : a₁ + b₁ = a₂ + b₂ := hα₁.symm.trans (hα.trans hα₂)
      have hmul : b₁ * (t - 2) = b₂ * (t - 2) := by
        have ht_split : t - 1 = 1 + (t - 2) := by lia
        have hk₁ : a₁ + b₁ + b₁ * (t - 2) = k - 1 := by
          calc a₁ + b₁ + b₁ * (t - 2) = a₁ + b₁ * (1 + (t - 2)) := by
                rw [mul_add, mul_one, add_assoc]
            _ = a₁ + b₁ * (t - 1) := by rw [← ht_split]
            _ = k - 1 := hab₁
        have hk₂ : a₂ + b₂ + b₂ * (t - 2) = k - 1 := by
          calc a₂ + b₂ + b₂ * (t - 2) = a₂ + b₂ * (1 + (t - 2)) := by
                rw [mul_add, mul_one, add_assoc]
            _ = a₂ + b₂ * (t - 1) := by rw [← ht_split]
            _ = k - 1 := hab₂
        lia
      have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right (by lia : 0 < t - 2) hmul
      have ha_eq : a₁ = a₂ := by lia
      subst ha_eq hb_eq
      exact ⟨e₁.trans e₂.symm⟩

/-- **Unique independence number among minimum cluster graphs**: for `1 ≤ t ≤ k ≤ n`, two
non-isomorphic edge-minimum `(n, k, t)`-cluster-graphs have distinct independence numbers. -/
theorem indepNum_ne_of_isEmpty_iso_of_min_cluster_isNKTGraph
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hc₁ : G₁.IsClusterGraph) (h₁ : IsNKTGraph G₁ n k t)
    (hmin₁ : ∀ ⦃G' : SimpleGraph V₁⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k t → #G₁.edgeFinset ≤ #G'.edgeFinset)
    (hc₂ : G₂.IsClusterGraph) (h₂ : IsNKTGraph G₂ n k t)
    (hmin₂ : ∀ ⦃G' : SimpleGraph V₂⦄ [DecidableRel G'.Adj],
      G'.IsClusterGraph → IsNKTGraph G' n k t → #G₂.edgeFinset ≤ #G'.edgeFinset)
    (hiso : IsEmpty (G₁ ≃g G₂)) :
    G₁.indepNum ≠ G₂.indepNum :=
  fun hα ↦ hiso.false
    (nonempty_iso_of_indepNum_eq_of_min_cluster_isNKTGraph
      ht htk hkn hc₁ h₁ hmin₁ hc₂ h₂ hmin₂ hα).some

/-- Two non-isomorphic minimum `(n, k, t)`-graphs (`1 ≤ t ≤ k ≤ n`) that are both cluster graphs
have distinct independence numbers. -/
theorem IsMinNKTGraph.indepNum_ne_of_isEmpty_iso
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k t : ℕ}
    (h₁ : IsMinNKTGraph G₁ n k t) (hc₁ : G₁.IsClusterGraph)
    (h₂ : IsMinNKTGraph G₂ n k t) (hc₂ : G₂.IsClusterGraph)
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hiso : IsEmpty (G₁ ≃g G₂)) :
    G₁.indepNum ≠ G₂.indepNum :=
  indepNum_ne_of_isEmpty_iso_of_min_cluster_isNKTGraph
    ht htk hkn hc₁ h₁.isNKTGraph (fun _ _ _ hG' ↦ (isMinNKTGraph_iff.mp h₁).2 hG')
    hc₂ h₂.isNKTGraph (fun _ _ _ hG' ↦ (isMinNKTGraph_iff.mp h₂).2 hG') hiso

end UniqueIndepNum

end Papers.arxiv_2210_08370
