module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05619.Godan.Defs
public import Papers.arxiv_2211_05619.TreeGlue

/-!
# Vertex Connectivity of Alternating Group Networks and Godan Graphs

This module formalizes the vertex connectivity results for the $n$-dimensional alternating group
network $AN_n$ (`\label{lemANn}` part (2)), cluster-deleted alternating group networks
$AN_{n+1} \setminus V(AN_{n+1}^k)$, and the $n$-dimensional godan graph $EA_n$
(`\label{lemEAn}` part (4)) from `arXiv:2211.05619`:

- `alternatingGroupNet_isVertexConnected` and `vertexConnectivity_alternatingGroupNet`:
  $\kappa(AN_n) = n - 1$ for $n \ge 3$;
- `anComplementCluster_isVertexConnected` and `vertexConnectivity_anComplementCluster`:
  $\kappa(AN_{n+1} \setminus V(AN_{n+1}^k)) = n - 1$ for $n \ge 3$;
- `godanInduceAlternating_isVertexConnected`, `godanInduceOdd_isVertexConnected`,
  `godanGraph_isVertexConnected`, and `vertexConnectivity_godanGraph`:
  $\kappa(EA_n) = n$ for $n \ge 3$.

All declarations live in `Papers.«arxiv-2211.05619»` and are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_05619

open Equiv SimpleGraph Finset

/-! ## Arithmetic and Separator-Deletion Walk Helpers -/

private lemma two_mul_le_factorial {n : ℕ} (hn : 3 ≤ n) : 2 * n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have h6 : 6 ≤ m.factorial := by omega
    have hmul : (m + 1) * 6 ≤ (m + 1) * m.factorial := Nat.mul_le_mul_left (m + 1) h6
    omega

private lemma le_factorial_div_two {n : ℕ} (hn : 3 ≤ n) : n ≤ n.factorial / 2 := by
  have h := Nat.div_le_div_right (two_mul_le_factorial hn) (c := 2)
  rwa [Nat.mul_div_right n (by decide)] at h

private def WalkIn {V : Type*} (G : SimpleGraph V) (W : Set V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ W

private lemma walkIn_refl {V : Type*} {G : SimpleGraph V} {W : Set V} {u : V} (hu : u ∈ W) :
    WalkIn G W u u :=
  ⟨Walk.nil, by simp [hu]⟩

private lemma walkIn_symm {V : Type*} {G : SimpleGraph V} {W : Set V} {u v : V}
    (h : WalkIn G W u v) : WalkIn G W v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun w hw => hp w (by simpa using hw)⟩

private lemma walkIn_trans {V : Type*} {G : SimpleGraph V} {W : Set V} {u v z : V}
    (h₁ : WalkIn G W u v) : WalkIn G W v z → WalkIn G W u z := by
  obtain ⟨p₁, hp₁⟩ := h₁
  induction p₁ with
  | nil => exact id
  | @cons a _ _ hadj _ ih =>
    intro h₂
    obtain ⟨r, hr⟩ := ih (fun w hw => hp₁ w (List.mem_cons_of_mem a hw)) h₂
    refine ⟨Walk.cons hadj r, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hp₁ w (Walk.start_mem_support _)
    · exact hr w hw'

private lemma walkIn_of_adj {V : Type*} {G : SimpleGraph V} {W : Set V} {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) (hadj : G.Adj u v) : WalkIn G W u v := by
  refine ⟨hadj.toWalk, fun w hw => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl <;> assumption

private lemma walkIn_mono {V : Type*} {G : SimpleGraph V} {W₁ W₂ : Set V} (hsub : W₁ ⊆ W₂)
    {u v : V} (h : WalkIn G W₁ u v) : WalkIn G W₂ u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hsub (hp w hw)⟩

private lemma isVertexConnected_of_walkIn_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hcard : k + 1 ≤ Nat.card V)
    (hwalk : ∀ (SF : Finset V), #SF < k →
      ∀ ⦃u⦄, u ∉ SF → ∀ ⦃v⦄, v ∉ SF → WalkIn G {w | w ∉ SF} u v) :
    G.IsVertexConnected k := by
  cases nonempty_fintype V
  classical
  rw [SimpleGraph.isVertexConnected_iff, ENat.card_eq_coe_natCard]
  refine ⟨by exact_mod_cast hcard, fun s hs ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  let SF : Finset V := s.toFinset
  have hs_eq : (SF : Set V) = s := Set.coe_toFinset s
  have hSF : #SF < k := by
    rw [← hs_eq, Set.encard_coe_eq_coe_finsetCard] at hs
    exact_mod_cast hs
  have huSF : u ∉ SF := fun h => hu (Set.mem_toFinset.mp h)
  have hvSF : v ∉ SF := fun h => hv (Set.mem_toFinset.mp h)
  obtain ⟨p, hp⟩ := hwalk SF hSF huSF hvSF
  exact ⟨p.induce sᶜ (fun w hw hws => hp w hw (Set.mem_toFinset.mpr hws))⟩

private lemma isVertexConnected_induce_of_walkIn {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} {k : ℕ} (hcard : k + 1 ≤ Nat.card U)
    (hwalk : ∀ (SF : Finset V), (∀ w ∈ SF, w ∈ U) → #SF < k →
      ∀ ⦃u⦄, u ∈ U → u ∉ SF → ∀ ⦃v⦄, v ∈ U → v ∉ SF → WalkIn G {w | w ∈ U ∧ w ∉ SF} u v) :
    (G.induce U).IsVertexConnected k := by
  refine isVertexConnected_of_walkIn_compl hcard fun SF₀ hSF₀ x hx y hy => ?_
  classical
  let SF : Finset V := SF₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSF_sub : ∀ w ∈ SF, w ∈ U := by
    intro w hw; obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw; exact z.2
  have hSF_card : #SF < k := by simpa [SF] using hSF₀
  have hmem_iff : ∀ z : U, z.1 ∈ SF ↔ z ∈ SF₀ := fun z => by simp [SF]
  obtain ⟨p, hp⟩ := hwalk SF hSF_sub hSF_card x.2 (mt (hmem_iff x).mp hx) y.2
    (mt (hmem_iff y).mp hy)
  have hpU : ∀ w ∈ p.support, w ∈ U := fun w hw => (hp w hw).1
  refine ⟨p.induce U hpU, fun z hz => ?_⟩
  rw [Walk.support_induce, List.mem_attachWith] at hz
  exact (hmem_iff z).not.mp (hp z.1 hz).2

private lemma walkIn_cluster_sdiff {V : Type*} [Finite V] {G : SimpleGraph V} {C : Set V}
    [DecidablePred (· ∈ C)] {r : ℕ} (hC : (G.induce C).IsVertexConnected r)
    {SF : Finset V} (hSF : #(SF.filter (· ∈ C)) < r) :
    (∃ u ∈ C, u ∉ SF) ∧
      ∀ ⦃u⦄, u ∈ C → u ∉ SF → ∀ ⦃v⦄, v ∈ C → v ∉ SF → WalkIn G {w | w ∈ C ∧ w ∉ SF} u v := by
  cases nonempty_fintype V
  classical
  have hcardC : r + 1 ≤ #(Finset.univ.filter (· ∈ C)) := by
    have h1 := hC.add_one_le_natCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  obtain ⟨u₀, hu₀_univ, hu₀_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hSF.trans_le (Nat.le_of_succ_le hcardC))
  have hu₀C : u₀ ∈ C := (Finset.mem_filter.mp hu₀_univ).2
  have hu₀SF : u₀ ∉ SF := fun h => hu₀_not (Finset.mem_filter.mpr ⟨h, hu₀C⟩)
  refine ⟨⟨u₀, hu₀C, hu₀SF⟩, fun u huC huSF v hvC hvSF => ?_⟩
  let sCF : Finset C := Finset.univ.filter (fun x : C => x.1 ∈ SF)
  have hsCF_sub : sCF.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ SF.filter (· ∈ C) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩
  have hsCF_lt : #sCF < r := by
    calc #sCF = #(sCF.map ⟨Subtype.val, Subtype.val_injective⟩) := by rw [Finset.card_map]
      _ ≤ #(SF.filter (· ∈ C)) := Finset.card_le_card hsCF_sub
      _ < r := hSF
  let sC : Set C := (sCF : Set C)
  have hsC_encard : sC.encard < (r : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hsCF_lt
  have hu_sC : (⟨u, huC⟩ : C) ∈ sCᶜ := by
    simp [sC, sCF, huSF]
  have hv_sC : (⟨v, hvC⟩ : C) ∈ sCᶜ := by
    simp [sC, sCF, hvSF]
  obtain ⟨p⟩ := (SimpleGraph.isVertexConnected_iff.mp hC).2 hsC_encard ⟨⟨u, huC⟩, hu_sC⟩
    ⟨⟨v, hvC⟩, hv_sC⟩
  refine ⟨map_walk_induce (map_walk_induce p), fun w hw => ?_⟩
  rw [support_map_walk_induce, List.mem_map] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  rw [support_map_walk_induce, List.mem_map] at hx
  obtain ⟨z, _, hzx⟩ := hx
  have hz_not : x ∉ sC := hzx ▸ z.2
  exact ⟨x.2, fun hwSF => hz_not (by simp [sC, sCF, hwSF])⟩

/-! ## Cluster Connectivity of `AN_n` and `AN_{n+1} \ V(AN_{n+1}^k)` -/

private theorem alternatingGroupNet_three_isVertexConnected :
    (alternatingGroupNet 3).IsVertexConnected 2 := by
  rw [alternatingGroupNet_three_eq_top, SimpleGraph.isVertexConnected_top_iff,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, card_alternatingGroup_fin (by omega)]
  norm_cast

private lemma exists_disjoint_anCluster {m : ℕ} {C : Finset (Fin (m + 1))}
    {SF : Finset (alternatingGroup (Fin (m + 1)))} (h : #SF < #C) :
    ∃ c ∈ C, ∀ σ ∈ anClusterVerts m c, σ ∉ SF := by
  classical
  by_contra hne
  push Not at hne
  let fib : Fin (m + 1) → Finset (alternatingGroup (Fin (m + 1))) :=
    fun c => SF.filter (· ∈ anClusterVerts m c)
  have hpos : ∀ c ∈ C, 1 ≤ #(fib c) := fun c hc => by
    obtain ⟨σ, hσc, hσSF⟩ := hne c hc
    exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσSF, hσc⟩⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin (m + 1))) fib := by
    intro c₁ _ c₂ _ hc₁₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    exact (anClusterVerts_disjoint hc₁₂).notMem_of_mem_left
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hle : #C ≤ #SF := calc
    #C = ∑ _c ∈ C, 1 := by simp
    _ ≤ ∑ c ∈ C, #(fib c) := Finset.sum_le_sum hpos
    _ = #(C.biUnion fib) := (Finset.card_biUnion hdisj).symm
    _ ≤ #SF := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  omega

private lemma exists_cross_edge_to_free_cluster {m : ℕ} (hm : 3 ≤ m)
    {c c₀ : Fin (m + 1)} (hcc₀ : c ≠ c₀) {SF : Finset (alternatingGroup (Fin (m + 1)))}
    (hc₀ : ∀ σ ∈ anClusterVerts m c₀, σ ∉ SF)
    (hcard : #(SF.filter (· ∈ anClusterVerts m c)) < (m - 1).factorial / 2) :
    ∃ x ∈ anClusterVerts m c, x ∉ SF ∧
      anOutNeighbor hm x ∈ anClusterVerts m c₀ ∧ anOutNeighbor hm x ∉ SF := by
  rw [← card_anCrossClusterVerts hm hcc₀] at hcard
  obtain ⟨x, hx_cross, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [mem_anCrossClusterVerts_iff] at hx_cross
  have hxc : x ∈ anClusterVerts m c := (mem_anClusterVerts_iff c x).mpr hx_cross.1
  have hyc₀ : anOutNeighbor hm x ∈ anClusterVerts m c₀ := by
    rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last]
    exact hx_cross.2
  have hxSF : x ∉ SF := fun h => hx_not (Finset.mem_filter.mpr ⟨h, hxc⟩)
  exact ⟨x, hxc, hxSF, hyc₀, hc₀ _ hyc₀⟩

private lemma exists_cross_edge_three {c c₀ c₁ : Fin 4}
    (hcc₀ : c ≠ c₀) (hcc₁ : c ≠ c₁) (hc₀₁ : c₀ ≠ c₁)
    {SF : Finset (alternatingGroup (Fin 4))}
    (hc : #(SF.filter (· ∈ anClusterVerts 3 c)) ≤ 1) :
    ∃ x ∈ anClusterVerts 3 c, x ∉ SF ∧
      (anOutNeighbor (by omega) x ∈ anClusterVerts 3 c₀ ∨
        anOutNeighbor (by omega) x ∈ anClusterVerts 3 c₁) := by
  have hm3 : 3 ≤ 3 := le_rfl
  let AllC : Finset (alternatingGroup (Fin 4)) := Finset.univ.filter (· ∈ anClusterVerts 3 c)
  let BadC : Finset (alternatingGroup (Fin 4)) := SF.filter (· ∈ anClusterVerts 3 c)
  have hsub : BadC ⊆ AllC := Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hAll_card : #AllC = 3 := by
    rw [card_anClusterVerts hm3 c]
    decide
  have hBad_le : #BadC ≤ 1 := hc
  have hrem_card : 1 < #(AllC \ BadC) := by
    rw [Finset.card_sdiff_of_subset hsub, hAll_card]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp hrem_card
  have hu₁c : u₁ ∈ anClusterVerts 3 c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁).1).2
  have hu₂c : u₂ ∈ anClusterVerts 3 c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₂).1).2
  have hu₁SF : u₁ ∉ SF := fun h =>
    (Finset.mem_sdiff.mp hu₁).2 (Finset.mem_filter.mpr ⟨h, hu₁c⟩)
  have hu₂SF : u₂ ∉ SF := fun h =>
    (Finset.mem_sdiff.mp hu₂).2 (Finset.mem_filter.mpr ⟨h, hu₂c⟩)
  let l₁ : Fin 4 := (anOutNeighbor hm3 u₁).1 (Fin.last 3)
  let l₂ : Fin 4 := (anOutNeighbor hm3 u₂).1 (Fin.last 3)
  have hl₁c : l₁ ≠ c := fun h =>
    anOutNeighbor_notMem_same_cluster hm3 hu₁c ((mem_anClusterVerts_iff c _).mpr h)
  have hl₂c : l₂ ≠ c := fun h =>
    anOutNeighbor_notMem_same_cluster hm3 hu₂c ((mem_anClusterVerts_iff c _).mpr h)
  have hl₁₂ : l₁ ≠ l₂ := by
    intro heq
    have hmem₁ : u₁ ∈ anCrossClusterVerts 3 hm3 c l₁ := by
      rw [mem_anCrossClusterVerts_iff]
      exact ⟨(mem_anClusterVerts_iff c u₁).mp hu₁c, by simp [l₁, anOutNeighbor_apply_last]⟩
    have hmem₂ : u₂ ∈ anCrossClusterVerts 3 hm3 c l₁ := by
      rw [mem_anCrossClusterVerts_iff]
      exact ⟨(mem_anClusterVerts_iff c u₂).mp hu₂c,
        by simpa [l₂, anOutNeighbor_apply_last] using heq.symm⟩
    have hpair_sub : ({u₁, u₂} : Finset (alternatingGroup (Fin 4))) ⊆
        anCrossClusterVerts 3 hm3 c l₁ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card hpair_sub
    rw [Finset.card_pair hu₁₂, card_anCrossClusterVerts hm3 hl₁c.symm] at hcard_le
    revert hcard_le
    decide
  have hit : l₁ = c₀ ∨ l₁ = c₁ ∨ l₂ = c₀ ∨ l₂ = c₁ := by
    by_contra hnone
    push Not at hnone
    obtain ⟨h10, h11, h20, h21⟩ := hnone
    have := c.isLt; have := c₀.isLt; have := c₁.isLt; have := l₁.isLt; have := l₂.isLt
    simp only [ne_eq, Fin.ext_iff] at hcc₀ hcc₁ hc₀₁ hl₁c hl₂c hl₁₂ h10 h11 h20 h21
    omega
  rcases hit with h10 | h11 | h20 | h21
  · exact ⟨u₁, hu₁c, hu₁SF, Or.inl ((mem_anClusterVerts_iff c₀ _).mpr h10)⟩
  · exact ⟨u₁, hu₁c, hu₁SF, Or.inr ((mem_anClusterVerts_iff c₁ _).mpr h11)⟩
  · exact ⟨u₂, hu₂c, hu₂SF, Or.inl ((mem_anClusterVerts_iff c₀ _).mpr h20)⟩
  · exact ⟨u₂, hu₂c, hu₂SF, Or.inr ((mem_anClusterVerts_iff c₁ _).mpr h21)⟩

private lemma walkIn_clusters_sdiff {m : ℕ} (hm : 3 ≤ m)
    (hIH : (alternatingGroupNet m).IsVertexConnected (m - 1))
    {C : Finset (Fin (m + 1))} {SF : Finset (alternatingGroup (Fin (m + 1)))}
    (h_local : ∀ c ∈ C, #(SF.filter (· ∈ anClusterVerts m c)) < m - 1)
    (h_lt1 : #SF < #C) (h_lt2 : m = 3 → #SF + 1 < #C) :
    ∀ ⦃u⦄, u ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} →
      ∀ ⦃v⦄, v ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} →
        WalkIn (alternatingGroupNet (m + 1))
          {w | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} u v := by
  let W : Set (alternatingGroup (Fin (m + 1))) := {w | w.1 (Fin.last m) ∈ C ∧ w ∉ SF}
  have hConn : ∀ c : Fin (m + 1),
      ((alternatingGroupNet (m + 1)).induce (anClusterVerts m c)).IsVertexConnected (m - 1) :=
    fun c => (anClusterIso hm c).isVertexConnected_iff.mp hIH
  have hSubW : ∀ c ∈ C, {w | w ∈ anClusterVerts m c ∧ w ∉ SF} ⊆ W := fun c hc w hw =>
    ⟨(mem_anClusterVerts_iff c w).mp hw.1 ▸ hc, hw.2⟩
  have hInC : ∀ c ∈ C, ∀ u, u ∈ anClusterVerts m c → u ∉ SF →
      ∀ v, v ∈ anClusterVerts m c → v ∉ SF → WalkIn (alternatingGroupNet (m + 1)) W u v :=
    fun c hc u hu huSF v hv hvSF =>
      walkIn_mono (hSubW c hc)
        ((walkIn_cluster_sdiff (hConn c) (h_local c hc)).2 hu huSF hv hvSF)
  obtain ⟨c₀, hc₀C, hc₀_free⟩ := exists_disjoint_anCluster h_lt1
  obtain ⟨z₀, hz₀_c₀, hz₀_SF⟩ := (walkIn_cluster_sdiff (hConn c₀) (h_local c₀ hc₀C)).1
  have hReachZ₀ : ∀ c ∈ C, ∀ u ∈ anClusterVerts m c, u ∉ SF →
      WalkIn (alternatingGroupNet (m + 1)) W u z₀ := by
    intro c hc u hu huSF
    by_cases hcc₀ : c = c₀
    · subst hcc₀
      exact hInC c hc u hu huSF z₀ hz₀_c₀ hz₀_SF
    · by_cases hm4 : 4 ≤ m
      · have hfac : m - 1 ≤ (m - 1).factorial / 2 := le_factorial_div_two (by omega)
        obtain ⟨x, hxc, hxSF, hyc₀, hySF⟩ :=
          exists_cross_edge_to_free_cluster hm hcc₀ hc₀_free ((h_local c hc).trans_le hfac)
        exact walkIn_trans (hInC c hc u hu huSF x hxc hxSF)
          (walkIn_trans
            (walkIn_of_adj (hSubW c hc ⟨hxc, hxSF⟩) (hSubW c₀ hc₀C ⟨hyc₀, hySF⟩)
              (anOutNeighbor_adj hm x))
            (hInC c₀ hc₀C _ hyc₀ hySF z₀ hz₀_c₀ hz₀_SF))
      · have hm3 : m = 3 := by omega
        subst hm3
        have hlt_erase : #SF < #(C.erase c₀) := by
          have h2 := h_lt2 rfl
          rw [Finset.card_erase_of_mem hc₀C]
          omega
        obtain ⟨c₁, hc₁_erase, hc₁_free⟩ := exists_disjoint_anCluster hlt_erase
        have hc₁C : c₁ ∈ C := Finset.mem_of_mem_erase hc₁_erase
        have hc₁₀ : c₁ ≠ c₀ := Finset.ne_of_mem_erase hc₁_erase
        have hc₁_to_z₀ : ∀ y ∈ anClusterVerts 3 c₁,
            WalkIn (alternatingGroupNet 4) W y z₀ := by
          have hc₁_zero : #(SF.filter (· ∈ anClusterVerts 3 c₁)) = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro σ hσSF hσc₁
            exact hc₁_free σ hσc₁ hσSF
          obtain ⟨x₁, hx₁c₁, hx₁SF, hy₁c₀, hy₁SF⟩ :=
            exists_cross_edge_to_free_cluster hm hc₁₀ hc₀_free (by rw [hc₁_zero]; decide)
          intro y hyc₁
          have hySF : y ∉ SF := hc₁_free y hyc₁
          exact walkIn_trans (hInC c₁ hc₁C y hyc₁ hySF x₁ hx₁c₁ hx₁SF)
            (walkIn_trans
              (walkIn_of_adj (hSubW c₁ hc₁C ⟨hx₁c₁, hx₁SF⟩) (hSubW c₀ hc₀C ⟨hy₁c₀, hy₁SF⟩)
                (anOutNeighbor_adj hm x₁))
              (hInC c₀ hc₀C _ hy₁c₀ hy₁SF z₀ hz₀_c₀ hz₀_SF))
        by_cases hcc₁ : c = c₁
        · subst hcc₁
          exact hc₁_to_z₀ u hu
        · have hc_le1 : #(SF.filter (· ∈ anClusterVerts 3 c)) ≤ 1 := by
            have hloc := h_local c hc
            omega
          obtain ⟨x, hxc, hxSF, hy_or⟩ := exists_cross_edge_three hcc₀ hcc₁ hc₁₀.symm hc_le1
          rcases hy_or with hyc₀ | hyc₁
          · have hySF : anOutNeighbor (by omega) x ∉ SF := hc₀_free _ hyc₀
            exact walkIn_trans (hInC c hc u hu huSF x hxc hxSF)
              (walkIn_trans
                (walkIn_of_adj (hSubW c hc ⟨hxc, hxSF⟩) (hSubW c₀ hc₀C ⟨hyc₀, hySF⟩)
                  (anOutNeighbor_adj (by omega) x))
                (hInC c₀ hc₀C _ hyc₀ hySF z₀ hz₀_c₀ hz₀_SF))
          · have hySF : anOutNeighbor (by omega) x ∉ SF := hc₁_free _ hyc₁
            exact walkIn_trans (hInC c hc u hu huSF x hxc hxSF)
              (walkIn_trans
                (walkIn_of_adj (hSubW c hc ⟨hxc, hxSF⟩) (hSubW c₁ hc₁C ⟨hyc₁, hySF⟩)
                  (anOutNeighbor_adj (by omega) x))
                (hc₁_to_z₀ _ hyc₁))
  intro u huW v hvW
  have hu_reach :=
    hReachZ₀ (u.1 (Fin.last m)) huW.1 u ((mem_anClusterVerts_iff _ u).mpr rfl) huW.2
  have hv_reach :=
    hReachZ₀ (v.1 (Fin.last m)) hvW.1 v ((mem_anClusterVerts_iff _ v).mpr rfl) hvW.2
  exact walkIn_trans hu_reach (walkIn_symm hv_reach)

private lemma anComplementCluster_step {m : ℕ} (hm : 3 ≤ m)
    (hIH : (alternatingGroupNet m).IsVertexConnected (m - 1)) (k : Fin (m + 1)) :
    ((alternatingGroupNet (m + 1)).induce (anClusterVerts m k)ᶜ).IsVertexConnected (m - 1) := by
  have hcard : (m - 1) + 1 ≤ Nat.card ↥((anClusterVerts m k)ᶜ) := by
    let c₁ : Fin (m + 1) := if k = 0 then ⟨1, by omega⟩ else 0
    have hc₁k : c₁ ≠ k := by
      dsimp only [c₁]
      split_ifs with hk0
      · subst hk0; simp [Fin.ext_iff]
      · exact Ne.symm hk0
    have hsub : Finset.univ.filter (· ∈ anClusterVerts m c₁) ⊆
        Finset.univ.filter (· ∈ (anClusterVerts m k)ᶜ) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨hσ.1, fun hσk => (anClusterVerts_disjoint hc₁k).notMem_of_mem_left hσ.2 hσk⟩
    have hle := Finset.card_le_card hsub
    rw [card_anClusterVerts hm c₁, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hle
    change m.factorial / 2 ≤ Nat.card ↥((anClusterVerts m k)ᶜ) at hle
    have hm_le := le_factorial_div_two hm
    omega
  refine isVertexConnected_induce_of_walkIn hcard fun SF _ hSF u huU huSF v hvU hvSF => ?_
  let C : Finset (Fin (m + 1)) := Finset.univ.erase k
  have hC_card : #C = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have h_local : ∀ c ∈ C, #(SF.filter (· ∈ anClusterVerts m c)) < m - 1 := fun c _ =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hSF
  have h_lt1 : #SF < #C := by omega
  have h_lt2 : m = 3 → #SF + 1 < #C := fun hm3 => by omega
  have heqW : {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} =
      {w | w ∈ (anClusterVerts m k)ᶜ ∧ w ∉ SF} := by
    ext w
    simp [C, Finset.mem_erase, Set.mem_compl_iff]
  have huW : u ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} :=
    heqW.symm ▸ ⟨huU, huSF⟩
  have hvW : v ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} :=
    heqW.symm ▸ ⟨hvU, hvSF⟩
  have hwalk := walkIn_clusters_sdiff hm hIH h_local h_lt1 h_lt2 huW hvW
  rwa [heqW] at hwalk

private lemma alternatingGroupNet_step {m : ℕ} (hm : 3 ≤ m)
    (hIH : (alternatingGroupNet m).IsVertexConnected (m - 1)) :
    (alternatingGroupNet (m + 1)).IsVertexConnected m := by
  have hcard : m + 1 ≤ Nat.card (alternatingGroup (Fin (m + 1))) := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup_fin (by omega)]
    exact le_factorial_div_two (by omega)
  refine isVertexConnected_of_walkIn_compl hcard fun SF hSF => ?_
  by_cases hbig : ∃ k : Fin (m + 1), m - 1 ≤ #(SF.filter (· ∈ anClusterVerts m k))
  · obtain ⟨k, hk⟩ := hbig
    have hSF_eq : SF.filter (· ∈ anClusterVerts m k) = SF :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hSF_in_k : ∀ s ∈ SF, s ∈ anClusterVerts m k := fun s hs => by
      rw [← hSF_eq, Finset.mem_filter] at hs
      exact hs.2
    have hcompl_free : ∀ w ∈ (anClusterVerts m k)ᶜ, w ∉ SF := fun w hw hwSF =>
      hw (hSF_in_k w hwSF)
    have hcompl_zero : #(SF.filter (· ∈ (anClusterVerts m k)ᶜ)) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s hsSF hsc => hcompl_free s hsc hsSF
    have hConn_compl := anComplementCluster_step hm hIH k
    obtain ⟨⟨z₀, hz₀_compl, hz₀_SF⟩, hInCompl⟩ :=
      walkIn_cluster_sdiff hConn_compl (by rw [hcompl_zero]; omega)
    let W : Set (alternatingGroup (Fin (m + 1))) := {w | w ∉ SF}
    have hSubW : {w | w ∈ (anClusterVerts m k)ᶜ ∧ w ∉ SF} ⊆ W := fun _ hw => hw.2
    have hReachZ₀ : ∀ u, u ∉ SF → WalkIn (alternatingGroupNet (m + 1)) W u z₀ := by
      intro u huSF
      by_cases huk : u ∈ anClusterVerts m k
      · have hy_compl : anOutNeighbor hm u ∈ (anClusterVerts m k)ᶜ :=
          anOutNeighbor_notMem_same_cluster hm huk
        have hy_SF : anOutNeighbor hm u ∉ SF := hcompl_free _ hy_compl
        exact walkIn_trans (walkIn_of_adj huSF hy_SF (anOutNeighbor_adj hm u))
          (walkIn_mono hSubW (hInCompl hy_compl hy_SF hz₀_compl hz₀_SF))
      · exact walkIn_mono hSubW (hInCompl huk huSF hz₀_compl hz₀_SF)
    exact fun u huSF v hvSF => walkIn_trans (hReachZ₀ u huSF) (walkIn_symm (hReachZ₀ v hvSF))
  · push Not at hbig
    let C : Finset (Fin (m + 1)) := Finset.univ
    have hC_card : #C = m + 1 := by simp [C]
    have h_local : ∀ c ∈ C, #(SF.filter (· ∈ anClusterVerts m c)) < m - 1 := fun c _ => hbig c
    have h_lt1 : #SF < #C := by omega
    have h_lt2 : m = 3 → #SF + 1 < #C := fun hm3 => by omega
    have heqW : {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} =
        {w | w ∉ SF} := by
      ext w; simp [C]
    intro u huSF v hvSF
    have huW : u ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} := by
      rwa [heqW]
    have hvW : v ∈ {w : alternatingGroup (Fin (m + 1)) | w.1 (Fin.last m) ∈ C ∧ w ∉ SF} := by
      rwa [heqW]
    have hwalk := walkIn_clusters_sdiff hm hIH h_local h_lt1 h_lt2 huW hvW
    rwa [heqW] at hwalk

/-- For `3 ≤ n`, the alternating group network `AN_n` is `(n - 1)`-vertex-connected
(`\label{lemANn}` part (2)). -/
theorem alternatingGroupNet_isVertexConnected {n : ℕ} (hn : 3 ≤ n) :
    (alternatingGroupNet n).IsVertexConnected (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact alternatingGroupNet_three_isVertexConnected
  | succ m hm ih => exact alternatingGroupNet_step hm ih

/-- For `3 ≤ n`, the alternating group network `AN_n` is connected. -/
theorem alternatingGroupNet_connected {n : ℕ} (hn : 3 ≤ n) :
    (alternatingGroupNet n).Connected :=
  (alternatingGroupNet_isVertexConnected hn).connected (Nat.cast_ne_zero.mpr (by omega))

/-- For `3 ≤ n`, the vertex connectivity of `AN_n` is `n - 1` (`\label{lemANn}` part (2)). -/
theorem vertexConnectivity_alternatingGroupNet {n : ℕ} (hn : 3 ≤ n) :
    (alternatingGroupNet n).vertexConnectivity = (n - 1 : ℕ) := by
  refine le_antisymm ?_
    ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (n - 1)).mp
      (alternatingGroupNet_isVertexConnected hn))
  have hdeg := alternatingGroupNet_isRegularOfDegree hn (1 : alternatingGroup (Fin n))
  exact (vertexConnectivity_le_degree (1 : alternatingGroup (Fin n))).trans (by simp [hdeg])

/-- Deleting any single cluster from `AN_{n+1}` (`3 ≤ n`) leaves an `(n - 1)`-vertex-connected
induced subgraph. -/
theorem anComplementCluster_isVertexConnected {n : ℕ} (hn : 3 ≤ n) (k : Fin (n + 1)) :
    ((alternatingGroupNet (n + 1)).induce (anClusterVerts n k)ᶜ).IsVertexConnected (n - 1) :=
  anComplementCluster_step hn (alternatingGroupNet_isVertexConnected hn) k

/-- Deleting any single cluster from `AN_{n+1}` (`3 ≤ n`) leaves a connected induced subgraph. -/
theorem anComplementCluster_connected {n : ℕ} (hn : 3 ≤ n) (k : Fin (n + 1)) :
    ((alternatingGroupNet (n + 1)).induce (anClusterVerts n k)ᶜ).Connected :=
  (anComplementCluster_isVertexConnected hn k).connected (Nat.cast_ne_zero.mpr (by omega))

/-- Deleting any single cluster from `AN_{n+1}` (`3 ≤ n`) gives vertex connectivity `n - 1`. -/
theorem vertexConnectivity_anComplementCluster {n : ℕ} (hn : 3 ≤ n) (k : Fin (n + 1)) :
    ((alternatingGroupNet (n + 1)).induce (anClusterVerts n k)ᶜ).vertexConnectivity =
      (n - 1 : ℕ) := by
  classical
  let H := (alternatingGroupNet (n + 1)).induce (anClusterVerts n k)ᶜ
  have hconn : H.IsVertexConnected (n - 1) := anComplementCluster_isVertexConnected hn k
  have : Nonempty ↥((anClusterVerts n k)ᶜ) := hconn.nonempty
  refine le_antisymm ?_
    ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (n - 1)).mp hconn)
  let c : Fin (n + 1) := if k = 0 then ⟨1, by omega⟩ else 0
  have hck : c ≠ k := by
    dsimp only [c]
    split_ifs with hk0
    · subst hk0; simp [Fin.ext_iff]
    · exact Ne.symm hk0
  have hne : (anCrossClusterVerts n hn c k).Nonempty := by
    rw [← Finset.card_pos, card_anCrossClusterVerts hn hck]
    have h2 : 2 ≤ (n - 1).factorial :=
      (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le (by omega)
    exact Nat.div_pos h2 (by decide)
  obtain ⟨σ, hσ⟩ := hne
  rw [mem_anCrossClusterVerts_iff] at hσ
  have hσc : σ ∈ anClusterVerts n c := (mem_anClusterVerts_iff c σ).mpr hσ.1
  have hσ_compl : σ ∈ (anClusterVerts n k)ᶜ :=
    fun hσk => (anClusterVerts_disjoint hck).notMem_of_mem_left hσc hσk
  have hout_k : anOutNeighbor hn σ ∈ anClusterVerts n k := by
    rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last]
    exact hσ.2
  let v₀ : ↥((anClusterVerts n k)ᶜ) := ⟨σ, hσ_compl⟩
  let N_in : Finset (alternatingGroup (Fin (n + 1))) :=
    (H.neighborFinset v₀).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : N_in ⊆
      ((alternatingGroupNet (n + 1)).neighborFinset σ).erase (anOutNeighbor hn σ) := by
    intro τ hτ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hτ
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun heq => w.2 ((show w.1 = anOutNeighbor hn σ from heq).symm ▸ hout_k), hw⟩
  have hout_mem : anOutNeighbor hn σ ∈ (alternatingGroupNet (n + 1)).neighborFinset σ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (anOutNeighbor_adj hn σ)
  have hdeg_le : H.degree v₀ ≤ n - 1 := by
    calc H.degree v₀ = #(H.neighborFinset v₀) := (H.card_neighborFinset_eq_degree v₀).symm
      _ = #N_in := by rw [Finset.card_map]
      _ ≤ #(((alternatingGroupNet (n + 1)).neighborFinset σ).erase (anOutNeighbor hn σ)) :=
        Finset.card_le_card hsub
      _ = #((alternatingGroupNet (n + 1)).neighborFinset σ) - 1 :=
        Finset.card_erase_of_mem hout_mem
      _ = (alternatingGroupNet (n + 1)).degree σ - 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ = n - 1 := by
        rw [alternatingGroupNet_isRegularOfDegree (by omega) σ]
        omega
  exact (vertexConnectivity_le_degree v₀).trans (Nat.cast_le.mpr hdeg_le)

/-! ## Vertex Connectivity of Godan Graphs `EA_n` -/

/-- The even-permutation half `EA_n[A_n]` of the godan graph is `(n - 1)`-vertex-connected
for `3 ≤ n`. -/
theorem godanInduceAlternating_isVertexConnected {n : ℕ} (hn : 3 ≤ n) :
    ((godanGraph n).induce
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))).IsVertexConnected (n - 1) :=
  (godanInduceAlternatingIso hn).isVertexConnected_iff.mp
    (alternatingGroupNet_isVertexConnected hn)

/-- The odd-permutation half `EA_n[S_n \ A_n]` of the godan graph is `(n - 1)`-vertex-connected
for `3 ≤ n`. -/
theorem godanInduceOdd_isVertexConnected {n : ℕ} (hn : 3 ≤ n) :
    ((godanGraph n).induce
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))ᶜ).IsVertexConnected (n - 1) :=
  (godanInduceOddIso hn).isVertexConnected_iff.mp (alternatingGroupNet_isVertexConnected hn)

/-- The even-permutation half `EA_n[A_n]` of the godan graph is connected for `3 ≤ n`. -/
theorem godanInduceAlternating_connected {n : ℕ} (hn : 3 ≤ n) :
    ((godanGraph n).induce
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))).Connected :=
  (godanInduceAlternating_isVertexConnected hn).connected (Nat.cast_ne_zero.mpr (by omega))

/-- The odd-permutation half `EA_n[S_n \ A_n]` of the godan graph is connected for `3 ≤ n`. -/
theorem godanInduceOdd_connected {n : ℕ} (hn : 3 ≤ n) :
    ((godanGraph n).induce
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))ᶜ).Connected :=
  (godanInduceOdd_isVertexConnected hn).connected (Nat.cast_ne_zero.mpr (by omega))

/-- For `3 ≤ n`, the godan graph `EA_n` is `n`-vertex-connected (`\label{lemEAn}` part (4)). -/
theorem godanGraph_isVertexConnected {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).IsVertexConnected n := by
  classical
  have hcard : n + 1 ≤ Nat.card (Equiv.Perm (Fin n)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have h2n := two_mul_le_factorial hn
    omega
  refine isVertexConnected_of_walkIn_compl hcard fun SF hSF => ?_
  let EvenSet : Set (Equiv.Perm (Fin n)) := (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))
  let SF_even : Finset (Equiv.Perm (Fin n)) := SF.filter (· ∈ EvenSet)
  let SF_odd : Finset (Equiv.Perm (Fin n)) := SF.filter (· ∈ EvenSetᶜ)
  have hdisj : Disjoint SF_even SF_odd := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  have hunion : SF_even ∪ SF_odd = SF := by
    ext w
    simp only [SF_even, SF_odd, Set.mem_compl_iff, Finset.mem_union, Finset.mem_filter]
    by_cases hw : w ∈ EvenSet <;> simp [hw]
  have hsum : #SF_even + #SF_odd = #SF := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let W : Set (Equiv.Perm (Fin n)) := {w | w ∉ SF}
  have hSubEven : {w | w ∈ EvenSet ∧ w ∉ SF} ⊆ W := fun _ hw => hw.2
  have hSubOdd : {w | w ∈ EvenSetᶜ ∧ w ∉ SF} ⊆ W := fun _ hw => hw.2
  by_cases hodd0 : #SF_odd = 0
  · have hodd_free : ∀ w ∈ EvenSetᶜ, w ∉ SF := fun w hw hwSF => by
      have hmem : w ∈ SF_odd := Finset.mem_filter.mpr ⟨hwSF, hw⟩
      have hpos : 0 < #SF_odd := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    obtain ⟨⟨z₀, hz₀_odd, hz₀_SF⟩, hInOdd⟩ :=
      walkIn_cluster_sdiff (godanInduceOdd_isVertexConnected hn)
        (show #SF_odd < n - 1 by omega)
    have hReachZ₀ : ∀ u, u ∉ SF → WalkIn (godanGraph n) W u z₀ := fun u huSF => by
      by_cases hu : u ∈ EvenSet
      · have hy_odd : godanOutNeighbor hn u ∈ EvenSetᶜ :=
          (godanOutNeighbor_notMem_alternatingGroup_iff hn u).mpr hu
        have hy_SF : godanOutNeighbor hn u ∉ SF := hodd_free _ hy_odd
        exact walkIn_trans (walkIn_of_adj huSF hy_SF (godanOutNeighbor_adj hn u))
          (walkIn_mono hSubOdd (hInOdd hy_odd hy_SF hz₀_odd hz₀_SF))
      · exact walkIn_mono hSubOdd (hInOdd hu huSF hz₀_odd hz₀_SF)
    exact fun u huSF v hvSF => walkIn_trans (hReachZ₀ u huSF) (walkIn_symm (hReachZ₀ v hvSF))
  · by_cases heven0 : #SF_even = 0
    · have heven_free : ∀ w ∈ EvenSet, w ∉ SF := fun w hw hwSF => by
        have hmem : w ∈ SF_even := Finset.mem_filter.mpr ⟨hwSF, hw⟩
        have hpos : 0 < #SF_even := Finset.card_pos.mpr ⟨w, hmem⟩
        omega
      obtain ⟨⟨z₀, hz₀_even, hz₀_SF⟩, hInEven⟩ :=
        walkIn_cluster_sdiff (godanInduceAlternating_isVertexConnected hn)
          (show #SF_even < n - 1 by omega)
      have hReachZ₀ : ∀ u, u ∉ SF → WalkIn (godanGraph n) W u z₀ := fun u huSF => by
        by_cases hu : u ∈ EvenSet
        · exact walkIn_mono hSubEven (hInEven hu huSF hz₀_even hz₀_SF)
        · have hy_even : godanOutNeighbor hn u ∈ EvenSet :=
            (godanOutNeighbor_mem_alternatingGroup_iff hn u).mpr hu
          have hy_SF : godanOutNeighbor hn u ∉ SF := heven_free _ hy_even
          exact walkIn_trans (walkIn_of_adj huSF hy_SF (godanOutNeighbor_adj hn u))
            (walkIn_mono hSubEven (hInEven hy_even hy_SF hz₀_even hz₀_SF))
      exact fun u huSF v hvSF => walkIn_trans (hReachZ₀ u huSF) (walkIn_symm (hReachZ₀ v hvSF))
    · obtain ⟨_, hInEven⟩ :=
        walkIn_cluster_sdiff (godanInduceAlternating_isVertexConnected hn)
          (show #SF_even < n - 1 by omega)
      obtain ⟨_, hInOdd⟩ :=
        walkIn_cluster_sdiff (godanInduceOdd_isVertexConnected hn)
          (show #SF_odd < n - 1 by omega)
      let EvenFinset : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ EvenSet)
      have hEven_card : #EvenFinset = n.factorial / 2 := by
        rw [← Fintype.card_subtype]
        let e : EvenSet ≃ alternatingGroup (Fin n) :=
          { toFun := fun x => ⟨x.1, x.2⟩
            invFun := fun x => ⟨x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (card_alternatingGroup_fin hn)
      let BadEven : Finset (Equiv.Perm (Fin n)) :=
        SF_even ∪ SF_odd.image (godanOutNeighbor hn)
      have hBad_lt : #BadEven < #EvenFinset := by
        have hle₁ : #BadEven ≤ #SF_even + #(SF_odd.image (godanOutNeighbor hn)) :=
          Finset.card_union_le _ _
        have hle₂ : #(SF_odd.image (godanOutNeighbor hn)) ≤ #SF_odd := Finset.card_image_le
        have hfac := le_factorial_div_two hn
        rw [hEven_card]
        omega
      obtain ⟨u₀, hu₀_mem, hu₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
      have hu₀_even : u₀ ∈ EvenSet := (Finset.mem_filter.mp hu₀_mem).2
      have hu₀_SF : u₀ ∉ SF := fun h =>
        hu₀_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hu₀_even⟩))
      let v₀ : Equiv.Perm (Fin n) := godanOutNeighbor hn u₀
      have hv₀_odd : v₀ ∈ EvenSetᶜ :=
        (godanOutNeighbor_notMem_alternatingGroup_iff hn u₀).mpr hu₀_even
      have hv₀_SF : v₀ ∉ SF := fun h => by
        have hv₀_mem : v₀ ∈ SF_odd := Finset.mem_filter.mpr ⟨h, hv₀_odd⟩
        have himg : u₀ ∈ SF_odd.image (godanOutNeighbor hn) := by
          rw [Finset.mem_image]
          exact ⟨v₀, hv₀_mem, godanOutNeighbor_involutive hn u₀⟩
        exact hu₀_not (Finset.mem_union_right _ himg)
      have hReachU₀ : ∀ u, u ∉ SF → WalkIn (godanGraph n) W u u₀ := fun u huSF => by
        by_cases hu : u ∈ EvenSet
        · exact walkIn_mono hSubEven (hInEven hu huSF hu₀_even hu₀_SF)
        · exact walkIn_trans (walkIn_mono hSubOdd (hInOdd hu huSF hv₀_odd hv₀_SF))
            (walkIn_of_adj hv₀_SF hu₀_SF (godanOutNeighbor_adj hn u₀).symm)
      exact fun u huSF v hvSF => walkIn_trans (hReachU₀ u huSF) (walkIn_symm (hReachU₀ v hvSF))

/-- For `3 ≤ n`, the godan graph `EA_n` is connected. -/
theorem godanGraph_connected {n : ℕ} (hn : 3 ≤ n) : (godanGraph n).Connected :=
  (godanGraph_isVertexConnected hn).connected (Nat.cast_ne_zero.mpr (by omega))

/-- For `3 ≤ n`, the vertex connectivity of `EA_n` is `n` (`\label{lemEAn}` part (4)). -/
theorem vertexConnectivity_godanGraph {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).vertexConnectivity = n := by
  refine le_antisymm ?_
    ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity n).mp
      (godanGraph_isVertexConnected hn))
  have hdeg := godanGraph_isRegularOfDegree hn (1 : Equiv.Perm (Fin n))
  exact (vertexConnectivity_le_degree (1 : Equiv.Perm (Fin n))).trans (by simp [hdeg])

end Papers.arxiv_2211_05619
