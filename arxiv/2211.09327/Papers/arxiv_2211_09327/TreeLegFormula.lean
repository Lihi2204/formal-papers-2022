module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09327.Defs

/-!
# Kelenc–Tratnik–Yero Metric and Edge Metric Dimension Formula on Trees

This module formalizes the tree leg-sum formula of Kelenc, Tratnik, and Yero cited in
`arXiv:2211.09327v1` under standard Lean axioms, built on canonical `SimpleGraph` carriers
and the bridge-leg invariant `legCount` ($l_v$) from `Papers.«arxiv-2211.09327».Defs`:
- **Degree characterization of non-path finite trees**: a finite nonempty tree `G` is not
  isomorphic to any `pathGraph n` if and only if some vertex has degree at least `3`.
- **Exact leg-sum formula for $\beta(T)$ and $\beta_e(T)$**: for every finite non-path tree `G`,
  $$\beta(G) = \beta_e(G) = \sum_{v \in V,\, l_v > 1} (l_v - 1).$$

## Main declarations

- `Papers.«arxiv-2211.09327».isTree_not_iso_pathGraph_iff_exists_three_le_degree`
- `Papers.«arxiv-2211.09327».metricDim_eq_sum_legCount_sub_one_of_isTree`
- `Papers.«arxiv-2211.09327».edgeMetricDim_eq_sum_legCount_sub_one_of_isTree`
- `Papers.«arxiv-2211.09327».metricDim_eq_edgeMetricDim_of_isTree_not_path`

## Source correspondence

- Section 2 (`\label{prelim}`, Remark 1 `\label{keleremark}`):
  `isTree_not_iso_pathGraph_iff_exists_three_le_degree`,
  `metricDim_eq_sum_legCount_sub_one_of_isTree`,
  `edgeMetricDim_eq_sum_legCount_sub_one_of_isTree`,
  `metricDim_eq_edgeMetricDim_of_isTree_not_path`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Degree Characterization of Non-Path Finite Trees -/

section NonPathTreeCharacterization

variable {V : Type*}

private lemma exists_adj_dist_eq_sub_one_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ x : V} (hx : x ≠ v₀) : ∃ y : V, G.Adj y x ∧ G.dist v₀ y + 1 = G.dist v₀ x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x v₀
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ y _ hadj q =>
    have hq_ge := G.dist_le q
    obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist y v₀
    have hx_le : G.dist x v₀ ≤ G.dist y v₀ + 1 :=
      (G.dist_le (Walk.cons hadj r)).trans_eq (by simp [hr])
    simp only [Walk.length_cons] at hp
    exact ⟨y, hadj.symm,
      by rw [G.dist_comm (u := v₀) (v := y), G.dist_comm (u := v₀) (v := x)]; omega⟩

private lemma injective_dist_of_isTree_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg : ∀ v : V, G.degree v ≤ 2) {v₀ : V}
    (hv₀ : G.degree v₀ = 1) : Function.Injective (G.dist v₀) := by
  classical
  suffices ∀ d : ℕ, ∀ x y : V, G.dist v₀ x = d → G.dist v₀ y = d → x = y from
    fun x y hxy ↦ this (G.dist v₀ x) x y rfl hxy.symm
  intro d
  induction d with
  | zero =>
    intro x y hx hy
    exact ((hT.connected.dist_eq_zero_iff.mp hx).symm.trans (hT.connected.dist_eq_zero_iff.mp hy))
  | succ k ih =>
    intro x y hx hy
    have hxv₀ : x ≠ v₀ := fun h ↦ by subst h; simp at hx
    have hyv₀ : y ≠ v₀ := fun h ↦ by subst h; simp at hy
    obtain ⟨wx, hwx, hdwx⟩ := exists_adj_dist_eq_sub_one_of_ne hT.connected hxv₀
    obtain ⟨wy, hwy, hdwy⟩ := exists_adj_dist_eq_sub_one_of_ne hT.connected hyv₀
    have hwxy : wx = wy := ih wx wy (by omega) (by omega)
    subst hwxy
    by_contra hne
    rcases k with _ | k
    · have hwv₀ : wx = v₀ := (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
      subst hwv₀
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset wx := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (G.mem_neighborFinset wx z).mpr hwx
        · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset wx y).mpr hwy
      have hcard : 2 ≤ G.degree wx := by
        rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
        exact Finset.card_le_card hsub
      omega
    · have hwxv₀ : wx ≠ v₀ := fun h ↦ by subst h; simp at hdwx; omega
      obtain ⟨u, huw, hdu⟩ := exists_adj_dist_eq_sub_one_of_ne hT.connected hwxv₀
      have hux : u ≠ x := fun h ↦ by subst h; omega
      have huy : u ≠ y := fun h ↦ by subst h; omega
      have hsub : ({u, x, y} : Finset V) ⊆ G.neighborFinset wx := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (G.mem_neighborFinset wx z).mpr huw.symm
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact (G.mem_neighborFinset wx z).mpr hwx
          · rw [Finset.mem_singleton.mp hz'']; exact (G.mem_neighborFinset wx y).mpr hwy
      have hle : 3 ≤ G.degree wx := by
        have hcard3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hux, huy]), Finset.card_pair hne]
        rw [← G.card_neighborFinset_eq_degree, ← hcard3]
        exact Finset.card_le_card hsub
      have := hdeg wx; omega

/-- A finite nonempty tree `G` is not isomorphic to any `pathGraph n` if and only if `G` has a
vertex of degree at least `3`. -/
theorem isTree_not_iso_pathGraph_iff_exists_three_le_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (¬ ∃ n : ℕ, Nonempty (G ≃g pathGraph n)) ↔ ∃ v : V, 3 ≤ G.degree v := by
  classical
  have : Nonempty V := hT.connected.nonempty
  constructor
  · intro hnot
    by_contra hdeg; push Not at hdeg
    have hdeg' : ∀ v : V, G.degree v ≤ 2 := fun v ↦ Nat.lt_succ_iff.mp (hdeg v)
    apply hnot
    let n := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos
    by_cases hn1 : n = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨1, ⟨⟨Fintype.equivOfCardEq (by simp [n, hn1]), fun {a b} ↦ ?_⟩⟩⟩
      cases Subsingleton.elim a b; simp
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v₀, hv₀⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hinj := injective_dist_of_isTree_degree_le_two hT hdeg' hv₀
      have hdist_lt : ∀ x : V, G.dist v₀ x < n := fun x ↦ by
        obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist v₀ x
        have hlen := hp.support_nodup.length_le_card
        rw [Walk.length_support, hplen] at hlen; omega
      let φ : V → Fin n := fun x ↦ ⟨G.dist v₀ x, hdist_lt x⟩
      have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨fun x y h ↦ hinj (congrArg Fin.val h), by simp [n]⟩
      refine ⟨n, ⟨⟨Equiv.ofBijective φ hφ_bij, fun {a b} ↦ ?_⟩⟩⟩
      change (pathGraph n).Adj (φ a) (φ b) ↔ G.Adj a b
      rw [pathGraph_adj]; dsimp only [φ]; constructor
      · intro hstep
        wlog hlt : G.dist v₀ a + 1 = G.dist v₀ b generalizing a b
        · exact (this hstep.symm (hstep.resolve_left hlt)).symm
        have hb_ne : b ≠ v₀ := fun h ↦ by subst h; simp at hlt
        obtain ⟨y, hadj, hdy⟩ := exists_adj_dist_eq_sub_one_of_ne hT.connected hb_ne
        exact (hinj (by omega) : y = a) ▸ hadj
      · intro hab
        rcases hT.dist_eq_dist_add_one_of_adj v₀ hab with h1 | h2
        · exact Or.inr h1.symm
        · exact Or.inl h2.symm
  · rintro ⟨v, hv⟩ ⟨n, ⟨f⟩⟩
    rw [← G.card_neighborFinset_eq_degree] at hv
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card (s := G.neighborFinset v) |>.mp (by omega)
    have hfa := pathGraph_adj.mp (f.map_adj_iff.mpr ((G.mem_neighborFinset v a).mp ha))
    have hfb := pathGraph_adj.mp (f.map_adj_iff.mpr ((G.mem_neighborFinset v b).mp hb))
    have hfc := pathGraph_adj.mp (f.map_adj_iff.mpr ((G.mem_neighborFinset v c).mp hc))
    have hne_ab : (f a).val ≠ (f b).val := Fin.val_ne_of_ne (f.injective.ne hab)
    have hne_ac : (f a).val ≠ (f c).val := Fin.val_ne_of_ne (f.injective.ne hac)
    have hne_bc : (f b).val ≠ (f c).val := Fin.val_ne_of_ne (f.injective.ne hbc)
    omega

end NonPathTreeCharacterization

/-! ### 2. Tree Branch Geodesics and Disjointness of Multi-Leg Branches -/

section TreeLegFormula

variable {V : Type*}

private def treeBranch (G : SimpleGraph V) (v u : V) : Set V :=
  {w : V | G.dist u w < G.dist v w}

private noncomputable def legNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u ↦ ∀ w : V, G.dist u w < G.dist v w → G.degree w ≤ 2)

private lemma card_legNeighbors_eq_legCount [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (v : V) : (legNeighbors G v).card = legCount G v :=
  (legCount_eq_card_filter_neighborFinset_of_isTree hT v).symm

private lemma adj_of_mem_legNeighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u : V} (hu : u ∈ legNeighbors G v) : G.Adj v u :=
  (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1

private lemma degree_le_two_of_mem_legNeighbors [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u w : V} (hu : u ∈ legNeighbors G v) (hw : w ∈ treeBranch G v u) :
    G.degree w ≤ 2 :=
  (Finset.mem_filter.mp hu).2 w hw

private lemma isTree_length_eq_dist {G : SimpleGraph V} (hT : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist a b
  exact Subtype.mk.inj ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩) ▸ hqlen

private lemma self_mem_treeBranch {G : SimpleGraph V} {v u : V} (huv : G.Adj v u) :
    u ∈ treeBranch G v u := by
  change G.dist u u < G.dist v u
  simp [dist_eq_one_iff_adj.mpr huv]

private lemma mem_treeBranch_iff {G : SimpleGraph V} (hT : G.IsTree) {v u w : V}
    (huv : G.Adj v u) : w ∈ treeBranch G v u ↔ G.dist v w = G.dist u w + 1 := by
  have h := hT.dist_eq_dist_add_one_of_adj w huv
  rw [G.dist_comm (u := w) (v := v), G.dist_comm (u := w) (v := u)] at h
  change G.dist u w < G.dist v w ↔ _
  omega

private lemma notMem_treeBranch_iff {G : SimpleGraph V} (hT : G.IsTree) {v u z : V}
    (huv : G.Adj v u) : z ∉ treeBranch G v u ↔ G.dist u z = G.dist v z + 1 := by
  rw [mem_treeBranch_iff hT huv]
  have h := hT.dist_eq_dist_add_one_of_adj z huv
  rw [G.dist_comm (u := z) (v := v), G.dist_comm (u := z) (v := u)] at h
  omega

private lemma exists_neighbor_mem_treeBranch {G : SimpleGraph V} (hT : G.IsTree) {v w : V}
    (hwv : w ≠ v) : ∃ u : V, G.Adj v u ∧ w ∈ treeBranch G v u := by
  obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist v w
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ u _ huv q =>
    have hq := G.dist_le q
    simp only [Walk.length_cons] at hp
    exact ⟨u, huv, by change G.dist u w < G.dist v w; omega⟩

/-- Geodesic split across a tree edge `s(v, u)`: if `w ∈ treeBranch G v u` and
`z ∉ treeBranch G v u`, then `G.dist z w = G.dist z v + G.dist v w`. -/
private lemma dist_eq_add_of_mem_of_notMem_treeBranch {G : SimpleGraph V} (hT : G.IsTree)
    {v u w z : V} (huv : G.Adj v u) (hw : w ∈ treeBranch G v u) (hz : z ∉ treeBranch G v u) :
    G.dist z w = G.dist z v + G.dist v w := by
  classical
  have hw' : G.dist v w = G.dist u w + 1 := (mem_treeBranch_iff hT huv).mp hw
  have hz' : G.dist u z = G.dist v z + 1 := (notMem_treeBranch_iff hT huv).mp hz
  obtain ⟨pvz, hpvz, hpvz_len⟩ := hT.connected.exists_path_of_dist v z
  obtain ⟨puw, hpuw, hpuw_len⟩ := hT.connected.exists_path_of_dist u w
  have hu_not_pvz : u ∉ pvz.support := fun hu ↦ by
    have hle := G.dist_le (pvz.dropUntil u hu)
    have hsp : (pvz.takeUntil u hu).length + (pvz.dropUntil u hu).length = pvz.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hpos : 1 ≤ (pvz.takeUntil u hu).length :=
      (G.dist_le (pvz.takeUntil u hu)).trans' (by simp [dist_eq_one_iff_adj.mpr huv])
    omega
  have hv_not_puw : v ∉ puw.support := fun hv ↦ by
    have hle := G.dist_le (puw.dropUntil v hv)
    have hsp : (puw.takeUntil v hv).length + (puw.dropUntil v hv).length = puw.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hpos : 1 ≤ (puw.takeUntil v hv).length :=
      (G.dist_le (puw.takeUntil v hv)).trans' (by simp [dist_eq_one_iff_adj.mpr huv.symm])
    omega
  have hdisj : ∀ x ∈ pvz.support, x ∉ puw.support := fun x hx1 hx2 ↦ by
    let p₁ : G.Walk u x := Walk.cons huv.symm (pvz.takeUntil x hx1)
    have hp₁ : p₁.IsPath := (hpvz.takeUntil hx1).cons
      (fun hu ↦ hu_not_pvz (Walk.support_takeUntil_subset_support pvz hx1 hu))
    let p₂ : G.Walk u x := puw.takeUntil x hx2
    have heq : p₁ = p₂ := Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path u x).elim ⟨p₁, hp₁⟩ ⟨p₂, hpuw.takeUntil hx2⟩)
    have hv_p₁ : v ∈ p₁.support := by simp [p₁, Walk.support_cons]
    rw [heq] at hv_p₁
    exact hv_not_puw (Walk.support_takeUntil_subset_support puw hx2 hv_p₁)
  let q : G.Walk z w := pvz.reverse.append (Walk.cons huv puw)
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_append, Walk.support_reverse, Walk.support_cons, List.tail_cons]
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hpvz.support_nodup, hpuw.support_nodup,
      fun x hx y hy hxy ↦ hdisj x (List.mem_reverse.mp hx) (hxy ▸ hy)⟩
  have hq_len := isTree_length_eq_dist hT hq
  simp only [q, Walk.length_append, Walk.length_reverse, Walk.length_cons, hpvz_len, hpuw_len]
    at hq_len
  rw [G.dist_comm (u := z) (v := v)]; omega

private lemma disjoint_treeBranch_of_ne {G : SimpleGraph V} (hT : G.IsTree) {v u₁ u₂ w : V}
    (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) (hw₁ : w ∈ treeBranch G v u₁)
    (hw₂ : w ∈ treeBranch G v u₂) : False := by
  have hu₂_not : u₂ ∉ treeBranch G v u₁ := fun h ↦ by
    change G.dist u₁ u₂ < G.dist v u₂ at h
    rw [dist_eq_one_iff_adj.mpr hu₂] at h
    exact hne (hT.connected.dist_eq_zero_iff.mp (by omega))
  have hsplit := dist_eq_add_of_mem_of_notMem_treeBranch hT hu₁ hw₁ hu₂_not
  rw [dist_eq_one_iff_adj.mpr hu₂.symm] at hsplit
  change G.dist u₂ w < G.dist v w at hw₂
  omega

private lemma mem_treeBranch_and_dist_lt_of_outward {G : SimpleGraph V} (hT : G.IsTree)
    {z w v u q : V} (hzw : G.Adj z w) (hv : v ∈ treeBranch G z w) (hvu : G.Adj v u)
    (hz_not : z ∉ treeBranch G v u) (hq : q ∈ treeBranch G v u) :
    q ∈ treeBranch G z w ∧ G.dist z v < G.dist z q := by
  have hzq := dist_eq_add_of_mem_of_notMem_treeBranch hT hvu hq hz_not
  have hvq : 1 ≤ G.dist v q := by
    have := (mem_treeBranch_iff hT hvu).mp hq; omega
  refine ⟨by_contra fun hq_not ↦ ?_, by omega⟩
  have hqv := dist_eq_add_of_mem_of_notMem_treeBranch hT hzw hv hq_not
  have hzv_pos : 1 ≤ G.dist z v := by
    have := (mem_treeBranch_iff hT hzw).mp hv; omega
  rw [G.dist_comm (u := q) (v := v), G.dist_comm (u := q) (v := z)] at hqv
  omega

private lemma three_le_degree_of_one_lt_legCount [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) {v : V}
    (hv : 1 < legCount G v) : 3 ≤ G.degree v := by
  by_contra hle2
  rw [← card_legNeighbors_eq_legCount hT v] at hv
  have hsub : legNeighbors G v ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hcard_nb : (G.neighborFinset v).card ≤ 2 := by
    rw [G.card_neighborFinset_eq_degree]; omega
  have heq : legNeighbors G v = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨v₀, hv₀⟩ := hdeg3
  have hv₀_ne : v₀ ≠ v := fun h ↦ by subst h; omega
  obtain ⟨u, huv, hv₀_mem⟩ := exists_neighbor_mem_treeBranch hT hv₀_ne
  have hu_leg : u ∈ legNeighbors G v := heq ▸ (G.mem_neighborFinset v u).mpr huv
  have := degree_le_two_of_mem_legNeighbors hu_leg hv₀_mem
  omega

private lemma eq_of_mem_multi_leg_treeBranch [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) {v₁ u₁ v₂ u₂ w : V}
    (hv₁ : 1 < legCount G v₁) (hu₁ : u₁ ∈ legNeighbors G v₁)
    (hv₂ : 1 < legCount G v₂) (hu₂ : u₂ ∈ legNeighbors G v₂)
    (hw₁ : w ∈ treeBranch G v₁ u₁) (hw₂ : w ∈ treeBranch G v₂ u₂) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  by_cases hv : v₁ = v₂
  · subst hv
    refine ⟨rfl, by_contra fun hne ↦ ?_⟩
    exact disjoint_treeBranch_of_ne hT (adj_of_mem_legNeighbors hu₁)
      (adj_of_mem_legNeighbors hu₂) hne hw₁ hw₂
  · exfalso
    have hdeg₁ := three_le_degree_of_one_lt_legCount hT hdeg3 hv₁
    have hdeg₂ := three_le_degree_of_one_lt_legCount hT hdeg3 hv₂
    have hv₂_not : v₂ ∉ treeBranch G v₁ u₁ := fun h ↦ by
      have := degree_le_two_of_mem_legNeighbors hu₁ h; omega
    have hv₁_not : v₁ ∉ treeBranch G v₂ u₂ := fun h ↦ by
      have := degree_le_two_of_mem_legNeighbors hu₂ h; omega
    have h1 := dist_eq_add_of_mem_of_notMem_treeBranch hT (adj_of_mem_legNeighbors hu₁) hw₁ hv₂_not
    have h2 := dist_eq_add_of_mem_of_notMem_treeBranch hT (adj_of_mem_legNeighbors hu₂) hw₂ hv₁_not
    have hpos := hT.connected.pos_dist_of_ne hv
    rw [G.dist_comm (u := v₂) (v := v₁)] at h1
    omega

/-! ### 3. Lower Bounds for Metric and Edge Metric Generators -/

private lemma sum_legCount_sub_one_le_card_of_at_most_one_miss [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) (S : Finset V)
    (hmiss : ∀ v : V, 1 < legCount G v →
      ∀ u₁ ∈ legNeighbors G v, ∀ u₂ ∈ legNeighbors G v,
        (∀ z ∈ S, z ∉ treeBranch G v u₁) → (∀ z ∈ S, z ∉ treeBranch G v u₂) → u₁ = u₂) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) ≤ S.card := by
  classical
  let M : Finset V := Finset.univ.filter (fun v ↦ 1 < legCount G v)
  let B : (v : V) × V → Finset V := fun p ↦ S.filter (fun z ↦ z ∈ treeBranch G p.1 p.2)
  have hv_le : ∀ v ∈ M, legCount G v - 1 ≤ ∑ u ∈ legNeighbors G v, (B ⟨v, u⟩).card := by
    intro v hvM
    have hv1 : 1 < legCount G v := (Finset.mem_filter.mp hvM).2
    let H := (legNeighbors G v).filter (fun u ↦ (B ⟨v, u⟩).Nonempty)
    let K := (legNeighbors G v).filter (fun u ↦ ¬ (B ⟨v, u⟩).Nonempty)
    have hK : K.card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
      have h1 : ∀ z ∈ S, z ∉ treeBranch G v u₁ := fun z hz hmem ↦
        (Finset.mem_filter.mp hu₁).2 ⟨z, Finset.mem_filter.mpr ⟨hz, hmem⟩⟩
      have h2 : ∀ z ∈ S, z ∉ treeBranch G v u₂ := fun z hz hmem ↦
        (Finset.mem_filter.mp hu₂).2 ⟨z, Finset.mem_filter.mpr ⟨hz, hmem⟩⟩
      exact hmiss v hv1 u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 h1 h2
    have hpart : H.card + K.card = legCount G v := by
      rw [← card_legNeighbors_eq_legCount hT v]
      exact Finset.card_filter_add_card_filter_not _
    have hH_le : H.card ≤ ∑ u ∈ H, (B ⟨v, u⟩).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
    have hsub : ∑ u ∈ H, (B ⟨v, u⟩).card ≤ ∑ u ∈ legNeighbors G v, (B ⟨v, u⟩).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  calc
    ∑ v ∈ M, (legCount G v - 1)
      ≤ ∑ v ∈ M, ∑ u ∈ legNeighbors G v, (B ⟨v, u⟩).card := Finset.sum_le_sum hv_le
    _ = ∑ p ∈ M.sigma (legNeighbors G), (B p).card :=
        (Finset.sum_sigma M (legNeighbors G) (fun p ↦ (B p).card)).symm
    _ = ((M.sigma (legNeighbors G)).biUnion B).card := by
      refine (Finset.card_biUnion fun p₁ hp₁ p₂ hp₂ hpne ↦ ?_).symm
      change Disjoint (B p₁) (B p₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨h1, h2⟩ := eq_of_mem_multi_leg_treeBranch hT hdeg3
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2 (Finset.mem_sigma.mp hp₁).2
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2 (Finset.mem_sigma.mp hp₂).2
        (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
      exact hpne (Sigma.ext h1 (heq_of_eq h2))
    _ ≤ S.card := Finset.card_le_card fun z hz ↦ by
      rcases Finset.mem_biUnion.mp hz with ⟨_, _, hzB⟩
      exact (Finset.mem_filter.mp hzB).1

private lemma sum_legCount_sub_one_le_metricDim [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) ≤ G.metricDim := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [← hScard]
  refine sum_legCount_sub_one_le_card_of_at_most_one_miss hT hdeg3 S
    fun v _ u₁ hu₁ u₂ hu₂ hm₁ hm₂ ↦ by_contra fun hne ↦ ?_
  obtain ⟨z, hzS, hdiff⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hS hne
  have hd₁ := (notMem_treeBranch_iff hT (adj_of_mem_legNeighbors hu₁)).mp (hm₁ z hzS)
  have hd₂ := (notMem_treeBranch_iff hT (adj_of_mem_legNeighbors hu₂)).mp (hm₂ z hzS)
  rw [G.dist_comm (u := u₁) (v := z), G.dist_comm (u := v) (v := z)] at hd₁
  rw [G.dist_comm (u := u₂) (v := z), G.dist_comm (u := v) (v := z)] at hd₂
  exact hdiff (hd₁.trans hd₂.symm)

private lemma sum_legCount_sub_one_le_edgeMetricDim [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) ≤
      G.edgeMetricDim := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hScard]
  refine sum_legCount_sub_one_le_card_of_at_most_one_miss hT hdeg3 S
    fun v _ u₁ hu₁ u₂ hu₂ hm₁ hm₂ ↦ by_contra fun hne ↦ ?_
  have hadj₁ := adj_of_mem_legNeighbors hu₁
  have hadj₂ := adj_of_mem_legNeighbors hu₂
  let e₁ : G.edgeSet := ⟨s(v, u₁), hadj₁⟩
  let e₂ : G.edgeSet := ⟨s(v, u₂), hadj₂⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hne rfl
    · exact hadj₂.ne rfl
  obtain ⟨z, hzS, hdiff⟩ := (hT.connected.isEdgeMetricGenerator_iff_dist _).mp hS he_ne
  have hd₁ := (notMem_treeBranch_iff hT hadj₁).mp (hm₁ z hzS)
  have hd₂ := (notMem_treeBranch_iff hT hadj₂).mp (hm₂ z hzS)
  rw [G.dist_comm (u := u₁) (v := z), G.dist_comm (u := v) (v := z)] at hd₁
  rw [G.dist_comm (u := u₂) (v := z), G.dist_comm (u := v) (v := z)] at hd₂
  apply hdiff
  simp [e₁, e₂, edgeDist_mk, hd₁, hd₂]

/-! ### 4. Witness Resolving Set and Upper Bounds -/

private noncomputable def omittedLeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : V :=
  if h : (legNeighbors G v).Nonempty then Classical.choose h else v

private lemma omittedLeg_mem_legNeighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {v : V} (hv : 1 < legCount G v) : omittedLeg G v ∈ legNeighbors G v := by
  have hne : (legNeighbors G v).Nonempty := Finset.card_pos.mp <| by
    rw [card_legNeighbors_eq_legCount hT v]; omega
  dsimp only [omittedLeg]
  split_ifs
  exact Classical.choose_spec hne

private noncomputable def treeLegWitness [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  ((Finset.univ.filter (fun v ↦ 1 < legCount G v)).sigma
    (fun v ↦ (legNeighbors G v).erase (omittedLeg G v))).image Sigma.snd

private lemma mem_treeLegWitness_of_mem_erase [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (hv : 1 < legCount G v)
    (hu : u ∈ (legNeighbors G v).erase (omittedLeg G v)) : u ∈ treeLegWitness G :=
  Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, hu⟩, rfl⟩

private lemma card_treeLegWitness [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) :
    (treeLegWitness G).card =
      ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) := by
  dsimp only [treeLegWitness]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv1 : 1 < legCount G v := (Finset.mem_filter.mp hv).2
    rw [Finset.card_erase_of_mem (omittedLeg_mem_legNeighbors hT hv1),
      card_legNeighbors_eq_legCount hT v]
  · intro p₁ hp₁ p₂ hp₂ heq
    have hu₁ := Finset.mem_of_mem_erase (Finset.mem_sigma.mp hp₁).2
    have hu₂ := Finset.mem_of_mem_erase (Finset.mem_sigma.mp hp₂).2
    have hm₁ : p₁.2 ∈ treeBranch G p₁.1 p₁.2 := self_mem_treeBranch (adj_of_mem_legNeighbors hu₁)
    have hm₂ : p₁.2 ∈ treeBranch G p₂.1 p₂.2 := by
      rw [heq]; exact self_mem_treeBranch (adj_of_mem_legNeighbors hu₂)
    obtain ⟨h1, h2⟩ := eq_of_mem_multi_leg_treeBranch hT hdeg3
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2 hu₁
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2 hu₂ hm₁ hm₂
    exact Sigma.ext h1 (heq_of_eq h2)

private lemma exists_mem_treeLegWitness_of_not_legNeighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {z w : V} (hzw : G.Adj z w)
    (hw_not : w ∉ legNeighbors G z) : ∃ s ∈ treeLegWitness G, s ∈ treeBranch G z w := by
  classical
  have hw_nb : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
  have hex : ∃ q : V, q ∈ treeBranch G z w ∧ 3 ≤ G.degree q := by
    by_contra hall; push Not at hall
    exact hw_not (Finset.mem_filter.mpr ⟨hw_nb, fun q hq ↦ Nat.lt_succ_iff.mp (hall q hq)⟩)
  obtain ⟨q₀, hq₀_br, hq₀_deg⟩ := hex
  let D : Finset V := Finset.univ.filter (fun q ↦ q ∈ treeBranch G z w ∧ 3 ≤ G.degree q)
  obtain ⟨v, hvD, hv_max⟩ := Finset.exists_max_image D (G.dist z)
    ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_br, hq₀_deg⟩⟩
  obtain ⟨hv_br, hv_deg⟩ := (Finset.mem_filter.mp hvD).2
  have hvz : v ≠ z := fun h ↦ by subst h; change G.dist w v < G.dist v v at hv_br; simp at hv_br
  obtain ⟨p, hvp, hz_mem_p⟩ := exists_neighbor_mem_treeBranch hT hvz.symm
  have hout_leg : (G.neighborFinset v).erase p ⊆ legNeighbors G v := fun u hu ↦ by
    obtain ⟨hup, hu_nb⟩ := Finset.mem_erase.mp hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nb
    have hz_not_u : z ∉ treeBranch G v u := fun hz_u ↦
      disjoint_treeBranch_of_ne hT hvu hvp hup hz_u hz_mem_p
    refine Finset.mem_filter.mpr ⟨hu_nb, fun q hq ↦ by_contra fun hdeg_q ↦ ?_⟩
    obtain ⟨hq_zw, hlt⟩ := mem_treeBranch_and_dist_lt_of_outward hT hzw hv_br hvu hz_not_u hq
    have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_zw, by omega⟩
    have := hv_max q hqD; omega
  have hp_nb : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hvp
  have hcard_erase : 2 ≤ ((G.neighborFinset v).erase p).card := by
    rw [Finset.card_erase_of_mem hp_nb, G.card_neighborFinset_eq_degree]; omega
  have hv_leg : 1 < legCount G v := by
    rw [← card_legNeighbors_eq_legCount hT v]
    have := Finset.card_le_card hout_leg; omega
  have hrem_pos : 0 < (((G.neighborFinset v).erase p).erase (omittedLeg G v)).card := by
    by_cases hom : omittedLeg G v ∈ (G.neighborFinset v).erase p
    · rw [Finset.card_erase_of_mem hom]; omega
    · rw [Finset.erase_eq_of_notMem hom]; omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hrem_pos
  obtain ⟨hu₁_ne_om, hu₁_ep⟩ := Finset.mem_erase.mp hu₁
  obtain ⟨hu₁_ne_p, hu₁_nb⟩ := Finset.mem_erase.mp hu₁_ep
  have hvu₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁_nb
  have hz_not_u₁ : z ∉ treeBranch G v u₁ := fun hz_u₁ ↦
    disjoint_treeBranch_of_ne hT hvu₁ hvp hu₁_ne_p hz_u₁ hz_mem_p
  have hu₁_zw := (mem_treeBranch_and_dist_lt_of_outward hT hzw hv_br hvu₁ hz_not_u₁
    (self_mem_treeBranch hvu₁)).1
  exact ⟨u₁, mem_treeLegWitness_of_mem_erase hv_leg
    (Finset.mem_erase.mpr ⟨hu₁_ne_om, hout_leg hu₁_ep⟩), hu₁_zw⟩

private lemma at_most_one_neighbor_misses_treeLegWitness [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {z w₁ w₂ : V}
    (hw₁ : G.Adj z w₁) (hw₂ : G.Adj z w₂)
    (hm₁ : ∀ s ∈ treeLegWitness G, s ∉ treeBranch G z w₁)
    (hm₂ : ∀ s ∈ treeLegWitness G, s ∉ treeBranch G z w₂) : w₁ = w₂ := by
  by_contra hne
  have hl₁ : w₁ ∈ legNeighbors G z := by_contra fun hnot ↦ by
    obtain ⟨s, hs, hmem⟩ := exists_mem_treeLegWitness_of_not_legNeighbors hT hw₁ hnot
    exact hm₁ s hs hmem
  have hl₂ : w₂ ∈ legNeighbors G z := by_contra fun hnot ↦ by
    obtain ⟨s, hs, hmem⟩ := exists_mem_treeLegWitness_of_not_legNeighbors hT hw₂ hnot
    exact hm₂ s hs hmem
  have hsub : ({w₁, w₂} : Finset V) ⊆ legNeighbors G z := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hl₁
    · exact (Finset.mem_singleton.mp hu') ▸ hl₂
  have hz_leg : 1 < legCount G z := by
    rw [← card_legNeighbors_eq_legCount hT z]
    have := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub; omega
  by_cases hw₁_om : w₁ = omittedLeg G z
  · have hw₂_ne : w₂ ≠ omittedLeg G z := fun h ↦ hne (hw₁_om.trans h.symm)
    exact hm₂ w₂ (mem_treeLegWitness_of_mem_erase hz_leg (Finset.mem_erase.mpr ⟨hw₂_ne, hl₂⟩))
      (self_mem_treeBranch hw₂)
  · exact hm₁ w₁ (mem_treeLegWitness_of_mem_erase hz_leg (Finset.mem_erase.mpr ⟨hw₁_om, hl₁⟩))
      (self_mem_treeBranch hw₁)

private lemma dist_eq_add_of_min_on_path {G : SimpleGraph V} (hT : G.IsTree) {s₀ z w : V}
    {q : G.Walk z w} (hq : q.IsPath) (hmin : ∀ t ∈ q.support, G.dist s₀ z ≤ G.dist s₀ t) :
    G.dist s₀ w = G.dist s₀ z + G.dist z w := by
  cases q with
  | nil => simp
  | @cons _ u _ hu q' =>
    have hq_len := isTree_length_eq_dist hT hq
    have hq'_len := isTree_length_eq_dist hT hq.of_cons
    simp only [Walk.length_cons] at hq_len
    have hw_mem : w ∈ treeBranch G z u := by change G.dist u w < G.dist z w; omega
    have hs₀_not : s₀ ∉ treeBranch G z u := by
      have hle := hmin u (by simp [Walk.support_cons])
      rw [G.dist_comm (u := s₀) (v := z), G.dist_comm (u := s₀) (v := u)] at hle
      change ¬ G.dist u s₀ < G.dist z s₀; omega
    exact dist_eq_add_of_mem_of_notMem_treeBranch hT hu hw_mem hs₀_not

private lemma dist_lt_of_mem_branch_toward_left {G : SimpleGraph V} (hT : G.IsTree)
    {z u_x u_y x y s : V} (hu_x : G.Adj z u_x) (hu_y : G.Adj z u_y) (hne : u_x ≠ u_y)
    (hx : x ∈ treeBranch G z u_x) (hy : y ∈ treeBranch G z u_y)
    (hdxy : G.dist z x = G.dist z y) (hs : s ∈ treeBranch G z u_x) :
    G.dist s x < G.dist s y := by
  have hs_not_y : s ∉ treeBranch G z u_y := fun hs_y ↦
    disjoint_treeBranch_of_ne hT hu_x hu_y hne hs hs_y
  have hsy := dist_eq_add_of_mem_of_notMem_treeBranch hT hu_y hy hs_not_y
  have hzs := (mem_treeBranch_iff hT hu_x).mp hs
  have hzx := (mem_treeBranch_iff hT hu_x).mp hx
  have htri := hT.connected.dist_triangle (u := s) (v := u_x) (w := x)
  rw [G.dist_comm (u := z) (v := s), G.dist_comm (u := u_x) (v := s)] at hzs
  omega

private lemma isMetricGenerator_treeLegWitness [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg3 : ∃ v₀ : V, 3 ≤ G.degree v₀) :
    G.IsMetricGenerator (treeLegWitness G : Set V) := by
  have hSne : (treeLegWitness G).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hdeg3
    rw [← G.card_neighborFinset_eq_degree] at hv₀
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
      Finset.one_lt_card (s := G.neighborFinset v₀) |>.mp (by omega)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (at_most_one_neighbor_misses_treeLegWitness hT
      ((G.mem_neighborFinset v₀ w₁).mp hw₁) ((G.mem_neighborFinset v₀ w₂).mp hw₂)
      (by simp [hemp]) (by simp [hemp]))
  obtain ⟨s₀, hs₀⟩ := hSne
  rw [hT.connected.isMetricGenerator_iff_dist]
  intro x y hxy
  by_contra hnot; push Not at hnot
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist x y
  obtain ⟨z, hz_fin, hz_min_fin⟩ := Finset.exists_min_image p.support.toFinset (G.dist s₀)
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have hz_supp : z ∈ p.support := List.mem_toFinset.mp hz_fin
  have hz_min : ∀ t ∈ p.support, G.dist s₀ z ≤ G.dist s₀ t := fun t ht ↦
    hz_min_fin t (List.mem_toFinset.mpr ht)
  let p₁ : G.Walk z x := (p.takeUntil z hz_supp).reverse
  let p₂ : G.Walk z y := p.dropUntil z hz_supp
  have hp₁ : p₁.IsPath := (hp.takeUntil hz_supp).reverse
  have hp₂ : p₂.IsPath := hp.dropUntil hz_supp
  have hdx := dist_eq_add_of_min_on_path hT hp₁ fun t ht ↦
    hz_min t (Walk.support_takeUntil_subset_support p hz_supp
      (List.mem_reverse.mp (Walk.support_reverse _ ▸ ht)))
  have hdy := dist_eq_add_of_min_on_path hT hp₂ fun t ht ↦
    hz_min t (Walk.support_dropUntil_subset_support p hz_supp ht)
  have hs₀_eq := hnot s₀ hs₀
  have hd_zx_zy : G.dist z x = G.dist z y := by omega
  have hzx : z ≠ x := fun h ↦ by
    subst h; simp only [G.dist_self] at hd_zx_zy
    exact hxy (hT.connected.dist_eq_zero_iff.mp hd_zx_zy.symm)
  have hzy : z ≠ y := fun h ↦ by
    subst h; simp only [G.dist_self] at hd_zx_zy
    exact hxy (hT.connected.dist_eq_zero_iff.mp hd_zx_zy).symm
  cases hp₁_eq : p₁ with
  | nil => exact hzx rfl
  | @cons _ u_x _ hu_x q₁ =>
    cases hp₂_eq : p₂ with
    | nil => exact hzy rfl
    | @cons _ u_y _ hu_y q₂ =>
      have hx_br : x ∈ treeBranch G z u_x := by
        have h1 := isTree_length_eq_dist hT (hp₁_eq ▸ hp₁)
        have h2 := isTree_length_eq_dist hT (hp₁_eq ▸ hp₁).of_cons
        simp only [Walk.length_cons] at h1
        change G.dist u_x x < G.dist z x; omega
      have hy_br : y ∈ treeBranch G z u_y := by
        have h1 := isTree_length_eq_dist hT (hp₂_eq ▸ hp₂)
        have h2 := isTree_length_eq_dist hT (hp₂_eq ▸ hp₂).of_cons
        simp only [Walk.length_cons] at h1
        change G.dist u_y y < G.dist z y; omega
      have hu_ne : u_x ≠ u_y := fun h_eq ↦ by
        have hnd := hp.support_nodup
        rw [← Walk.take_spec p hz_supp, Walk.support_append] at hnd
        have hu_x_mem : u_x ∈ (p.takeUntil z hz_supp).support := by
          have : u_x ∈ p₁.support := by rw [hp₁_eq]; simp [Walk.support_cons]
          exact List.mem_reverse.mp (Walk.support_reverse _ ▸ this)
        have hu_y_mem : u_y ∈ (p.dropUntil z hz_supp).support.tail := by
          change u_y ∈ p₂.support.tail
          rw [hp₂_eq, Walk.support_cons, List.tail_cons]
          exact q₂.start_mem_support
        exact (List.nodup_append.mp hnd).2.2 u_x hu_x_mem u_y hu_y_mem h_eq
      have hm_x : ∀ s ∈ treeLegWitness G, s ∉ treeBranch G z u_x := fun s hs hs_x ↦
        (dist_lt_of_mem_branch_toward_left hT hu_x hu_y hu_ne hx_br hy_br hd_zx_zy hs_x).ne
          (hnot s hs)
      have hm_y : ∀ s ∈ treeLegWitness G, s ∉ treeBranch G z u_y := fun s hs hs_y ↦
        (dist_lt_of_mem_branch_toward_left hT hu_y hu_x hu_ne.symm hy_br hx_br
          hd_zx_zy.symm hs_y).ne (hnot s hs).symm
      exact hu_ne (at_most_one_neighbor_misses_treeLegWitness hT hu_x hu_y hm_x hm_y)

/-! ### 5. Main Exported Theorems -/

/-- Kelenc–Tratnik–Yero metric dimension formula for finite trees with a vertex of degree at least
`3`: `G.metricDim` equals $\sum_{v \in V,\, l_v > 1} (l_v - 1)$. -/
theorem metricDim_eq_sum_legCount_sub_one_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    G.metricDim = ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) := by
  classical
  refine le_antisymm ?_ (sum_legCount_sub_one_le_metricDim hT hdeg)
  exact (metricDim_le_of_isMetricGenerator (isMetricGenerator_treeLegWitness hT hdeg)).trans_eq
    (card_treeLegWitness hT hdeg)

/-- Kelenc–Tratnik–Yero edge metric dimension formula for finite trees with a vertex of degree at
least `3`: `G.edgeMetricDim` equals $\sum_{v \in V,\, l_v > 1} (l_v - 1)$. -/
theorem edgeMetricDim_eq_sum_legCount_sub_one_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    G.edgeMetricDim = ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) :=
  le_antisymm
    ((hT.connected.edgeMetricDim_le_metricDim_of_isBipartite hT.isBipartite).trans_eq
      (metricDim_eq_sum_legCount_sub_one_of_isTree hT hdeg))
    (sum_legCount_sub_one_le_edgeMetricDim hT hdeg)

/-- Kelenc–Tratnik–Yero formula on finite non-path trees: if `G` is a finite tree not
isomorphic to any `pathGraph n`, then `G.metricDim = G.edgeMetricDim` and both equal
$\sum_{v \in V,\, l_v > 1} (l_v - 1)$. -/
theorem metricDim_eq_edgeMetricDim_of_isTree_not_path [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (hnot : ¬ ∃ n : ℕ, Nonempty (G ≃g pathGraph n)) :
    G.metricDim = G.edgeMetricDim ∧
      G.edgeMetricDim =
        ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < legCount G v), (legCount G v - 1) := by
  classical
  have hdeg := (isTree_not_iso_pathGraph_iff_exists_three_le_degree hT).mp hnot
  have hm := metricDim_eq_sum_legCount_sub_one_of_isTree hT hdeg
  have he := edgeMetricDim_eq_sum_legCount_sub_one_of_isTree hT hdeg
  exact ⟨hm.trans he.symm, he⟩

end TreeLegFormula

end Papers.arxiv_2211_09327
