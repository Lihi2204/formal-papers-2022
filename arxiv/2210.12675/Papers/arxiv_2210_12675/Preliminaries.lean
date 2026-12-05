module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ButterflyGraph
public import PaperLib.Combinatorics.SimpleGraph.GeodesicCover

/-!
# Preliminaries on Geodesic Covers and Butterfly Networks

Formalization of Section 2 of Paul Manuel, Sandi Klavžar,
R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Monotonicity and maximal-geodesic reduction**: monotonicity of `eGeodesicCoverNumOn` and
   `geodesicCoverNumOn` in the target vertex subset `S`, antitonicity in the walk family `Y`, and
   reduction of the global geodesic cover number to maximal geodesics.
2. **Balanced complete bipartite graphs**: exact evaluation of
   `(completeBipartiteGraph (Fin r) (Fin r)).geodesicCoverNum` for `2 ≤ r`.
3. **Boundary-level rigidity on `butterflyGraph r`**: internal-vertex exclusion lemmas via
   `butterflyLevelZeroSwap` and `butterflyRevIso`, endpoint-pair characterization for distinct
   boundary support vertices, `≤ 2` boundary-level cardinality bounds, maximality criterion, the
   `≤ 3` degree-`2` vertex bound, and the `3`-degree-`2` endpoint/maximality criterion.
4. **Non-vacuity and sharpness witnesses**: concrete verifications on
   `completeBipartiteGraph (Fin 3) (Fin 3)`, `butterflyGraph 3`, and `butterflyGraph 2`.

## Main declarations

* `eGeodesicCoverNumOn_mono_target`, `geodesicCoverNumOn_mono_target`,
  `eGeodesicCoverNumOn_anti_walks`, `geodesicCoverNumOn_anti_walks`,
  `eGeodesicCoverNum_eq_on_maximalGeodesicWalks`, `geodesicCoverNum_eq_on_maximalGeodesicWalks`.
* `geodesicCoverNum_completeBipartiteGraph_eq`.
* `ne_level_zero_of_internal_and_exists_level_zero`,
  `ne_level_last_of_internal_and_exists_level_last`,
  `set_pair_eq_endpoints_of_mem_support_level_zero`,
  `ne_level_zero_of_internal_of_two_mem_support_level_zero`,
  `set_pair_eq_endpoints_of_mem_support_level_last`,
  `ne_level_last_of_internal_of_two_mem_support_level_last`.
* `card_level_zero_mem_support_le_two`, `length_filter_level_zero_mem_support_le_two`,
  `card_level_last_mem_support_le_two`, `length_filter_level_last_mem_support_le_two`,
  `isMaximalGeodesic_of_endpoints_level_zero_or_last`, `card_degree_two_mem_support_le_three`,
  `length_filter_degree_two_mem_support_le_three`,
  `endpoints_same_boundary_of_three_degree_two`,
  `endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two`,
  `endpoints_degree_two_and_isMaximalGeodesic_of_three_filter_degree_two`.
* `geodesicCoverNum_completeBipartiteGraph_three_witness`,
  `butterflyGraph_three_maximal_geodesic_three_degree_two_witness`,
  `butterflyGraph_two_crossWalk_not_isMaximalGeodesic_witness`,
  `butterflyGraph_two_nil_not_isMaximalGeodesic_witness`.

## Source correspondence

Formalizes Section 2 of
`geodesic_cover_problem.tex`:
* : `eGeodesicCoverNumOn_mono_target`,
  `geodesicCoverNumOn_mono_target`, `eGeodesicCoverNumOn_anti_walks`,
  `geodesicCoverNumOn_anti_walks`, `eGeodesicCoverNum_eq_on_maximalGeodesicWalks`,
  `geodesicCoverNum_eq_on_maximalGeodesicWalks`.
* : `geodesicCoverNum_completeBipartiteGraph_eq`.
* : `ne_level_zero_of_internal_and_exists_level_zero`,
  `ne_level_last_of_internal_and_exists_level_last`,
  `set_pair_eq_endpoints_of_mem_support_level_zero`,
  `ne_level_zero_of_internal_of_two_mem_support_level_zero`,
  `set_pair_eq_endpoints_of_mem_support_level_last`,
  `ne_level_last_of_internal_of_two_mem_support_level_last`,
  `card_level_zero_mem_support_le_two`, `length_filter_level_zero_mem_support_le_two`,
  `card_level_last_mem_support_le_two`, `length_filter_level_last_mem_support_le_two`.
* : `isMaximalGeodesic_of_endpoints_level_zero_or_last`.
* : `card_degree_two_mem_support_le_three`,
  `length_filter_degree_two_mem_support_le_three`.
* : `endpoints_same_boundary_of_three_degree_two`,
  `endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two`,
  `endpoints_degree_two_and_isMaximalGeodesic_of_three_filter_degree_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Monotonicity and Maximal-Geodesic Reduction -/

section GeodesicCoverReduction
variable {V : Type*} {G : SimpleGraph V}

/-- Extended restricted geodesic cover number is monotone in the target vertex subset `S`. -/
theorem eGeodesicCoverNumOn_mono_target {Y : Set (Σ u v : V, G.Walk u v)} {S' S'' : Set V}
    (hS : S' ⊆ S'') : G.eGeodesicCoverNumOn Y S' ≤ G.eGeodesicCoverNumOn Y S'' :=
  eGeodesicCoverNumOn_mono_left hS

/-- Finite restricted geodesic cover number is monotone in the target vertex subset `S`
whenever the larger target `S''` admits a finite `Y`-geodesic cover. -/
theorem geodesicCoverNumOn_mono_target {Y : Set (Σ u v : V, G.Walk u v)} {S' S'' : Set V}
    (hS : S' ⊆ S'') (hne : G.eGeodesicCoverNumOn Y S'' ≠ ⊤) :
    G.geodesicCoverNumOn Y S' ≤ G.geodesicCoverNumOn Y S'' :=
  geodesicCoverNumOn_mono_left hS hne

/-- Extended restricted geodesic cover number is antitone in the allowed walk family `Y`. -/
theorem eGeodesicCoverNumOn_anti_walks {Y' Y'' : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (hY : Y' ⊆ Y'') : G.eGeodesicCoverNumOn Y'' S ≤ G.eGeodesicCoverNumOn Y' S :=
  eGeodesicCoverNumOn_anti_right hY

/-- Finite restricted geodesic cover number is antitone in the allowed walk family `Y`
whenever the smaller walk family `Y'` admits a finite cover of `S`. -/
theorem geodesicCoverNumOn_anti_walks {Y' Y'' : Set (Σ u v : V, G.Walk u v)} {S : Set V}
    (hY : Y' ⊆ Y'') (hne : G.eGeodesicCoverNumOn Y' S ≠ ⊤) :
    G.geodesicCoverNumOn Y'' S ≤ G.geodesicCoverNumOn Y' S :=
  geodesicCoverNumOn_anti_right hY hne

/-- The extended geodesic cover number of any simple graph `G` equals the extended restricted
cover number using only maximal geodesics `G.maximalGeodesicWalks`. -/
theorem eGeodesicCoverNum_eq_on_maximalGeodesicWalks (G : SimpleGraph V) :
    G.eGeodesicCoverNum = G.eGeodesicCoverNumOn G.maximalGeodesicWalks Set.univ :=
  G.eGeodesicCoverNum_eq_maximalGeodesicWalks

/-- The geodesic cover number of any simple graph `G` equals the restricted cover number using
only maximal geodesics `G.maximalGeodesicWalks`. -/
theorem geodesicCoverNum_eq_on_maximalGeodesicWalks (G : SimpleGraph V) :
    G.geodesicCoverNum = G.geodesicCoverNumOn G.maximalGeodesicWalks Set.univ :=
  G.geodesicCoverNum_eq_maximalGeodesicWalks

end GeodesicCoverReduction

/-! ### 2. Balanced Complete Bipartite Graphs -/

section CompleteBipartite

/-- For `2 ≤ r`, the geodesic cover number of the balanced complete bipartite graph `K_{r, r}`
equals `⌈(2 : ℚ) / 3 * r⌉₊`. -/
theorem geodesicCoverNum_completeBipartiteGraph_eq (r : ℕ) (hr : 2 ≤ r) :
    (completeBipartiteGraph (Fin r) (Fin r)).geodesicCoverNum = ⌈(2 : ℚ) / 3 * r⌉₊ :=
  geodesicCoverNum_completeBipartiteGraph_fin r hr

end CompleteBipartite

/-! ### 3. Internal-Vertex Structural Lemmas on `butterflyGraph r` -/

section ButterflyInternalStructure

private lemma butterflyLevelZeroSwap_eq_of_adj_level_zero {r : ℕ} (hr : 1 ≤ r)
    {w x y : Fin (r + 1) × (Fin r → Bool)} (hw : w.1.1 = 0)
    (hx : (butterflyGraph r).Adj w x) (hy : (butterflyGraph r).Adj w y) (hxy : x ≠ y) :
    butterflyLevelZeroSwap r hr x = y := by
  rcases w with ⟨j, s⟩
  obtain rfl : j = 0 := Fin.ext hw
  have hx_spec : x.1 = ⟨1, Nat.succ_lt_succ hr⟩ ∧
      (x.2 = s ∨ x.2 = Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩)) := by
    rcases butterflyGraph_adj.mp hx with ⟨_, hlev, hbit⟩ | ⟨_, hlev, _⟩
    · exact ⟨Fin.ext hlev, hbit⟩
    · simp only [Fin.val_zero] at hlev; omega
  have hy_spec : y.1 = ⟨1, Nat.succ_lt_succ hr⟩ ∧
      (y.2 = s ∨ y.2 = Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩)) := by
    rcases butterflyGraph_adj.mp hy with ⟨_, hlev, hbit⟩ | ⟨_, hlev, _⟩
    · exact ⟨Fin.ext hlev, hbit⟩
    · simp only [Fin.val_zero] at hlev; omega
  have hx' : x = (⟨1, Nat.succ_lt_succ hr⟩, x.2) := Prod.ext hx_spec.1 rfl
  have hy' : y = (⟨1, Nat.succ_lt_succ hr⟩, y.2) := Prod.ext hy_spec.1 rfl
  rcases hx_spec.2 with hxs | hxs
  · have hys : y.2 ≠ s := fun heq ↦ hxy (hx'.trans (by rw [hxs, ← heq, ← hy']))
    have hyt : y.2 = Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩) := hy_spec.2.resolve_left hys
    rw [hx', hxs, butterflyLevelZeroSwap_level_one hr s, ← hyt, ← hy']
  · have hyt : y.2 ≠ Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩) := fun heq ↦
      hxy (hx'.trans (by rw [hxs, ← heq, ← hy']))
    have hys : y.2 = s := hy_spec.2.resolve_right hyt
    have hx_swap : x = butterflyLevelZeroSwap r hr (⟨1, Nat.succ_lt_succ hr⟩, s) := by
      rw [butterflyLevelZeroSwap_level_one hr s, ← hxs, ← hx']
    rw [hx_swap, butterflyLevelZeroSwap_apply_apply, ← hys, ← hy']

/-- In `butterflyGraph r` (`1 ≤ r`), if an internal vertex `p.getVert k` (`0 < k < p.length`) of
a geodesic walk `p` lies at level `0`, then no other vertex `p.getVert m` (`m ≤ p.length`,
`m ≠ k`) lies at level `0`. -/
theorem ne_level_zero_of_internal_and_exists_level_zero {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {k m : ℕ} (hk0 : 0 < k) (hkp : k < p.length)
    (hk_lev : (p.getVert k).1.1 = 0) (hm : m ≤ p.length) (hmk : m ≠ k) :
    (p.getVert m).1.1 ≠ 0 := by
  intro hm_lev
  have hadj1 : (butterflyGraph r).Adj (p.getVert (k - 1)) (p.getVert k) := by
    have hadj := p.adj_getVert_succ (by omega : k - 1 < p.length)
    rwa [show k - 1 + 1 = k by omega] at hadj
  have hadj2 : (butterflyGraph r).Adj (p.getVert k) (p.getVert (k + 1)) :=
    p.adj_getVert_succ hkp
  have hne : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
    have hd := hp.dist_getVert (by omega : k - 1 ≤ k + 1) (by omega : k + 1 ≤ p.length)
    rw [heq, dist_self] at hd; omega
  have hswap_nb :
      butterflyLevelZeroSwap r hr (p.getVert (k - 1)) = p.getVert (k + 1) :=
    butterflyLevelZeroSwap_eq_of_adj_level_zero hr hk_lev hadj1.symm hadj2 hne
  have hswap_fix : butterflyLevelZeroSwap r hr (p.getVert m) = p.getVert m := by
    have h0 : p.getVert m = (0, (p.getVert m).2) := Prod.ext (Fin.ext hm_lev) rfl
    conv_lhs => rw [h0]
    exact (butterflyLevelZeroSwap_zero hr (p.getVert m).2).trans h0.symm
  have hdist_eq : (butterflyGraph r).dist (p.getVert m) (p.getVert (k - 1)) =
      (butterflyGraph r).dist (p.getVert m) (p.getVert (k + 1)) := by
    calc (butterflyGraph r).dist (p.getVert m) (p.getVert (k - 1))
        = (butterflyGraph r).dist (butterflyLevelZeroSwap r hr (p.getVert m))
            (butterflyLevelZeroSwap r hr (p.getVert (k - 1))) :=
          ((butterflyLevelZeroSwap r hr).dist_eq _ _).symm
      _ = (butterflyGraph r).dist (p.getVert m) (p.getVert (k + 1)) := by
          rw [hswap_fix, hswap_nb]
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have h1 := hp.dist_getVert (by omega : m ≤ k - 1) (by omega : k - 1 ≤ p.length)
    have h2 := hp.dist_getVert (by omega : m ≤ k + 1) (by omega : k + 1 ≤ p.length)
    omega
  · have h1 := hp.dist_getVert (by omega : k - 1 ≤ m) hm
    have h2 := hp.dist_getVert (by omega : k + 1 ≤ m) hm
    rw [SimpleGraph.dist_comm (u := p.getVert m),
      SimpleGraph.dist_comm (u := p.getVert m)] at hdist_eq
    omega

/-- In `butterflyGraph r` (`1 ≤ r`), if an internal vertex `p.getVert k` (`0 < k < p.length`) of
a geodesic walk `p` lies at level `r`, then no other vertex `p.getVert m` (`m ≤ p.length`,
`m ≠ k`) lies at level `r`. -/
theorem ne_level_last_of_internal_and_exists_level_last {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {k m : ℕ} (hk0 : 0 < k) (hkp : k < p.length)
    (hk_lev : (p.getVert k).1.1 = r) (hm : m ≤ p.length) (hmk : m ≠ k) :
    (p.getVert m).1.1 ≠ r := by
  let q := p.map (butterflyRevIso r).toHom
  have hq : q.IsGeodesic := hp.map_iso (butterflyRevIso r)
  have hlen : q.length = p.length := Walk.length_map _ _
  have hq_lev : (q.getVert k).1.1 = 0 := by
    rw [Walk.getVert_map]
    change (butterflyRevIso r (p.getVert k)).1.1 = 0
    simp only [butterflyRevIso_apply, Fin.val_rev, hk_lev]
    omega
  intro hm_lev
  have hm_q : (q.getVert m).1.1 = 0 := by
    rw [Walk.getVert_map]
    change (butterflyRevIso r (p.getVert m)).1.1 = 0
    simp only [butterflyRevIso_apply, Fin.val_rev, hm_lev]
    omega
  exact ne_level_zero_of_internal_and_exists_level_zero hr hq hk0 (hlen ▸ hkp) hq_lev
    (hlen ▸ hm) hmk hm_q

private lemma internal_and_endpoints_of_two_mem_support {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (P : V → Prop)
    (hprop : ∀ {k m : ℕ}, 0 < k → k < p.length → P (p.getVert k) → m ≤ p.length → m ≠ k →
      ¬ P (p.getVert m))
    {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b) (hPa : P a) (hPb : P b) :
    (∀ k : ℕ, 0 < k → k < p.length → ¬ P (p.getVert k)) ∧ ({a, b} : Set V) = {u, v} := by
  obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  have hiab : ia ≠ ib := fun h ↦ hab (hia_eq.symm.trans (h ▸ hib_eq))
  have hno_int : ∀ k : ℕ, 0 < k → k < p.length → ¬ P (p.getVert k) := by
    intro k hk0 hkp hkP
    by_cases hka : ia = k
    · exact hprop hk0 hkp hkP hib_le (fun h ↦ hiab (hka.trans h.symm)) (hib_eq.symm ▸ hPb)
    · exact hprop hk0 hkp hkP hia_le hka (hia_eq.symm ▸ hPa)
  have hend : ∀ {x : V} {ix : ℕ}, p.getVert ix = x → ix ≤ p.length → P x → x = u ∨ x = v := by
    intro x ix hix_eq hix_le hPx
    rcases Nat.eq_zero_or_pos ix with rfl | hix0
    · left; simpa using hix_eq.symm
    · rcases lt_or_eq_of_le hix_le with hlt | rfl
      · exact False.elim (hno_int ix hix0 hlt (hix_eq.symm ▸ hPx))
      · right; simpa using hix_eq.symm
  refine ⟨hno_int, ?_⟩
  rcases hend hia_eq hia_le hPa with rfl | rfl <;>
      rcases hend hib_eq hib_le hPb with rfl | rfl
  · exact False.elim (hab rfl)
  · rfl
  · exact Set.pair_comm a b
  · exact False.elim (hab rfl)

/-- If `1 ≤ r` and a geodesic `p : (butterflyGraph r).Walk u v` visits two distinct vertices
`a ≠ b` at level `0`, then `{a, b} = {u, v}`. -/
theorem set_pair_eq_endpoints_of_mem_support_level_zero {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {a b : Fin (r + 1) × (Fin r → Bool)}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b)
    (ha0 : a.1.1 = 0) (hb0 : b.1.1 = 0) :
    ({a, b} : Set (Fin (r + 1) × (Fin r → Bool))) = {u, v} :=
  (internal_and_endpoints_of_two_mem_support (fun w ↦ w.1.1 = 0)
    (fun hk0 hkp hk_lev hm hmk ↦
      ne_level_zero_of_internal_and_exists_level_zero hr hp hk0 hkp hk_lev hm hmk)
    ha hb hab ha0 hb0).2

/-- If `1 ≤ r` and a geodesic `p : (butterflyGraph r).Walk u v` visits two distinct vertices
`a ≠ b` at level `0`, then no internal vertex of `p` lies at level `0`. -/
theorem ne_level_zero_of_internal_of_two_mem_support_level_zero {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {a b : Fin (r + 1) × (Fin r → Bool)}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b)
    (ha0 : a.1.1 = 0) (hb0 : b.1.1 = 0) {k : ℕ} (hk0 : 0 < k) (hkp : k < p.length) :
    (p.getVert k).1.1 ≠ 0 :=
  (internal_and_endpoints_of_two_mem_support (fun w ↦ w.1.1 = 0)
    (fun hk0' hkp' hk_lev hm hmk ↦
      ne_level_zero_of_internal_and_exists_level_zero hr hp hk0' hkp' hk_lev hm hmk)
    ha hb hab ha0 hb0).1 k hk0 hkp

/-- If `1 ≤ r` and a geodesic `p : (butterflyGraph r).Walk u v` visits two distinct vertices
`a ≠ b` at level `r`, then `{a, b} = {u, v}`. -/
theorem set_pair_eq_endpoints_of_mem_support_level_last {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {a b : Fin (r + 1) × (Fin r → Bool)}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b)
    (har : a.1.1 = r) (hbr : b.1.1 = r) :
    ({a, b} : Set (Fin (r + 1) × (Fin r → Bool))) = {u, v} :=
  (internal_and_endpoints_of_two_mem_support (fun w ↦ w.1.1 = r)
    (fun hk0 hkp hk_lev hm hmk ↦
      ne_level_last_of_internal_and_exists_level_last hr hp hk0 hkp hk_lev hm hmk)
    ha hb hab har hbr).2

/-- If `1 ≤ r` and a geodesic `p : (butterflyGraph r).Walk u v` visits two distinct vertices
`a ≠ b` at level `r`, then no internal vertex of `p` lies at level `r`. -/
theorem ne_level_last_of_internal_of_two_mem_support_level_last {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) {a b : Fin (r + 1) × (Fin r → Bool)}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b)
    (har : a.1.1 = r) (hbr : b.1.1 = r) {k : ℕ} (hk0 : 0 < k) (hkp : k < p.length) :
    (p.getVert k).1.1 ≠ r :=
  (internal_and_endpoints_of_two_mem_support (fun w ↦ w.1.1 = r)
    (fun hk0' hkp' hk_lev hm hmk ↦
      ne_level_last_of_internal_and_exists_level_last hr hp hk0' hkp' hk_lev hm hmk)
    ha hb hab har hbr).1 k hk0 hkp

end ButterflyInternalStructure

/-! ### 4. Boundary Counts, Maximality Criterion, and Degree-`2` Bounds -/

section ButterflyBoundaryAndDegreeTwo

private lemma card_filter_support_toFinset_eq_length_filter {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic)
    (P : V → Prop) [DecidablePred P] :
    {w ∈ p.support.toFinset | P w}.card = (p.support.filter fun w ↦ decide (P w)).length := by
  rw [← List.toFinset_card_of_nodup (hp.isPath.support_nodup.filter _)]
  congr 1; ext x; simp

/-- Every geodesic of `butterflyGraph r` contains at most two vertices of level `0` (as a `Finset`
cardinality). -/
theorem card_level_zero_mem_support_le_two {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    {w ∈ p.support.toFinset | w.1.1 = 0}.card ≤ 2 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hle : {w ∈ p.support.toFinset | w.1.1 = 0}.card ≤
        Fintype.card (Fin 1 × (Fin 0 → Bool)) := Finset.card_le_univ _
    rw [card_butterflyVertex 0] at hle; omega
  · let S := {w ∈ p.support.toFinset | w.1.1 = 0}
    by_cases hle1 : S.card ≤ 1
    · exact hle1.trans (by omega)
    · obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hle1)
      have ha_sup : a ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp haS).1
      have ha0 : a.1.1 = 0 := (Finset.mem_filter.mp haS).2
      have hb_sup : b ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hbS).1
      have hb0 : b.1.1 = 0 := (Finset.mem_filter.mp hbS).2
      have hsub : S ⊆ ({u, v} : Finset (Fin (r + 1) × (Fin r → Bool))) := by
        intro w hwS
        have hw_sup : w ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hwS).1
        have hw0 : w.1.1 = 0 := (Finset.mem_filter.mp hwS).2
        have hmem_set : ∀ {z : Fin (r + 1) × (Fin r → Bool)}, z ∈ p.support → z.1.1 = 0 →
            w ≠ z → w ∈ ({u, v} : Finset _) := by
          intro z hz_sup hz0 hwz
          have hpair := set_pair_eq_endpoints_of_mem_support_level_zero hr hp hw_sup hz_sup hwz
            hw0 hz0
          have hw_pair : w ∈ ({u, v} : Set _) := hpair ▸ Set.mem_insert w {z}
          simpa using hw_pair
        by_cases hwa : w = a
        · exact hmem_set hb_sup hb0 (hwa ▸ hab)
        · exact hmem_set ha_sup ha0 hwa
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Every geodesic of `butterflyGraph r` contains at most two vertices of level `0` (as a filtered
support list length). -/
theorem length_filter_level_zero_mem_support_le_two {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    (p.support.filter fun w ↦ decide (w.1.1 = 0)).length ≤ 2 :=
  (card_filter_support_toFinset_eq_length_filter hp _).symm.trans_le
    (card_level_zero_mem_support_le_two hp)

/-- Every geodesic of `butterflyGraph r` contains at most two vertices of level `r` (as a `Finset`
cardinality). -/
theorem card_level_last_mem_support_le_two {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    {w ∈ p.support.toFinset | w.1.1 = r}.card ≤ 2 := by
  classical
  let q := p.map (butterflyRevIso r).toHom
  have hq : q.IsGeodesic := hp.map_iso (butterflyRevIso r)
  have himg : ({w ∈ p.support.toFinset | w.1.1 = r}.image (butterflyRevIso r)) ⊆
      {w' ∈ q.support.toFinset | w'.1.1 = 0} := by
    intro w' hw'; rw [Finset.mem_image] at hw'; obtain ⟨w, hw, rfl⟩ := hw'
    have hw_sup : w ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    have hwr : w.1.1 = r := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
    · rw [Walk.support_map, List.mem_map]; exact ⟨w, hw_sup, rfl⟩
    · simp only [butterflyRevIso_apply, Fin.val_rev, hwr]; omega
  have hcard : {w ∈ p.support.toFinset | w.1.1 = r}.card =
      ({w ∈ p.support.toFinset | w.1.1 = r}.image (butterflyRevIso r)).card :=
    (Finset.card_image_of_injective _ (butterflyRevIso r).injective).symm
  exact hcard.trans_le ((Finset.card_le_card himg).trans (card_level_zero_mem_support_le_two hq))

/-- Every geodesic of `butterflyGraph r` contains at most two vertices of level `r` (as a filtered
support list length). -/
theorem length_filter_level_last_mem_support_le_two {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    (p.support.filter fun w ↦ decide (w.1.1 = r)).length ≤ 2 :=
  (card_filter_support_toFinset_eq_length_filter hp _).symm.trans_le
    (card_level_last_mem_support_le_two hp)

private lemma le_dist_of_adj_left_level_zero {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (huv : u ≠ v) (p : (butterflyGraph r).Walk u v)
    (hp : p.IsGeodesic) (hu0 : u.1.1 = 0) (hv0 : v.1.1 = 0) :
    ∀ u', (butterflyGraph r).Adj u' u →
      (butterflyGraph r).dist u' v ≤ (butterflyGraph r).dist u v := by
  intro u' hu'; by_contra hlt; push Not at hlt
  let q : (butterflyGraph r).Walk u' v := Walk.cons hu' p
  have hq_dist : (butterflyGraph r).dist u' v ≤ q.length := dist_le q
  have hp_len : p.length = (butterflyGraph r).dist u v := Walk.isGeodesic_iff.mp hp
  have hq_len : q.length = (butterflyGraph r).dist u v + 1 := by simp [q, hp_len]
  have hq_geo : q.IsGeodesic := by rw [Walk.isGeodesic_iff]; omega
  have hp_pos : 0 < p.length := by
    by_contra hp0
    have h0 : p.length = 0 := by omega
    rw [Walk.length_eq_zero_iff] at h0; cases h0; exact huv rfl
  have h1_lt : 1 < q.length := by simp [q]; omega
  have hget1 : (q.getVert 1).1.1 = 0 := by simpa [q] using hu0
  have hget_end : (q.getVert q.length).1.1 = 0 := by simpa [q] using hv0
  exact ne_level_zero_of_internal_and_exists_level_zero hr hq_geo zero_lt_one h1_lt hget1
    le_rfl (Nat.ne_of_gt h1_lt) hget_end

/-- A nontrivial geodesic `p : (butterflyGraph r).Walk u v` with two distinct end vertices
(`u ≠ v`) whose end vertices are either both at level `0` or both at level `r` is a maximal
geodesic. -/
theorem isMaximalGeodesic_of_endpoints_level_zero_or_last {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} (huv : u ≠ v)
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic)
    (hlev : (u.1.1 = 0 ∧ v.1.1 = 0) ∨ (u.1.1 = r ∧ v.1.1 = r)) :
    p.IsMaximalGeodesic := by
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hsub : Subsingleton (Fin 1 × (Fin 0 → Bool)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [card_butterflyVertex 0]; norm_num)
      exact False.elim (huv (hsub.allEq u v))
    · exact hr
  have hzero : ∀ {x y : Fin (r + 1) × (Fin r → Bool)} (q : (butterflyGraph r).Walk x y),
      x ≠ y → q.IsGeodesic → x.1.1 = 0 → y.1.1 = 0 → q.IsMaximalGeodesic := by
    intro x y q hxy hq hx0 hy0
    refine (Walk.isMaximalGeodesic_iff_forall_adj q).mpr ⟨hq, ?_, ?_⟩
    · exact le_dist_of_adj_left_level_zero hr hxy q hq hx0 hy0
    · intro y' hy'
      rw [SimpleGraph.dist_comm (u := x) (v := y'), SimpleGraph.dist_comm (u := x) (v := y)]
      exact le_dist_of_adj_left_level_zero hr hxy.symm q.reverse hq.reverse hy0 hx0 y' hy'.symm
  rcases hlev with ⟨hu0, hv0⟩ | ⟨hur, hvr⟩
  · exact hzero p huv hp hu0 hv0
  · let e := butterflyRevIso r
    have he_ne : e u ≠ e v := e.injective.ne huv
    have heu0 : (e u).1.1 = 0 := by simp only [e, butterflyRevIso_apply, Fin.val_rev, hur]; omega
    have hev0 : (e v).1.1 = 0 := by simp only [e, butterflyRevIso_apply, Fin.val_rev, hvr]; omega
    have hmax := hzero (p.map e.toHom) he_ne (hp.map_iso e) heu0 hev0
    exact (e.isMaximalGeodesic_walkEquiv_iff ⟨u, v, p⟩).mp hmax

private lemma level_zero_or_last_of_degree_eq_two {r : ℕ}
    {v : Fin (r + 1) × (Fin r → Bool)} (hdeg : (butterflyGraph r).degree v = 2) :
    1 ≤ r ∧ (v.1.1 = 0 ∨ v.1.1 = r) := by
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hlt : (butterflyGraph 0).degree v < Fintype.card (Fin 1 × (Fin 0 → Bool)) :=
        (butterflyGraph 0).degree_lt_card_verts v
      rw [card_butterflyVertex 0] at hlt; omega
    · exact hr
  refine ⟨hr, ?_⟩; by_contra hneither; push Not at hneither
  have h1 : 1 ≤ v.1.1 := Nat.pos_of_ne_zero hneither.1
  have h2 : v.1.1 < r := lt_of_le_of_ne (Nat.le_of_lt_succ v.1.isLt) hneither.2
  have h4 := degree_butterflyGraph_internal h1 h2 v.2
  rw [show (v.1, v.2) = v from rfl] at h4; omega

private lemma degree_butterflyGraph_eq_two_iff_of_one_le {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    (butterflyGraph r).degree v = 2 ↔ v.1.1 = 0 ∨ v.1.1 = r := by
  refine ⟨fun h ↦ (level_zero_or_last_of_degree_eq_two h).2, fun h ↦ ?_⟩
  rcases h with h0 | hr'
  · exact (Prod.ext (Fin.ext h0) rfl : v = (0, v.2)) ▸ degree_butterflyGraph_zero hr v.2
  · exact (Prod.ext (Fin.ext hr') rfl : v = (Fin.last r, v.2)) ▸ degree_butterflyGraph_last hr v.2

private lemma split_degree_two_support {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (p : (butterflyGraph r).Walk u v) :
    {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.card =
      {w ∈ p.support.toFinset | w.1.1 = 0}.card +
        {w ∈ p.support.toFinset | w.1.1 = r}.card := by
  classical
  have heq : {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2} =
      {w ∈ p.support.toFinset | w.1.1 = 0} ∪ {w ∈ p.support.toFinset | w.1.1 = r} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union,
      degree_butterflyGraph_eq_two_iff_of_one_le hr]; tauto
  have hdisj : Disjoint {w ∈ p.support.toFinset | w.1.1 = 0}
      {w ∈ p.support.toFinset | w.1.1 = r} := by
    rw [Finset.disjoint_left]; intro w hw0 hwr
    have h0 : w.1.1 = 0 := (Finset.mem_filter.mp hw0).2
    have hlast : w.1.1 = r := (Finset.mem_filter.mp hwr).2
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj]

private lemma endpoints_eq_level_zero_of_two_le_card {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic)
    (hcard : 2 ≤ {w ∈ p.support.toFinset | w.1.1 = 0}.card) :
    u ≠ v ∧ u.1.1 = 0 ∧ v.1.1 = 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
    {w ∈ p.support.toFinset | w.1.1 = 0}.card)
  have ha_sup : a ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  have ha0 : a.1.1 = 0 := (Finset.mem_filter.mp ha).2
  have hb_sup : b ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hb).1
  have hb0 : b.1.1 = 0 := (Finset.mem_filter.mp hb).2
  have hpair := set_pair_eq_endpoints_of_mem_support_level_zero hr hp ha_sup hb_sup hab ha0 hb0
  have hu_mem : u ∈ ({a, b} : Set _) := hpair ▸ Set.mem_insert u {v}
  have hv_mem : v ∈ ({a, b} : Set _) := hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  have hu0 : u.1.1 = 0 := by rcases hu_mem with rfl | rfl <;> assumption
  have hv0 : v.1.1 = 0 := by rcases hv_mem with rfl | rfl <;> assumption
  have huv : u ≠ v := by
    intro heq; subst heq
    have ha_eq : a = u := by simpa using (hpair ▸ Set.mem_insert a {b} : a ∈ ({u, u} : Set _))
    have hb_eq : b = u := by
      simpa using (hpair ▸ Set.mem_insert_of_mem a (Set.mem_singleton b) : b ∈ ({u, u} : Set _))
    exact hab (ha_eq.trans hb_eq.symm)
  exact ⟨huv, hu0, hv0⟩

private lemma endpoints_eq_level_last_of_two_le_card {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic)
    (hcard : 2 ≤ {w ∈ p.support.toFinset | w.1.1 = r}.card) :
    u ≠ v ∧ u.1.1 = r ∧ v.1.1 = r := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
    {w ∈ p.support.toFinset | w.1.1 = r}.card)
  have ha_sup : a ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  have har : a.1.1 = r := (Finset.mem_filter.mp ha).2
  have hb_sup : b ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hb).1
  have hbr : b.1.1 = r := (Finset.mem_filter.mp hb).2
  have hpair := set_pair_eq_endpoints_of_mem_support_level_last hr hp ha_sup hb_sup hab har hbr
  have hu_mem : u ∈ ({a, b} : Set _) := hpair ▸ Set.mem_insert u {v}
  have hv_mem : v ∈ ({a, b} : Set _) := hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  have hur : u.1.1 = r := by rcases hu_mem with rfl | rfl <;> assumption
  have hvr : v.1.1 = r := by rcases hv_mem with rfl | rfl <;> assumption
  have huv : u ≠ v := by
    intro heq; subst heq
    have ha_eq : a = u := by simpa using (hpair ▸ Set.mem_insert a {b} : a ∈ ({u, u} : Set _))
    have hb_eq : b = u := by
      simpa using (hpair ▸ Set.mem_insert_of_mem a (Set.mem_singleton b) : b ∈ ({u, u} : Set _))
    exact hab (ha_eq.trans hb_eq.symm)
  exact ⟨huv, hur, hvr⟩

/-- Every geodesic of `butterflyGraph r` covers at most three vertices of degree `2` (as a
`Finset` cardinality). -/
theorem card_degree_two_mem_support_le_three {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.card ≤ 3 := by
  classical
  by_cases hne : {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hr : 1 ≤ r := (level_zero_or_last_of_degree_eq_two (Finset.mem_filter.mp hw₀).2).1
    rw [split_degree_two_support hr p]
    have h0 := card_level_zero_mem_support_le_two hp
    have hr_le := card_level_last_mem_support_le_two hp
    by_contra hgt
    have hu0 := (endpoints_eq_level_zero_of_two_le_card hr hp (by omega)).2.1
    have hur := (endpoints_eq_level_last_of_two_le_card hr hp (by omega)).2.1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Every geodesic of `butterflyGraph r` covers at most three vertices of degree `2` (as a
filtered support list length). -/
theorem length_filter_degree_two_mem_support_le_three {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic) :
    (p.support.filter fun w ↦ decide ((butterflyGraph r).degree w = 2)).length ≤ 3 :=
  (card_filter_support_toFinset_eq_length_filter hp _).symm.trans_le
    (card_degree_two_mem_support_le_three hp)

/-- If a geodesic `p : (butterflyGraph r).Walk u v` covers three vertices of degree `2`, then
`1 ≤ r`, `u ≠ v`, and either `u` and `v` both lie at level `0` or both lie at level `r`. -/
theorem endpoints_same_boundary_of_three_degree_two {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic)
    (hcard : 3 ≤ {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.card) :
    1 ≤ r ∧ u ≠ v ∧ ((u.1.1 = 0 ∧ v.1.1 = 0) ∨ (u.1.1 = r ∧ v.1.1 = r)) := by
  classical
  have hne : {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hne
  have hr : 1 ≤ r := (level_zero_or_last_of_degree_eq_two (Finset.mem_filter.mp hw₀).2).1
  rw [split_degree_two_support hr p] at hcard
  have h0 := card_level_zero_mem_support_le_two hp
  have hr_le := card_level_last_mem_support_le_two hp
  by_cases h20 : 2 ≤ {w ∈ p.support.toFinset | w.1.1 = 0}.card
  · obtain ⟨huv, hu0, hv0⟩ := endpoints_eq_level_zero_of_two_le_card hr hp h20
    exact ⟨hr, huv, Or.inl ⟨hu0, hv0⟩⟩
  · obtain ⟨huv, hur, hvr⟩ := endpoints_eq_level_last_of_two_le_card hr hp (by omega)
    exact ⟨hr, huv, Or.inr ⟨hur, hvr⟩⟩

/-- If a geodesic `p : (butterflyGraph r).Walk u v` covers three vertices of degree `2` (by
`Finset` cardinality), then both end vertices `u` and `v` have degree `2` and `p` is maximal. -/
theorem endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic)
    (hcard : 3 ≤ {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}.card) :
    (butterflyGraph r).degree u = 2 ∧ (butterflyGraph r).degree v = 2 ∧ p.IsMaximalGeodesic := by
  obtain ⟨hr, huv, hlev⟩ := endpoints_same_boundary_of_three_degree_two hp hcard
  have hdeg_u : (butterflyGraph r).degree u = 2 :=
    (degree_butterflyGraph_eq_two_iff_of_one_le hr u).mpr
      (hlev.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have hdeg_v : (butterflyGraph r).degree v = 2 :=
    (degree_butterflyGraph_eq_two_iff_of_one_le hr v).mpr
      (hlev.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  exact ⟨hdeg_u, hdeg_v, isMaximalGeodesic_of_endpoints_level_zero_or_last huv hp hlev⟩

/-- If a geodesic `p : (butterflyGraph r).Walk u v` covers three vertices of degree `2` (by
filtered support list length), then both end vertices `u` and `v` have degree `2` and `p` is
maximal. -/
theorem endpoints_degree_two_and_isMaximalGeodesic_of_three_filter_degree_two {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v}
    (hp : p.IsGeodesic)
    (hlen : 3 ≤ (p.support.filter fun w ↦ decide ((butterflyGraph r).degree w = 2)).length) :
    (butterflyGraph r).degree u = 2 ∧ (butterflyGraph r).degree v = 2 ∧ p.IsMaximalGeodesic :=
  endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two hp
    (by rwa [card_filter_support_toFinset_eq_length_filter hp])

end ButterflyBoundaryAndDegreeTwo

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Complete bipartite cover-number witness**: `(completeBipartiteGraph (Fin 3) (Fin 3))` has
geodesic cover number `2`. -/
theorem geodesicCoverNum_completeBipartiteGraph_three_witness :
    (completeBipartiteGraph (Fin 3) (Fin 3)).geodesicCoverNum = 2 := by
  rw [geodesicCoverNum_completeBipartiteGraph_eq 3 (by decide), ceil_two_thirds_mul_eq]

/-- **Positive maximal-geodesic witness on `butterflyGraph 3`**: the concatenated cross-walk from
`(0, 000)` through `(Fin.last 3, 000)` to `(0, 001)` is a maximal geodesic covering exact
counts of `3` degree-`2` vertices (`2` at level `0` and `1` at level `3`). -/
theorem butterflyGraph_three_maximal_geodesic_three_degree_two_witness :
    let s : Fin 3 → Bool := fun _ ↦ false
    let t : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
    let m : Fin 3 → Bool := fun _ ↦ false
    let p : (butterflyGraph 3).Walk (0, s) (0, t) :=
      (butterflyCrossWalk s m).append (butterflyCrossWalk t m).reverse
    p.IsGeodesic ∧ p.IsMaximalGeodesic ∧
      {w ∈ p.support.toFinset | (butterflyGraph 3).degree w = 2}.card = 3 ∧
      {w ∈ p.support.toFinset | w.1.1 = 0}.card = 2 ∧
      {w ∈ p.support.toFinset | w.1.1 = 3}.card = 1 := by
  classical
  let s : Fin 3 → Bool := fun _ ↦ false
  let t : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
  let m : Fin 3 → Bool := fun _ ↦ false
  let p : (butterflyGraph 3).Walk (0, s) (0, t) :=
    (butterflyCrossWalk s m).append (butterflyCrossWalk t m).reverse
  have hbit : ((0 : Fin 4), s).2 ⟨3 - 1, by decide⟩ ≠ ((0 : Fin 4), t).2 ⟨3 - 1, by decide⟩ := by
    decide
  have hlow : 6 ≤ (butterflyGraph 3).dist (0, s) (0, t) := by
    simpa using sub_level_add_le_dist_of_bit_last_ne (r := 3) (by decide) hbit
  have hlen : p.length = 6 := by simp [p]
  have hup : (butterflyGraph 3).dist (0, s) (0, t) ≤ 6 := hlen ▸ dist_le p
  have hp : p.IsGeodesic := by rw [Walk.isGeodesic_iff]; omega
  have huv : ((0 : Fin 4), s) ≠ (0, t) := fun h ↦
    hbit (congrFun (congrArg Prod.snd h) ⟨3 - 1, by decide⟩)
  have hmax : p.IsMaximalGeodesic :=
    isMaximalGeodesic_of_endpoints_level_zero_or_last huv hp (Or.inl ⟨rfl, rfl⟩)
  let u₀ : Fin 4 × (Fin 3 → Bool) := (0, s)
  let v₀ : Fin 4 × (Fin 3 → Bool) := (0, t)
  let m₀ : Fin 4 × (Fin 3 → Bool) := (Fin.last 3, m)
  have hu_sup : u₀ ∈ p.support := Walk.start_mem_support p
  have hv_sup : v₀ ∈ p.support := Walk.end_mem_support p
  have hm_sup : m₀ ∈ p.support :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support _))
  have hum : u₀ ≠ m₀ := fun h ↦ by
    have h1 := congrArg (fun x ↦ x.1.1) h; simp [u₀, m₀] at h1
  have hvm : v₀ ≠ m₀ := fun h ↦ by
    have h1 := congrArg (fun x ↦ x.1.1) h; simp [v₀, m₀] at h1
  have hsub3 : ({u₀, m₀, v₀} : Finset (Fin 4 × (Fin 3 → Bool))) ⊆
      {w ∈ p.support.toFinset | (butterflyGraph 3).degree w = 2} := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
    · rcases hw with rfl | rfl | rfl <;> assumption
    · rcases hw with rfl | rfl | rfl
      · exact degree_butterflyGraph_zero (by decide) s
      · exact degree_butterflyGraph_last (by decide) m
      · exact degree_butterflyGraph_zero (by decide) t
  have hcard3_ge : 3 ≤ {w ∈ p.support.toFinset | (butterflyGraph 3).degree w = 2}.card := by
    have hnot : u₀ ∉ ({m₀, v₀} : Finset (Fin 4 × (Fin 3 → Bool))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hum, huv⟩
    have htri : ({u₀, m₀, v₀} : Finset (Fin 4 × (Fin 3 → Bool))).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hvm.symm]
    exact htri.symm.trans_le (Finset.card_le_card hsub3)
  have hcard3 : {w ∈ p.support.toFinset | (butterflyGraph 3).degree w = 2}.card = 3 :=
    le_antisymm (card_degree_two_mem_support_le_three hp) hcard3_ge
  have hsub0 : ({u₀, v₀} : Finset (Fin 4 × (Fin 3 → Bool))) ⊆
      {w ∈ p.support.toFinset | w.1.1 = 0} := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_sup, rfl⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_sup, rfl⟩
  have hcard0 : {w ∈ p.support.toFinset | w.1.1 = 0}.card = 2 := by
    have hpair : ({u₀, v₀} : Finset (Fin 4 × (Fin 3 → Bool))).card = 2 := Finset.card_pair huv
    exact le_antisymm (card_level_zero_mem_support_le_two hp)
      (hpair.symm.trans_le (Finset.card_le_card hsub0))
  have hsplit := split_degree_two_support (r := 3) (by decide) p
  have hcard_last : {w ∈ p.support.toFinset | w.1.1 = 3}.card = 1 := by omega
  exact ⟨hp, hmax, hcard3, hcard0, hcard_last⟩

/-- **Sharpness witness for mixed-level endpoints on `butterflyGraph 2`**: the cross-walk
`butterflyCrossWalk (fun _ ↦ false) (fun _ ↦ false)` from `(0, 00)` to `(Fin.last 2, 00)` is a
geodesic covering `2` degree-`2` vertices, yet is not maximal because `(Fin.last 2, 00)` extends
to `(1, 01)` at distance `3` from `(0, 00)`. -/
theorem butterflyGraph_two_crossWalk_not_isMaximalGeodesic_witness :
    let s : Fin 2 → Bool := fun _ ↦ false
    let p : (butterflyGraph 2).Walk (0, s) (Fin.last 2, s) := butterflyCrossWalk s s
    ((0 : Fin 3), s) ≠ (Fin.last 2, s) ∧ p.IsGeodesic ∧
      {w ∈ p.support.toFinset | (butterflyGraph 2).degree w = 2}.card = 2 ∧
      ¬ p.IsMaximalGeodesic := by
  classical
  let s : Fin 2 → Bool := fun _ ↦ false
  let p : (butterflyGraph 2).Walk (0, s) (Fin.last 2, s) := butterflyCrossWalk s s
  have huv : ((0 : Fin 3), s) ≠ (Fin.last 2, s) := fun h ↦ by
    have h1 := congrArg (fun x ↦ x.1.1) h; simp at h1
  have hp : p.IsGeodesic := isGeodesic_butterflyCrossWalk s s
  have hset : {w ∈ p.support.toFinset | (butterflyGraph 2).degree w = 2} =
      {((0 : Fin 3), s), (Fin.last 2, s)} := by
    ext w
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
      degree_butterflyGraph_eq_two_iff (r := 2) (by decide)]
    constructor
    · rintro ⟨hw_sup, hw0 | hw2⟩
      · have hw_inter : w ∈ ({x | x ∈ (butterflyCrossWalk s s).support} ∩
            {x | x.1 = 0} : Set _) := ⟨hw_sup, Fin.ext hw0⟩
        rw [support_inter_level_zero_butterflyCrossWalk s s, Set.mem_singleton_iff] at hw_inter
        exact Or.inl hw_inter
      · have hw_inter : w ∈ ({x | x ∈ (butterflyCrossWalk s s).support} ∩
            {x | x.1 = Fin.last 2} : Set _) := ⟨hw_sup, Fin.ext hw2⟩
        rw [support_inter_level_last_butterflyCrossWalk s s, Set.mem_singleton_iff] at hw_inter
        exact Or.inr hw_inter
    · rintro (rfl | rfl)
      · exact ⟨Walk.start_mem_support p, Or.inl rfl⟩
      · exact ⟨Walk.end_mem_support p, Or.inr rfl⟩
  have hcard2 : {w ∈ p.support.toFinset | (butterflyGraph 2).degree w = 2}.card = 2 := by
    rw [hset, Finset.card_pair huv]
  have hnot_max : ¬ p.IsMaximalGeodesic := by
    intro hmax
    let v' : Fin 3 × (Fin 2 → Bool) := (⟨1, by decide⟩, fun i ↦ decide (i.1 = 1))
    have hadj : (butterflyGraph 2).Adj (Fin.last 2, s) v' := by decide
    have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hmax).2.2 v' hadj
    have hbit : ((0 : Fin 3), s).2 ⟨2 - 1, by decide⟩ ≠ v'.2 ⟨2 - 1, by decide⟩ := by decide
    have h3 : 3 ≤ (butterflyGraph 2).dist (0, s) v' := by
      simpa [v'] using sub_level_add_le_dist_of_bit_last_ne (r := 2) (by decide) hbit
    have h2 : (butterflyGraph 2).dist (0, s) (Fin.last 2, s) = 2 :=
      dist_butterflyGraph_zero_last s s
    omega
  exact ⟨huv, hp, hcard2, hnot_max⟩

/-- **Sharpness witness for distinct endpoints on `butterflyGraph 2`**: the trivial walk
`Walk.nil` at `(0, 00)` has both endpoints at level `0` and is a geodesic, yet is not maximal. -/
theorem butterflyGraph_two_nil_not_isMaximalGeodesic_witness :
    let u : Fin 3 × (Fin 2 → Bool) := (0, fun _ ↦ false)
    (Walk.nil : (butterflyGraph 2).Walk u u).IsGeodesic ∧
      ¬ (Walk.nil : (butterflyGraph 2).Walk u u).IsMaximalGeodesic := by
  let u : Fin 3 × (Fin 2 → Bool) := (0, fun _ ↦ false)
  refine ⟨Walk.isGeodesic_nil, fun hmax ↦ ?_⟩
  let v' : Fin 3 × (Fin 2 → Bool) := (⟨1, by decide⟩, fun _ ↦ false)
  have hadj : (butterflyGraph 2).Adj u v' := by decide
  have hle := ((Walk.isMaximalGeodesic_iff_forall_adj (Walk.nil :
    (butterflyGraph 2).Walk u u)).mp hmax).2.2 v' hadj
  have hdist : (butterflyGraph 2).dist u v' = 1 := dist_eq_one_iff_adj.mpr hadj
  rw [hdist, dist_self] at hle; omega

end Witnesses

end Papers.arxiv_2210_12675
