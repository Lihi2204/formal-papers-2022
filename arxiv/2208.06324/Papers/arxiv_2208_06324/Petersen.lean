module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_06324.Connectivity
public import Papers.arxiv_2208_06324.PlaneFlags

/-!
# Odd Cycles, the Petersen Graph, and Three-Connected Geodetic Families

This module completes the formalization of Asaf Etgar and Nati Linial, *On the Connectivity and
Diameter of Geodetic Graphs* (`arXiv:2208.06324`), establishing:
1. Odd-cycle examples (`cycleGraph (n + 3)` and `cycleGraph (2 * k + 3)`), showing that the
   minimum-degree hypothesis `3 ≤ δ(G)` in Theorem 1.1 cannot be
   relaxed to `2`.
2. Tightness of Theorem 1.1 via the Petersen graph `SimpleGraph.generalizedPetersenGraph 5 2`:
   geodetic, `3`-regular (`minDegree = 3`), `3`-vertex-connected, not `4`-vertex-connected, with
   exact vertex connectivity `3` and diameter `2`.
3. Section 4 consequences upgrading the prime-power affine (`q ≥ 3`, diameter `5`) and projective
   (diameter `4`) flag-graph families to `3`-vertex-connectivity, together with the three known
   cubic geodetic blocks `K_4`, `GP(5, 2)`, and `Flag(PG_2(2))`.

## Main declarations

* `Papers.arxiv_2208_06324.isRegularOfDegree_cycleGraph`,
  `Papers.arxiv_2208_06324.isVertexConnected_two_cycleGraph`,
  `Papers.arxiv_2208_06324.not_isVertexConnected_three_cycleGraph`,
  `Papers.arxiv_2208_06324.vertexConnectivity_cycleGraph`,
  `Papers.arxiv_2208_06324.isGeodetic_cycleGraph_odd`,
  `Papers.arxiv_2208_06324.cycleGraph_odd_geodetic_not_threeConnected`: `2`-regularity,
  `2`-vertex-connectivity, exact vertex connectivity `2`, and geodeticity of odd cycles.
* `Papers.arxiv_2208_06324.isVertexConnected_two_petersenGraph`,
  `Papers.arxiv_2208_06324.isGeodetic_petersenGraph`,
  `Papers.arxiv_2208_06324.isRegularOfDegree_petersenGraph`,
  `Papers.arxiv_2208_06324.isVertexConnected_three_petersenGraph`,
  `Papers.arxiv_2208_06324.not_isVertexConnected_four_petersenGraph`,
  `Papers.arxiv_2208_06324.vertexConnectivity_petersenGraph`,
  `Papers.arxiv_2208_06324.petersenGraph_tightness`: geodeticity, cubic regularity, exact
  vertex connectivity `3`, diameter `2`, and tightness of the main theorem on the Petersen graph.
* `Papers.arxiv_2208_06324.isVertexConnected_three_flagGraph_affinePlane`,
  `Papers.arxiv_2208_06324.isVertexConnected_three_flagGraph_projectivePlane`,
  `Papers.arxiv_2208_06324.exists_flagGraph_affinePlane_threeConnected_minDegree_ge`,
  `Papers.arxiv_2208_06324.exists_flagGraph_projectivePlane_threeConnected_minDegree_ge`:
  `3`-vertex-connectivity of affine (`3 ≤ q`) and arbitrary projective plane flag graphs, and
  `3`-connected prime-power families of diameters `5` and `4` with arbitrarily large minimum degree.
* `Papers.arxiv_2208_06324.k4_cubic_geodetic_threeConnected`,
  `Papers.arxiv_2208_06324.fanoFlagGraph_cubic_geodetic_threeConnected`,
  `Papers.arxiv_2208_06324.three_known_cubic_geodetic_blocks`: joint characterization of the
  three known cubic geodetic blocks `K_4`, `GP(5, 2)`, and `Flag(PG_2(2))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.06324`):
* Section 1 (`main.tex:56`): `isRegularOfDegree_cycleGraph`, `isVertexConnected_two_cycleGraph`,
  `not_isVertexConnected_three_cycleGraph`, `vertexConnectivity_cycleGraph`,
  `isGeodetic_cycleGraph_odd`, `cycleGraph_odd_geodetic_not_threeConnected`.
* Section 1, Theorem 1.1 (`main.tex:96-98`, ):
  `isVertexConnected_two_petersenGraph`, `isGeodetic_petersenGraph`,
  `isRegularOfDegree_petersenGraph`, `isVertexConnected_three_petersenGraph`,
  `not_isVertexConnected_four_petersenGraph`, `vertexConnectivity_petersenGraph`,
  `petersenGraph_tightness`.
* Section 4 (`main.tex:403-410`): `isVertexConnected_three_flagGraph_affinePlane`,
  `isVertexConnected_three_flagGraph_projectivePlane`,
  `exists_flagGraph_affinePlane_threeConnected_minDegree_ge`,
  `exists_flagGraph_projectivePlane_threeConnected_minDegree_ge`,
  `k4_cubic_geodetic_threeConnected`, `fanoFlagGraph_cubic_geodetic_threeConnected`,
  `three_known_cubic_geodetic_blocks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

open SimpleGraph

private lemma vertexConnectivity_eq_of_isVertexConnected_of_degree_eq
    {V : Type*} {G : SimpleGraph V} [Nontrivial V] {d : ℕ}
    (hd_conn : G.IsVertexConnected d) (v₀ : V) [Fintype (G.neighborSet v₀)]
    (hv₀ : G.degree v₀ = d) :
    G.vertexConnectivity = d ∧ ¬ G.IsVertexConnected (d + 1) := by
  have hle : G.vertexConnectivity ≤ d := by
    calc G.vertexConnectivity
        ≤ G.edgeConnectivity := vertexConnectivity_le_edgeConnectivity
      _ ≤ G.degree v₀ := G.edgeConnectivity_le_degree v₀
      _ = d := by exact_mod_cast hv₀
  have hge : (d : ℕ∞) ≤ G.vertexConnectivity :=
    (G.isVertexConnected_iff_le_vertexConnectivity d).mp hd_conn
  have hvc : G.vertexConnectivity = d := le_antisymm hle hge
  refine ⟨hvc, fun hsucc ↦ ?_⟩
  have hle' : ((d + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
    (G.isVertexConnected_iff_le_vertexConnectivity (d + 1)).mp hsucc
  rw [hvc] at hle'
  have hnat : d + 1 ≤ d := by exact_mod_cast hle'
  omega

private lemma mem_of_walk_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hstep : ∀ {a b : V}, a ∈ S → G.Adj a b → b ∈ S) {x z : V} (r : G.Walk x z)
    (hx : x ∈ S) : z ∈ S := by
  induction r with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hstep hx hadj)

/-! ### 1. Odd Cycles as 2-Regular Geodetic Examples -/

section OddCycles

/-- Every cycle graph `cycleGraph (n + 3)` on `n + 3` vertices is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph (n : ℕ) :
    (cycleGraph (n + 3)).IsRegularOfDegree 2 := by
  intro v
  exact cycleGraph_degree_three_le

/-- Every cycle graph `cycleGraph (n + 3)` on `n + 3` vertices is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph (n : ℕ) :
    (cycleGraph (n + 3)).IsVertexConnected 2 := by
  have hcyc := (cycleGraph.isCycle_cycle (n := n)).isVertexConnected_two_toSubgraph
  have hmem : ∀ u : Fin (n + 3), u ∈ (cycleGraph.cycle n).toSubgraph.verts :=
    fun u ↦ (cycleGraph.cycle n).mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle u)
  let e := Equiv.subtypeUnivEquiv hmem
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · have hcard := hcyc.add_one_le_card
    rw [ENat.card_congr e] at hcard
    exact hcard
  · exact (hcyc.isVertexReachable ⟨u, hmem u⟩ ⟨v, hmem v⟩).map
      (cycleGraph.cycle n).toSubgraph.hom Subtype.coe_injective

/-- Every cycle graph `cycleGraph (n + 3)` on `n + 3` vertices has exact vertex connectivity
`2`. -/
theorem vertexConnectivity_cycleGraph (n : ℕ) :
    (cycleGraph (n + 3)).vertexConnectivity = 2 := by
  have : Nontrivial (Fin (n + 3)) := ⟨⟨0, 1, by simp⟩⟩
  exact (vertexConnectivity_eq_of_isVertexConnected_of_degree_eq
    (isVertexConnected_two_cycleGraph n) 0 (isRegularOfDegree_cycleGraph n 0)).1

/-- No cycle graph `cycleGraph (n + 3)` on `n + 3` vertices is `3`-vertex-connected. -/
theorem not_isVertexConnected_three_cycleGraph (n : ℕ) :
    ¬ (cycleGraph (n + 3)).IsVertexConnected 3 := by
  have : Nontrivial (Fin (n + 3)) := ⟨⟨0, 1, by simp⟩⟩
  exact (vertexConnectivity_eq_of_isVertexConnected_of_degree_eq
    (isVertexConnected_two_cycleGraph n) 0 (isRegularOfDegree_cycleGraph n 0)).2

/-- Every odd cycle graph `cycleGraph (2 * k + 3)` is geodetic. -/
theorem isGeodetic_cycleGraph_odd (k : ℕ) : (cycleGraph (2 * k + 3)).IsGeodetic := by
  classical
  have hconn : (cycleGraph (2 * k + 3)).Connected := connected_cycleGraph_add_one
  by_contra hnot
  obtain ⟨x, c, _, _, _, _, hc, heven, -, -⟩ :=
    (not_isGeodetic_iff_exists_evenCycle hconn).mp hnot
  have hadj_mem : ∀ {a b : Fin (2 * k + 3)},
      a ∈ c.support → (cycleGraph (2 * k + 3)).Adj a b → b ∈ c.support := by
    intro a b ha hab
    have hnc_sub : (c.toSubgraph.neighborSet a).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two ha
    have hnc_G : ((cycleGraph (2 * k + 3)).neighborSet a).ncard = 2 := by
      rw [ncard_neighborSet, cycleGraph_degree_three_le]
    have hsub : c.toSubgraph.neighborSet a ⊆ (cycleGraph (2 * k + 3)).neighborSet a :=
      fun z hz ↦ c.toSubgraph.adj_sub hz
    have heq : c.toSubgraph.neighborSet a = (cycleGraph (2 * k + 3)).neighborSet a :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hb_mem : b ∈ c.toSubgraph.neighborSet a := by
      rw [heq]; exact hab
    exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hb_mem.symm)
  have hall : ∀ z : Fin (2 * k + 3), z ∈ c.support := fun z ↦
    (hconn x z).elim fun w ↦
      mem_of_walk_of_adj (S := {v | v ∈ c.support}) (fun h ↦ hadj_mem h) w c.start_mem_support
  have htail_mem : ∀ z : Fin (2 * k + 3), z ∈ c.support.tail := by
    intro z
    cases hc_eq : c with
    | nil => exact (hc.not_nil (hc_eq ▸ Walk.Nil.nil)).elim
    | @cons _ y _ hadj rest =>
      rcases eq_or_ne z x with rfl | hzx
      · rw [Walk.support_cons, List.tail_cons]
        exact rest.end_mem_support
      · have hz_supp : z ∈ (Walk.cons hadj rest).support := hc_eq ▸ hall z
        rw [Walk.support_cons, List.mem_cons] at hz_supp
        rw [Walk.support_cons, List.tail_cons]
        exact hz_supp.resolve_left hzx
  have hfin : c.support.tail.toFinset = Finset.univ := by
    ext z; simp [htail_mem z]
  have hcard : c.length = 2 * k + 3 := by
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]; omega
    rw [← hlen, ← List.toFinset_card_of_nodup hc.support_nodup, hfin, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard] at heven
  obtain ⟨m, hm⟩ := heven
  omega

/-- Each odd cycle `cycleGraph (2 * k + 3)` is geodetic, `2`-regular, and `2`-vertex-connected,
yet not `3`-vertex-connected (with vertex connectivity `2`), showing that the minimum-degree
condition `3 ≤ δ(G)` in the 3-connectivity theorem for 2-connected geodetic graphs cannot be
relaxed to `2`. -/
theorem cycleGraph_odd_geodetic_not_threeConnected (k : ℕ) :
    (cycleGraph (2 * k + 3)).IsGeodetic ∧
      (cycleGraph (2 * k + 3)).IsRegularOfDegree 2 ∧
      (cycleGraph (2 * k + 3)).IsVertexConnected 2 ∧
      ¬ (cycleGraph (2 * k + 3)).IsVertexConnected 3 ∧
      (cycleGraph (2 * k + 3)).vertexConnectivity = 2 :=
  ⟨isGeodetic_cycleGraph_odd k,
    isRegularOfDegree_cycleGraph (2 * k),
    isVertexConnected_two_cycleGraph (2 * k),
    not_isVertexConnected_three_cycleGraph (2 * k),
    vertexConnectivity_cycleGraph (2 * k)⟩

end OddCycles

/-! ### 2. Petersen Graph `GP(5, 2)` and Tightness of the Main Theorem -/

section PetersenGraph

private def petersenWalkAvoidInlZero :
    (generalizedPetersenGraph 5 2).Walk (.inl 4) (.inr 4) :=
  .cons (v := .inl 3) (by decide) <|
    .cons (v := .inl 2) (by decide) <|
      .cons (v := .inl 1) (by decide) <|
        .cons (v := .inr 1) (by decide) <|
          .cons (v := .inr 3) (by decide) <|
            .cons (v := .inr 0) (by decide) <|
              .cons (v := .inr 2) (by decide) <|
                .cons (v := .inr 4) (by decide) .nil

private lemma petersenWalkAvoidInlZero_support :
    petersenWalkAvoidInlZero.support =
      [.inl 4, .inl 3, .inl 2, .inl 1, .inr 1, .inr 3, .inr 0, .inr 2, .inr 4] :=
  rfl

private def petersenWalkAvoidInrZero :
    (generalizedPetersenGraph 5 2).Walk (.inr 2) (.inl 2) :=
  .cons (v := .inr 4) (by decide) <|
    .cons (v := .inr 1) (by decide) <|
      .cons (v := .inr 3) (by decide) <|
        .cons (v := .inl 3) (by decide) <|
          .cons (v := .inl 4) (by decide) <|
            .cons (v := .inl 0) (by decide) <|
              .cons (v := .inl 1) (by decide) <|
                .cons (v := .inl 2) (by decide) .nil

private lemma petersenWalkAvoidInrZero_support :
    petersenWalkAvoidInrZero.support =
      [.inr 2, .inr 4, .inr 1, .inr 3, .inl 3, .inl 4, .inl 0, .inl 1, .inl 2] :=
  rfl

private lemma not_isCutVertex_of_avoiding_walk {V : Type*} {G : SimpleGraph V}
    {x a b : V} (p : G.Walk a b) (hx : x ∉ p.support)
    (hall : ∀ w : V, w ≠ x → w ∈ p.support) : ¬ G.IsCutVertex x := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, hux, hwx, -, hsupp⟩
  have hu := hall u hux
  have hw := hall w hwx
  let q : G.Walk u w := (p.takeUntil u hu).reverse.append (p.takeUntil w hw)
  have hmem := hsupp q
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
  exact hmem.elim (fun h ↦ hx (p.support_takeUntil_subset_support hu h))
    (fun h ↦ hx (p.support_takeUntil_subset_support hw h))

private lemma not_isCutVertex_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x : V} (hx : ¬ G.IsCutVertex x) : ¬ H.IsCutVertex (e x) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
  rintro ⟨u, w, hux, hwx, hreach, hall⟩
  refine hx ⟨e.symm u, e.symm w, fun h ↦ hux (by simpa using congrArg e h),
    fun h ↦ hwx (by simpa using congrArg e h), hreach.map e.symm.toHom, fun p ↦ ?_⟩
  have hmem := hall ((p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply w))
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  obtain ⟨z, hz, hzx⟩ := hmem
  exact e.injective hzx ▸ hz

/-- The Petersen graph `generalizedPetersenGraph 5 2` is `2`-vertex-connected. -/
theorem isVertexConnected_two_petersenGraph :
    (generalizedPetersenGraph 5 2).IsVertexConnected 2 := by
  refine isVertexConnected_two_iff.mpr ⟨?_, connected_generalizedPetersenGraph (by decide), ?_⟩
  · rw [ENat.card_eq_coe_natCard, card_generalizedPetersenVertex (by decide)]
    norm_num
  · have h_inl0 : ¬ (generalizedPetersenGraph 5 2).IsCutVertex (.inl 0) :=
      not_isCutVertex_of_avoiding_walk petersenWalkAvoidInlZero
        (by rw [petersenWalkAvoidInlZero_support]; decide)
        (by rw [petersenWalkAvoidInlZero_support]; decide)
    have h_inr0 : ¬ (generalizedPetersenGraph 5 2).IsCutVertex (.inr 0) :=
      not_isCutVertex_of_avoiding_walk petersenWalkAvoidInrZero
        (by rw [petersenWalkAvoidInrZero_support]; decide)
        (by rw [petersenWalkAvoidInrZero_support]; decide)
    rintro (i | i)
    · simpa using not_isCutVertex_iso (gpShift 5 2 i) h_inl0
    · simpa using not_isCutVertex_iso (gpShift 5 2 i) h_inr0

private lemma petersen_unique_common_neighbor_inl (v : ZMod 5 ⊕ ZMod 5)
    (hne : .inl 0 ≠ v) (hnadj : ¬ (generalizedPetersenGraph 5 2).Adj (.inl 0) v) :
    ∃! w : ZMod 5 ⊕ ZMod 5,
      (generalizedPetersenGraph 5 2).Adj (.inl 0) w ∧
      (generalizedPetersenGraph 5 2).Adj w v := by
  rcases v with j | j <;> fin_cases j
  · exact (hne rfl).elim
  · exact (hnadj (by decide)).elim
  · refine ⟨.inl 1, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inl 4, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · exact (hnadj (by decide)).elim
  · exact (hnadj (by decide)).elim
  · refine ⟨.inl 1, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inr 0, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inr 0, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inl 4, by decide, fun w hw ↦ ?_⟩; revert w hw; decide

private lemma petersen_unique_common_neighbor_inr (v : ZMod 5 ⊕ ZMod 5)
    (hne : .inr 0 ≠ v) (hnadj : ¬ (generalizedPetersenGraph 5 2).Adj (.inr 0) v) :
    ∃! w : ZMod 5 ⊕ ZMod 5,
      (generalizedPetersenGraph 5 2).Adj (.inr 0) w ∧
      (generalizedPetersenGraph 5 2).Adj w v := by
  rcases v with j | j <;> fin_cases j
  · exact (hnadj (by decide)).elim
  · refine ⟨.inl 0, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inr 2, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inr 3, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · refine ⟨.inl 0, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · exact (hne rfl).elim
  · refine ⟨.inr 3, by decide, fun w hw ↦ ?_⟩; revert w hw; decide
  · exact (hnadj (by decide)).elim
  · exact (hnadj (by decide)).elim
  · refine ⟨.inr 2, by decide, fun w hw ↦ ?_⟩; revert w hw; decide

private lemma existsUnique_geodesic_petersen_zero
    {u : ZMod 5 ⊕ ZMod 5} (hu : u = .inl 0 ∨ u = .inr 0) (v : ZMod 5 ⊕ ZMod 5) :
    ∃! p : (generalizedPetersenGraph 5 2).Walk u v, p.IsGeodesic := by
  let G := generalizedPetersenGraph 5 2
  have hconn : G.Connected := connected_generalizedPetersenGraph (by decide)
  have htop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hd_le : G.dist u v ≤ 2 :=
    (dist_le_diam htop).trans_eq diam_generalizedPetersenGraph_five_two
  rcases show G.dist u v = 0 ∨ G.dist u v = 1 ∨ G.dist u v = 2 by omega with hd | hd | hd
  · obtain rfl : u = v := hconn.dist_eq_zero_iff.mp hd
    refine ⟨Walk.nil, ?_, fun p hp ↦ ?_⟩
    · dsimp only; rw [Walk.isGeodesic_iff]; simp
    · have h0 : p.length = 0 := by simpa [hd] using Walk.isGeodesic_iff.mp hp
      exact (Walk.length_eq_zero_iff.mp h0).eq_nil
  · have hadj : G.Adj u v := G.dist_eq_one_iff_adj.mp hd
    refine ⟨Walk.cons hadj Walk.nil, ?_, fun p hp ↦ ?_⟩
    · dsimp only; rw [Walk.isGeodesic_iff, Walk.length_cons, Walk.length_nil, hd]
    · have h1 : p.length = 1 := hd ▸ Walk.isGeodesic_iff.mp hp
      cases p with
      | nil => simp at h1
      | cons h p' =>
        simp only [Walk.length_cons, Nat.add_eq_right] at h1
        cases p' with
        | nil => rfl
        | cons _ _ => simp at h1
  · have hne : u ≠ v := fun h ↦ by subst h; simp at hd
    have hnadj : ¬ G.Adj u v := fun h ↦ by rw [G.dist_eq_one_iff_adj.mpr h] at hd; omega
    have huniq : ∃! w, G.Adj u w ∧ G.Adj w v := by
      rcases hu with rfl | rfl
      · exact petersen_unique_common_neighbor_inl v hne hnadj
      · exact petersen_unique_common_neighbor_inr v hne hnadj
    obtain ⟨w, ⟨h₁, h₂⟩, hw_uniq⟩ := huniq
    refine ⟨Walk.cons h₁ (Walk.cons h₂ Walk.nil), ?_, fun p hp ↦ ?_⟩
    · dsimp only
      rw [Walk.isGeodesic_iff, Walk.length_cons, Walk.length_cons, Walk.length_nil, hd]
    · have h2 : p.length = 2 := (Walk.isGeodesic_iff.mp hp).trans hd
      cases p with
      | nil => simp at h2
      | cons ha₁ q =>
        cases q with
        | nil => simp at h2
        | cons ha₂ r =>
          cases r with
          | nil =>
            rename_i w'
            have heq : w' = w := hw_uniq w' ⟨ha₁, ha₂⟩
            subst heq
            rfl
          | cons _ _ => simp at h2

private lemma existsUnique_geodesic_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u₀ v₀ : V} (h : ∃! p : G.Walk u₀ v₀, p.IsGeodesic) :
    ∃! q : H.Walk (e u₀) (e v₀), q.IsGeodesic := by
  obtain ⟨p, hp, hp_uniq⟩ := h
  refine ⟨p.map e.toHom, ?_, fun q hq ↦ ?_⟩
  · dsimp only
    rw [Walk.isGeodesic_iff, Walk.length_map, e.dist_eq]
    exact hp
  · have hq' : ((q.map e.symm.toHom).copy (e.symm_apply_apply u₀)
        (e.symm_apply_apply v₀)).IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_copy, Walk.length_map, ← e.dist_eq]
      exact hq
    have hmap := congrArg (Walk.map e.toHom) (hp_uniq _ hq')
    apply Walk.ext_support
    have hsupp := congrArg Walk.support hmap
    rw [Walk.support_map, Walk.support_copy, Walk.support_map, List.map_map] at hsupp
    have hfn : ((⇑e.toHom) ∘ (⇑e.symm.toHom)) = id := funext e.apply_symm_apply
    rw [hfn, List.map_id] at hsupp
    exact hsupp

/-- The Petersen graph `generalizedPetersenGraph 5 2` is geodetic. -/
theorem isGeodetic_petersenGraph : (generalizedPetersenGraph 5 2).IsGeodetic := by
  refine ⟨connected_generalizedPetersenGraph (by decide), fun u v ↦ ?_⟩
  rcases u with i | i
  · have hu : gpShift 5 2 i (.inl 0) = .inl i := by simp
    have hv : gpShift 5 2 i ((gpShift 5 2 i).symm v) = v := (gpShift 5 2 i).apply_symm_apply v
    have h := existsUnique_geodesic_map_iso (gpShift 5 2 i)
      (existsUnique_geodesic_petersen_zero (u := .inl 0) (Or.inl rfl) ((gpShift 5 2 i).symm v))
    rwa [hu, hv] at h
  · have hu : gpShift 5 2 i (.inr 0) = .inr i := by simp
    have hv : gpShift 5 2 i ((gpShift 5 2 i).symm v) = v := (gpShift 5 2 i).apply_symm_apply v
    have h := existsUnique_geodesic_map_iso (gpShift 5 2 i)
      (existsUnique_geodesic_petersen_zero (u := .inr 0) (Or.inr rfl) ((gpShift 5 2 i).symm v))
    rwa [hu, hv] at h

/-- The Petersen graph `generalizedPetersenGraph 5 2` is `3`-regular (cubic). -/
theorem isRegularOfDegree_petersenGraph :
    (generalizedPetersenGraph 5 2).IsRegularOfDegree 3 :=
  isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)

/-- The Petersen graph `generalizedPetersenGraph 5 2` is `3`-vertex-connected. -/
theorem isVertexConnected_three_petersenGraph :
    (generalizedPetersenGraph 5 2).IsVertexConnected 3 :=
  isVertexConnected_three_of_isVertexConnected_two_of_degree
    isVertexConnected_two_petersenGraph
    isGeodetic_petersenGraph
    fun v ↦ (isRegularOfDegree_petersenGraph v).ge

/-- The Petersen graph `generalizedPetersenGraph 5 2` has exact vertex connectivity `3`. -/
theorem vertexConnectivity_petersenGraph :
    (generalizedPetersenGraph 5 2).vertexConnectivity = 3 :=
  (vertexConnectivity_eq_of_isVertexConnected_of_degree_eq
    isVertexConnected_three_petersenGraph (.inl 0) (isRegularOfDegree_petersenGraph (.inl 0))).1

/-- The Petersen graph `generalizedPetersenGraph 5 2` is not `4`-vertex-connected. -/
theorem not_isVertexConnected_four_petersenGraph :
    ¬ (generalizedPetersenGraph 5 2).IsVertexConnected 4 :=
  (vertexConnectivity_eq_of_isVertexConnected_of_degree_eq
    isVertexConnected_three_petersenGraph (.inl 0) (isRegularOfDegree_petersenGraph (.inl 0))).2

/-- Tightness of the 3-connectivity theorem for 2-connected geodetic graphs via the Petersen
graph `generalizedPetersenGraph 5 2`: it has `10` vertices, is geodetic, is `3`-regular with
minimum degree `3`, is `3`-vertex-connected, is not `4`-vertex-connected, has exact vertex
connectivity `3`, and has diameter `2`. -/
theorem petersenGraph_tightness :
    Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 ∧
      (generalizedPetersenGraph 5 2).IsGeodetic ∧
      (generalizedPetersenGraph 5 2).IsRegularOfDegree 3 ∧
      (generalizedPetersenGraph 5 2).minDegree = 3 ∧
      (generalizedPetersenGraph 5 2).IsVertexConnected 3 ∧
      ¬ (generalizedPetersenGraph 5 2).IsVertexConnected 4 ∧
      (generalizedPetersenGraph 5 2).vertexConnectivity = 3 ∧
      (generalizedPetersenGraph 5 2).diam = 2 :=
  ⟨Nat.card_eq_fintype_card.symm.trans (card_generalizedPetersenVertex (by decide)),
    isGeodetic_petersenGraph,
    isRegularOfDegree_petersenGraph,
    isRegularOfDegree_petersenGraph.minDegree_eq,
    isVertexConnected_three_petersenGraph,
    not_isVertexConnected_four_petersenGraph,
    vertexConnectivity_petersenGraph,
    diam_generalizedPetersenGraph_five_two⟩

end PetersenGraph

/-! ### 3. Three-Connected Flag-Graph Families and Three Known Cubic Geodetic Blocks -/

section ThreeConnectedFamilies

/-- For any affine plane `(P, L)` of finite order `q ≥ 3`, `flagGraph P L` is
`3`-vertex-connected. -/
theorem isVertexConnected_three_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite (Configuration.Direction P L)]
    (hq : 3 ≤ Configuration.AffinePlane.order P L) :
    (flagGraph P L).IsVertexConnected 3 :=
  isVertexConnected_three_of_isVertexConnected_two
    isVertexConnected_two_flagGraph_affinePlane
    isGeodetic_flagGraph_affinePlane
    (three_le_encard_neighborSet_flagGraph_affinePlane hq)

/-- For any (finite or infinite) projective plane `(P, L)`, `flagGraph P L` is
`3`-vertex-connected. -/
theorem isVertexConnected_three_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (flagGraph P L).IsVertexConnected 3 :=
  isVertexConnected_three_of_isVertexConnected_two
    isVertexConnected_two_flagGraph_projectivePlane
    isGeodetic_flagGraph_projectivePlane
    three_le_encard_neighborSet_flagGraph_projectivePlane

/-- For every threshold `m : ℕ`, there exists a finite `3`-vertex-connected geodetic graph of
diameter `5` whose vertices all have degree at least `max m 3`. -/
theorem exists_flagGraph_affinePlane_threeConnected_minDegree_ge (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.IsGeodetic ∧ G.IsVertexConnected 3 ∧ G.diam = 5 ∧ ∀ v : V, max m 3 ≤ G.degree v := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max m 3)
  obtain ⟨P, L, hMem, hFinP, hFinL, hFinV, hAff, hLF, hOrd, _, hgeo, _, hdiam, hdegP, hdegF, _⟩ :=
    exists_flagGraph_affinePlane_of_isPrimePow hp.isPrimePow
  have : Finite (Configuration.Direction P L) :=
    Finite.of_surjective (Configuration.directionOf (P := P) (L := L))
      Configuration.directionOf_surjective
  refine ⟨FlagVertex P L, hFinV, flagGraph P L, hLF, hgeo,
    isVertexConnected_three_flagGraph_affinePlane (hOrd ▸ le_trans (le_max_right m 3) hpm),
    hdiam, ?_⟩
  rintro (p₀ | f)
  · rw [hdegP p₀]; omega
  · rw [hdegF f]; exact hpm

/-- For every threshold `m : ℕ`, there exists a finite regular `3`-vertex-connected geodetic graph
of diameter `4` and degree at least `max m 3`. -/
theorem exists_flagGraph_projectivePlane_threeConnected_minDegree_ge (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite) (d : ℕ),
      max m 3 ≤ d ∧ G.IsRegularOfDegree d ∧ G.IsGeodetic ∧ G.IsVertexConnected 3 ∧ G.diam = 4 := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max m 3)
  obtain ⟨D, inst, _, _, _, hreg, _, _, _, hgeo, hdiam⟩ :=
    exists_flagGraph_projectivePlane_of_isPrimePow hp.isPrimePow
  exact ⟨FlagVertex (ZMod (p ^ 2 + p + 1)) (Configuration.CyclicLine (p ^ 2 + p + 1) D),
    inferInstance, flagGraph _ _, inferInstance, p + 1, by omega, hreg, hgeo,
    isVertexConnected_three_flagGraph_projectivePlane, hdiam⟩

/-- The complete graph `K_4` (`⊤ : SimpleGraph (Fin 4)`) has `4` vertices, is geodetic and
`3`-regular, is `3`-vertex-connected, is not `4`-vertex-connected, has exact vertex connectivity
`3`, and has diameter `1`. -/
theorem k4_cubic_geodetic_threeConnected :
    Fintype.card (Fin 4) = 4 ∧
      (⊤ : SimpleGraph (Fin 4)).IsGeodetic ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 4 ∧
      (⊤ : SimpleGraph (Fin 4)).vertexConnectivity = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).diam = 1 := by
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hcardE : ENat.card (Fin 4) = 4 := by
    rw [ENat.card_eq_coe_fintype_card, hcard]
    norm_num
  refine ⟨hcard, isGeodetic_top, ?_, ?_, ?_, ?_, diam_top⟩
  · simpa [hcard] using (IsRegularOfDegree.top (V := Fin 4))
  · rw [isVertexConnected_top_iff, hcardE]
    norm_num
  · rw [isVertexConnected_top_iff, hcardE]
    norm_num
  · rw [vertexConnectivity_top, hcardE]
    decide

/-- The Fano plane flag graph `Flag(PG_2(2))` (`flagGraph (ZMod 7) Configuration.FanoCyclicLine`)
has `28` vertices, is geodetic and `3`-regular, is `3`-vertex-connected, is not
`4`-vertex-connected, has exact vertex connectivity `3`, and has diameter `4`. -/
theorem fanoFlagGraph_cubic_geodetic_threeConnected :
    Fintype.card (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) = 28 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsGeodetic ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsRegularOfDegree 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 3 ∧
      ¬ (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 4 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).vertexConnectivity = 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).diam = 4 := by
  obtain ⟨hcard, hreg, _, hgeo, _, hdiam⟩ := fanoCyclic_flagGraph_cubic_geodetic_and_diam
  have h3 : (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 3 :=
    isVertexConnected_three_flagGraph_projectivePlane
  have : Nontrivial (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) :=
    ⟨⟨.inl 0, .inl 1, by decide⟩⟩
  have hvc := vertexConnectivity_eq_of_isVertexConnected_of_degree_eq h3 (.inl 0) (hreg (.inl 0))
  exact ⟨hcard, hgeo, hreg, h3, hvc.2, hvc.1, hdiam⟩

/-- Joint witness theorem for the three known cubic geodetic blocks `K_4`, `GP(5, 2)`, and
`Flag(PG_2(2))`: they have `4`, `10`, and `28` vertices respectively, diameters `1`, `2`, and `4`,
are all geodetic and `3`-regular, and each has exact vertex connectivity `3`. -/
theorem three_known_cubic_geodetic_blocks :
    (Fintype.card (Fin 4) = 4 ∧
      (⊤ : SimpleGraph (Fin 4)).IsGeodetic ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 4 ∧
      (⊤ : SimpleGraph (Fin 4)).vertexConnectivity = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).diam = 1) ∧
    (Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 ∧
      (generalizedPetersenGraph 5 2).IsGeodetic ∧
      (generalizedPetersenGraph 5 2).IsRegularOfDegree 3 ∧
      (generalizedPetersenGraph 5 2).IsVertexConnected 3 ∧
      ¬ (generalizedPetersenGraph 5 2).IsVertexConnected 4 ∧
      (generalizedPetersenGraph 5 2).vertexConnectivity = 3 ∧
      (generalizedPetersenGraph 5 2).diam = 2) ∧
    (Fintype.card (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) = 28 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsGeodetic ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsRegularOfDegree 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 3 ∧
      ¬ (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 4 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).vertexConnectivity = 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).diam = 4) := by
  obtain ⟨hc, hg, hr, _, h3, hn4, hv, hd⟩ := petersenGraph_tightness
  exact ⟨k4_cubic_geodetic_threeConnected, ⟨hc, hg, hr, h3, hn4, hv, hd⟩,
    fanoFlagGraph_cubic_geodetic_threeConnected⟩

end ThreeConnectedFamilies

end Papers.arxiv_2208_06324

end
