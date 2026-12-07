module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Path Eccentricity, Central Paths, Longest Paths, and Component Lower-Bound Certificates

This module formalizes the foundational definitions and results from Section 1 of Gómez and
Gutiérrez, *Path eccentricity of graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Vertex-to-set distance**: `distToSet`, `distToSet_def`, `distToSet_le_of_mem`,
  `exists_mem_dist_eq_distToSet`, `le_distToSet_iff`, `distToSet_le_iff`,
  `distToSet_eq_zero_of_mem`, `distToSet_eq_zero_iff`, `distToSet_le_dist_add_distToSet`,
  `coe_distToSet_eq_edistToSet`, `iso_distToSet_image_eq`, `exists_shortest_path_to_set`.
- **Walk vertex sets and walk eccentricity**: `walkVertSet`, `mem_walkVertSet`,
  `walkVertSet_nonempty`, `ncard_walkVertSet_of_isPath`, `walkEccent`, `walkEccent_def`,
  `distToSet_le_walkEccent`, `exists_distToSet_eq_walkEccent`, `walkEccent_le_iff`,
  `walkEccent_le_iff_exists_mem`, `walkEccent_eq_zero_iff_isHamiltonian`, `walkEccent_nil`,
  `walkEccent_anti_support`, `walkEccent_reverse`, `walkEccent_le_iff_isDistDominatingSet`,
  `walkEccent_le_one_iff_isDominatingSet`, `iso_walkEccent_eq`.
- **Path eccentricity, $\ell$-dominating paths, central paths, and longest paths**:
  `pathEccent`, `pathEccent_def`, `pathEccent_le_walkEccent`,
  `exists_isPath_walkEccent_eq_pathEccent`, `le_pathEccent_iff`, `pathEccent_le_iff`,
  `iso_pathEccent_eq`, `coe_pathEccent_le_radius`, `pathEccent_eq_zero_iff`,
  `IsDominatingPath`, `exists_isDominatingPath_iff_pathEccent_le`, `IsCentralPath`,
  `exists_isCentralPath`, `isCentralPath_iff_walkEccent_le`, `IsLongestPath`,
  `exists_isLongestPath`, `IsLongestPath.isHamiltonian_of_exists_isHamiltonian`,
  `HasCentralLongestPaths`, `hasCentralLongestPaths_of_exists_isHamiltonian`,
  `hasCentralLongestPaths_of_isHamiltonian`.
- **Component lower-bound certificate**: `compEccent`, `compEccent_def`, `distToSet_le_compEccent`,
  `exists_mem_compEccent_eq`, `le_compEccent_iff`, `ncard_hitComponents_le_ncard_inter_add_one`,
  `ncard_hitComponents_le_ncard_add_one`, `exists_disjoint_compEccent_le_walkEccent`,
  `prop_certificate`, `le_pathEccent_of_forall_compEccent`.
- **Benchmark evaluations**: `pathEccent_pathGraph_three`, `hasCentralLongestPaths_pathGraph_three`,
  `pathEccent_claw`.

## Source correspondence

- `intro.tex` lines 6–7 ($d_G(u, S)$): `distToSet`.
- `intro.tex` lines 38–46 ($\mathrm{ecc}_G(P)$, central paths, Hamiltonian characterization):
  `walkEccent`, `IsCentralPath`, `walkEccent_eq_zero_iff_isHamiltonian`, `pathEccent_eq_zero_iff`.
- `intro.tex` lines 60–69 ($\mathrm{pe}(G)$ and $\ell$-dominating paths):
  `pathEccent`, `IsDominatingPath`, `exists_isDominatingPath_iff_pathEccent_le`.
- `intro.tex` lines 121–123 ($\mathrm{pe}(G) \le \mathrm{rad}(G)$): `coe_pathEccent_le_radius`.
- `intro.tex` lines 173–193: `compEccent`,
  `exists_disjoint_compEccent_le_walkEccent`, `prop_certificate`,
  `le_pathEccent_of_forall_compEccent`.
- `longest.tex` lines 12–14: `IsLongestPath`, `HasCentralLongestPaths`,
  `hasCentralLongestPaths_of_exists_isHamiltonian`, `hasCentralLongestPaths_of_isHamiltonian`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 1. Vertex-to-Set Distance and Shortest Paths to a Vertex Set -/

section DistToSet

variable {V W : Type*}

/-- The $\mathbb{N}$-valued graph distance $d_G(u, S) = \min \{ d_G(u, v) : v \in S \}$ from a
vertex `u` to a vertex subset `S` in `G`. -/
@[expose] noncomputable def distToSet (G : SimpleGraph V) (u : V) (S : Set V) : ℕ :=
  sInf ((G.dist u) '' S)

/-- Definitional expansion of `distToSet`. -/
theorem distToSet_def (G : SimpleGraph V) (u : V) (S : Set V) :
    distToSet G u S = sInf ((G.dist u) '' S) := rfl

/-- Upper bound on `distToSet G u S` witnessed by a member `v ∈ S`. -/
theorem distToSet_le_of_mem {G : SimpleGraph V} {u v : V} {S : Set V} (hv : v ∈ S) :
    distToSet G u S ≤ G.dist u v :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- When `S` is nonempty, the minimum in `distToSet G u S` is attained at some vertex `v ∈ S`. -/
theorem exists_mem_dist_eq_distToSet {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) (u : V) :
    ∃ v ∈ S, G.dist u v = distToSet G u S := by
  have hmem := Nat.sInf_mem (hS.image (G.dist u))
  rcases hmem with ⟨v, hv, hdist⟩
  exact ⟨v, hv, hdist⟩

/-- Lower-bound characterization of `distToSet G u S` for nonempty `S`. -/
@[simp, grind =]
theorem le_distToSet_iff {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {u : V} {k : ℕ} :
    k ≤ distToSet G u S ↔ ∀ v ∈ S, k ≤ G.dist u v := by
  constructor
  · intro hk v hv
    exact hk.trans (distToSet_le_of_mem hv)
  · intro hall
    obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
    exact hdist ▸ hall v hv

/-- Upper-bound characterization of `distToSet G u S` for nonempty `S`. -/
theorem distToSet_le_iff {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {u : V} {k : ℕ} :
    distToSet G u S ≤ k ↔ ∃ v ∈ S, G.dist u v ≤ k := by
  constructor
  · intro hk
    obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
    exact ⟨v, hv, hdist.le.trans hk⟩
  · rintro ⟨v, hv, hvk⟩
    exact (distToSet_le_of_mem hv).trans hvk

/-- Every vertex in `S` has distance zero to `S`. -/
theorem distToSet_eq_zero_of_mem {G : SimpleGraph V} {u : V} {S : Set V} (hu : u ∈ S) :
    distToSet G u S = 0 :=
  Nat.eq_zero_of_le_zero ((distToSet_le_of_mem hu).trans (by simp))

/-- In a connected graph, a vertex has distance zero to a nonempty set `S` if and only if it
belongs to `S`. -/
theorem distToSet_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    (hS : S.Nonempty) {u : V} :
    distToSet G u S = 0 ↔ u ∈ S := by
  refine ⟨fun h0 ↦ ?_, distToSet_eq_zero_of_mem⟩
  obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
  have huv : u = v := (hconn.dist_eq_zero_iff).mp (hdist.trans h0)
  exact huv ▸ hv

/-- Monotonicity (antitonicity) of `distToSet` with respect to set inclusion on nonempty sets. -/
theorem distToSet_anti {G : SimpleGraph V} {S T : Set V} (hS : S.Nonempty) (hST : S ⊆ T) (u : V) :
    distToSet G u T ≤ distToSet G u S := by
  obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
  exact hdist ▸ distToSet_le_of_mem (hST hv)

/-- Triangle inequality for vertex-to-set distance in a connected graph. -/
theorem distToSet_le_dist_add_distToSet {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    (hS : S.Nonempty) (u w : V) :
    distToSet G u S ≤ G.dist u w + distToSet G w S := by
  obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS w
  calc distToSet G u S ≤ G.dist u v := distToSet_le_of_mem hv
    _ ≤ G.dist u w + G.dist w v := hconn.dist_triangle
    _ = G.dist u w + distToSet G w S := by rw [hdist]

/-- In a connected graph with `S` nonempty, the cast of `distToSet G u S` to `ℕ∞` coincides with
`SimpleGraph.edistToSet G u S`. -/
theorem coe_distToSet_eq_edistToSet {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    (hS : S.Nonempty) (u : V) :
    (distToSet G u S : ℕ∞) = G.edistToSet u S := by
  apply le_antisymm
  · rw [le_edistToSet_iff]
    intro v hv
    rw [← (hconn u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (distToSet_le_of_mem hv)
  · obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
    rw [← hdist, (hconn u v).coe_dist_eq_edist]
    exact edistToSet_le_of_mem hv

/-- Graph isomorphisms preserve `distToSet`. -/
theorem iso_distToSet_image_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V)
    (S : Set V) :
    distToSet H (e u) (e '' S) = distToSet G u S := by
  have himg : (H.dist (e u)) '' (e '' S) = (G.dist u) '' S := by
    ext d
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [SimpleGraph.dist, e.edist_eq]
  rw [distToSet, distToSet, himg]

/-- For a singleton `{v}`, `distToSet G u {v}` equals `G.dist u v`. -/
@[simp]
theorem distToSet_singleton (G : SimpleGraph V) (u v : V) :
    distToSet G u {v} = G.dist u v := by
  simp [distToSet]

/-- In a connected graph, for every vertex `u` and nonempty set `S`, there exists a shortest path
`Q` from `u` to some `v ∈ S` of length `distToSet G u S` that meets `S` only at its terminal
endpoint `v`. -/
theorem exists_shortest_path_to_set {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty)
    (hconn : G.Connected) (u : V) :
    ∃ v ∈ S, ∃ Q : G.Walk u v, Q.IsPath ∧ Q.length = distToSet G u S ∧
      ∀ w ∈ Q.support, w ∈ S → w = v := by
  classical
  obtain ⟨v, hv, hdist⟩ := exists_mem_dist_eq_distToSet hS u
  obtain ⟨W, hWlen⟩ := hconn.exists_walk_length_eq_dist u v
  let Q : G.Walk u v := W.bypass
  have hQpath : Q.IsPath := W.bypass_isPath
  have hQlen : Q.length = distToSet G u S := by
    apply le_antisymm
    · exact W.length_bypass_le_length.trans (hWlen.trans hdist).le
    · exact hdist ▸ G.dist_le Q
  refine ⟨v, hv, Q, hQpath, hQlen, fun w hwQ hwS ↦ ?_⟩
  by_contra hwv
  have hlt : (Q.takeUntil w hwQ).length < Q.length := Walk.length_takeUntil_lt_length hwQ hwv
  have hle : distToSet G u S ≤ (Q.takeUntil w hwQ).length :=
    (distToSet_le_of_mem hwS).trans (G.dist_le (Q.takeUntil w hwQ))
  omega

end DistToSet

/-! ### 2. Walk Vertex Sets and Walk Eccentricity -/

section WalkEccent

variable {V W : Type*}

/-- The set of vertices $V(P)$ visited by a walk `P`. -/
@[expose] def walkVertSet {G : SimpleGraph V} {u v : V} (P : G.Walk u v) : Set V :=
  {x : V | x ∈ P.support}

/-- Membership in `walkVertSet P` is membership in `P.support`. -/
@[simp, grind =]
theorem mem_walkVertSet {G : SimpleGraph V} {u v x : V} {P : G.Walk u v} :
    x ∈ walkVertSet P ↔ x ∈ P.support := Iff.rfl

/-- Every walk vertex set is nonempty, witnessed by its start vertex. -/
theorem walkVertSet_nonempty {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    (walkVertSet P).Nonempty :=
  ⟨u, P.start_mem_support⟩

/-- Every walk vertex set is finite. -/
theorem walkVertSet_finite {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    (walkVertSet P).Finite := by
  classical
  exact P.support.toFinset.finite_toSet.subset fun x hx ↦
    Finset.mem_coe.mpr (List.mem_toFinset.mpr hx)

/-- The vertex set of a path of length $L$ has cardinality $L + 1$. -/
theorem ncard_walkVertSet_of_isPath {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) :
    (walkVertSet P).ncard = P.length + 1 := by
  classical
  have heq : walkVertSet P = (P.support.toFinset : Set V) := by
    ext x
    simp [walkVertSet]
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.support_nodup, P.length_support]

/-- Vertex set of a trivial walk. -/
@[simp]
theorem walkVertSet_nil {G : SimpleGraph V} (u : V) :
    walkVertSet (Walk.nil : G.Walk u u) = {u} := by
  ext x
  simp [walkVertSet]

/-- Vertex set of a `cons` walk. -/
@[simp]
theorem walkVertSet_cons {G : SimpleGraph V} {u v w : V} (h : G.Adj u v) (P : G.Walk v w) :
    walkVertSet (Walk.cons h P) = insert u (walkVertSet P) := by
  ext x
  simp [walkVertSet]

/-- Vertex set of a reversed walk. -/
@[simp]
theorem walkVertSet_reverse {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    walkVertSet P.reverse = walkVertSet P := by
  ext x
  simp [walkVertSet]

/-- Vertex set of an appended walk. -/
theorem walkVertSet_append {G : SimpleGraph V} {u v w : V} (P : G.Walk u v) (Q : G.Walk v w) :
    walkVertSet (P.append Q) = walkVertSet P ∪ walkVertSet Q := by
  ext x
  simp [walkVertSet, Walk.mem_support_append_iff]

/-- Vertex set of a mapped walk. -/
theorem walkVertSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {u v : V}
    (P : G.Walk u v) :
    walkVertSet (P.map f) = f '' walkVertSet P := by
  ext y
  simp [walkVertSet]

/-- The **eccentricity** $\mathrm{ecc}_G(P) = \max \{ d_G(w, V(P)) : w \in V(G) \}$ of a walk
`P` in `G`. -/
@[expose] noncomputable def walkEccent (G : SimpleGraph V) {u v : V} (P : G.Walk u v) : ℕ :=
  sSup ((fun w : V ↦ distToSet G w (walkVertSet P)) '' Set.univ)

/-- Definitional expansion of `walkEccent`. -/
theorem walkEccent_def (G : SimpleGraph V) {u v : V} (P : G.Walk u v) :
    walkEccent G P = sSup ((fun w : V ↦ distToSet G w (walkVertSet P)) '' Set.univ) := rfl

private theorem bddAbove_distToSet_univ [Finite V] (G : SimpleGraph V) (S : Set V) :
    BddAbove ((fun w : V ↦ distToSet G w S) '' Set.univ) :=
  (Set.toFinite _).bddAbove

/-- In a finite graph, every vertex lies at distance at most `walkEccent G P` from
`walkVertSet P`. -/
theorem distToSet_le_walkEccent [Finite V] {G : SimpleGraph V} {u v : V} (P : G.Walk u v)
    (w : V) :
    distToSet G w (walkVertSet P) ≤ walkEccent G P :=
  le_csSup (bddAbove_distToSet_univ G (walkVertSet P)) ⟨w, Set.mem_univ w, rfl⟩

/-- In a finite graph, `walkEccent G P` is attained at some vertex `w : V`. -/
theorem exists_distToSet_eq_walkEccent [Finite V] {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) :
    ∃ w : V, distToSet G w (walkVertSet P) = walkEccent G P := by
  have hne : ((fun w : V ↦ distToSet G w (walkVertSet P)) '' Set.univ).Nonempty :=
    ⟨distToSet G u (walkVertSet P), u, Set.mem_univ u, rfl⟩
  have hmem := Nat.sSup_mem hne (bddAbove_distToSet_univ G (walkVertSet P))
  rcases hmem with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

/-- Upper-bound characterization of `walkEccent` on finite graphs. -/
@[simp, grind =]
theorem walkEccent_le_iff [Finite V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v} {k : ℕ} :
    walkEccent G P ≤ k ↔ ∀ w : V, distToSet G w (walkVertSet P) ≤ k := by
  constructor
  · intro hk w
    exact (distToSet_le_walkEccent P w).trans hk
  · intro hall
    obtain ⟨w, hw⟩ := exists_distToSet_eq_walkEccent P
    exact hw ▸ hall w

/-- Explicit witness form of `walkEccent G P ≤ k` on finite graphs. -/
theorem walkEccent_le_iff_exists_mem [Finite V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    {k : ℕ} :
    walkEccent G P ≤ k ↔ ∀ w : V, ∃ x ∈ P.support, G.dist w x ≤ k := by
  rw [walkEccent_le_iff]
  refine forall_congr' fun w ↦ ?_
  rw [distToSet_le_iff (walkVertSet_nonempty P)]
  rfl

/-- Lower-bound characterization of `walkEccent` on finite graphs. -/
theorem le_walkEccent_iff [Finite V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v} {k : ℕ} :
    k ≤ walkEccent G P ↔ ∃ w : V, k ≤ distToSet G w (walkVertSet P) := by
  constructor
  · intro hk
    obtain ⟨w, hw⟩ := exists_distToSet_eq_walkEccent P
    exact ⟨w, hw.symm ▸ hk⟩
  · rintro ⟨w, hw⟩
    exact hw.trans (distToSet_le_walkEccent P w)

/-- Larger walk supports have smaller or equal walk eccentricity. -/
theorem walkEccent_anti_support [Finite V] {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (hsub : ∀ x ∈ P.support, x ∈ Q.support) :
    walkEccent G Q ≤ walkEccent G P := by
  rw [walkEccent_le_iff]
  intro w
  have hsub' : walkVertSet P ⊆ walkVertSet Q := hsub
  exact (distToSet_anti (walkVertSet_nonempty P) hsub' w).trans (distToSet_le_walkEccent P w)

/-- Reversing a walk preserves its walk eccentricity. -/
@[simp]
theorem walkEccent_reverse {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    walkEccent G P.reverse = walkEccent G P := by
  simp [walkEccent, walkVertSet_reverse]

/-- Copying endpoints of a walk preserves its walk eccentricity. -/
@[simp]
theorem walkEccent_copy {G : SimpleGraph V} {u v u' v' : V} (P : G.Walk u v) (hu : u = u')
    (hv : v = v') :
    walkEccent G (P.copy hu hv) = walkEccent G P := by
  subst hu hv
  rfl

/-- In a finite connected graph, `walkEccent G P ≤ k` is equivalent to `walkVertSet P` being a
distance-`k` dominating set in `G`. -/
theorem walkEccent_le_iff_isDistDominatingSet [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {P : G.Walk u v} {k : ℕ} :
    walkEccent G P ≤ k ↔ G.IsDistDominatingSet k (walkVertSet P) := by
  rw [walkEccent_le_iff, isDistDominatingSet_iff_forall_edistToSet_le]
  refine forall_congr' fun w ↦ ?_
  rw [← coe_distToSet_eq_edistToSet hconn (walkVertSet_nonempty P) w, Nat.cast_le]

/-- In a finite connected graph, `walkEccent G P ≤ 1` is equivalent to `walkVertSet P` being an
ordinary dominating set in `G`. -/
theorem walkEccent_le_one_iff_isDominatingSet [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (P : G.Walk u v) :
    walkEccent G P ≤ 1 ↔ G.IsDominatingSet (walkVertSet P) := by
  rw [walkEccent_le_iff_isDistDominatingSet hconn, isDistDominatingSet_one_iff]

/-- In a finite connected graph, the walk eccentricity of the trivial walk at `u` equals the vertex
eccentricity `G.eccent u`. -/
theorem walkEccent_nil [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    (walkEccent G (Walk.nil : G.Walk u u) : ℕ∞) = G.eccent u := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_distToSet_eq_walkEccent (Walk.nil : G.Walk u u)
    rw [← hw, walkVertSet_nil, distToSet_singleton, (hconn w u).coe_dist_eq_edist, edist_comm]
    exact edist_le_eccent
  · rw [eccent_le_iff]
    intro w
    have hle := distToSet_le_walkEccent (Walk.nil : G.Walk u u) w
    rw [walkVertSet_nil, distToSet_singleton] at hle
    rw [edist_comm, ← (hconn w u).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hle

/-- In a finite connected graph, a path has eccentricity zero if and only if it is Hamiltonian. -/
theorem walkEccent_eq_zero_iff_isHamiltonian [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    walkEccent G P = 0 ↔ P.IsHamiltonian := by
  rw [← Nat.le_zero, walkEccent_le_iff_isDistDominatingSet hconn, isDistDominatingSet_zero_iff,
    Set.eq_univ_iff_forall, hP.isHamiltonian_iff]
  rfl

/-- DecidableEq-free characterization: in a finite connected graph, a path has eccentricity zero
if and only if its support contains every vertex. -/
theorem walkEccent_eq_zero_iff_forall_mem_support [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (P : G.Walk u v) :
    walkEccent G P = 0 ↔ ∀ w : V, w ∈ P.support := by
  rw [← Nat.le_zero, walkEccent_le_iff_isDistDominatingSet hconn, isDistDominatingSet_zero_iff,
    Set.eq_univ_iff_forall]
  rfl

/-- Graph isomorphisms preserve walk eccentricity. -/
theorem iso_walkEccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V}
    (P : G.Walk u v) :
    walkEccent H (P.map e.toHom) = walkEccent G P := by
  have himg : ((fun w : W ↦ distToSet H w (walkVertSet (P.map e.toHom))) '' Set.univ) =
      ((fun x : V ↦ distToSet G x (walkVertSet P)) '' Set.univ) := by
    ext d
    simp only [Set.mem_image, Set.mem_univ, true_and, walkVertSet_map]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨e.symm w, ?_⟩
      have h := iso_distToSet_image_eq e (e.symm w) (walkVertSet P)
      simpa using h.symm
    · rintro ⟨x, rfl⟩
      exact ⟨e x, iso_distToSet_image_eq e x (walkVertSet P)⟩
  rw [walkEccent, walkEccent, himg]

end WalkEccent

/-! ### 3. Path Eccentricity, Dominating Paths, Central Paths, and Longest Paths -/

section PathEccent

variable {V W : Type*}

private theorem isPath_map_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H}
    (hf : Function.Injective f) {u v : V} (P : G.Walk u v) :
    (P.map f).IsPath ↔ P.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, Walk.support_map, List.nodup_map_iff hf]

/-- The **path eccentricity** $\mathrm{pe}(G) = \min \{ \mathrm{ecc}_G(P) : P \text{ is a path in }
G \}$ of a simple graph `G`. -/
@[expose] noncomputable def pathEccent (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P = k}

/-- Definitional expansion of `pathEccent`. -/
theorem pathEccent_def (G : SimpleGraph V) :
    pathEccent G = sInf {k : ℕ | ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P = k} :=
  rfl

/-- Every path in `G` has walk eccentricity at least `pathEccent G`. -/
theorem pathEccent_le_walkEccent {G : SimpleGraph V} {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    pathEccent G ≤ walkEccent G P :=
  Nat.sInf_le ⟨u, v, P, hP, rfl⟩

/-- On a nonempty vertex type, `pathEccent G` is attained by some path in `G`. -/
theorem exists_isPath_walkEccent_eq_pathEccent [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P = pathEccent G := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hne : {k : ℕ | ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P = k}.Nonempty :=
    ⟨walkEccent G (Walk.nil : G.Walk u₀ u₀), u₀, u₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower-bound characterization of `pathEccent G` on nonempty graphs. -/
@[simp, grind =]
theorem le_pathEccent_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ pathEccent G ↔ ∀ (u v : V) (P : G.Walk u v), P.IsPath → k ≤ walkEccent G P := by
  constructor
  · intro hk u v P hP
    exact hk.trans (pathEccent_le_walkEccent hP)
  · intro hall
    obtain ⟨u, v, P, hP, heq⟩ := exists_isPath_walkEccent_eq_pathEccent G
    exact heq ▸ hall u v P hP

/-- Upper-bound characterization of `pathEccent G` on nonempty graphs. -/
theorem pathEccent_le_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    pathEccent G ≤ k ↔ ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P ≤ k := by
  constructor
  · intro hk
    obtain ⟨u, v, P, hP, heq⟩ := exists_isPath_walkEccent_eq_pathEccent G
    exact ⟨u, v, P, hP, heq.le.trans hk⟩
  · rintro ⟨u, v, P, hP, hle⟩
    exact (pathEccent_le_walkEccent hP).trans hle

/-- Graph isomorphisms preserve path eccentricity. -/
theorem iso_pathEccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    pathEccent G = pathEccent H := by
  have hset : {k : ℕ | ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ walkEccent G P = k} =
      {k : ℕ | ∃ (u' v' : W) (Q : H.Walk u' v'), Q.IsPath ∧ walkEccent H Q = k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, v, P, hP, rfl⟩
      exact ⟨e u, e v, P.map e.toHom, (isPath_map_iff e.injective P).mpr hP, iso_walkEccent_eq e P⟩
    · rintro ⟨u', v', Q, hQ, rfl⟩
      exact ⟨e.symm u', e.symm v', Q.map e.symm.toHom,
        (isPath_map_iff e.symm.injective Q).mpr hQ, iso_walkEccent_eq e.symm Q⟩
  rw [pathEccent, pathEccent, hset]

/-- Since every vertex forms a path of length zero, the path eccentricity of a finite connected
graph is bounded above by its radius. -/
theorem coe_pathEccent_le_radius [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (pathEccent G : ℕ∞) ≤ G.radius := by
  have := hconn.nonempty
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  rw [← hu, ← walkEccent_nil hconn u]
  exact Nat.cast_le.mpr (pathEccent_le_walkEccent Walk.IsPath.nil)

/-- In a finite connected graph, the path eccentricity is zero if and only if the graph admits a
Hamiltonian path. -/
theorem pathEccent_eq_zero_iff [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    pathEccent G = 0 ↔ ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian := by
  have := hconn.nonempty
  rw [← Nat.le_zero, pathEccent_le_iff]
  constructor
  · rintro ⟨u, v, P, hP, hle⟩
    exact ⟨u, v, P,
      (walkEccent_eq_zero_iff_isHamiltonian hconn hP).mp (Nat.eq_zero_of_le_zero hle)⟩
  · rintro ⟨u, v, P, hH⟩
    exact ⟨u, v, P, hH.isPath,
      ((walkEccent_eq_zero_iff_isHamiltonian hconn hH.isPath).mpr hH).le⟩

/-- A walk `P` is an **$\ell$-dominating path** in `G` if `P` is a path and
$\mathrm{ecc}_G(P) \le \ell$. -/
@[expose] def IsDominatingPath (G : SimpleGraph V) (ℓ : ℕ) {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∧ walkEccent G P ≤ ℓ

/-- Definitional expansion of `IsDominatingPath`. -/
theorem isDominatingPath_def (G : SimpleGraph V) (ℓ : ℕ) {u v : V} (P : G.Walk u v) :
    IsDominatingPath G ℓ P = (P.IsPath ∧ walkEccent G P ≤ ℓ) := rfl

/-- Logical characterization of `IsDominatingPath`. -/
@[simp, grind =]
theorem isDominatingPath_iff {G : SimpleGraph V} {ℓ : ℕ} {u v : V} {P : G.Walk u v} :
    IsDominatingPath G ℓ P ↔ P.IsPath ∧ walkEccent G P ≤ ℓ := Iff.rfl

/-- A nonempty graph `G` admits an $\ell$-dominating path if and only if
$\mathrm{pe}(G) \le \ell$. -/
theorem exists_isDominatingPath_iff_pathEccent_le [Nonempty V] {G : SimpleGraph V} (ℓ : ℕ) :
    (∃ (u v : V) (P : G.Walk u v), IsDominatingPath G ℓ P) ↔ pathEccent G ≤ ℓ :=
  (pathEccent_le_iff (G := G) (k := ℓ)).symm

/-- Graph isomorphisms preserve $\ell$-dominating paths. -/
theorem iso_isDominatingPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ℓ : ℕ}
    {u v : V} {P : G.Walk u v} :
    IsDominatingPath H ℓ (P.map e.toHom) ↔ IsDominatingPath G ℓ P := by
  rw [isDominatingPath_iff, isDominatingPath_iff, iso_walkEccent_eq e P,
    isPath_map_iff e.injective P]

/-- A walk `P` is a **central path** of `G` if `P` is a path attaining the minimum walk eccentricity
`pathEccent G`. -/
@[expose] def IsCentralPath (G : SimpleGraph V) {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∧ walkEccent G P = pathEccent G

/-- Definitional expansion of `IsCentralPath`. -/
theorem isCentralPath_def (G : SimpleGraph V) {u v : V} (P : G.Walk u v) :
    IsCentralPath G P = (P.IsPath ∧ walkEccent G P = pathEccent G) := rfl

/-- Logical characterization of `IsCentralPath`. -/
@[simp, grind =]
theorem isCentralPath_iff {G : SimpleGraph V} {u v : V} {P : G.Walk u v} :
    IsCentralPath G P ↔ P.IsPath ∧ walkEccent G P = pathEccent G := Iff.rfl

/-- Every nonempty graph admits a central path. -/
theorem exists_isCentralPath [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (P : G.Walk u v), IsCentralPath G P :=
  exists_isPath_walkEccent_eq_pathEccent G

/-- A central path has walk eccentricity at most that of any path in `G`. -/
theorem IsCentralPath.walkEccent_le {G : SimpleGraph V} {u v u' v' : V} {P : G.Walk u v}
    (hP : IsCentralPath G P) {Q : G.Walk u' v'} (hQ : Q.IsPath) :
    walkEccent G P ≤ walkEccent G Q :=
  hP.2.symm ▸ pathEccent_le_walkEccent hQ

/-- A walk is a central path if and only if it is a path minimizing walk eccentricity among all
paths in `G`. -/
theorem isCentralPath_iff_walkEccent_le {G : SimpleGraph V} {u v : V} {P : G.Walk u v} :
    IsCentralPath G P ↔
      P.IsPath ∧ ∀ (u' v' : V) (Q : G.Walk u' v'), Q.IsPath → walkEccent G P ≤ walkEccent G Q := by
  refine ⟨fun hP ↦ ⟨hP.1, fun _ _ _ hQ ↦ hP.walkEccent_le hQ⟩, fun ⟨hP, hall⟩ ↦ ⟨hP, ?_⟩⟩
  have : Nonempty V := ⟨u⟩
  apply le_antisymm
  · exact le_pathEccent_iff.mpr hall
  · exact pathEccent_le_walkEccent hP

/-- Graph isomorphisms preserve central paths. -/
theorem iso_isCentralPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V}
    {P : G.Walk u v} :
    IsCentralPath H (P.map e.toHom) ↔ IsCentralPath G P := by
  rw [isCentralPath_iff, isCentralPath_iff, iso_walkEccent_eq e P, iso_pathEccent_eq e,
    isPath_map_iff e.injective P]

/-- A walk `P` is a **longest path** of `G` if `P` is a path of maximum length among all paths in
`G`. -/
@[expose] def IsLongestPath (G : SimpleGraph V) {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∧ ∀ (u' v' : V) (Q : G.Walk u' v'), Q.IsPath → Q.length ≤ P.length

/-- Definitional expansion of `IsLongestPath`. -/
theorem isLongestPath_def (G : SimpleGraph V) {u v : V} (P : G.Walk u v) :
    IsLongestPath G P =
      (P.IsPath ∧ ∀ (u' v' : V) (Q : G.Walk u' v'), Q.IsPath → Q.length ≤ P.length) := rfl

/-- Logical characterization of `IsLongestPath`. -/
@[grind =]
theorem isLongestPath_iff {G : SimpleGraph V} {u v : V} {P : G.Walk u v} :
    IsLongestPath G P ↔
      P.IsPath ∧ ∀ (u' v' : V) (Q : G.Walk u' v'), Q.IsPath → Q.length ≤ P.length := Iff.rfl

/-- Every path in a finite graph has length strictly less than `Nat.card V`. -/
theorem isPath_length_lt_natCard [Finite V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) :
    P.length < Nat.card V := by
  have hle : (walkVertSet P).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [ncard_walkVertSet_of_isPath hP, Set.ncard_univ] at hle
  omega

/-- Every nonempty finite graph admits a longest path. -/
theorem exists_isLongestPath [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (P : G.Walk u v), IsLongestPath G P := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let Lset : Set ℕ := {L : ℕ | ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ P.length = L}
  have hne : Lset.Nonempty := ⟨0, u₀, u₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hbdd : BddAbove Lset := by
    refine ⟨Nat.card V, ?_⟩
    rintro L ⟨u, v, P, hP, rfl⟩
    exact (isPath_length_lt_natCard hP).le
  obtain ⟨u, v, P, hP, hlen⟩ := Nat.sSup_mem hne hbdd
  refine ⟨u, v, P, hP, fun u' v' Q hQ ↦ ?_⟩
  rw [hlen]
  exact le_csSup hbdd ⟨u', v', Q, hQ, rfl⟩

/-- Graph isomorphisms preserve longest paths. -/
theorem iso_isLongestPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V}
    {P : G.Walk u v} :
    IsLongestPath H (P.map e.toHom) ↔ IsLongestPath G P := by
  constructor
  · rintro ⟨hPmap, hall⟩
    refine ⟨(isPath_map_iff e.injective P).mp hPmap, fun u' v' Q hQ ↦ ?_⟩
    simpa using hall (e u') (e v') (Q.map e.toHom) ((isPath_map_iff e.injective Q).mpr hQ)
  · rintro ⟨hP, hall⟩
    refine ⟨(isPath_map_iff e.injective P).mpr hP, fun u' v' Q hQ ↦ ?_⟩
    have hle := hall (e.symm u') (e.symm v') (Q.map e.symm.toHom)
      ((isPath_map_iff e.symm.injective Q).mpr hQ)
    simpa using hle

/-- If a finite graph admits a Hamiltonian path, then every longest path is Hamiltonian. -/
theorem IsLongestPath.isHamiltonian_of_exists_isHamiltonian [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {P : G.Walk u v} (hP : IsLongestPath G P)
    (hH : ∃ (a b : V) (H : G.Walk a b), H.IsHamiltonian) :
    P.IsHamiltonian := by
  obtain ⟨a, b, H, hHam⟩ := hH
  rw [Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq] at hHam ⊢
  refine ⟨‹Finite V›, hP.1, le_antisymm ?_ ?_⟩
  · have hlt := isPath_length_lt_natCard hP.1
    omega
  · rw [← hHam.2.2]
    exact hP.2 a b H hHam.2.1

/-- Structural property stating that every longest path of `G` is a central path of `G`. -/
@[expose] def HasCentralLongestPaths (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (P : G.Walk u v), IsLongestPath G P → IsCentralPath G P

/-- Definitional expansion of `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_def (G : SimpleGraph V) :
    HasCentralLongestPaths G =
      ∀ ⦃u v : V⦄ (P : G.Walk u v), IsLongestPath G P → IsCentralPath G P := rfl

/-- Graph isomorphisms push forward `HasCentralLongestPaths`. -/
theorem HasCentralLongestPaths.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : HasCentralLongestPaths G) : HasCentralLongestPaths H := by
  intro u' v' Q hQ
  have hQ' : IsLongestPath G (Q.map e.symm.toHom) := (iso_isLongestPath_iff e.symm).mpr hQ
  have hC' : IsCentralPath G (Q.map e.symm.toHom) := hG _ hQ'
  have hpath : Q.IsPath := hQ.1
  have hecc : walkEccent H Q = pathEccent H := by
    calc walkEccent H Q
        = walkEccent G (Q.map e.symm.toHom) := (iso_walkEccent_eq e.symm Q).symm
      _ = pathEccent G := hC'.2
      _ = pathEccent H := iso_pathEccent_eq e
  exact ⟨hpath, hecc⟩

/-- Graph isomorphisms preserve `HasCentralLongestPaths`. -/
theorem iso_hasCentralLongestPaths_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasCentralLongestPaths G ↔ HasCentralLongestPaths H :=
  ⟨HasCentralLongestPaths.map_iso e, HasCentralLongestPaths.map_iso e.symm⟩

/-- In a finite connected graph that admits a Hamiltonian path, every longest path is a central
path of eccentricity zero. -/
theorem hasCentralLongestPaths_of_exists_isHamiltonian [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hH : ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian) :
    HasCentralLongestPaths G := by
  intro u v P hP
  have hHam : P.IsHamiltonian := hP.isHamiltonian_of_exists_isHamiltonian hH
  have hpe0 : pathEccent G = 0 := (pathEccent_eq_zero_iff hconn).mpr hH
  have hecc0 : walkEccent G P = 0 := (walkEccent_eq_zero_iff_isHamiltonian hconn hP.1).mpr hHam
  exact ⟨hP.1, hecc0.trans hpe0.symm⟩

/-- Every finite Hamiltonian graph has a Hamiltonian path, hence every longest path in a
Hamiltonian graph is a central path. -/
theorem exists_isHamiltonian_walk_of_isHamiltonian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) :
    ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian := by
  by_cases hcard : Fintype.card V = 1
  · have ⟨u, _⟩ := Fintype.card_eq_one_iff.mp hcard
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨u, u, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
  · obtain ⟨a, C, hC⟩ := hG hcard
    exact ⟨_, a, C.tail, hC.isHamiltonian_tail⟩

/-- In any finite Hamiltonian graph, every longest path is a central path. -/
theorem hasCentralLongestPaths_of_isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) :
    HasCentralLongestPaths G :=
  hasCentralLongestPaths_of_exists_isHamiltonian hG.connected
    (exists_isHamiltonian_walk_of_isHamiltonian hG)

end PathEccent

/-! ### 4. Component Lower-Bound Certificate -/

section Certificate

variable {V : Type*}

/-- Relative eccentricity $\mathrm{ecc}_G(S, C) = \max \{ d_G(u, S) : u \in V(C) \}$ of a vertex
subset `S` with respect to a connected component `C` of `G - S` (modeled as `G.induce Sᶜ`). -/
@[expose] noncomputable def compEccent (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : ℕ :=
  sSup ((fun u : ↑Sᶜ ↦ distToSet G u.1 S) '' C.supp)

/-- Definitional expansion of `compEccent`. -/
theorem compEccent_def (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    compEccent G S C = sSup ((fun u : ↑Sᶜ ↦ distToSet G u.1 S) '' C.supp) := rfl

private theorem bddAbove_compEccent [Finite V] (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    BddAbove ((fun u : ↑Sᶜ ↦ distToSet G u.1 S) '' C.supp) :=
  (Set.toFinite _).bddAbove

/-- Every vertex `u` in component `C` of `G - S` has `distToSet G u.1 S ≤ compEccent G S C`. -/
theorem distToSet_le_compEccent [Finite V] {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {u : ↑Sᶜ} (hu : u ∈ C.supp) :
    distToSet G u.1 S ≤ compEccent G S C :=
  le_csSup (bddAbove_compEccent G S C) ⟨u, hu, rfl⟩

/-- On a finite graph, `compEccent G S C` is attained at some vertex `u ∈ C.supp`. -/
theorem exists_mem_compEccent_eq [Finite V] (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    ∃ u : ↑Sᶜ, u ∈ C.supp ∧ distToSet G u.1 S = compEccent G S C := by
  have hne := C.nonempty_supp.image (fun u : ↑Sᶜ ↦ distToSet G u.1 S)
  obtain ⟨u, hu, heq⟩ := Nat.sSup_mem hne (bddAbove_compEccent G S C)
  exact ⟨u, hu, heq⟩

/-- Lower-bound characterization of `compEccent` on finite graphs. -/
theorem le_compEccent_iff [Finite V] {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {k : ℕ} :
    k ≤ compEccent G S C ↔ ∃ u : ↑Sᶜ, u ∈ C.supp ∧ k ≤ distToSet G u.1 S := by
  constructor
  · intro hk
    obtain ⟨u, hu, heq⟩ := exists_mem_compEccent_eq G S C
    exact ⟨u, hu, heq.symm ▸ hk⟩
  · rintro ⟨u, hu, hle⟩
    exact hle.trans (distToSet_le_compEccent hu)

/-- Upper-bound characterization of `compEccent` on finite graphs. -/
@[simp, grind =]
theorem compEccent_le_iff [Finite V] {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {k : ℕ} :
    compEccent G S C ≤ k ↔ ∀ u : ↑Sᶜ, u ∈ C.supp → distToSet G u.1 S ≤ k := by
  constructor
  · intro hk u hu
    exact (distToSet_le_compEccent hu).trans hk
  · intro hall
    obtain ⟨u, hu, heq⟩ := exists_mem_compEccent_eq G S C
    exact heq ▸ hall u hu

/-- The set of connected components of `G - S` intersected by a walk `P`. -/
@[expose] def hitComponents {G : SimpleGraph V} (S : Set V) {u v : V} (P : G.Walk u v) :
    Set (G.induce Sᶜ).ConnectedComponent :=
  {C : (G.induce Sᶜ).ConnectedComponent | ∃ x : ↑Sᶜ, x ∈ C.supp ∧ x.1 ∈ P.support}

private theorem ncard_hitComponents_aux [Finite V] {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (P : G.Walk u v), P.IsPath →
      ((u ∈ S → (hitComponents S P).ncard ≤ (walkVertSet P ∩ S).ncard) ∧
       (u ∉ S → (hitComponents S P).ncard ≤ (walkVertSet P ∩ S).ncard + 1)) := by
  intro u v P hP
  induction P with
  | @nil x =>
    constructor
    · intro hxS
      have hempty : hitComponents S (Walk.nil : G.Walk x x) = ∅ := by
        ext C
        simp only [hitComponents, Set.mem_ofPred_eq, Walk.support_nil, List.mem_singleton,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, _, rfl⟩
        exact y.2 hxS
      simp [hempty]
    · intro hxS
      have hsub : hitComponents S (Walk.nil : G.Walk x x) ⊆
          {(G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩} := by
        rintro C ⟨y, hyC, hyP⟩
        simp only [Walk.support_nil, List.mem_singleton] at hyP
        have hyx : y = ⟨x, hxS⟩ := Subtype.ext hyP
        rw [Set.mem_singleton_iff, ← hyx]
        exact ((ConnectedComponent.mem_supp_iff C y).mp hyC).symm
      calc (hitComponents S (Walk.nil : G.Walk x x)).ncard
          ≤ ({(G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩} : Set _).ncard :=
            Set.ncard_le_ncard hsub
        _ = 1 := Set.ncard_singleton _
        _ ≤ (walkVertSet (Walk.nil : G.Walk x x) ∩ S).ncard + 1 := Nat.le_add_left _ _
  | @cons x y z hxy Q ih =>
    rw [Walk.cons_isPath_iff] at hP
    rcases hP with ⟨hQ, hxQ⟩
    obtain ⟨ih_in, ih_out⟩ := ih hQ
    constructor
    · intro hxS
      have hhit_eq : hitComponents S (Walk.cons hxy Q) = hitComponents S Q := by
        ext C
        simp only [hitComponents, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
        refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
        exact ⟨fun h ↦ h.resolve_left fun hwx ↦ w.2 (hwx ▸ hxS), Or.inr⟩
      have hinter_eq : walkVertSet (Walk.cons hxy Q) ∩ S = insert x (walkVertSet Q ∩ S) := by
        ext w
        simp only [walkVertSet_cons, Set.mem_inter_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hwQ, hwS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwQ, hwS⟩
        · rintro (rfl | ⟨hwQ, hwS⟩)
          · exact ⟨Or.inl rfl, hxS⟩
          · exact ⟨Or.inr hwQ, hwS⟩
      have hxnot : x ∉ walkVertSet Q ∩ S := fun h ↦ hxQ h.1
      rw [hhit_eq, hinter_eq, Set.ncard_insert_of_notMem hxnot (Set.toFinite _)]
      by_cases hyS : y ∈ S
      · exact (ih_in hyS).trans (Nat.le_succ _)
      · exact ih_out hyS
    · intro hxS
      have hinter_eq : walkVertSet (Walk.cons hxy Q) ∩ S = walkVertSet Q ∩ S := by
        ext w
        simp only [walkVertSet_cons, Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨fun ⟨hw, hwS⟩ ↦ ⟨hw.resolve_left fun hwx ↦ hxS (hwx ▸ hwS), hwS⟩,
          fun ⟨hw, hwS⟩ ↦ ⟨Or.inr hw, hwS⟩⟩
      rw [hinter_eq]
      by_cases hyS : y ∈ S
      · have hsub : hitComponents S (Walk.cons hxy Q) ⊆
            insert ((G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩) (hitComponents S Q) := by
          rintro C ⟨w, hwC, hwP⟩
          simp only [Walk.support_cons, List.mem_cons] at hwP
          rcases hwP with hwx | hwQ
          · left
            have hwx' : w = ⟨x, hxS⟩ := Subtype.ext hwx
            rw [← hwx']
            exact ((ConnectedComponent.mem_supp_iff C w).mp hwC).symm
          · exact Or.inr ⟨w, hwC, hwQ⟩
        calc (hitComponents S (Walk.cons hxy Q)).ncard
            ≤ (insert ((G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩) (hitComponents S Q)).ncard :=
              Set.ncard_le_ncard hsub
          _ ≤ (hitComponents S Q).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ (walkVertSet Q ∩ S).ncard + 1 := Nat.add_le_add_right (ih_in hyS) 1
      · have hhit_eq : hitComponents S (Walk.cons hxy Q) = hitComponents S Q := by
          ext C
          simp only [hitComponents, Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
          constructor
          · rintro ⟨w, hwC, hwx | hwQ⟩
            · refine ⟨⟨y, hyS⟩, ?_, Q.start_mem_support⟩
              have hwx' : w = ⟨x, hxS⟩ := Subtype.ext hwx
              have hxC : (⟨x, hxS⟩ : ↑Sᶜ) ∈ C.supp := hwx' ▸ hwC
              have hadj : (G.induce Sᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
              exact C.mem_supp_of_adj_mem_supp hxC hadj
            · exact ⟨w, hwC, hwQ⟩
          · rintro ⟨w, hwC, hwQ⟩
            exact ⟨w, hwC, Or.inr hwQ⟩
        rw [hhit_eq]
        exact ih_out hyS

/-- A path `P` in a finite graph intersects at most `|V(P) ∩ S| + 1` connected components of
`G - S`. -/
theorem ncard_hitComponents_le_ncard_inter_add_one [Finite V] {G : SimpleGraph V} (S : Set V)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    (hitComponents S P).ncard ≤ (walkVertSet P ∩ S).ncard + 1 := by
  obtain ⟨hin, hout⟩ := ncard_hitComponents_aux S P hP
  by_cases hu : u ∈ S
  · exact (hin hu).trans (Nat.le_succ _)
  · exact hout hu

/-- A path `P` in a finite graph intersects at most `|S| + 1` connected components of `G - S`. -/
theorem ncard_hitComponents_le_ncard_add_one [Finite V] {G : SimpleGraph V} (S : Set V)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    (hitComponents S P).ncard ≤ S.ncard + 1 :=
  (ncard_hitComponents_le_ncard_inter_add_one S hP).trans
    (Nat.add_le_add_right (Set.ncard_le_ncard Set.inter_subset_right) 1)

/-- If a connected graph `G` satisfies `|C(G - S)| ≥ |S| + 2`, then `S` is necessarily nonempty. -/
theorem nonempty_of_ncard_add_two_le_card_components {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent) :
    S.Nonempty := by
  by_contra hSno
  rw [Set.not_nonempty_iff_eq_empty] at hSno
  subst hSno
  have hiso : G.induce (∅ : Set V)ᶜ ≃g G :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Set.notMem_empty x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hconn' : (G.induce (∅ : Set V)ᶜ).Connected := hiso.connected_iff.mpr hconn
  have hcard1 : Nat.card (G.induce (∅ : Set V)ᶜ).ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.mpr hconn'
  rw [Set.ncard_empty, hcard1] at hS
  omega

/-- Every walk from a vertex `u` in a component `C` of `G - S` to a vertex outside `C` (either in
`S` or in a different component of `G - S`) must contain a vertex of `S`. -/
private theorem exists_mem_support_mem_of_not_mem_comp {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {a b : V} (haS : a ∉ S)
    (haC : (⟨a, haS⟩ : ↑Sᶜ) ∈ C.supp) (P : G.Walk a b)
    (hb : ∀ hbS : b ∉ S, (⟨b, hbS⟩ : ↑Sᶜ) ∉ C.supp) :
    ∃ s ∈ P.support, s ∈ S := by
  induction P with
  | @nil x =>
    exact absurd haC (hb haS)
  | @cons x y z hxy Q ih =>
    by_cases hyS : y ∈ S
    · exact ⟨y, List.mem_cons_of_mem x Q.start_mem_support, hyS⟩
    · have hadj : (G.induce Sᶜ).Adj ⟨x, haS⟩ ⟨y, hyS⟩ := hxy
      have hyC : (⟨y, hyS⟩ : ↑Sᶜ) ∈ C.supp := C.mem_supp_of_adj_mem_supp haC hadj
      obtain ⟨s, hsQ, hsS⟩ := ih hyS hyC hb
      exact ⟨s, List.mem_cons_of_mem x hsQ, hsS⟩

/-- Key separation inequality: if a path `P` in a finite connected graph `G` is disjoint from a
connected component `C` of `G - S`, then `compEccent G S C ≤ walkEccent G P`. -/
theorem compEccent_le_walkEccent_of_disjoint [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} {C : (G.induce Sᶜ).ConnectedComponent} {u v : V}
    (P : G.Walk u v) (hdisj : C ∉ hitComponents S P) :
    compEccent G S C ≤ walkEccent G P := by
  rw [compEccent_le_iff]
  intro x hxC
  suffices hle : distToSet G x.1 S ≤ distToSet G x.1 (walkVertSet P) from
    hle.trans (distToSet_le_walkEccent P x.1)
  obtain ⟨w, hwP, hdist⟩ := exists_mem_dist_eq_distToSet (walkVertSet_nonempty P) x.1
  obtain ⟨W, hWlen⟩ := hconn.exists_walk_length_eq_dist x.1 w
  have hw_not_C : ∀ hwS : w ∉ S, (⟨w, hwS⟩ : ↑Sᶜ) ∉ C.supp :=
    fun hwS hwC ↦ hdisj ⟨⟨w, hwS⟩, hwC, hwP⟩
  obtain ⟨s, hsW, hsS⟩ := exists_mem_support_mem_of_not_mem_comp x.2 hxC W hw_not_C
  classical
  calc distToSet G x.1 S ≤ G.dist x.1 s := distToSet_le_of_mem hsS
    _ ≤ (W.takeUntil s hsW).length := G.dist_le _
    _ ≤ W.length := Walk.length_takeUntil_le_length W hsW
    _ = G.dist x.1 w := hWlen
    _ = distToSet G x.1 (walkVertSet P) := hdist

/-- For every path `P` in a finite connected graph `G` and every `S ⊆ V` with
`|C(G - S)| ≥ |S| + 2`, there exists a connected component `C` of `G - S` disjoint from `V(P)`
such that `compEccent G S C ≤ walkEccent G P`. -/
theorem exists_disjoint_compEccent_le_walkEccent [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V}
    (hS : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    ∃ C : (G.induce Sᶜ).ConnectedComponent,
      (∀ x : ↑Sᶜ, x ∈ C.supp → x.1 ∉ P.support) ∧ compEccent G S C ≤ walkEccent G P := by
  have hlt : (hitComponents S P).ncard <
      (Set.univ : Set (G.induce Sᶜ).ConnectedComponent).ncard := by
    rw [Set.ncard_univ]
    have hle := ncard_hitComponents_le_ncard_add_one S hP
    omega
  have hne_diff :
      ((Set.univ : Set (G.induce Sᶜ).ConnectedComponent) \ hitComponents S P).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by
      have hdiff := Set.ncard_sdiff (Set.subset_univ (hitComponents S P)) (Set.toFinite _)
      omega)
  obtain ⟨C, _, hCnot⟩ := hne_diff
  refine ⟨C, fun x hxC hxP ↦ hCnot ⟨x, hxC, hxP⟩,
    compEccent_le_walkEccent_of_disjoint hconn P hCnot⟩

/-- Component lower-bound certificate: if `G` is a finite connected graph and `S ⊆ V` satisfies
`|C(G - S)| ≥ |S| + 2`, then $\mathrm{pe}(G) \ge \min \{ \mathrm{ecc}_G(S, C) : C \in
\mathcal{C}(G - S) \}$. -/
theorem prop_certificate [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    (hS : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent) :
    sInf (Set.range (compEccent G S)) ≤ pathEccent G := by
  have := hconn.nonempty
  obtain ⟨u, v, P, hP, hpe⟩ := exists_isPath_walkEccent_eq_pathEccent G
  obtain ⟨C, _, hle⟩ := exists_disjoint_compEccent_le_walkEccent hconn hS hP
  have hmem : compEccent G S C ∈ Set.range (compEccent G S) := ⟨C, rfl⟩
  exact (Nat.sInf_le hmem).trans (hle.trans hpe.le)

/-- Ergonomic tightness corollary of `prop_certificate`: if `|C(G - S)| ≥ |S| + 2` and every
component `C` of `G - S` has `m ≤ compEccent G S C`, then `m ≤ pathEccent G`. -/
theorem le_pathEccent_of_forall_compEccent [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent) {m : ℕ}
    (hm : ∀ C : (G.induce Sᶜ).ConnectedComponent, m ≤ compEccent G S C) :
    m ≤ pathEccent G := by
  have hpos : 0 < Nat.card (G.induce Sᶜ).ConnectedComponent := by omega
  obtain ⟨⟨C₀⟩, _⟩ := Nat.card_pos_iff.mp hpos
  have hmin : m ≤ sInf (Set.range (compEccent G S)) := by
    have hne : (Set.range (compEccent G S)).Nonempty := ⟨compEccent G S C₀, C₀, rfl⟩
    obtain ⟨C, hC⟩ := Nat.sInf_mem hne
    exact hC ▸ hm C
  exact hmin.trans (prop_certificate hconn hS)

end Certificate

/-! ### 5. Concrete Benchmark Evaluations -/

section Benchmarks

private theorem exists_isHamiltonian_pathGraph_three :
    ∃ (u v : Fin 3) (P : (pathGraph 3).Walk u v), P.IsHamiltonian := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  let P : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  refine ⟨0, 2, P, Walk.IsPath.isHamiltonian_of_mem ?_ ?_⟩
  · simp [P, Walk.cons_isPath_iff]
  · intro w
    fin_cases w <;> simp [P]

/-- The three-vertex path graph `pathGraph 3` has path eccentricity `0`. -/
theorem pathEccent_pathGraph_three : pathEccent (pathGraph 3) = 0 :=
  (pathEccent_eq_zero_iff (connected_pathGraph_add_one 2)).mpr
    exists_isHamiltonian_pathGraph_three

/-- Every longest path of `pathGraph 3` is a central path. -/
theorem hasCentralLongestPaths_pathGraph_three : HasCentralLongestPaths (pathGraph 3) :=
  hasCentralLongestPaths_of_exists_isHamiltonian (connected_pathGraph_add_one 2)
    exists_isHamiltonian_pathGraph_three

/-- The claw graph $K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) is connected, admits a
cutset $S = \{\mathrm{inl}\,0\}$ leaving $3 \ge |S| + 2$ leaf components each at distance $1$ from
$S$, and therefore has exact path eccentricity $\mathrm{pe}(K_{1,3}) = 1$ via `prop_certificate`. -/
theorem pathEccent_claw :
    pathEccent (completeBipartiteGraph (Fin 1) (Fin 3)) = 1 := by
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  have hconn : G.Connected := by
    refine Connected.of_isUniversal (v := Sum.inl 0) fun w hw ↦ ?_
    rcases w with i | j
    · fin_cases i
      exact absurd rfl hw
    · simp [G]
  apply le_antisymm
  · -- Upper bound `pathEccent G ≤ 1`: the single-vertex path at `Sum.inl 0` dominates every leaf.
    rw [pathEccent_le_iff]
    refine ⟨Sum.inl 0, Sum.inl 0, Walk.nil, Walk.IsPath.nil, ?_⟩
    rw [walkEccent_le_iff_exists_mem]
    intro w
    refine ⟨Sum.inl 0, Walk.start_mem_support _, ?_⟩
    rcases w with i | j
    · fin_cases i
      simp
    · have hadj : G.Adj (Sum.inr j) (Sum.inl 0) := by simp [G]
      exact G.dist_le hadj.toWalk
  · -- Lower bound `1 ≤ pathEccent G` via `le_pathEccent_of_forall_compEccent` with `S = {inl 0}`.
    let S : Set (Fin 1 ⊕ Fin 3) := {Sum.inl 0}
    have hbot : G.induce Sᶜ = ⊥ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [induce_adj, SimpleGraph.bot_adj, iff_false]
      rcases x with i | j <;> rcases y with i' | j'
      · fin_cases i
        exact absurd rfl hx
      · fin_cases i
        exact absurd rfl hx
      · fin_cases i'
        exact absurd rfl hy
      · simp [G]
    have hcard_S : S.ncard = 1 := Set.ncard_singleton _
    have hcard_compl : Nat.card ↑Sᶜ = 3 := by
      have hequiv : ↑Sᶜ ≃ Fin 3 :=
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | Sum.inl i, hx => nomatch (by fin_cases i; exact hx rfl : False)
            | Sum.inr j, _ => j
          invFun := fun j ↦ ⟨Sum.inr j, by simp [S]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            rcases x with i | j
            · fin_cases i
              exact absurd rfl hx
            · rfl
          right_inv := fun _ ↦ rfl }
      simpa using Nat.card_congr hequiv
    have hcard_comp : Nat.card (G.induce Sᶜ).ConnectedComponent = 3 := by
      rw [hbot]
      have heq : ConnectedComponent (⊥ : SimpleGraph ↑Sᶜ) ≃ ↑Sᶜ :=
        { toFun := ConnectedComponent.lift id fun u v p _ ↦ by
            cases p with
            | nil => rfl
            | cons h _ => exact False.elim h
          invFun := SimpleGraph.connectedComponentMk _
          left_inv := ConnectedComponent.ind fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, hcard_compl]
    have hS_bound : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
      omega
    refine le_pathEccent_of_forall_compEccent hconn hS_bound fun C ↦ ?_
    rw [le_compEccent_iff]
    obtain ⟨u, hu⟩ := C.nonempty_supp
    refine ⟨u, hu, ?_⟩
    rw [le_distToSet_iff (Set.singleton_nonempty _)]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact hconn.pos_dist_of_ne (fun heq ↦ u.2 (heq ▸ rfl))

end Benchmarks

end Papers.arxiv_2202_02599
