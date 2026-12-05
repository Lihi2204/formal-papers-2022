module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.HyperbolicOneRing
public import Papers.arxiv_2208_04304.BarycentricQC

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Euclidean Maximum Principles on One-Ring Neighborhoods and Compact Surfaces

This module formalizes in Lean with standard axioms the Euclidean discrete-conformal maximum
principles of Section 3 (`\label{maximum}`) of Song Dai's paper *A Remark on the Rigidity of
Delaunay Triangulated Plane* (`arXiv:2208.04304v1`), covering the $1$-ring Euclidean maximum
principle (`\label{mp}`) and the global Euclidean maximum principle on compact triangulated
surfaces with boundary (`\label{mpg}`), together with the sharp interior-connectedness repair and
explicit dividing-chord counterexample for global constancy.

## Main declarations

- $1$-ring combinatorics and Euclidean maximum principle (`\label{mp}`):
  `oneSkeleton_oneRingComplex_center_adj_iff`, `isLinkCycle_oneRingComplex_center`,
  `finite_oneRing_vertices_of_isLinkCycle`, `nonempty_oneRing_boundary_of_isLinkCycle`,
  `oneRing_boundary_nonempty_of_isLinkCycle`, `boundaryVertices_oneRingComplex_eq_of_isLinkCycle`,
  `euclidean_oneRing_const_of_le_center`, `euclidean_oneRing_const_of_center_le`,
  `euclidean_oneRing_exists_le_and_ge`, `euclidean_oneRing_abs_max_principle`,
  `euclidean_oneRing_abs_max_principle_ambient`.
- Compact-surface boundary nonemptiness, global $|u|$ maximum principle, and sharp constancy
  propagation (`\label{mpg}`):
  `boundaryVertices_nonempty_of_fintype_geodesicEmbedding`,
  `euclidean_compact_abs_max_principle`, `euclidean_compact_const_on_interior_closure`,
  `euclidean_compact_const_of_interior_abs_max`.
- Dividing-chord compact-disk counterexample for global constancy without interior reachability:
  `chordComplex`, `chordComplex_isLocallyFiniteSurface`, `chordComplex_connected`,
  `chordComplex_innerVertices_eq`, `chordComplex_boundaryVertices_eq`,
  `chordVert`, `chordVert'`, `chordPhi`, `chordPhi'`,
  `chordPhi_isGeodesicEmbedding`, `chordPhi'_isGeodesicEmbedding`,
  `chordPhi_isDelaunay`, `chordPhi'_isDelaunay`, `euclidean_compact_chord_counterexample`
  (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 3, Lemma 3.1 (`\label{mp}`, lines 199--203): `isLinkCycle_oneRingComplex_center`,
  `finite_oneRing_vertices_of_isLinkCycle`, `nonempty_oneRing_boundary_of_isLinkCycle`,
  `euclidean_oneRing_exists_le_and_ge`, `euclidean_oneRing_abs_max_principle`,
  `euclidean_oneRing_abs_max_principle_ambient`.
- Section 3, Lemma 3.2 (`\label{mpg}`, lines 205--209):
  `boundaryVertices_nonempty_of_fintype_geodesicEmbedding`,
  `euclidean_compact_abs_max_principle`, `euclidean_compact_const_on_interior_closure`,
  `euclidean_compact_const_of_interior_abs_max`, `euclidean_compact_chord_counterexample`.

## Formalization notes

- Section 3, Lemma 3.2 (`\label{mpg}`, `arXiv:2208.04304v1`, lines 205--209): the boundary maximum
  bound $\max_{j \in V} |u_j| \le \max_{j \in \partial V} |u_j|$ holds unconditionally for every
  finite triangulated surface with Delaunay planar geodesic embeddings
  (`euclidean_compact_abs_max_principle`). For the second assertion ("if
  $\max_{j \in V^o} |u_j| = \max_{j \in V} |u_j|$, then $u$ is a constant on $V$"), propagation of
  constancy from an interior maximum vertex $i_0 \in V^o$ via the $1$-ring maximum principle holds
  across the interior-reachable component of $i_0$ and all of its $1$-skeleton neighbors
  (`euclidean_compact_const_on_interior_closure`), hence globally whenever $V^o$ is connected and
  every boundary vertex is adjacent to $V^o$ (`euclidean_compact_const_of_interior_abs_max`). When
  a compact triangulated disk contains a dividing interior chord joining two boundary vertices, a
  boundary flap triangle across that chord has a third vertex with no neighbor in $V^o$, allowing a
  nonconstant discrete conformal factor on Delaunay planar geodesic embeddings
  (`euclidean_compact_chord_counterexample`).
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.Green
open scoped Real

/-! ### 1. $1$-Ring Combinatorics and Euclidean Maximum Principle -/

section OneRingMaxPrinciple

variable {V : Type*}

/-- A vertex `w` of `oneRingComplex T i` is adjacent to the center vertex `⟨i, Or.inl rfl⟩` in
`(oneRingComplex T i).oneSkeleton` if and only if `w.1 ≠ i`. -/
@[simp, grind =]
theorem oneSkeleton_oneRingComplex_center_adj_iff {T : AbstractSimplicialComplex V} {i : V}
    (w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    (oneRingComplex T i).oneSkeleton.Adj ⟨i, Or.inl rfl⟩ w ↔ w.1 ≠ i := by
  rw [oneSkeleton_oneRingComplex_spoke_adj_iff]
  exact ⟨fun hadj h ↦ hadj.ne h.symm, fun hne ↦ w.2.resolve_left hne⟩

/-- Whenever `i` has a cyclic vertex link in `T`, the center vertex `⟨i, Or.inl rfl⟩` also has a
cyclic vertex link in `oneRingComplex T i`. -/
theorem isLinkCycle_oneRingComplex_center {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    ((oneRingComplex T i).vertexLink ⟨i, Or.inl rfl⟩).IsLinkCycle := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, hc_adj, _⟩ := exists_cyclic_enum_triangles hlink
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let c' : Fin m → {v : V // v = i ∨ T.oneSkeleton.Adj i v} := fun r ↦ ⟨c r, Or.inr (hc_adj r)⟩
  have hc'_inj : Function.Injective c' := fun r s h ↦ hc_inj (congrArg Subtype.val h)
  have hpure : ((oneRingComplex T i).vertexLink i₀).IsPure 1 := by
    refine PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ ?_
    obtain ⟨hρ_ne, hi₀_not, hins⟩ := (oneRingComplex T i).mem_vertexLink_iff.mp hρ
    obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i (insert i₀ ρ)).mp hins
    let ρ_val : Finset V := ρ.image Subtype.val
    have hi_not : i ∉ ρ_val := fun hi_mem ↦ by
      obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hi_mem
      have hw_i₀ : w = i₀ := Subtype.ext hw_eq
      exact hi₀_not (hw_i₀ ▸ hw)
    have hins_sub : insert i ρ_val ⊆ τ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiτ
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx'
        exact hsub (Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)
    have hρ_lk : ρ_val ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
      ⟨hρ_ne.image _, hi_not, (T.isRelLowerSet_faces hτ).2 hins_sub (Finset.insert_nonempty _ _)⟩
    obtain ⟨η, hη, hρ_sub, hη_card⟩ :=
      PreAbstractSimplicialComplex.isPure_iff.mp (isLinkCycle_iff.mp hlink).2.1 ρ_val hρ_lk
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hη_card
    have htri_uw : IsTriangle T i u w := vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hη⟩)
    let u' : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨u, Or.inr htri_uw.adj_12⟩
    let w' : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨w, Or.inr htri_uw.adj_13⟩
    have huw' : u' ≠ w' := fun h ↦ huw (congrArg Subtype.val h)
    have hadj' : ((oneRingComplex T i).vertexLink i₀).oneSkeleton.Adj u' w' :=
      vertexLink_oneSkeleton_adj_iff_isTriangle.mpr
        ((isTriangle_oneRingComplex_iff (Or.inl rfl)).mpr htri_uw)
    refine ⟨{u', w'}, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj').2, fun z hz ↦ ?_,
      Finset.card_pair huw'⟩
    rcases Finset.mem_insert.mp (hρ_sub (Finset.mem_image_of_mem _ hz)) with hzu | hzw
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hzu))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hzw))))
  have hverts' : ((oneRingComplex T i).vertexLink i₀).vertices = Set.range c' := by
    ext v
    rw [(oneRingComplex T i).mem_vertices_vertexLink_iff, oneSkeleton_oneRingComplex_spoke_adj_iff,
      ← T.mem_vertices_vertexLink_iff, hverts]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩
  have hadj' : ∀ r s : Fin m,
      ((oneRingComplex T i).vertexLink i₀).oneSkeleton.Adj (c' r) (c' s) ↔ cycAdj m r s :=
    fun r s ↦ by
      rw [vertexLink_oneSkeleton_adj_iff_isTriangle, isTriangle_oneRingComplex_iff (Or.inl rfl),
        ← vertexLink_oneSkeleton_adj_iff_isTriangle, hadj]
  exact isLinkCycle_of_cyclic_enum hm hpure c' hc'_inj hverts' hadj'

/-- Whenever `(T.vertexLink i).IsLinkCycle`, the vertex type
`{v : V // v = i ∨ T.oneSkeleton.Adj i v}` of `oneRingComplex T i` is finite. -/
theorem finite_oneRing_vertices_of_isLinkCycle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    Finite {v : V // v = i ∨ T.oneSkeleton.Adj i v} := by
  obtain ⟨_, _, c, _, hverts, _, _, _⟩ := exists_cyclic_enum_triangles hlink
  have hfin_lk : (T.vertexLink i).vertices.Finite := hverts ▸ Set.finite_range c
  have hfin : {v : V | v = i ∨ T.oneSkeleton.Adj i v}.Finite :=
    (hfin_lk.insert i).subset fun v hv ↦ by
      rcases hv with hvi | hadj
      · rw [hvi]; exact Set.mem_insert i _
      · exact Set.mem_insert_of_mem i (T.mem_vertices_vertexLink_iff.mpr hadj)
  exact hfin.to_subtype

/-- Whenever `(T.vertexLink i).IsLinkCycle`, the boundary vertex subtype
`{v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} // v.1 ≠ i}` of `oneRingComplex T i` is nonempty. -/
theorem nonempty_oneRing_boundary_of_isLinkCycle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    Nonempty {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} // v.1 ≠ i} := by
  obtain ⟨m, hm, c, _, _, _, hc_adj, _⟩ := exists_cyclic_enum_triangles hlink
  exact ⟨⟨⟨c ⟨0, by omega⟩, Or.inr (hc_adj ⟨0, by omega⟩)⟩, (hc_adj ⟨0, by omega⟩).ne.symm⟩⟩

/-- Set-level nonemptiness of `{v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} | v.1 ≠ i}` under
`(T.vertexLink i).IsLinkCycle`. -/
theorem oneRing_boundary_nonempty_of_isLinkCycle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} | v.1 ≠ i}.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := nonempty_oneRing_boundary_of_isLinkCycle hlink
  exact ⟨v, hv⟩

/-- Under `(T.vertexLink i).IsLinkCycle`, the combinatorial boundary
`boundaryVertices (oneRingComplex T i) Set.univ` of `oneRingComplex T i` coincides with
`{v | v.1 ≠ i}`. -/
theorem boundaryVertices_oneRingComplex_eq_of_isLinkCycle {T : AbstractSimplicialComplex V}
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    boundaryVertices (oneRingComplex T i) Set.univ = {v | v.1 ≠ i} := by
  classical
  obtain ⟨m, hm, c, _, hverts, _, hc_adj, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  ext v
  simp only [mem_boundaryVertices_iff, Set.mem_univ, true_and, isInnerVertex_univ_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun hnot hvi ↦ by
      have hvi₀ : v = i₀ := Subtype.ext hvi
      exact hnot (hvi₀ ▸ isLinkCycle_oneRingComplex_center hlink),
    fun hne hv_cyc ↦ ?_⟩
  obtain ⟨r, hr⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr (v.2.resolve_left hne)
  let w : {u : V // u = i ∨ T.oneSkeleton.Adj i u} :=
    ⟨c (cycNext hm0 r), Or.inr (hc_adj (cycNext hm0 r))⟩
  have htri_vw : IsTriangle (oneRingComplex T i) v w i₀ := by
    refine (isTriangle_oneRingComplex_iff (Or.inr (Or.inr rfl))).mpr ?_
    have ht := (htri_c r).rot; rwa [hr] at ht
  have hw_adj_i₀ : ((oneRingComplex T i).vertexLink v).oneSkeleton.Adj w i₀ :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mpr htri_vw
  have hdeg2 : {z | ((oneRingComplex T i).vertexLink v).oneSkeleton.Adj w z}.ncard = 2 :=
    (isLinkCycle_iff.mp hv_cyc).2.2.2.2 w (mem_vertices_of_oneSkeleton_adj hw_adj_i₀.symm)
  have hset_eq : {z | ((oneRingComplex T i).vertexLink v).oneSkeleton.Adj w z} = {i₀} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hzi ↦ hzi ▸ hw_adj_i₀⟩
    have htri_z : IsTriangle (oneRingComplex T i) v w z :=
      vertexLink_oneSkeleton_adj_iff_isTriangle.mp hz
    by_contra hzi
    have hzi_val : z.1 ≠ i := fun h ↦ hzi (Subtype.ext h)
    have hwi_val : w.1 ≠ i := (hc_adj (cycNext hm0 r)).ne.symm
    obtain ⟨_, _, _, hmem⟩ := isTriangle_iff.mp htri_z
    obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
    have hsub_er : ({v.1, w.1, z.1} : Finset V) ⊆ τ.erase i := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_erase.mpr ⟨?_, hsub ?_⟩
      · rcases hx with rfl | rfl | rfl <;> assumption
      · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by simp)
    have her_lk : τ.erase i ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
      ⟨⟨v.1, hsub_er (by simp)⟩, Finset.notMem_erase i τ, by rwa [Finset.insert_erase hiτ]⟩
    have hle2 : (τ.erase i).card ≤ 2 := (isLinkCycle_iff.mp hlink).2.1.card_le her_lk
    have hcard3 : ({v.1, w.1, z.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem
          (by simp [Subtype.val_injective.ne htri_z.1, Subtype.val_injective.ne htri_z.2.2.1.symm]),
        Finset.card_pair (Subtype.val_injective.ne htri_z.2.1)]
    have hle := Finset.card_le_card hsub_er
    omega
  rw [hset_eq, Set.ncard_singleton] at hdeg2
  omega

/-- Maximum-at-center constancy on `oneRingComplex T i`: if two Delaunay planar geodesic embeddings
of `oneRingComplex T i` are discretely conformal with factor `u` satisfying
`u j ≤ u ⟨i, Or.inl rfl⟩` on `{j | j.1 ≠ i}`, then `u` is constant on `oneRingComplex T i`. -/
theorem euclidean_oneRing_const_of_le_center {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ φ' : (oneRingComplex T i).Realization → ℂ}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hφ' : IsGeodesicEmbedding (oneRingComplex T i) φ')
    (hdel : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ))
    (hdel' : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ'))
    {u : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) φ' a b =
        conformalScale u (inducedMetric (oneRingComplex T i) φ) a b)
    (hle : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u j ≤ u ⟨i, Or.inl rfl⟩) :
    ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = u ⟨i, Or.inl rfl⟩ := by
  have hlinkR := isLinkCycle_oneRingComplex_center hlink
  have heq := isLinkCycle_max_principle hlinkR hφ.isPLMetric_inducedMetric
    hφ'.isPLMetric_inducedMetric hdel hdel'
    (hφ.discreteCurvature_eq_zero Complex.finrank_real_complex hlinkR)
    (hφ'.discreteCurvature_eq_zero Complex.finrank_real_complex hlinkR) hconf
    fun j hadj ↦ hle j ((oneSkeleton_oneRingComplex_center_adj_iff j).mp hadj)
  intro w
  by_cases hwi : w.1 = i
  · exact congrArg u (Subtype.ext hwi)
  · exact heq w ((oneSkeleton_oneRingComplex_center_adj_iff w).mpr hwi)

/-- Minimum-at-center constancy on `oneRingComplex T i`: if two Delaunay planar geodesic embeddings
of `oneRingComplex T i` are discretely conformal with factor `u` satisfying
`u ⟨i, Or.inl rfl⟩ ≤ u j` on `{j | j.1 ≠ i}`, then `u` is constant on `oneRingComplex T i`. -/
theorem euclidean_oneRing_const_of_center_le {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ φ' : (oneRingComplex T i).Realization → ℂ}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hφ' : IsGeodesicEmbedding (oneRingComplex T i) φ')
    (hdel : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ))
    (hdel' : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ'))
    {u : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) φ' a b =
        conformalScale u (inducedMetric (oneRingComplex T i) φ) a b)
    (hge : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u ⟨i, Or.inl rfl⟩ ≤ u j) :
    ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = u ⟨i, Or.inl rfl⟩ := by
  have hlinkR := isLinkCycle_oneRingComplex_center hlink
  have heq := isLinkCycle_min_principle hlinkR hφ.isPLMetric_inducedMetric
    hφ'.isPLMetric_inducedMetric hdel hdel'
    (hφ.discreteCurvature_eq_zero Complex.finrank_real_complex hlinkR)
    (hφ'.discreteCurvature_eq_zero Complex.finrank_real_complex hlinkR) hconf
    fun j hadj ↦ hge j ((oneSkeleton_oneRingComplex_center_adj_iff j).mp hadj)
  intro w
  by_cases hwi : w.1 = i
  · exact congrArg u (Subtype.ext hwi)
  · exact heq w ((oneSkeleton_oneRingComplex_center_adj_iff w).mpr hwi)

/-- Two-sided boundary comparison and constancy principle on `oneRingComplex T i`: for any two
Delaunay planar geodesic embeddings `φ, φ'` of `oneRingComplex T i` with
`inducedMetric (oneRingComplex T i) φ' = conformalScale u (inducedMetric (oneRingComplex T i) φ)`
on edges, there exist boundary vertices `j_min, j_max` in `{v // v.1 ≠ i}` satisfying
`u j_min.1 ≤ u ⟨i, Or.inl rfl⟩ ≤ u j_max.1`, and either one-sided inequality across `{v // v.1 ≠ i}`
forces `u` to be constant on `oneRingComplex T i`. -/
theorem euclidean_oneRing_exists_le_and_ge {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ φ' : (oneRingComplex T i).Realization → ℂ}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hφ' : IsGeodesicEmbedding (oneRingComplex T i) φ')
    (hdel : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ))
    (hdel' : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ'))
    {u : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) φ' a b =
        conformalScale u (inducedMetric (oneRingComplex T i) φ) a b) :
    (∃ j_min : {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} // v.1 ≠ i},
        u j_min.1 ≤ u ⟨i, Or.inl rfl⟩) ∧
      (∃ j_max : {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} // v.1 ≠ i},
        u ⟨i, Or.inl rfl⟩ ≤ u j_max.1) ∧
      ((∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u ⟨i, Or.inl rfl⟩ ≤ u j) →
        ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = u ⟨i, Or.inl rfl⟩) ∧
      ((∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u j ≤ u ⟨i, Or.inl rfl⟩) →
        ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = u ⟨i, Or.inl rfl⟩) := by
  obtain ⟨b₀⟩ := nonempty_oneRing_boundary_of_isLinkCycle hlink
  have hmin_c := euclidean_oneRing_const_of_center_le hlink hφ hφ' hdel hdel' hconf
  have hmax_c := euclidean_oneRing_const_of_le_center hlink hφ hφ' hdel hdel' hconf
  refine ⟨?_, ?_, hmin_c, hmax_c⟩
  · by_contra! hgt
    exact (hgt b₀).ne' (hmin_c (fun j hj ↦ (hgt ⟨j, hj⟩).le) b₀.1)
  · by_contra! hlt
    exact (hlt b₀).ne (hmax_c (fun j hj ↦ (hlt ⟨j, hj⟩).le) b₀.1)

/-- Euclidean $1$-ring absolute-value maximum principle on `oneRingComplex T i`: for any two
Delaunay planar geodesic embeddings `φ, φ'` of `oneRingComplex T i` discretely conformal via `u`,
`max_{w ∈ R_i} |u w| ≤ max_{j ∈ ∂R_i} |u j|`, and if `|u|` attains its $1$-ring maximum at the
center `⟨i, Or.inl rfl⟩`, then `u` is constant on `oneRingComplex T i`. -/
theorem euclidean_oneRing_abs_max_principle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ φ' : (oneRingComplex T i).Realization → ℂ}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hφ' : IsGeodesicEmbedding (oneRingComplex T i) φ')
    (hdel : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ))
    (hdel' : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ'))
    {u : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) φ' a b =
        conformalScale u (inducedMetric (oneRingComplex T i) φ) a b) :
    (∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
        ∃ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i ∧ |u w| ≤ |u j|) ∧
      sSup (Set.range fun w ↦ |u w|) ≤
        sSup ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ |u j|) '' {j | j.1 ≠ i}) ∧
      ((∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, |u w| ≤ |u ⟨i, Or.inl rfl⟩|) →
        ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = u ⟨i, Or.inl rfl⟩) := by
  let _ : Finite {v : V // v = i ∨ T.oneSkeleton.Adj i v} :=
    finite_oneRing_vertices_of_isLinkCycle hlink
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let _ : Nonempty {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i₀⟩
  obtain ⟨⟨j_min, hj_min⟩, ⟨j_max, hj_max⟩, hmin_c, hmax_c⟩ :=
    euclidean_oneRing_exists_le_and_ge hlink hφ hφ' hdel hdel' hconf
  have hbd_vert : ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      ∃ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i ∧ |u w| ≤ |u j| := fun w ↦ by
    by_cases hwi : w.1 = i
    · have hw_eq : w = i₀ := Subtype.ext hwi; subst hw_eq
      rcases le_or_gt 0 (u i₀) with hnn | hneg
      · exact ⟨j_max.1, j_max.2, by rw [abs_of_nonneg hnn]; exact hj_max.trans (le_abs_self _)⟩
      · exact ⟨j_min.1, j_min.2, by
          rw [abs_of_neg hneg]; exact (neg_le_neg hj_min).trans (neg_le_abs _)⟩
    · exact ⟨w, hwi, le_rfl⟩
  have hsup : sSup (Set.range fun w ↦ |u w|) ≤
      sSup ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ |u j|) '' {j | j.1 ≠ i}) := by
    have hbdd : BddAbove ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ |u j|) ''
        {j | j.1 ≠ i}) := (Set.toFinite _).bddAbove
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨j, hj_ne, hle⟩ := hbd_vert w
    exact hle.trans (le_csSup hbdd ⟨j, hj_ne, rfl⟩)
  refine ⟨hbd_vert, hsup, fun hmax ↦ ?_⟩
  rcases le_or_gt 0 (u i₀) with hnn | hneg
  · exact hmax_c fun j _ ↦ (le_abs_self (u j)).trans ((hmax j).trans_eq (abs_of_nonneg hnn))
  · exact hmin_c fun j _ ↦ by
      have h1 := (neg_le_abs (u j)).trans ((hmax j).trans_eq (abs_of_neg hneg))
      linarith

/-- Ambient-complex wrapper for `euclidean_oneRing_abs_max_principle` around an interior vertex `i`
(`(T.vertexLink i).IsLinkCycle`) for Delaunay planar geodesic embeddings
`φ, φ' : T.Realization → ℂ`. -/
theorem euclidean_oneRing_abs_max_principle_ambient {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ')
    (hdel : IsDelaunay T (inducedMetric T φ)) (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) :
    (∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) →
        ∃ j : V, T.oneSkeleton.Adj i j ∧ |u v| ≤ |u j|) ∧
      sSup ((fun v ↦ |u v|) '' {v : V | v = i ∨ T.oneSkeleton.Adj i v}) ≤
        sSup ((fun j ↦ |u j|) '' {j : V | T.oneSkeleton.Adj i j}) ∧
      ((∀ j : V, T.oneSkeleton.Adj i j → |u j| ≤ |u i|) →
        ∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) → u v = u i) := by
  classical
  let ψ := φ ∘ (oneRingInclusion T i).realizationMap
  let ψ' := φ' ∘ (oneRingInclusion T i).realizationMap
  have hmet (g : T.Realization → ℂ) (a b : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      inducedMetric (oneRingComplex T i) (g ∘ (oneRingInclusion T i).realizationMap) a b =
        inducedMetric T g a.1 b.1 := by
    simp only [inducedMetric_apply, Function.comp_apply, oneRingInclusion_realizationMap_vertex]
  have htri_amb {a b c : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (htri : IsTriangle (oneRingComplex T i) a b c) : IsTriangle T a.1 b.1 c.1 := by
    obtain ⟨hab, hbc, hca, hmem⟩ := isTriangle_iff.mp htri
    obtain ⟨_, τ, hτ, _, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
    refine isTriangle_iff.mpr ⟨Subtype.val_injective.ne hab, Subtype.val_injective.ne hbc,
      Subtype.val_injective.ne hca, (T.isRelLowerSet_faces hτ).2 ?_ (by simp)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hsub (Finset.mem_image_of_mem _ (by simp))
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hsub (Finset.mem_image_of_mem _ (by simp))
      · rw [Finset.mem_singleton.mp hx2]
        exact hsub (Finset.mem_image_of_mem _ (by simp))
  have hdelR (g : T.Realization → ℂ) (hd : IsDelaunay T (inducedMetric T g)) :
      IsDelaunay (oneRingComplex T i)
        (inducedMetric (oneRingComplex T i) (g ∘ (oneRingInclusion T i).realizationMap)) := by
    intro a b k₁ k₂ hne hk₁ hk₂
    have hang (k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        triAngle (inducedMetric (oneRingComplex T i) (g ∘ (oneRingInclusion T i).realizationMap))
          k a b = triAngle (inducedMetric T g) k.1 a.1 b.1 := by
      simp only [triAngle_def, triCosAngle_def, hmet]
    rw [hang k₁, hang k₂]
    exact hd a.1 b.1 k₁.1 k₂.1 (Subtype.val_injective.ne hne) (htri_amb hk₁) (htri_amb hk₂)
  have hconfR : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) ψ' a b =
        conformalScale (u ∘ Subtype.val) (inducedMetric (oneRingComplex T i) ψ) a b := by
    intro a b hadj
    rw [hmet φ' a b, hconf a.1 b.1 (oneSkeleton_adj_of_oneRingComplex_adj hadj)]
    simp only [conformalScale_apply, Function.comp_apply, ← hmet φ a b]
    rfl
  obtain ⟨hbd, hsup, hconst⟩ := euclidean_oneRing_abs_max_principle hlink
    (IsGeodesicEmbedding.comp_oneRingInclusion hφ i)
    (IsGeodesicEmbedding.comp_oneRingInclusion hφ' i)
    (hdelR φ hdel) (hdelR φ' hdel') hconfR
  have hset1 : (Set.range fun w : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ |u w.1|) =
      (fun v ↦ |u v|) '' {v : V | v = i ∨ T.oneSkeleton.Adj i v} := by
    ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, hw⟩, fun ⟨v, hv, hx⟩ ↦ ⟨⟨v, hv⟩, hx⟩⟩
  have hset2 : ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ |u j.1|) ''
        {j | j.1 ≠ i}) = (fun j ↦ |u j|) '' {j : V | T.oneSkeleton.Adj i j} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j.1, j.2.resolve_left hj, hx⟩,
      fun ⟨j, hadj, hx⟩ ↦ ⟨⟨j, Or.inr hadj⟩, hadj.ne.symm, hx⟩⟩
  refine ⟨fun v hv ↦ ?_, by simpa only [Function.comp_apply, hset1, hset2] using hsup,
    fun hle v hv ↦ ?_⟩
  · obtain ⟨j, hj_ne, hle⟩ := hbd ⟨v, hv⟩
    exact ⟨j.1, j.2.resolve_left hj_ne, hle⟩
  · refine hconst (fun w ↦ ?_) ⟨v, hv⟩
    rcases w.2 with hwi | hadj
    · simp [Function.comp_apply, hwi]
    · exact hle w.1 hadj

end OneRingMaxPrinciple

/-! ### 2. Compact Surface Euclidean Maximum Principle and Sharp Repaired Constancy -/

section CompactSurfaceMaxPrinciple

variable {V : Type*}

private lemma not_isLinkCycle_of_re_ge_neighbors {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    (hle : ∀ j : V, T.oneSkeleton.Adj i j → (φ (T.vertex j)).re ≤ (φ (T.vertex i)).re) : False := by
  classical
  let S : Set ℂ := {z : ℂ | z.re ≤ (φ (T.vertex i)).re}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    simp only [S, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    calc a * x.re + b * y.re
        ≤ a * (φ (T.vertex i)).re + b * (φ (T.vertex i)).re :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * (φ (T.vertex i)).re := by ring
      _ = (φ (T.vertex i)).re := by rw [hab, one_mul]
  have hstar_sub : φ '' closedStar T i ⊆ S := by
    rintro _ ⟨x, hx_star, rfl⟩
    obtain ⟨σ, hσ, hiσ, hx_supp⟩ := mem_closedStar_iff.mp hx_star
    obtain ⟨τ, hτ, hστ, hτ_card⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hsurf.1 σ hσ
    have hiτ : i ∈ τ := hστ hiσ
    obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hiτ, hτ_card])
    have hij : i ≠ j := by
      rintro rfl; exact Finset.notMem_erase i τ (herase ▸ Finset.mem_insert_self i {k})
    have hik : i ≠ k := by
      rintro rfl; exact Finset.notMem_erase i τ
        (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
    have hτ_eq : τ = {i, j, k} := by rw [← Finset.insert_erase hiτ, herase]
    have htri : IsTriangle T i j k :=
      isTriangle_iff.mpr ⟨hij, hjk, hik.symm, hτ_eq ▸ mem_toPreAbstractSimplicialComplex.mp hτ⟩
    have hmem_cl : φ x ∈ φ '' closedSimplex T {i, j, k} := ⟨x, hx_supp.trans (hτ_eq ▸ hστ), rfl⟩
    rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (hτ_eq ▸ mem_toPreAbstractSimplicialComplex.mp hτ) (by simp)] at hmem_cl
    refine convexHull_min ?_ hS_conv hmem_cl
    rintro _ (rfl | rfl | rfl)
    · exact le_refl (φ (T.vertex i)).re
    · exact hle j htri.adj_12
    · exact hle k htri.adj_13
  have hint := hφ.vertex_mem_interior_image_closedStar Complex.finrank_real_complex hlink
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let z : ℂ := φ (T.vertex i) + ((δ / 2 : ℝ) : ℂ)
  have hz_ball : z ∈ Metric.ball (φ (T.vertex i)) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - φ (T.vertex i) = ((δ / 2 : ℝ) : ℂ) := by dsimp [z]; abel
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz_re : z.re ≤ (φ (T.vertex i)).re := hstar_sub (hball hz_ball)
  simp only [z, Complex.add_re, Complex.ofReal_re] at hz_re
  linarith

/-- Every nonempty finite locally finite triangulated surface admitting a planar geodesic embedding
`φ : T.Realization → ℂ` has a nonempty set of boundary vertices `boundaryVertices T Set.univ`. -/
theorem boundaryVertices_nonempty_of_fintype_geodesicEmbedding [Finite V] [Nonempty V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    (boundaryVertices T Set.univ).Nonempty := by
  cases nonempty_fintype V
  obtain ⟨v₀, -, hv₀_max⟩ :=
    Finset.univ.exists_max_image (fun v ↦ (φ (T.vertex v)).re) Finset.univ_nonempty
  refine ⟨v₀, mem_boundaryVertices_iff.mpr ⟨Set.mem_univ v₀, fun hinner ↦ ?_⟩⟩
  exact not_isLinkCycle_of_re_ge_neighbors hsurf hφ (isInnerVertex_univ_iff.mp hinner)
    fun j _ ↦ hv₀_max j (Finset.mem_univ j)

/-- Unconditional compact-surface Euclidean maximum principle: for any finite nonempty locally
finite triangulated surface `T` and any two Delaunay planar geodesic embeddings `φ, φ'` discretely
conformal via `u`, every vertex `v : V` satisfies `|u v| ≤ |u b|` for some boundary vertex
`b ∈ boundaryVertices T Set.univ` (and equivalently in `Finset.sup'` form). -/
theorem euclidean_compact_abs_max_principle [Fintype V] [Nonempty V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ')
    (hdel : IsDelaunay T (inducedMetric T φ)) (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) :
    (∀ v : V, ∃ b ∈ boundaryVertices T Set.univ, |u v| ≤ |u b|) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun v ↦ |u v|) ≤
        (Set.toFinite (boundaryVertices T Set.univ)).toFinset.sup'
          ((Set.toFinite (boundaryVertices T Set.univ)).toFinset_nonempty.mpr
            (boundaryVertices_nonempty_of_fintype_geodesicEmbedding hsurf hφ))
          (fun b ↦ |u b|) := by
  classical
  obtain ⟨v₀, -, hv₀_max⟩ :=
    Finset.univ.exists_max_image (fun v ↦ |u v|) Finset.univ_nonempty
  have hex_b : ∃ b ∈ boundaryVertices T Set.univ, |u v₀| ≤ |u b| := by
    by_contra! hlt
    let C : Finset V := Finset.univ.filter (fun v ↦ u v = u v₀)
    obtain ⟨v_star, hv_star_C, hv_star_re⟩ := C.exists_max_image
      (fun v ↦ (φ (T.vertex v)).re) ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, rfl⟩⟩
    have hu_star : u v_star = u v₀ := (Finset.mem_filter.mp hv_star_C).2
    have hlink_star : (T.vertexLink v_star).IsLinkCycle := by
      by_contra hnot_cyc
      have hb : v_star ∈ boundaryVertices T Set.univ := mem_boundaryVertices_iff.mpr
        ⟨Set.mem_univ _, fun h ↦ hnot_cyc (isInnerVertex_univ_iff.mp h)⟩
      exact (hlt v_star hb).ne (congrArg abs hu_star)
    have hconst_star := (euclidean_oneRing_abs_max_principle_ambient hlink_star hφ hφ' hdel hdel'
      hconf).2.2 (fun j _ ↦ by rw [hu_star]; exact hv₀_max j (Finset.mem_univ j))
    exact not_isLinkCycle_of_re_ge_neighbors hsurf hφ hlink_star fun j hadj ↦
      hv_star_re j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (hconst_star j (Or.inr hadj)).trans hu_star⟩)
  have hpt : ∀ v : V, ∃ b ∈ boundaryVertices T Set.univ, |u v| ≤ |u b| := fun v ↦ by
    obtain ⟨b, hb, hle⟩ := hex_b
    exact ⟨b, hb, (hv₀_max v (Finset.mem_univ v)).trans hle⟩
  refine ⟨hpt, Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_⟩
  obtain ⟨b, hb, hle⟩ := hpt v
  exact hle.trans (Finset.le_sup' (f := fun x ↦ |u x|) ((Set.toFinite _).mem_toFinset.mpr hb))

/-- Sharp interior-reachability propagation of constancy: if an interior vertex
`i₀ ∈ innerVertices T Set.univ` attains `max_{v : V} |u v|`, then `i₀` belongs to its
interior-reachable set `S`, and `u w = u i₀` holds for every `w ∈ S` and every $1$-skeleton
neighbor of `S`. -/
theorem euclidean_compact_const_on_interior_closure
    {T : AbstractSimplicialComplex V} {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ')
    (hdel : IsDelaunay T (inducedMetric T φ)) (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    {i₀ : V} (hi₀ : i₀ ∈ innerVertices T Set.univ) (hmax : ∀ v : V, |u v| ≤ |u i₀|) :
    let S : Set V := {w ∈ innerVertices T Set.univ |
      Relation.ReflTransGen
        (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
          T.oneSkeleton.Adj a b) i₀ w}
    i₀ ∈ S ∧ (∀ w ∈ S, u w = u i₀) ∧ ∀ w ∈ S, ∀ z : V, T.oneSkeleton.Adj w z → u z = u i₀ := by
  intro S
  have hstep : ∀ {a : V}, a ∈ innerVertices T Set.univ → u a = u i₀ →
      ∀ z : V, T.oneSkeleton.Adj a z → u z = u i₀ := fun {a} ha hua z hadj ↦ by
    have hlink_a : (T.vertexLink a).IsLinkCycle :=
      isInnerVertex_univ_iff.mp (mem_innerVertices_iff.mp ha)
    have hconst := (euclidean_oneRing_abs_max_principle_ambient hlink_a hφ hφ' hdel hdel'
      hconf).2.2 (fun j _ ↦ by rw [hua]; exact hmax j)
    exact (hconst z (Or.inr hadj)).trans hua
  have hS_eq : ∀ w ∈ S, u w = u i₀ := by
    rintro w ⟨-, hw_rel⟩
    induction hw_rel with
    | refl => rfl
    | @tail b c _ hbc ih => exact hstep hbc.1 ih c hbc.2.2
  exact ⟨⟨hi₀, Relation.ReflTransGen.refl⟩, hS_eq, fun w hw z hadj ↦ hstep hw.1 (hS_eq w hw) z hadj⟩

/-- Sharp global constancy criterion when `|u|` attains its global maximum at an interior vertex:
if `innerVertices T Set.univ` is connected in the induced $1$-skeleton and every vertex belongs to
or has a neighbor in `innerVertices T Set.univ` (no chordal boundary flap), then `u` is globally
constant on `V`. -/
theorem euclidean_compact_const_of_interior_abs_max
    {T : AbstractSimplicialComplex V} {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ')
    (hdel : IsDelaunay T (inducedMetric T φ)) (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    (hconn : (T.oneSkeleton.induce (innerVertices T Set.univ)).Preconnected)
    (hflap : ∀ v : V,
      v ∈ innerVertices T Set.univ ∨ ∃ w ∈ innerVertices T Set.univ, T.oneSkeleton.Adj v w)
    (hex : ∃ i₀ ∈ innerVertices T Set.univ, ∀ v : V, |u v| ≤ |u i₀|) :
    ∀ a b : V, u a = u b := by
  obtain ⟨i₀, hi₀, hmax⟩ := hex
  obtain ⟨-, hcl1, hcl2⟩ :=
    euclidean_compact_const_on_interior_closure hφ hφ' hdel hdel' hconf hi₀ hmax
  have hwalk_rel : ∀ {x y : innerVertices T Set.univ},
      (T.oneSkeleton.induce (innerVertices T Set.univ)).Walk x y →
      Relation.ReflTransGen
        (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
          T.oneSkeleton.Adj a b) x.1 y.1 := by
    intro x y p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b c hadj _ ih =>
      exact (Relation.ReflTransGen.single ⟨a.2, b.2, hadj⟩).trans ih
  have hmem_S : ∀ w ∈ innerVertices T Set.univ,
      w ∈ {w ∈ innerVertices T Set.univ |
        Relation.ReflTransGen
          (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
            T.oneSkeleton.Adj a b) i₀ w} := fun w hw ↦ by
    obtain ⟨p⟩ := hconn ⟨i₀, hi₀⟩ ⟨w, hw⟩
    exact ⟨hw, hwalk_rel p⟩
  have hall : ∀ v : V, u v = u i₀ := fun v ↦ by
    rcases hflap v with hv | ⟨w, hw, hadj⟩
    · exact hcl1 v (hmem_S v hv)
    · exact hcl2 w (hmem_S w hw) v hadj.symm
  exact fun a b ↦ (hall a).trans (hall b).symm

end CompactSurfaceMaxPrinciple

/-! ### 3. Dividing-Chord Counterexample on a Compact Triangulated Disk -/

section DividingChordCounterexample

private def chordTri : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 3} | 1 => {1, 2, 3} | 2 => {2, 0, 3} | 3 => {0, 1, 4}

private def chordTris : Finset (Finset (Fin 5)) := Finset.univ.image chordTri

private lemma chordCover (v : Fin 5) : ∃ t ∈ chordTris, v ∈ t := by fin_cases v <;> decide

/-- Four-triangle compact disk triangulation on `Fin 5` generated by `{0, 1, 3}`, `{1, 2, 3}`,
`{2, 0, 3}`, and the boundary flap `{0, 1, 4}` across the dividing chord `{0, 1}`. -/
def chordComplex : AbstractSimplicialComplex (Fin 5) :=
  AbstractSimplicialComplex.ofTriangles chordTris chordCover

/-- Face membership in `chordComplex`: nonempty subsets of `{0, 1, 3}`, `{1, 2, 3}`, `{2, 0, 3}`,
or `{0, 1, 4}`. -/
@[simp, grind =]
lemma mem_chordComplex_iff {σ : Finset (Fin 5)} :
    σ ∈ chordComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {1, 2, 3} ∨ σ ⊆ {2, 0, 3} ∨ σ ⊆ {0, 1, 4}) := by
  dsimp only [chordComplex]
  rw [AbstractSimplicialComplex.mem_ofTriangles_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [chordTris, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.isValue, Fin.exists_fin_zero, or_false]
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨{0, 1, 3}, Or.inl rfl, h⟩
    · exact ⟨{1, 2, 3}, Or.inr (Or.inl rfl), h⟩
    · exact ⟨{2, 0, 3}, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨{0, 1, 4}, Or.inr (Or.inr (Or.inr rfl)), h⟩

private lemma chordTri_card_three (t : Finset (Fin 5)) (ht : t ∈ chordTris) : t.card = 3 := by
  decide +revert

private def chordHasTri (v u w : Fin 5) : Bool :=
  u != w && v != u && v != w &&
    (List.finRange 4).any fun r ↦ decide (v ∈ chordTri r ∧ u ∈ chordTri r ∧ w ∈ chordTri r)

private def chordHasEdge (v u : Fin 5) : Bool :=
  v != u && (List.finRange 4).any fun r ↦ decide (v ∈ chordTri r ∧ u ∈ chordTri r)

private lemma chordComplex_link_adj_iff (v u w : Fin 5) :
    (chordComplex.vertexLink v).oneSkeleton.Adj u w ↔ chordHasTri v u w = true := by
  dsimp only [chordComplex]
  rw [ofTriangles_vertexLink_adj]
  simp [chordTris, chordHasTri, and_assoc]

private lemma chordComplex_link_vert_iff (v u : Fin 5) :
    u ∈ (chordComplex.vertexLink v).vertices ↔ chordHasEdge v u = true := by
  dsimp only [chordComplex]
  rw [ofTriangles_vertexLink_mem_vertices]
  simp [chordTris, chordHasEdge, ne_comm]

private def chordLinkPathWitness : Fin 5 → List (Fin 5)
  | 0 => [4, 1, 3, 2] | 1 => [4, 0, 3, 2] | 2 => [0, 3, 1] | 3 => [] | 4 => [0, 1]

private def chordChainP : List (Fin 5) → List (Fin 5 × Fin 5)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: chordChainP (b :: r)

private lemma chord_reachable_of_chainP {G : SimpleGraph (Fin 5)} :
    ∀ {xs : List (Fin 5)}, (∀ p ∈ chordChainP xs, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [chordChainP])).reachable
    have ih := chord_reachable_of_chainP (xs := b :: r)
      (fun p hp ↦ hch p (by simp [chordChainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private def chordWheel : Fin 3 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2

private lemma chordComplex_vertexLink_three_isLinkCycle :
    (chordComplex.vertexLink 3).IsLinkCycle := by
  refine isLinkCycle_of_cyclic_enum (by omega : 3 ≤ 3)
    (ofTriangles_vertexLink_isPure_one chordCover chordTri_card_three 3)
    chordWheel (by decide) ?_ ?_
  · have hverts : (chordComplex.vertexLink 3).vertices = ↑(({0, 1, 2} : Finset (Fin 5))) := by
      ext v; rw [chordComplex_link_vert_iff]; fin_cases v <;> decide
    rw [hverts]
    ext v
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_range,
      Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]
    simp [chordWheel, eq_comm]
  · intro i j
    rw [chordComplex_link_adj_iff, cycAdj_iff]
    fin_cases i <;> fin_cases j <;> decide

private lemma chordComplex_vertexLink_isLinkPath_of_ne_three {v : Fin 5} (hv : v ≠ 3) :
    (chordComplex.vertexLink v).IsLinkPath := by
  have hpure : (chordComplex.vertexLink v).IsPure 1 :=
    ofTriangles_vertexLink_isPure_one chordCover chordTri_card_three v
  have hdeg_eq (u : Fin 5) :
      ({w : Fin 5 | (chordComplex.vertexLink v).oneSkeleton.Adj u w}).ncard =
        ((List.finRange 5).filter (chordHasTri v u)).length := by
    have hset : {w : Fin 5 | (chordComplex.vertexLink v).oneSkeleton.Adj u w} =
        ↑(((List.finRange 5).filter (chordHasTri v u)).toFinset) := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, true_and, chordComplex_link_adj_iff]
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  have hchk : (List.finRange 5).any (chordHasEdge v) && (List.finRange 5).all (fun u ↦
      !chordHasEdge v u || (decide (u ∈ chordLinkPathWitness v) &&
        (((List.finRange 5).filter (chordHasTri v u)).length == 1 ||
         ((List.finRange 5).filter (chordHasTri v u)).length == 2))) &&
      (chordChainP (chordLinkPathWitness v)).all (fun p ↦ chordHasTri v p.1 p.2) &&
      (((List.finRange 5).filter fun u ↦ chordHasEdge v u &&
        (((List.finRange 5).filter (chordHasTri v u)).length == 1)).length == 2) = true := by
    fin_cases v <;> first | exact absurd rfl hv | decide
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩, hdeg1⟩ := hchk
  have hinfo (u : Fin 5) (hu : u ∈ (chordComplex.vertexLink v).vertices) :
      u ∈ chordLinkPathWitness v ∧ (((List.finRange 5).filter (chordHasTri v u)).length = 1 ∨
        ((List.finRange 5).filter (chordHasTri v u)).length = 2) :=
    (hvu u (List.mem_finRange u)).elim
      (fun h0 ↦ absurd ((chordComplex_link_vert_iff v u).mp hu) (by rw [h0]; decide)) id
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
       ⟨u₀, (chordComplex_link_vert_iff v u₀).mpr hu₀⟩,
     fun u hu w hw ↦ chord_reachable_of_chainP
       (fun p hp ↦ (chordComplex_link_adj_iff v p.1 p.2).mpr (hch p hp))
       u (hinfo u hu).1 w (hinfo w hw).1,
     fun u hu ↦ by rw [hdeg_eq u]; exact (hinfo u hu).2, ?_⟩
  have hset : {u ∈ (chordComplex.vertexLink v).vertices |
        ({w : Fin 5 | (chordComplex.vertexLink v).oneSkeleton.Adj u w}).ncard = 1} =
      ↑(((List.finRange 5).filter fun u ↦ chordHasEdge v u &&
        (((List.finRange 5).filter (chordHasTri v u)).length == 1)).toFinset) := by
    ext u
    simp only [Set.mem_sep_iff, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    rw [chordComplex_link_vert_iff, hdeg_eq u]
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _), hdeg1]

/-- `chordComplex` is a locally finite triangulated surface (`IsPure 2`, `3` has a $3$-cycle link,
and `0, 1, 2, 4` have path links). -/
theorem chordComplex_isLocallyFiniteSurface : IsLocallyFiniteSurface chordComplex := by
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_, fun v ↦ ?_⟩
  · have hσ' : σ ∈ chordComplex := mem_toPreAbstractSimplicialComplex.mp hσ
    dsimp only [chordComplex] at hσ'
    obtain ⟨hne, t, ht, hsub⟩ := AbstractSimplicialComplex.mem_ofTriangles_iff.mp hσ'
    refine ⟨t, mem_toPreAbstractSimplicialComplex.mpr ?_, hsub, chordTri_card_three t ht⟩
    dsimp only [chordComplex]
    exact AbstractSimplicialComplex.mem_ofTriangles_iff.mpr ⟨hne.mono hsub, t, ht, le_rfl⟩
  · by_cases hv : v = 3
    · exact Or.inl (hv ▸ chordComplex_vertexLink_three_isLinkCycle)
    · exact Or.inr (chordComplex_vertexLink_isLinkPath_of_ne_three hv)

/-- The $1$-skeleton of `chordComplex` is connected. -/
theorem chordComplex_connected : chordComplex.oneSkeleton.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj0 (w : Fin 5) (hw : w ≠ 0) : chordComplex.oneSkeleton.Adj 0 w := by
    rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_chordComplex_iff]
    fin_cases w <;> first | exact absurd rfl hw | decide
  have hreach0 (w : Fin 5) : chordComplex.oneSkeleton.Reachable 0 w := by
    by_cases hw : w = 0
    · subst hw; exact SimpleGraph.Reachable.refl 0
    · exact (hadj0 w hw).reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- The set of interior vertices of `chordComplex` is the singleton `{3}`. -/
theorem chordComplex_innerVertices_eq : innerVertices chordComplex Set.univ = {3} := by
  ext v
  rw [mem_innerVertices_iff, isInnerVertex_univ_iff, Set.mem_singleton_iff]
  refine ⟨fun hcyc ↦ ?_, fun hv ↦ hv ▸ chordComplex_vertexLink_three_isLinkCycle⟩
  by_contra hv
  have hpath := chordComplex_vertexLink_isLinkPath_of_ne_three hv
  obtain ⟨a, b, _, hend⟩ := Set.ncard_eq_two.mp (isLinkPath_iff.mp hpath).2.2.2.2.2
  have ha : a ∈ (chordComplex.vertexLink v).vertices ∧
      ({w : Fin 5 | (chordComplex.vertexLink v).oneSkeleton.Adj a w}).ncard = 1 :=
    (Set.ext_iff.mp hend a).mpr (by simp)
  have ha2 := (isLinkCycle_iff.mp hcyc).2.2.2.2 a ha.1
  omega

/-- The set of boundary vertices of `chordComplex` is `{0, 1, 2, 4}`. -/
theorem chordComplex_boundaryVertices_eq :
    boundaryVertices chordComplex Set.univ = {0, 1, 2, 4} := by
  ext v
  rw [boundaryVertices_def, chordComplex_innerVertices_eq]
  fin_cases v <;> simp

/-- Reference planar vertex coordinates on `chordComplex`:
`0 ↦ 1`, `1 ↦ -1/2 + I * √3/2`, `2 ↦ -1/2 - I * √3/2`, `3 ↦ 0`, `4 ↦ 3 * (1/2 + I * √3/2)`. -/
noncomputable def chordVert : Fin 5 → ℂ
  | 0 => 1
  | 1 => -1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  | 2 => -1 / 2 - Complex.I * (Real.sqrt 3 / 2)
  | 3 => 0
  | 4 => 3 * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))

/-- Definitional unfolding of `chordVert`. -/
lemma chordVert_def (v : Fin 5) :
    chordVert v = match v with
      | 0 => 1
      | 1 => -1 / 2 + Complex.I * (Real.sqrt 3 / 2)
      | 2 => -1 / 2 - Complex.I * (Real.sqrt 3 / 2)
      | 3 => 0
      | 4 => 3 * (1 / 2 + Complex.I * (Real.sqrt 3 / 2)) := by rfl

/-- Deformed planar vertex coordinates on `chordComplex`:
`0 ↦ 2 * z_0`, `1 ↦ 2 * z_1`, `2 ↦ 2 * z_2`, `3 ↦ 0`, `4 ↦ (1 + √11) * (1/2 + I * √3/2)`. -/
noncomputable def chordVert' : Fin 5 → ℂ
  | 0 => 2 * chordVert 0
  | 1 => 2 * chordVert 1
  | 2 => 2 * chordVert 2
  | 3 => 0
  | 4 => (1 + Real.sqrt 11) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))

/-- Definitional unfolding of `chordVert'`. -/
lemma chordVert'_def (v : Fin 5) :
    chordVert' v = match v with
      | 0 => 2 * chordVert 0
      | 1 => 2 * chordVert 1
      | 2 => 2 * chordVert 2
      | 3 => 0
      | 4 => (1 + Real.sqrt 11) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2)) := by rfl

/-- Reference planar barycentric geodesic embedding of `chordComplex` interpolating `chordVert`. -/
noncomputable def chordPhi : chordComplex.Realization → ℂ :=
  baryEmbedding chordComplex (fun x ↦ x.1.sum fun v c ↦ c • chordVert v)

/-- Definitional unfolding of `chordPhi`. -/
lemma chordPhi_def :
    chordPhi = baryEmbedding chordComplex (fun x ↦ x.1.sum fun v c ↦ c • chordVert v) := by rfl

/-- Deformed planar barycentric geodesic embedding of `chordComplex` interpolating `chordVert'`. -/
noncomputable def chordPhi' : chordComplex.Realization → ℂ :=
  baryEmbedding chordComplex (fun x ↦ x.1.sum fun v c ↦ c • chordVert' v)

/-- Definitional unfolding of `chordPhi'`. -/
lemma chordPhi'_def :
    chordPhi' = baryEmbedding chordComplex (fun x ↦ x.1.sum fun v c ↦ c • chordVert' v) := by rfl

/-- `chordPhi` evaluates to `chordVert v` at each vertex `v : Fin 5`. -/
@[simp, grind =]
lemma chordPhi_vertex (v : Fin 5) : chordPhi (chordComplex.vertex v) = chordVert v := by
  rw [chordPhi_def, baryEmbedding_vertex, vertex_val,
    Finsupp.sum_single_index (zero_smul ℝ (chordVert v)), one_smul]

/-- `chordPhi'` evaluates to `chordVert' v` at each vertex `v : Fin 5`. -/
@[simp, grind =]
lemma chordPhi'_vertex (v : Fin 5) : chordPhi' (chordComplex.vertex v) = chordVert' v := by
  rw [chordPhi'_def, baryEmbedding_vertex, vertex_val,
    Finsupp.sum_single_index (zero_smul ℝ (chordVert' v)), one_smul]

private noncomputable def chordParamVert (s t : ℝ) : Fin 5 → ℂ
  | 0 => (s : ℂ)
  | 1 => (s : ℂ) * (-1 / 2 + Complex.I * (Real.sqrt 3 / 2))
  | 2 => (s : ℂ) * (-1 / 2 - Complex.I * (Real.sqrt 3 / 2))
  | 3 => 0
  | 4 => (t : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))

private noncomputable def chordParamEmbed (s t : ℝ) (x : chordComplex.Realization) : ℂ :=
  ∑ v : Fin 5, x.1 v • chordParamVert s t v

private lemma chordParamEmbed_vertex (s t : ℝ) (v : Fin 5) :
    chordParamEmbed s t (chordComplex.vertex v) = chordParamVert s t v := by
  simp only [chordParamEmbed, vertex_val]
  rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [Finsupp.single_eq_of_ne hwv])
    (fun hv ↦ (hv (Finset.mem_univ v)).elim)]
  simp

private lemma chordPhi_eq_param : chordPhi = chordParamEmbed 1 3 := by
  ext x
  rw [chordPhi_def, baryEmbedding_def, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _)
      (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (x.1 v • ·) ?_
  rw [vertex_val, Finsupp.sum_single_index (zero_smul ℝ (chordVert v)), one_smul]
  fin_cases v <;> simp [chordVert, chordParamVert]

private lemma chordPhi'_eq_param : chordPhi' = chordParamEmbed 2 (1 + Real.sqrt 11) := by
  ext x
  rw [chordPhi'_def, baryEmbedding_def, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _)
      (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (x.1 v • ·) ?_
  rw [vertex_val, Finsupp.sum_single_index (zero_smul ℝ (chordVert' v)), one_smul]
  fin_cases v <;> simp [chordVert', chordVert, chordParamVert]

private lemma chordRealization_support_props (x : chordComplex.Realization) :
    x.1 0 + x.1 1 + x.1 2 + x.1 3 + x.1 4 = 1 ∧
      (x.1 4 = 0 ∨ (x.1 2 = 0 ∧ x.1 3 = 0)) ∧
      (x.1 0 = 0 ∨ x.1 1 = 0 ∨ x.1 2 = 0) := by
  have hsum := Realization.sum_eq_one chordComplex x
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_five] at hsum
  obtain ⟨_, hcases⟩ := mem_chordComplex_iff.mp (support_mem chordComplex x)
  have hz_not {v : Fin 5} {σ : Finset (Fin 5)} (hsub : x.1.support ⊆ σ) (hv : v ∉ σ) :
      x.1 v = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hv (hsub h)
  rcases hcases with h0 | h1 | h2 | h3
  · exact ⟨hsum, Or.inl (hz_not h0 (by decide)), Or.inr (Or.inr (hz_not h0 (by decide)))⟩
  · exact ⟨hsum, Or.inl (hz_not h1 (by decide)), Or.inl (hz_not h1 (by decide))⟩
  · exact ⟨hsum, Or.inl (hz_not h2 (by decide)), Or.inr (Or.inl (hz_not h2 (by decide)))⟩
  · exact ⟨hsum, Or.inr ⟨hz_not h3 (by decide), hz_not h3 (by decide)⟩,
      Or.inr (Or.inr (hz_not h3 (by decide)))⟩

private lemma chordParamVert_re (s t : ℝ) : ∀ v : Fin 5,
    (chordParamVert s t v).re = match v with
      | 0 => s | 1 => s * (-1 / 2) | 2 => s * (-1 / 2) | 3 => 0 | 4 => t / 2
  | 0 | 1 | 2 | 3 | 4 => by simp [chordParamVert, div_eq_mul_inv]

private lemma chordParamVert_im (s t : ℝ) : ∀ v : Fin 5,
    (chordParamVert s t v).im = match v with
      | 0 => 0 | 1 => s * (Real.sqrt 3 / 2) | 2 => -(s * (Real.sqrt 3 / 2))
      | 3 => 0 | 4 => t * (Real.sqrt 3 / 2)
  | 0 | 1 | 2 | 3 | 4 => by simp [chordParamVert, mul_neg]

private lemma chordParamEmbed_re_im (s t : ℝ) (z : chordComplex.Realization) :
    (chordParamEmbed s t z).re =
        z.1 0 * s + z.1 1 * (s * (-1 / 2)) + z.1 2 * (s * (-1 / 2)) + z.1 4 * (t / 2) ∧
      (chordParamEmbed s t z).im =
        z.1 1 * (s * (Real.sqrt 3 / 2)) - z.1 2 * (s * (Real.sqrt 3 / 2)) +
          z.1 4 * (t * (Real.sqrt 3 / 2)) := by
  have hre : (chordParamEmbed s t z).re = ∑ v : Fin 5, z.1 v * (chordParamVert s t v).re := by
    simp [chordParamEmbed]
  have him : (chordParamEmbed s t z).im = ∑ v : Fin 5, z.1 v * (chordParamVert s t v).im := by
    simp [chordParamEmbed]
  rw [hre, him, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [Fin.isValue, chordParamVert_re, chordParamVert_im]
  exact ⟨by ring, by ring⟩

private lemma chordParamEmbed_injective {s t : ℝ} (hs : 0 < s) (ht : s / 2 < t) :
    Function.Injective (chordParamEmbed s t) := by
  intro x y hxy
  let ζ_bar : ℂ := 1 / 2 - Complex.I * (Real.sqrt 3 / 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hζ_re : ζ_bar.re = 1 / 2 := by simp [ζ_bar]
  have hζ_im : ζ_bar.im = -(Real.sqrt 3 / 2) := by simp [ζ_bar]
  have hrot_re (z : chordComplex.Realization) :
      (ζ_bar * chordParamEmbed s t z).re =
        (s / 2) * (z.1 0 + z.1 1) - s * z.1 2 + t * z.1 4 := by
    obtain ⟨hre, him⟩ := chordParamEmbed_re_im s t z
    rw [Complex.mul_re, hζ_re, hζ_im, hre, him]
    linear_combination ((z.1 1 - z.1 2) * s / 4 + z.1 4 * t / 4) * hsq3
  have hrot_im (z : chordComplex.Realization) :
      (ζ_bar * chordParamEmbed s t z).im =
        (s * Real.sqrt 3 / 2) * (z.1 1 - z.1 0) := by
    obtain ⟨hre, him⟩ := chordParamEmbed_re_im s t z
    rw [Complex.mul_im, hζ_re, hζ_im, hre, him]
    ring
  have hre_eq : (ζ_bar * chordParamEmbed s t x).re = (ζ_bar * chordParamEmbed s t y).re :=
    congrArg (fun w ↦ (ζ_bar * w).re) hxy
  have him_eq : (ζ_bar * chordParamEmbed s t x).im = (ζ_bar * chordParamEmbed s t y).im :=
    congrArg (fun w ↦ (ζ_bar * w).im) hxy
  rw [hrot_re x, hrot_re y] at hre_eq
  rw [hrot_im x, hrot_im y] at him_eq
  obtain ⟨hx_sum, hx_4, hx_012⟩ := chordRealization_support_props x
  obtain ⟨hy_sum, hy_4, hy_012⟩ := chordRealization_support_props y
  have hmax4 (z : chordComplex.Realization)
      (hsum : z.1 0 + z.1 1 + z.1 2 + z.1 3 + z.1 4 = 1)
      (h4 : z.1 4 = 0 ∨ (z.1 2 = 0 ∧ z.1 3 = 0)) :
      max (((s / 2) * (z.1 0 + z.1 1) - s * z.1 2 + t * z.1 4) - s / 2) 0 =
        (t - s / 2) * z.1 4 := by
    have hz2 := Realization.nonneg chordComplex z 2
    have hz3 := Realization.nonneg chordComplex z 3
    have hz4 := Realization.nonneg chordComplex z 4
    rcases h4 with hz40 | ⟨hz20, hz30⟩
    · rw [hz40, mul_zero, add_zero, mul_zero]
      refine max_eq_right ?_
      have hsum0 : z.1 0 + z.1 1 + z.1 2 + z.1 3 = 1 := by linarith
      have hlin : (s / 2) * (z.1 0 + z.1 1) - s * z.1 2 - s / 2 =
          -(3 / 2) * (s * z.1 2) - (1 / 2) * (s * z.1 3) := by linear_combination (s / 2) * hsum0
      rw [hlin]; linarith [mul_nonneg hs.le hz2, mul_nonneg hs.le hz3]
    · rw [hz20, mul_zero, sub_zero]
      have hsum0 : z.1 0 + z.1 1 + z.1 4 = 1 := by linarith
      have hlin : (s / 2) * (z.1 0 + z.1 1) + t * z.1 4 - s / 2 =
          (t - s / 2) * z.1 4 := by linear_combination (s / 2) * hsum0
      rw [hlin, max_eq_left (mul_nonneg (by linarith) hz4)]
  have hc4 : x.1 4 = y.1 4 := by
    have hm : max (((s / 2) * (x.1 0 + x.1 1) - s * x.1 2 + t * x.1 4) - s / 2) 0 =
        max (((s / 2) * (y.1 0 + y.1 1) - s * y.1 2 + t * y.1 4) - s / 2) 0 := by rw [hre_eq]
    rw [hmax4 x hx_sum hx_4, hmax4 y hy_sum hy_4] at hm
    exact mul_left_cancel₀ (by linarith : t - s / 2 ≠ 0) hm
  have hdiff10 : x.1 1 - x.1 0 = y.1 1 - y.1 0 :=
    mul_left_cancel₀ (by positivity : s * Real.sqrt 3 / 2 ≠ 0) him_eq
  have hx' : (s / 2) * (x.1 0 + x.1 1) - s * x.1 2 =
      (s / 2) * (y.1 0 + y.1 1) - s * y.1 2 := by
    have ht4 : t * x.1 4 = t * y.1 4 := by rw [hc4]
    linarith
  have hc02 : x.1 0 - x.1 2 = y.1 0 - y.1 2 := by
    have hs_eq : s * (x.1 0 - x.1 2) = s * (y.1 0 - y.1 2) := by
      linear_combination hx' - (s / 2) * hdiff10
    exact mul_left_cancel₀ hs.ne' hs_eq
  have hc12 : x.1 1 - x.1 2 = y.1 1 - y.1 2 := by linarith
  have hmin2 (z : chordComplex.Realization) (h012 : z.1 0 = 0 ∨ z.1 1 = 0 ∨ z.1 2 = 0) :
      min (min (z.1 0 - z.1 2) (z.1 1 - z.1 2)) 0 = -z.1 2 := by
    have hz0 := Realization.nonneg chordComplex z 0
    have hz1 := Realization.nonneg chordComplex z 1
    have hz2 := Realization.nonneg chordComplex z 2
    rcases h012 with h0 | h1 | h2
    · have hm1 : min (-z.1 2) (z.1 1 - z.1 2) = -z.1 2 := min_eq_left (by linarith)
      rw [h0, zero_sub, hm1, min_eq_left (by linarith)]
    · have hm1 : min (z.1 0 - z.1 2) (-z.1 2) = -z.1 2 := min_eq_right (by linarith)
      rw [h1, zero_sub, hm1, min_eq_left (by linarith)]
    · rw [h2, sub_zero, sub_zero, neg_zero, min_eq_right (le_min hz0 hz1)]
  have hc2 : x.1 2 = y.1 2 := by
    have hm : min (min (x.1 0 - x.1 2) (x.1 1 - x.1 2)) 0 =
        min (min (y.1 0 - y.1 2) (y.1 1 - y.1 2)) 0 := by rw [hc02, hc12]
    rw [hmin2 x hx_012, hmin2 y hy_012] at hm; linarith
  have hc0 : x.1 0 = y.1 0 := by linarith
  have hc1 : x.1 1 = y.1 1 := by linarith
  have hc3 : x.1 3 = y.1 3 := by linarith
  refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
  fin_cases v <;> assumption

private lemma chordParamEmbed_isGeodesicEmbedding {s t : ℝ} (hs : 0 < s) (ht : s / 2 < t) :
    IsGeodesicEmbedding chordComplex (chordParamEmbed s t) := by
  have hcont : Continuous (chordParamEmbed s t) := continuous_finsetSum _ fun v _ ↦
    ((continuous_apply v).comp (continuous_realization_coe chordComplex)).smul continuous_const
  have _ : CompactSpace chordComplex.Realization :=
    (compactSpace_realization_iff_finite chordComplex).mpr inferInstance
  refine ⟨(hcont.isClosedEmbedding (chordParamEmbed_injective hs ht)).isEmbedding,
    fun i j σ hij hσ hσ_eq ↦ ?_⟩
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  rw [chordParamEmbed_vertex, chordParamEmbed_vertex]
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum_ij : x.1 i + x.1 j = 1 := by
      have hs1 := Realization.sum_eq_one chordComplex x
      rwa [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij] at hs1
    refine ⟨x.1 i, x.1 j, Realization.nonneg _ x i, Realization.nonneg _ x j, hsum_ij, ?_⟩
    rw [chordParamEmbed, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 5)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h)]),
      Finset.sum_pair hij]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let f : Fin 5 →₀ ℝ := a • Finsupp.single i 1 + b • Finsupp.single j 1
    have hfa (v : Fin 5) : f v = (if i = v then a else 0) + (if j = v then b else 0) := by
      simp [f, Finsupp.single_apply]
    have hf_supp : f.support ⊆ {i, j} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hfa, Ne.symm hn.1, Ne.symm hn.2])
    let x : chordComplex.Realization := chordComplex.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hfa]; split_ifs <;> linarith, ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij]; simp [hfa, hij, hij.symm, hab]⟩
    have hx_val : x.1 = f := faceInclusion_val _ _ _
    refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
    rw [chordParamEmbed, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 5)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hf_supp (hx_val ▸ h))]),
      Finset.sum_pair hij]; simp [hx_val, hfa, hij, hij.symm]

/-- `chordPhi` is a planar geodesic embedding of `chordComplex`. -/
theorem chordPhi_isGeodesicEmbedding : IsGeodesicEmbedding chordComplex chordPhi := by
  rw [chordPhi_eq_param]
  exact chordParamEmbed_isGeodesicEmbedding (by norm_num) (by norm_num)

/-- `chordPhi'` is a planar geodesic embedding of `chordComplex`. -/
theorem chordPhi'_isGeodesicEmbedding : IsGeodesicEmbedding chordComplex chordPhi' := by
  rw [chordPhi'_eq_param]
  have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  exact chordParamEmbed_isGeodesicEmbedding (by norm_num) (by linarith)

private lemma chordParam_edge_sq (s t : ℝ) :
    (∀ a : Fin 5, a ∈ ({0, 1, 2} : Finset (Fin 5)) →
      ‖chordParamVert s t a - chordParamVert s t 3‖ ^ 2 = s ^ 2) ∧
    (∀ a b : Fin 5, a ∈ ({0, 1, 2} : Finset (Fin 5)) → b ∈ ({0, 1, 2} : Finset (Fin 5)) → a ≠ b →
      ‖chordParamVert s t a - chordParamVert s t b‖ ^ 2 = 3 * s ^ 2) ∧
    (∀ a : Fin 5, a ∈ ({0, 1} : Finset (Fin 5)) →
      ‖chordParamVert s t a - chordParamVert s t 4‖ ^ 2 = t ^ 2 - s * t + s ^ 2) := by
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun a ha ↦ ?_, fun a b ha hb hab ↦ ?_, fun a ha ↦ ?_⟩
  · have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by revert a ha; decide
    rcases ha' with rfl | rfl | rfl <;>
      rw [hsq, Complex.sub_re, Complex.sub_im, chordParamVert_re, chordParamVert_re,
        chordParamVert_im, chordParamVert_im] <;>
      dsimp only <;> first | linear_combination 0 * hsq3 | linear_combination (s ^ 2 / 4) * hsq3
  · have hab' : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by revert a b ha hb hab; decide
    rcases hab' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hsq, Complex.sub_re, Complex.sub_im, chordParamVert_re, chordParamVert_re,
        chordParamVert_im, chordParamVert_im] <;>
      dsimp only <;> first | linear_combination (s ^ 2 / 4) * hsq3 | linear_combination s ^ 2 * hsq3
  · have ha' : a = 0 ∨ a = 1 := by revert a ha; decide
    rcases ha' with rfl | rfl <;>
      rw [hsq, Complex.sub_re, Complex.sub_im, chordParamVert_re, chordParamVert_re,
        chordParamVert_im, chordParamVert_im] <;>
      dsimp only <;>
      first | linear_combination (t ^ 2 / 4) * hsq3 | linear_combination ((s - t) ^ 2 / 4) * hsq3

private lemma chordSharedEdge_cases {i j k₁ k₂ : Fin 5} (hkl : k₁ ≠ k₂)
    (hk₁ : IsTriangle chordComplex i j k₁) (hk₂ : IsTriangle chordComplex i j k₂) :
    ((i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ (k₁ = 3 ∧ k₂ = 4 ∨ k₁ = 4 ∧ k₂ = 3)) ∨
      ((i = 3 ∧ j ∈ ({0, 1, 2} : Finset (Fin 5)) ∨ j = 3 ∧ i ∈ ({0, 1, 2} : Finset (Fin 5))) ∧
        k₁ ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ k₂ ∈ ({0, 1, 2} : Finset (Fin 5))) := by
  have hb₁ : chordHasTri k₁ i j = true :=
    (chordComplex_link_adj_iff k₁ i j).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr hk₁.rot')
  have hb₂ : chordHasTri k₂ i j = true :=
    (chordComplex_link_adj_iff k₂ i j).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr hk₂.rot')
  clear hk₁ hk₂
  revert i j k₁ k₂ hkl hb₁ hb₂
  decide

private lemma add_le_pi_of_cos_add_nonneg {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hcos : 0 ≤ Real.cos α + Real.cos β) :
    α + β ≤ Real.pi := by
  have hle : Real.cos (Real.pi - β) ≤ Real.cos α := by rw [Real.cos_pi_sub]; linarith
  have h := (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hα0.le, hαπ.le⟩).mp hle
  linarith

private lemma chordParamEmbed_isDelaunay {s t : ℝ} (hs : 0 < s) (ht : s / 2 < t)
    (hq_ge : 3 * s ^ 2 ≤ t ^ 2 - s * t + s ^ 2) :
    IsDelaunay chordComplex (inducedMetric chordComplex (chordParamEmbed s t)) := by
  have hφ := chordParamEmbed_isGeodesicEmbedding hs ht
  have hl := hφ.isPLMetric_inducedMetric
  set l := inducedMetric chordComplex (chordParamEmbed s t)
  obtain ⟨hsp_sq, hout_sq, hfl_sq⟩ := chordParam_edge_sq s t
  have hl_sq (a b : Fin 5) : l a b ^ 2 = ‖chordParamVert s t a - chordParamVert s t b‖ ^ 2 := by
    simp only [l, inducedMetric_apply, chordParamEmbed_vertex]
  have hq_pos : 0 < t ^ 2 - s * t + s ^ 2 := by nlinarith
  have htri013 : IsTriangle chordComplex 3 0 1 := isTriangle_iff.mpr
    ⟨by decide, by decide, by decide, mem_chordComplex_iff.mpr ⟨by decide, Or.inl (by decide)⟩⟩
  have htri014 : IsTriangle chordComplex 4 0 1 := isTriangle_iff.mpr
    ⟨by decide, by decide, by decide,
      mem_chordComplex_iff.mpr ⟨by decide, Or.inr (Or.inr (Or.inr (by decide)))⟩⟩
  have hcos301 : Real.cos (triAngle l 3 0 1) = -1 / 2 := by
    rw [cos_triAngle hl htri013, triCosAngle_def]
    have h30_pos : 0 < l 3 0 := hl.pos_12 htri013
    have h31_pos : 0 < l 3 1 := hl.pos_13 htri013
    have h30_sq : l 3 0 ^ 2 = s ^ 2 := by rw [hl.symm 3 0, hl_sq 0 3]; exact hsp_sq 0 (by decide)
    have h31_sq : l 3 1 ^ 2 = s ^ 2 := by rw [hl.symm 3 1, hl_sq 1 3]; exact hsp_sq 1 (by decide)
    have h01_sq : l 0 1 ^ 2 = 3 * s ^ 2 := by
      rw [hl_sq 0 1]; exact hout_sq 0 1 (by decide) (by decide) (by decide)
    have h30 : l 3 0 = s := by nlinarith
    have h31 : l 3 1 = s := by nlinarith
    rw [h30_sq, h31_sq, h01_sq, h30, h31]
    have hs_ne := hs.ne'; field_simp; ring
  have hcos401 : 1 / 2 ≤ Real.cos (triAngle l 4 0 1) := by
    rw [cos_triAngle hl htri014, triCosAngle_def]
    have h40_pos : 0 < l 4 0 := hl.pos_12 htri014
    have h41_pos : 0 < l 4 1 := hl.pos_13 htri014
    set q := t ^ 2 - s * t + s ^ 2
    have h40_sq : l 4 0 ^ 2 = q := by rw [hl.symm 4 0, hl_sq 0 4]; exact hfl_sq 0 (by decide)
    have h41_sq : l 4 1 ^ 2 = q := by rw [hl.symm 4 1, hl_sq 1 4]; exact hfl_sq 1 (by decide)
    have h01_sq : l 0 1 ^ 2 = 3 * s ^ 2 := by
      rw [hl_sq 0 1]; exact hout_sq 0 1 (by decide) (by decide) (by decide)
    have h40_eq : l 4 0 = l 4 1 := by nlinarith
    have hmul_sq : 2 * l 4 0 * l 4 0 = 2 * l 4 0 ^ 2 := by ring
    rw [h40_sq, h41_sq, h01_sq, ← h40_eq, hmul_sq, h40_sq,
      le_div_iff₀ (by positivity : 0 < 2 * q)]
    linarith
  have hchord01 : triAngle l 3 0 1 + triAngle l 4 0 1 ≤ Real.pi :=
    add_le_pi_of_cos_add_nonneg (triAngle_pos hl htri013) (triAngle_lt_pi hl htri013)
      (triAngle_pos hl htri014) (triAngle_lt_pi hl htri014) (by linarith)
  have hspoke_cos_pos {k a b : Fin 5} (htri : IsTriangle chordComplex k a b)
      (hk : k ∈ ({0, 1, 2} : Finset (Fin 5)))
      (hab : a = 3 ∧ b ∈ ({0, 1, 2} : Finset (Fin 5)) ∨
        b = 3 ∧ a ∈ ({0, 1, 2} : Finset (Fin 5))) :
      0 < Real.cos (triAngle l k a b) := by
    rw [cos_triAngle hl htri, triCosAngle_def]
    have hden : 0 < 2 * l k a * l k b := mul_pos (mul_pos two_pos (hl.pos_12 htri)) (hl.pos_13 htri)
    rw [div_pos_iff_of_pos_right hden]
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · have h1 : l k 3 ^ 2 = s ^ 2 := by rw [hl_sq]; exact hsp_sq k hk
      have h2 : l k b ^ 2 = 3 * s ^ 2 := by rw [hl_sq]; exact hout_sq k b hk hb htri.2.2.1.symm
      have h3 : l 3 b ^ 2 = s ^ 2 := by rw [hl.symm 3 b, hl_sq]; exact hsp_sq b hb
      nlinarith
    · have h1 : l k a ^ 2 = 3 * s ^ 2 := by rw [hl_sq]; exact hout_sq k a hk ha htri.1
      have h2 : l k 3 ^ 2 = s ^ 2 := by rw [hl_sq]; exact hsp_sq k hk
      have h3 : l a 3 ^ 2 = s ^ 2 := by rw [hl_sq]; exact hsp_sq a ha
      nlinarith
  intro i j k₁ k₂ hkl hk₁ hk₂
  rcases chordSharedEdge_cases hkl hk₁ hk₂ with ⟨hij, hk12⟩ | ⟨hij, hk₁_in, hk₂_in⟩
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hchord01
    · rw [add_comm]; exact hchord01
    · rw [triAngle_swap (hl.symm 1 0), triAngle_swap (hl.symm 1 0)]; exact hchord01
    · rw [triAngle_swap (hl.symm 1 0), triAngle_swap (hl.symm 1 0), add_comm]; exact hchord01
  · exact add_le_pi_of_cos_add_nonneg (triAngle_pos hl hk₁.rot') (triAngle_lt_pi hl hk₁.rot')
      (triAngle_pos hl hk₂.rot') (triAngle_lt_pi hl hk₂.rot')
      (by linarith [hspoke_cos_pos hk₁.rot' hk₁_in hij, hspoke_cos_pos hk₂.rot' hk₂_in hij])

/-- The reference embedding `chordPhi` induces a Delaunay Euclidean PL metric on `chordComplex`. -/
theorem chordPhi_isDelaunay : IsDelaunay chordComplex (inducedMetric chordComplex chordPhi) := by
  rw [chordPhi_eq_param]
  exact chordParamEmbed_isDelaunay (by norm_num) (by norm_num) (by norm_num)

/-- The deformed embedding `chordPhi'` induces a Delaunay Euclidean PL metric on `chordComplex`. -/
theorem chordPhi'_isDelaunay : IsDelaunay chordComplex (inducedMetric chordComplex chordPhi') := by
  rw [chordPhi'_eq_param]
  have h11_pos : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  exact chordParamEmbed_isDelaunay (by norm_num) (by linarith) (by nlinarith)

private lemma chord_conformal_on_edges :
    let u : Fin 5 → ℝ := ![Real.log 2, Real.log 2, Real.log 2, Real.log 2, 0]
    ∀ a b : Fin 5, chordComplex.oneSkeleton.Adj a b →
      inducedMetric chordComplex chordPhi' a b =
        conformalScale u (inducedMetric chordComplex chordPhi) a b := by
  intro u
  have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hconf_04 : ∀ a : Fin 5, a ∈ ({0, 1} : Finset (Fin 5)) →
      ‖chordVert' a - chordVert' 4‖ = Real.exp (Real.log 2 / 2) * ‖chordVert a - chordVert 4‖ := by
    intro a ha
    have hv1 : ∀ w : Fin 5, chordVert w = chordParamVert 1 3 w := fun w ↦ by
      fin_cases w <;> simp [chordVert, chordParamVert]
    have hv2 : ∀ w : Fin 5, chordVert' w = chordParamVert 2 (1 + Real.sqrt 11) w := fun w ↦ by
      fin_cases w <;> simp [chordVert', chordVert, chordParamVert]
    rw [hv1 a, hv1 4, hv2 a, hv2 4]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hfl1 := (chordParam_edge_sq 1 3).2.2 a ha
    have hfl2 := (chordParam_edge_sq 2 (1 + Real.sqrt 11)).2.2 a ha
    have hexp_two : (2 : ℕ) * (Real.log 2 / 2) = Real.log 2 := by push_cast; ring
    rw [mul_pow, hfl2, hfl1, ← Real.exp_nat_mul, hexp_two,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  intro a b hadj
  have hedge : chordHasEdge a b = true :=
    (chordComplex_link_vert_iff a b).mp (chordComplex.mem_vertices_vertexLink_iff.mpr hadj)
  simp only [inducedMetric_apply, chordPhi_vertex, chordPhi'_vertex, conformalScale_apply]
  have hcases : (a ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧ b ∈ ({0, 1, 2, 3} : Finset (Fin 5))) ∨
      (a ∈ ({0, 1} : Finset (Fin 5)) ∧ b = 4) ∨
      (a = 4 ∧ b ∈ ({0, 1} : Finset (Fin 5))) := by
    clear hsq11 hconf_04 hadj
    revert a b hedge; decide
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, rfl⟩ | ⟨rfl, hb⟩
  · have hu_a : u a = Real.log 2 := by fin_cases a <;> first | exact absurd ha (by decide) | rfl
    have hu_b : u b = Real.log 2 := by fin_cases b <;> first | exact absurd hb (by decide) | rfl
    have hv_a : chordVert' a = 2 * chordVert a := by
      fin_cases a <;> first | exact absurd ha (by decide) | simp [chordVert', chordVert]
    have hv_b : chordVert' b = 2 * chordVert b := by
      fin_cases b <;> first | exact absurd hb (by decide) | simp [chordVert', chordVert]
    rw [hu_a, hu_b, hv_a, hv_b, add_self_div_two, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← mul_sub, norm_mul, Complex.norm_ofNat]
  · have hu_a : u a = Real.log 2 := by fin_cases a <;> first | exact absurd ha (by decide) | rfl
    have hu_4 : u 4 = 0 := rfl
    rw [hu_a, hu_4, add_zero]; exact hconf_04 a ha
  · have hu_b : u b = Real.log 2 := by fin_cases b <;> first | exact absurd hb (by decide) | rfl
    have hu_4 : u 4 = 0 := rfl
    rw [hu_4, hu_b, zero_add, norm_sub_rev (chordVert' 4), norm_sub_rev (chordVert 4)]
    exact hconf_04 b hb

/-- Explicit dividing-chord counterexample on `chordComplex`: both `chordPhi` and `chordPhi'` are
Delaunay planar barycentric geodesic embeddings of the connected compact triangulated disk
`chordComplex` (`Fin 5`), discretely conformal with factor
`u = ![Real.log 2, Real.log 2, Real.log 2, Real.log 2, 0]`, where the unique interior vertex `3`
attains `max_{v : Fin 5} |u v| = Real.log 2` while `u 4 = 0 ≠ u 3` across the chord `{0, 1}`. -/
theorem euclidean_compact_chord_counterexample :
    let u : Fin 5 → ℝ := ![Real.log 2, Real.log 2, Real.log 2, Real.log 2, 0]
    IsLocallyFiniteSurface chordComplex ∧
      chordComplex.oneSkeleton.Connected ∧
      IsGeodesicEmbedding chordComplex chordPhi ∧
      IsGeodesicEmbedding chordComplex chordPhi' ∧
      IsDelaunay chordComplex (inducedMetric chordComplex chordPhi) ∧
      IsDelaunay chordComplex (inducedMetric chordComplex chordPhi') ∧
      (∀ a b : Fin 5, chordComplex.oneSkeleton.Adj a b →
        inducedMetric chordComplex chordPhi' a b =
          conformalScale u (inducedMetric chordComplex chordPhi) a b) ∧
      (3 : Fin 5) ∈ innerVertices chordComplex Set.univ ∧
      (∀ v : Fin 5, |u v| ≤ |u 3|) ∧
      |u 3| = Real.log 2 ∧
      u 4 = 0 ∧
      u 4 ≠ u 3 := by
  intro u
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3_in : (3 : Fin 5) ∈ innerVertices chordComplex Set.univ := by
    rw [chordComplex_innerVertices_eq]; exact Set.mem_singleton 3
  have hu3_abs : |u 3| = Real.log 2 := abs_of_pos hlog2_pos
  have hu_le : ∀ v : Fin 5, |u v| ≤ |u 3| := fun v ↦ by
    rw [hu3_abs]
    fin_cases v <;> simp [u, abs_of_pos hlog2_pos, hlog2_pos.le]
  exact ⟨chordComplex_isLocallyFiniteSurface, chordComplex_connected,
    chordPhi_isGeodesicEmbedding, chordPhi'_isGeodesicEmbedding,
    chordPhi_isDelaunay, chordPhi'_isDelaunay, chord_conformal_on_edges, h3_in, hu_le,
    hu3_abs, rfl, hlog2_pos.ne⟩

end DividingChordCounterexample

end Papers.arxiv_2208_04304
