module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.FacetCharacterization

import Mathlib.Analysis.Convex.Extreme

/-!
# Adjacency of Facets of Flow Polytopes

Formalization of Section 7 (`se_Adjacency_of_Facets`: `PRO_non_adjacency_of_facets` and
`REM_many_networks`) of Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering polytopes
and flow polytopes* (`arXiv:2207.06925v1`), together with a counterexample demonstrating the
necessity of the degree-`1` side condition in subcases `(i)(2)` and `(ii)(2)`.

## Main declarations

- `Papers.«arxiv-2207.06925».IsNonAdjFacetPair`: the repaired degree-`2` corridor configuration
  characterizing pairs of distinct good arcs whose facets are non-adjacent.
- `Papers.«arxiv-2207.06925».pro_non_adjacency_of_facets`: necessary and sufficient condition for
  two distinct facets `F_a` and `F_b` of `flowPolytope D s t` to be non-adjacent.
- `Papers.«arxiv-2207.06925».rem_many_networks`: if no node has reduced in-degree `2` or reduced
  out-degree `2`, then all pairs of distinct facets of `flowPolytope D s t` are adjacent.
- `Papers.«arxiv-2207.06925».nonAdjCounterDigraph`,
  `Papers.«arxiv-2207.06925».pro_non_adjacency_counterexample`: `6`-node, `8`-arc reduced
  network where the un-repaired Condition `(ii)(2)` holds yet `F_a` and `F_b` are adjacent.

## Source correspondence

- `PRO_non_adjacency_of_facets`: `IsNonAdjFacetPair`, `pro_non_adjacency_of_facets`.
- `REM_many_networks`: `rem_many_networks`.
- `PRO_non_adjacency_of_facets` counterexample: `nonAdjCounterDigraph`,
  `pro_non_adjacency_counterexample`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

section FacetAdjacency

variable {N : Type*}

/-! ### Non-adjacency condition and path-covering equivalence -/

/-- Repaired non-adjacency condition for the facets `F_a` and `F_b` defined by two good arcs
`a` and `b` of `(D, s, t)`. -/
def IsNonAdjFacetPair (D : Digraph N) (s t : N) (a b : Arc D) : Prop :=
  (corridorInit D s t a = corridorInit D s t b ∧
    redOutDeg D s t (corridorInit D s t a) = 2 ∧
    (2 ≤ redInDeg D s t (corridorInit D s t a) ∨
      ∃ e ∈ redArcs D s t, e.1.2 = corridorInit D s t a ∧
        redInDeg D s t (corridorInit D s t a) = 1 ∧
        2 ≤ redInDeg D s t (corridorInit D s t e) ∧
        redOutDeg D s t (corridorInit D s t e) = 1)) ∨
  (corridorTerm D s t a = corridorTerm D s t b ∧
    redInDeg D s t (corridorTerm D s t a) = 2 ∧
    (2 ≤ redOutDeg D s t (corridorTerm D s t a) ∨
      ∃ e ∈ redArcs D s t, e.1.1 = corridorTerm D s t a ∧
        redOutDeg D s t (corridorTerm D s t a) = 1 ∧
        2 ≤ redOutDeg D s t (corridorTerm D s t e) ∧
        redInDeg D s t (corridorTerm D s t e) = 1))

/-- Unfolding lemma for `IsNonAdjFacetPair`. -/
lemma isNonAdjFacetPair_def (D : Digraph N) (s t : N) (a b : Arc D) :
    IsNonAdjFacetPair D s t a b ↔
      (corridorInit D s t a = corridorInit D s t b ∧
        redOutDeg D s t (corridorInit D s t a) = 2 ∧
        (2 ≤ redInDeg D s t (corridorInit D s t a) ∨
          ∃ e ∈ redArcs D s t, e.1.2 = corridorInit D s t a ∧
            redInDeg D s t (corridorInit D s t a) = 1 ∧
            2 ≤ redInDeg D s t (corridorInit D s t e) ∧
            redOutDeg D s t (corridorInit D s t e) = 1)) ∨
      (corridorTerm D s t a = corridorTerm D s t b ∧
        redInDeg D s t (corridorTerm D s t a) = 2 ∧
        (2 ≤ redOutDeg D s t (corridorTerm D s t a) ∨
          ∃ e ∈ redArcs D s t, e.1.1 = corridorTerm D s t a ∧
            redOutDeg D s t (corridorTerm D s t a) = 1 ∧
            2 ≤ redOutDeg D s t (corridorTerm D s t e) ∧
            redInDeg D s t (corridorTerm D s t e) = 1)) := Iff.rfl

private lemma arcZeroFace_inter_subset_arcZeroFace_iff [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} (a b c : Arc D) :
    arcZeroFace D s t a ∩ arcZeroFace D s t b ⊆ arcZeroFace D s t c ↔
      ∀ P, IsSTPath D s t P → c ∈ P → a ∈ P ∨ b ∈ P := by
  classical
  constructor
  · intro hsub P hP hcP
    by_contra hnone; push Not at hnone
    have hmem : charVec P ∈ arcZeroFace D s t a ∩ arcZeroFace D s t b :=
      ⟨⟨charVec_mem_flowPolytope hP, by simp [charVec_apply, hnone.1]⟩,
       ⟨charVec_mem_flowPolytope hP, by simp [charVec_apply, hnone.2]⟩⟩
    have hc0 := (hsub hmem).2
    simp [charVec_apply, hcP] at hc0
  · intro hcover x hx
    refine ⟨hx.1.1, ?_⟩
    have hface : Convex.IsFace (flowPolytope D s t) (arcZeroFace D s t a ∩ arcZeroFace D s t b) :=
      (isFace_arcZeroFace D s t a).inter (isFace_arcZeroFace D s t b)
    rw [hface.eq_convexHull_extremePoints (isPolytope_flowPolytope hD s t)] at hx
    let H : Set (Arc D → ℝ) := {y | y c = 0}
    have hHconv : Convex ℝ H := fun y hy z hz u v _ _ _ ↦ by
      simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
      rw [hy, hz, mul_zero, mul_zero, add_zero]
    refine convexHull_min (fun y hy ↦ ?_) hHconv hx
    rcases hy with ⟨hy_ext, hy_a, hy_b⟩
    rw [thm_geometric_reformulation hD] at hy_ext
    obtain ⟨P, hP, rfl⟩ := hy_ext
    have haP : a ∉ P := fun ha ↦ by have := hy_a.2; simp [charVec_apply, ha] at this
    have hbP : b ∉ P := fun hb ↦ by have := hy_b.2; simp [charVec_apply, hb] at this
    have hcP : c ∉ P := fun hc ↦ (hcover P hP hc).elim haP hbP
    simp [H, charVec_apply, hcP]

private lemma isGoodArc_mem_redArcs {D : Digraph N} {s t : N} {a : Arc D}
    (ha : IsGoodArc D s t a) : a ∈ redArcs D s t := by
  obtain ⟨_, hC, haC, _⟩ := ha; exact hC.subset_redArcs haC

private lemma isGoodArc_isPaperFacet [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : IsGoodArc D s t a) :
    IsPaperFacet (flowPolytope D s t) (arcZeroFace D s t a) :=
  (prop_FDI hD a).mpr ⟨isGoodArc_mem_redArcs ha, Or.inr ha⟩

private lemma two_paths_of_ne_arcZeroFace [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : arcZeroFace D s t a ≠ arcZeroFace D s t b) :
    ∃ P Q : Set (Arc D), IsSTPath D s t P ∧ IsSTPath D s t Q ∧ P ≠ Q := by
  by_contra hnot; push Not at hnot
  have ⟨P, hP, _⟩ := ha
  have huniq : ∃! Q : Set (Arc D), IsSTPath D s t Q := ⟨P, hP, fun Q hQ ↦ hnot Q P hQ hP⟩
  have hFa := isPaperFacet_of_unique_stPath hD huniq ha
  have hFb := isPaperFacet_of_unique_stPath hD huniq hb
  have hpoly : flowPolytope D s t = {charVec P} := by
    rw [flowPolytope_eq_convexHull hD]
    have hset : {charVec Q | (Q : Set (Arc D)) (_ : IsSTPath D s t Q)} = {charVec P} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hQx⟩ ↦ hQx ▸ congrArg charVec (hnot Q P hQ hP),
        fun h ↦ ⟨P, hP, h.symm⟩⟩
    rw [hset, convexHull_singleton]
  rw [hpoly, isPaperFacet_singleton_iff] at hFa hFb
  exact hne (hFa.trans hFb.symm)

private lemma not_unique_stPath_of_ne_arcZeroFace [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : arcZeroFace D s t a ≠ arcZeroFace D s t b) :
    ¬ ∃! P : Set (Arc D), IsSTPath D s t P := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀⟩ := two_paths_of_ne_arcZeroFace hD ha hb hne
  rintro ⟨R, _, hR⟩; exact hPQ₀ ((hR P₀ hP₀).trans (hR Q₀ hQ₀).symm)

private lemma transGen_trans_refl {r : N → N → Prop} {u v w : N}
    (h1 : Relation.TransGen r u v) (h2 : Relation.ReflTransGen r v w) :
    Relation.TransGen r u w := by
  induction h2 with
  | refl => exact h1
  | tail _ hadj ih => exact Relation.TransGen.tail ih hadj

private lemma walk_exists_cons_of_ne {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (huv : u ≠ v) :
    ∃ (w : N) (e : D.AdjHom w v) (q : ArrowWalk D.AdjHom u w), p = q.cons e := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons w _ q e => exact ⟨w, e, q, rfl⟩

/-! ### Digraph-reversal duality for `(i)` vs `(ii)` -/

section ReverseDuality

private abbrev revDigraph (D : Digraph N) : Digraph N where
  Adj u v := D.Adj v u

private def revArc {D : Digraph N} : Arc D ≃ Arc (revDigraph D) where
  toFun a := ⟨(a.1.2, a.1.1), a.2⟩
  invFun a := ⟨(a.1.2, a.1.1), a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma revArc_apply {D : Digraph N} (a : Arc D) :
    revArc a = ⟨(a.1.2, a.1.1), a.2⟩ := rfl

private lemma revArc_symm_apply {D : Digraph N} (a : Arc (revDigraph D)) :
    revArc.symm a = ⟨(a.1.2, a.1.1), a.2⟩ := rfl

private def revWalk {D : Digraph N} {u v : N} (p : ArrowWalk D.AdjHom u v) :
    ArrowWalk (revDigraph D).AdjHom v u :=
  @Quiver.Path.rec N ⟨D.AdjHom⟩ u
    (fun x _ ↦ ArrowWalk (revDigraph D).AdjHom x u)
    (ArrowWalk.nil u)
    (fun {_ z} _ e ih ↦ ArrowWalk.comp ((ArrowWalk.nil z).cons ⟨e.down⟩) ih) v p

private lemma revWalk_nil {D : Digraph N} (u : N) :
    revWalk (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = ArrowWalk.nil u := rfl

private lemma revWalk_cons {D : Digraph N} {u w z : N} (q : ArrowWalk D.AdjHom u w)
    (e : D.AdjHom w z) :
    revWalk (q.cons e) = ArrowWalk.comp ((ArrowWalk.nil z).cons ⟨e.down⟩) (revWalk q) := rfl

private lemma revWalk_length {D : Digraph N} {u v : N} (p : ArrowWalk D.AdjHom u v) :
    (revWalk p).length = p.length := by
  induction p with
  | nil => rw [revWalk_nil]; rfl
  | @cons w z q e ih =>
    rw [revWalk_cons]
    dsimp only [ArrowWalk.length, ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons] at ih ⊢
    rw [@Quiver.Path.length_comp N ⟨(revDigraph D).AdjHom⟩,
      @Quiver.Path.length_cons N ⟨(revDigraph D).AdjHom⟩,
      @Quiver.Path.length_nil N ⟨(revDigraph D).AdjHom⟩,
      @Quiver.Path.length_cons N ⟨D.AdjHom⟩, ih]
    omega

private lemma mem_revWalk_vertices_iff {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (x : N) :
    x ∈ (revWalk p).vertices ↔ x ∈ p.vertices := by
  induction p with
  | nil => rw [revWalk_nil]; simp
  | @cons w z q e ih =>
    rw [revWalk_cons, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.concat_eq_append]
    have hdrop : ([z] ++ [w]).dropLast = [z] := rfl
    rw [hdrop]
    simp only [List.mem_append, List.mem_singleton, ih]
    tauto

private lemma arcSetOfWalk_revWalk {D : Digraph N} {u v : N} (p : ArrowWalk D.AdjHom u v) :
    arcSetOfWalk (revWalk p) = revArc '' arcSetOfWalk p := by
  induction p with
  | nil => rw [revWalk_nil]; simp
  | @cons w z q e ih =>
    rw [revWalk_cons, arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_cons,
      arcSetOfWalk_nil, ih, Set.image_insert_eq]
    ext a
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, revArc_apply]

private lemma isAcyclic_revDigraph_iff {D : Digraph N} :
    (revDigraph D).IsAcyclic ↔ D.IsAcyclic := by
  have hrev : ∀ u v : N, Relation.TransGen (revDigraph D).Adj u v ↔
      Relation.TransGen D.Adj v u := fun u v ↦ by
    constructor <;> intro h <;>
    · induction h with
      | single hadj => exact Relation.TransGen.single hadj
      | tail _ hadj ih => exact Relation.TransGen.head hadj ih
  constructor <;> intro h v hv
  · exact h v ((hrev v v).mpr hv)
  · exact h v ((hrev v v).mp hv)

private lemma isSTPath_revDigraph_iff {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (P : Set (Arc D)) :
    IsSTPath (revDigraph D) t s (revArc '' P) ↔ IsSTPath D s t P := by
  have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
  constructor
  · rintro ⟨q, hq_pos, _, hq_eq⟩
    refine ⟨revWalk (D := revDigraph D) q, by rw [revWalk_length]; exact hq_pos,
      hD.isPath_arrowWalk _, ?_⟩
    rw [arcSetOfWalk_revWalk, ← hq_eq, Set.image_image]
    ext ⟨⟨u, v⟩, huv⟩; simp [revArc_apply]
  · rintro ⟨p, hp_pos, _, rfl⟩
    refine ⟨revWalk p, by rw [revWalk_length]; exact hp_pos,
      hDr.isPath_arrowWalk _, (arcSetOfWalk_revWalk p).symm⟩

private lemma isSTPath_revDigraph_iff' {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (Q : Set (Arc (revDigraph D))) :
    IsSTPath (revDigraph D) t s Q ↔ IsSTPath D s t (revArc.symm '' Q) := by
  have h := isSTPath_revDigraph_iff hD (s := s) (t := t) (revArc.symm '' Q)
  rw [Set.image_image] at h
  have himg : (fun x : Arc (revDigraph D) ↦ revArc (revArc.symm x)) '' Q = Q := by
    ext x; simp [revArc.apply_symm_apply]
  rwa [himg] at h

private lemma mem_redArcs_revDigraph_iff {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (a : Arc D) :
    revArc a ∈ redArcs (revDigraph D) t s ↔ a ∈ redArcs D s t := by
  constructor
  · rintro ⟨Q, hQ, haQ⟩
    exact ⟨revArc.symm '' Q, (isSTPath_revDigraph_iff' hD Q).mp hQ,
      ⟨revArc a, haQ, revArc.symm_apply_apply a⟩⟩
  · rintro ⟨P, hP, haP⟩
    exact ⟨revArc '' P, (isSTPath_revDigraph_iff hD P).mpr hP, ⟨a, haP, rfl⟩⟩

private lemma redInDeg_revDigraph {D : Digraph N} (hD : D.IsAcyclic) (s t v : N) :
    redInDeg (revDigraph D) t s v = redOutDeg D s t v := by
  rw [redInDeg_def, redOutDeg_def]
  refine Set.ncard_congr (fun a _ ↦ revArc.symm a)
    (fun a ⟨ha, hav⟩ ↦ ⟨by rwa [← mem_redArcs_revDigraph_iff hD, revArc.apply_symm_apply],
      by simpa [revArc_symm_apply] using hav⟩)
    (fun a₁ a₂ _ _ h ↦ revArc.symm.injective h)
    fun b ⟨hb, hbv⟩ ↦ ⟨revArc b, ⟨(mem_redArcs_revDigraph_iff hD b).mpr hb,
      by simpa [revArc_apply] using hbv⟩, revArc.symm_apply_apply b⟩

private lemma redOutDeg_revDigraph {D : Digraph N} (hD : D.IsAcyclic) (s t v : N) :
    redOutDeg (revDigraph D) t s v = redInDeg D s t v :=
  (redInDeg_revDigraph (isAcyclic_revDigraph_iff.mpr hD) t s v).symm

private lemma isCorridorBetween_revDigraph {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} :
    IsCorridorBetween (revDigraph D) t s uₘ u₁ (revArc '' C) ↔
      IsCorridorBetween D s t u₁ uₘ C := by
  have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
  constructor
  · rintro ⟨p, hp_pos, _, hpC, hsub, hint, hm1, hmm⟩
    refine ⟨revWalk (D := revDigraph D) p, by rw [revWalk_length]; exact hp_pos,
      hD.isPath_arrowWalk _, ?_, fun a ha ↦ ?_, fun v hv hv1 hvm ↦ ?_, ?_, ?_⟩
    · rw [arcSetOfWalk_revWalk, ← hpC, Set.image_image]
      ext ⟨⟨u, v⟩, huv⟩; simp [revArc_apply]
    · rw [← mem_redArcs_revDigraph_iff hD]; exact hsub (revArc a) ⟨a, ha, rfl⟩
    · rw [mem_revWalk_vertices_iff] at hv
      obtain ⟨hin, hout⟩ := hint v hv hvm hv1
      rw [redInDeg_revDigraph hD] at hin; rw [redOutDeg_revDigraph hD] at hout
      exact ⟨hout, hin⟩
    · rw [redInDeg_revDigraph hD, redOutDeg_revDigraph hD] at hmm; exact hmm.symm
    · rw [redInDeg_revDigraph hD, redOutDeg_revDigraph hD] at hm1; exact hm1.symm
  · rintro ⟨p, hp_pos, _, rfl, hsub, hint, hm1, hmm⟩
    refine ⟨revWalk p, by rw [revWalk_length]; exact hp_pos, hDr.isPath_arrowWalk _,
      (arcSetOfWalk_revWalk p).symm, fun _ ⟨a, ha, h⟩ ↦
        h ▸ (mem_redArcs_revDigraph_iff hD a).mpr (hsub a ha), fun v hv hvm hv1 ↦ ?_, ?_, ?_⟩
    · rw [mem_revWalk_vertices_iff] at hv
      obtain ⟨hin, hout⟩ := hint v hv hv1 hvm
      rw [redInDeg_revDigraph hD, redOutDeg_revDigraph hD]; exact ⟨hout, hin⟩
    · rw [redInDeg_revDigraph hD, redOutDeg_revDigraph hD]; exact hmm.symm
    · rw [redInDeg_revDigraph hD, redOutDeg_revDigraph hD]; exact hm1.symm

private lemma corridorOf_revDigraph [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    corridorOf (revDigraph D) t s (revArc a) = revArc '' corridorOf D s t a := by
  have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
  have hc := corridorOf_spec hD ha
  exact corridorOf_eq_of_mem hDr ⟨_, _, (isCorridorBetween_revDigraph hD).mpr hc.1⟩ ⟨a, hc.2, rfl⟩

private lemma corridorOf_revDigraph_ne [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : corridorOf D s t a ≠ corridorOf D s t b) :
    corridorOf (revDigraph D) t s (revArc a) ≠ corridorOf (revDigraph D) t s (revArc b) := by
  rw [corridorOf_revDigraph hD ha, corridorOf_revDigraph hD hb]
  intro h; apply hne; ext x
  simpa [revArc.injective.mem_set_image] using
    (congrArg (fun S : Set (Arc (revDigraph D)) ↦ revArc x ∈ S) h)

private lemma corridorEndpoints_revDigraph [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    corridorInit (revDigraph D) t s (revArc a) = corridorTerm D s t a ∧
      corridorTerm (revDigraph D) t s (revArc a) = corridorInit D s t a := by
  have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
  have hspec := corridorOf_spec hDr ((mem_redArcs_revDigraph_iff hD a).mpr ha)
  rw [corridorOf_revDigraph hD ha] at hspec
  exact IsCorridorBetween.endpoints_unique hDr hspec.1
    ((isCorridorBetween_revDigraph hD).mpr (corridorOf_spec hD ha).1)

private lemma corridorInit_revDigraph [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    corridorInit (revDigraph D) t s (revArc a) = corridorTerm D s t a :=
  (corridorEndpoints_revDigraph hD ha).1

private lemma corridorTerm_revDigraph [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    corridorTerm (revDigraph D) t s (revArc a) = corridorInit D s t a :=
  (corridorEndpoints_revDigraph hD ha).2

private lemma isGoodArc_revDigraph_iff [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (a : Arc D) :
    IsGoodArc (revDigraph D) t s (revArc a) ↔ IsGoodArc D s t a := by
  have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
  constructor
  · intro hg
    have har : revArc a ∈ redArcs (revDigraph D) t s := isGoodArc_mem_redArcs hg
    have ha : a ∈ redArcs D s t := (mem_redArcs_revDigraph_iff hD a).mp har
    rw [isGoodArc_iff hDr har] at hg
    rw [isGoodArc_iff hD ha, ← redOutDeg_revDigraph hD s t, ← redInDeg_revDigraph hD s t,
      ← corridorInit_revDigraph hD ha, ← corridorTerm_revDigraph hD ha]
    exact hg.symm
  · intro hg
    have ha : a ∈ redArcs D s t := isGoodArc_mem_redArcs hg
    have har : revArc a ∈ redArcs (revDigraph D) t s := (mem_redArcs_revDigraph_iff hD a).mpr ha
    rw [isGoodArc_iff hD ha] at hg
    rw [isGoodArc_iff hDr har, corridorInit_revDigraph hD ha, corridorTerm_revDigraph hD ha,
      redOutDeg_revDigraph hD, redInDeg_revDigraph hD]
    exact hg.symm

end ReverseDuality

private lemma walk_uncons_of_ne {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (huv : u ≠ v) :
    ∃ (w : N) (e : D.AdjHom u w) (q : ArrowWalk D.AdjHom w v),
      arcSetOfWalk p = insert ⟨(u, w), e.down⟩ (arcSetOfWalk q) := by
  obtain ⟨w, e, q_rev, hq⟩ := walk_exists_cons_of_ne (revWalk p) huv.symm
  refine ⟨w, ⟨e.down⟩, revWalk (D := revDigraph D) q_rev, ?_⟩
  have h1 : arcSetOfWalk p = revArc.symm '' arcSetOfWalk (revWalk p) := by
    rw [arcSetOfWalk_revWalk, Set.image_image]
    ext ⟨⟨x, y⟩, hxy⟩; simp [revArc_apply, revArc_symm_apply]
  rw [h1, hq, arcSetOfWalk_cons, Set.image_insert_eq, arcSetOfWalk_revWalk]
  ext ⟨⟨x, y⟩, hxy⟩
  simp [revArc_apply, revArc_symm_apply]

/-! ### Path and corridor ordering helpers -/

/-- Any two arc-disjoint corridors appearing in an `s`–`t` walk `r` are ordered linearly along
`r`. -/
private lemma corridors_ordered_on_path {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {u₁ uₘ w₁ wₘ : N} {C K : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    (hK : IsCorridorBetween D s t w₁ wₘ K) (hdisj : Disjoint C K)
    (r : ArrowWalk D.AdjHom s t) (hr : IsSTPath D s t (arcSetOfWalk r))
    (hCr : C ⊆ arcSetOfWalk r) (hKr : K ⊆ arcSetOfWalk r) :
    Relation.ReflTransGen D.Adj uₘ w₁ ∨ Relation.ReflTransGen D.Adj wₘ u₁ := by
  obtain ⟨⟨a₁, ha₁C, ha₁t, _⟩, _, _⟩ := isCorridorBetween_endpoints hD hC
  obtain ⟨⟨k₁, hk₁K, hk₁t, _⟩, _, _⟩ := isCorridorBetween_endpoints hD hK
  obtain ⟨r₁, r₂, _, _, hr_eq, _, hr₂_reach⟩ :=
    isSTPath_split_at_corridor hD hC r hr hCr
  obtain ⟨r₁', r₂', _, _, hr'_eq, hr₁'_reach, hr₂'_reach⟩ :=
    isSTPath_split_at_corridor hD hK r hr hKr
  have hk₁_mem : k₁ ∈ arcSetOfWalk r := hKr hk₁K
  rw [hr_eq] at hk₁_mem
  rcases hk₁_mem with (hk₁_r1 | hk₁_C) | hk₁_r2
  · have hwu : Relation.TransGen D.Adj w₁ u₁ := by
      obtain ⟨_, r_mid, _, _⟩ := walk_split_at_arc r₁ hk₁_r1
      have hmid : Relation.ReflTransGen D.Adj k₁.1.2 u₁ :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r_mid⟩
      exact hk₁t ▸ transGen_trans_refl (Relation.TransGen.single k₁.2) hmid
    have ha₁_mem : a₁ ∈ arcSetOfWalk r := hCr ha₁C
    rw [hr'_eq] at ha₁_mem
    rcases ha₁_mem with (ha₁_r1 | ha₁_K) | ha₁_r2
    · exfalso
      have huw : Relation.ReflTransGen D.Adj a₁.1.2 w₁ := hr₁'_reach a₁ ha₁_r1
      exact false_of_cycle_mid hD a₁.2
        (huw.trans (Relation.TransGen.to_reflTransGen (ha₁t ▸ hwu)))
    · exact absurd ha₁_K (Set.disjoint_left.mp hdisj ha₁C)
    · exact Or.inr (ha₁t ▸ hr₂'_reach a₁ ha₁_r2)
  · exact absurd hk₁_C (Set.disjoint_right.mp hdisj hk₁K)
  · exact Or.inl (hk₁t ▸ hr₂_reach k₁ hk₁_r2)

/-- If two distinct corridors terminate at `u` and `redInDeg D s t u = 2`, then any `s`–`t` path
passing through `u` must traverse one of those two corridors. -/
private lemma path_contains_a_or_b_of_term_inDeg_two [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : corridorOf D s t a ≠ corridorOf D s t b)
    (hterm : corridorTerm D s t a = corridorTerm D s t b)
    (hdeg : redInDeg D s t (corridorTerm D s t a) = 2)
    {p : ArrowWalk D.AdjHom s t} (hp : IsSTPath D s t (arcSetOfWalk p))
    (hu : corridorTerm D s t a ∈ p.vertices) :
    a ∈ arcSetOfWalk p ∨ b ∈ arcSetOfWalk p := by
  let u := corridorTerm D s t a
  change u ∈ p.vertices at hu
  have hus : u ≠ s := fun h ↦ by
    have h0 := redInDeg_source_eq_zero hD s t
    have : redInDeg D s t u = 2 := hdeg
    rw [h, h0] at this; omega
  obtain ⟨p₁, _, _, hsp⟩ := walk_split_at_vertex p hu
  obtain ⟨w, e, q₁, heq⟩ := walk_exists_cons_of_ne p₁ hus.symm
  let d : Arc D := ⟨(w, u), e.down⟩
  have hd_p : d ∈ arcSetOfWalk p := by
    rw [hsp, heq, arcSetOfWalk_cons]
    exact Or.inl (Set.mem_insert _ _)
  have hd_red : d ∈ redArcs D s t := ⟨arcSetOfWalk p, hp, hd_p⟩
  have hca := corridorOf_spec hD ha
  have hcb := corridorOf_spec hD hb
  obtain ⟨_, ⟨aₘ, haₘC, haₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hca.1
  obtain ⟨_, ⟨bₘ, hbₘC, hbₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hcb.1
  have hab_disj : Disjoint (corridorOf D s t a) (corridorOf D s t b) :=
    Set.disjoint_left.mpr fun x hxa hxb ↦
      hne (corridorOf_eq_of_mem hD ⟨_, _, hca.1⟩ hxa ▸
        corridorOf_eq_of_mem hD ⟨_, _, hcb.1⟩ hxb)
  have ham_ne : aₘ ≠ bₘ := fun h ↦ Set.disjoint_left.mp hab_disj haₘC (h ▸ hbₘC)
  let S : Set (Arc D) := {x | x ∈ redArcs D s t ∧ x.1.2 = u}
  have hpair_sub : ({aₘ, bₘ} : Set (Arc D)) ⊆ S := by
    rintro x (rfl | rfl)
    · exact ⟨hca.1.subset_redArcs haₘC, haₘ_h⟩
    · exact ⟨hcb.1.subset_redArcs hbₘC, hbₘ_h.trans hterm.symm⟩
  have hS_ncard : S.ncard = 2 := by rw [← redInDeg_def]; exact hdeg
  have hpair_eq : ({aₘ, bₘ} : Set (Arc D)) = S :=
    Set.eq_of_subset_of_ncard_le hpair_sub (by rw [Set.ncard_pair ham_ne, hS_ncard])
      (Set.toFinite S)
  have hd_mem : d ∈ ({aₘ, bₘ} : Set (Arc D)) := hpair_eq ▸ ⟨hd_red, rfl⟩
  rcases hd_mem with rfl | rfl
  · left
    exact isSTPath_subset_of_inter_isCorridorBetween hD hca.1 hp ⟨d, hd_p, haₘC⟩ hca.2
  · right
    exact isSTPath_subset_of_inter_isCorridorBetween hD hcb.1 hp ⟨d, hd_p, hbₘC⟩ hcb.2

/-- Builds an `s`–`t` path containing `a` (via a walk from `corridorTerm a` to `w`) and avoiding
`e₁` whenever two distinct reduced arcs leave `w`. -/
private lemma exists_stPath_with_arc_avoiding_out [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t w : N} {a e₁ e₂ : Arc D} (ha : a ∈ redArcs D s t)
    (r : ArrowWalk D.AdjHom (corridorTerm D s t a) w)
    (he₁_t : e₁.1.1 = w) (he₂ : e₂ ∈ redArcs D s t) (he₂_t : e₂.1.1 = w) (hne : e₁ ≠ e₂) :
    ∃ P : Set (Arc D), IsSTPath D s t P ∧ a ∈ P ∧ e₁ ∉ P := by
  have ⟨Q, hQ, haQ⟩ := ha
  obtain ⟨q, hq_pos, _, hQeq⟩ := hQ
  have hst : s ≠ t := fun h ↦ by
    subst h
    exact hq_pos.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD s q)
  have hQ' : IsSTPath D s t (arcSetOfWalk q) := isSTPath_arcSetOfWalk hD hst q
  have hc := corridorOf_spec hD ha
  obtain ⟨q₁, _, _, _, _, _, _⟩ :=
    isSTPath_split_at_corridor hD hc.1 q hQ'
      (isSTPath_subset_of_inter_isCorridorBetween hD hc.1 hQ' ⟨a, hQeq ▸ haQ, hc.2⟩)
  obtain ⟨pC, _, _, hCeq, _⟩ := hc.1
  let q_u : ArrowWalk D.AdjHom s (corridorTerm D s t a) := q₁.comp pC
  obtain ⟨T, hT, he₂T⟩ := he₂
  obtain ⟨t_w, _, _, hTeq⟩ := hT
  have hT' : IsSTPath D s t (arcSetOfWalk t_w) := isSTPath_arcSetOfWalk hD hst t_w
  have hw_t : w ∈ t_w.vertices := he₂_t ▸ (endpoints_mem_walk (hTeq ▸ he₂T)).1
  obtain ⟨t₁, t₂, _, hst_w⟩ := walk_split_at_vertex t_w hw_t
  have he₁_not_t2 : e₁ ∉ arcSetOfWalk t₂ := fun h ↦
    hne ((isSTPath_arc_at_vertex hD hT').1 e₁ (by rw [hst_w]; exact Or.inr h) e₂ (hTeq ▸ he₂T)
      (he₁_t.trans he₂_t.symm))
  have he₁_not_qu : e₁ ∉ arcSetOfWalk q_u := fun h ↦ by
    obtain ⟨_, r_q, _, _⟩ := walk_split_at_arc q_u h
    have h1 : Relation.ReflTransGen D.Adj e₁.1.2 (corridorTerm D s t a) :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r_q⟩
    have h2 : Relation.ReflTransGen D.Adj (corridorTerm D s t a) w :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩
    exact false_of_cycle_mid hD e₁.2 (h1.trans (he₁_t ▸ h2))
  have he₁_not_r : e₁ ∉ arcSetOfWalk r := fun h ↦ by
    obtain ⟨_, r_r, _, _⟩ := walk_split_at_arc r h
    exact false_of_cycle_mid hD e₁.2 (he₁_t ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r_r⟩)
  let walk := (q_u.comp r).comp t₂
  refine ⟨arcSetOfWalk walk, by rw [arcSetOfWalk_comp]; exact isSTPath_comp hD hst (q_u.comp r) t₂,
    ?_, ?_⟩
  · rw [arcSetOfWalk_comp, arcSetOfWalk_comp, arcSetOfWalk_comp, ← hCeq]
    exact Or.inl (Or.inl (Or.inr hc.2))
  · simp only [walk, arcSetOfWalk_comp, Set.mem_union, not_or]
    exact ⟨⟨he₁_not_qu, he₁_not_r⟩, he₁_not_t2⟩

/-! ### Sufficiency direction of `PRO_non_adjacency_of_facets` -/

private lemma exists_separating_arc_of_cond_ii [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : corridorOf D s t a ≠ corridorOf D s t b)
    (hterm : corridorTerm D s t a = corridorTerm D s t b)
    (hdeg : redInDeg D s t (corridorTerm D s t a) = 2)
    (hcase : 2 ≤ redOutDeg D s t (corridorTerm D s t a) ∨
      ∃ e ∈ redArcs D s t, e.1.1 = corridorTerm D s t a ∧
        redOutDeg D s t (corridorTerm D s t a) = 1 ∧
        2 ≤ redOutDeg D s t (corridorTerm D s t e) ∧
        redInDeg D s t (corridorTerm D s t e) = 1) :
    ∃ e₁ ∈ redArcs D s t,
      (∀ P, IsSTPath D s t P → e₁ ∈ P → a ∈ P ∨ b ∈ P) ∧
      (∃ P, IsSTPath D s t P ∧ a ∈ P ∧ e₁ ∉ P) ∧
      (∃ P, IsSTPath D s t P ∧ b ∈ P ∧ e₁ ∉ P) := by
  let u := corridorTerm D s t a
  rcases hcase with h2 | ⟨e, he_red, he_t, _, he_out2, he_in1⟩
  · have h2' : 2 ≤ redOutDeg D s t u := h2
    obtain ⟨e₁, he₁_red, he₁_t⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {x : Arc D | x ∈ redArcs D s t ∧ x.1.1 = u})
      (by rw [← redOutDeg_def]; omega)
    obtain ⟨e₂, he₂_red, he₂_t, he₁₂⟩ := exists_ne_redOut_of_two_le h2 e₁
    refine ⟨e₁, he₁_red, fun P hP he₁P ↦ ?_, ?_, ?_⟩
    · obtain ⟨p, hp_pos, _, hPeq⟩ := hP
      have hst : s ≠ t := fun h ↦ by
        subst h
        exact hp_pos.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD s p)
      have hP' : IsSTPath D s t (arcSetOfWalk p) := isSTPath_arcSetOfWalk hD hst p
      have hvert : u ∈ p.vertices := by
        rw [← he₁_t]; exact (endpoints_mem_walk (hPeq ▸ he₁P)).1
      exact hPeq ▸ path_contains_a_or_b_of_term_inDeg_two hD ha hb hne hterm hdeg hP' hvert
    · exact exists_stPath_with_arc_avoiding_out hD ha (ArrowWalk.nil u) he₁_t he₂_red he₂_t
        he₁₂.symm
    · exact exists_stPath_with_arc_avoiding_out hD hb (hterm ▸ ArrowWalk.nil u) he₁_t he₂_red
        he₂_t he₁₂.symm
  · let w := corridorTerm D s t e
    have he_out2' : 2 ≤ redOutDeg D s t w := he_out2
    obtain ⟨e₁, he₁_red, he₁_t⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {x : Arc D | x ∈ redArcs D s t ∧ x.1.1 = w})
      (by rw [← redOutDeg_def]; omega)
    obtain ⟨e₂, he₂_red, he₂_t, he₁₂⟩ := exists_ne_redOut_of_two_le he_out2 e₁
    have hce := corridorOf_spec hD he_red
    have hu_init : corridorInit D s t e = u := by
      obtain ⟨pC, _, _, hCeq, _, hint, _, _⟩ := hce.1
      have he_pC : e ∈ arcSetOfWalk pC := hCeq ▸ hce.2
      have hu_vert : u ∈ pC.vertices := by
        change corridorTerm D s t a ∈ pC.vertices
        rw [← he_t]; exact (endpoints_mem_walk he_pC).1
      by_contra hne_u
      have hu_term : u ≠ corridorTerm D s t e := fun h ↦ by
        obtain ⟨_, _, hno_out⟩ := isCorridorBetween_endpoints hD hce.1
        exact (hno_out e hce.2).2 (he_t.trans h)
      have hdeg_u := (hint u hu_vert (fun h ↦ hne_u h.symm) hu_term).1
      change redInDeg D s t u = 2 at hdeg; omega
    obtain ⟨p_e, _, _, _, _, _⟩ := hce.1
    have r_uw : ArrowWalk D.AdjHom u w := hu_init ▸ p_e
    refine ⟨e₁, he₁_red, fun P hP he₁P ↦ ?_, ?_, ?_⟩
    · obtain ⟨p, hp_pos, _, hPeq⟩ := hP
      have hst : s ≠ t := fun h ↦ by
        subst h
        exact hp_pos.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD s p)
      have hP' : IsSTPath D s t (arcSetOfWalk p) := isSTPath_arcSetOfWalk hD hst p
      have hw_p : w ∈ p.vertices := by
        rw [← he₁_t]; exact (endpoints_mem_walk (hPeq ▸ he₁P)).1
      have hws : w ≠ s := fun h ↦ by
        have h0 := redInDeg_source_eq_zero hD s t
        have : redInDeg D s t w = 1 := he_in1
        rw [h, h0] at this; omega
      obtain ⟨p₁, _, _, hsp⟩ := walk_split_at_vertex p hw_p
      obtain ⟨z, f, _, hfp⟩ := walk_exists_cons_of_ne p₁ hws.symm
      let d : Arc D := ⟨(z, w), f.down⟩
      have hd_p : d ∈ arcSetOfWalk p := by
        rw [hsp, hfp, arcSetOfWalk_cons]
        exact Or.inl (Set.mem_insert _ _)
      have hd_red : d ∈ redArcs D s t := ⟨arcSetOfWalk p, hP', hd_p⟩
      obtain ⟨_, ⟨eₘ, heₘC, heₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hce.1
      have hd_eq : d = eₘ := eq_of_redInDeg_eq_one he_in1 hd_red rfl
        (hce.1.subset_redArcs heₘC) heₘ_h
      have he_in_p : e ∈ arcSetOfWalk p :=
        isSTPath_subset_of_inter_isCorridorBetween hD hce.1 hP' ⟨d, hd_p, hd_eq ▸ heₘC⟩ hce.2
      exact hPeq ▸ path_contains_a_or_b_of_term_inDeg_two hD ha hb hne hterm hdeg hP'
        (he_t ▸ (endpoints_mem_walk he_in_p).1)
    · exact exists_stPath_with_arc_avoiding_out hD ha r_uw he₁_t he₂_red he₂_t he₁₂.symm
    · exact exists_stPath_with_arc_avoiding_out hD hb (hterm ▸ r_uw) he₁_t he₂_red he₂_t he₁₂.symm

private lemma exists_separating_arc_of_isNonAdjFacetPair [Finite N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t)
    (hne : corridorOf D s t a ≠ corridorOf D s t b) (hpair : IsNonAdjFacetPair D s t a b) :
    ∃ e₁ ∈ redArcs D s t,
      (∀ P, IsSTPath D s t P → e₁ ∈ P → a ∈ P ∨ b ∈ P) ∧
      (∃ P, IsSTPath D s t P ∧ a ∈ P ∧ e₁ ∉ P) ∧
      (∃ P, IsSTPath D s t P ∧ b ∈ P ∧ e₁ ∉ P) := by
  rcases hpair with ⟨hinit, hdeg, hcase⟩ | ⟨hterm, hdeg, hcase⟩
  · have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
    have har : revArc a ∈ redArcs (revDigraph D) t s := (mem_redArcs_revDigraph_iff hD a).mpr ha
    have hbr : revArc b ∈ redArcs (revDigraph D) t s := (mem_redArcs_revDigraph_iff hD b).mpr hb
    have hne_r := corridorOf_revDigraph_ne hD ha hb hne
    have hterm_r : corridorTerm (revDigraph D) t s (revArc a) =
        corridorTerm (revDigraph D) t s (revArc b) := by
      rw [corridorTerm_revDigraph hD ha, corridorTerm_revDigraph hD hb]; exact hinit
    have hdeg_r : redInDeg (revDigraph D) t s (corridorTerm (revDigraph D) t s (revArc a)) = 2 := by
      rw [corridorTerm_revDigraph hD ha, redInDeg_revDigraph hD]; exact hdeg
    have hcase_r : 2 ≤ redOutDeg (revDigraph D) t s
          (corridorTerm (revDigraph D) t s (revArc a)) ∨
        ∃ e ∈ redArcs (revDigraph D) t s,
          e.1.1 = corridorTerm (revDigraph D) t s (revArc a) ∧
          redOutDeg (revDigraph D) t s (corridorTerm (revDigraph D) t s (revArc a)) = 1 ∧
          2 ≤ redOutDeg (revDigraph D) t s (corridorTerm (revDigraph D) t s e) ∧
          redInDeg (revDigraph D) t s (corridorTerm (revDigraph D) t s e) = 1 := by
      rw [corridorTerm_revDigraph hD ha, redOutDeg_revDigraph hD]
      rcases hcase with h2 | ⟨e, he_red, he2, h1, h2, h3⟩
      · exact Or.inl h2
      · right
        refine ⟨revArc e, (mem_redArcs_revDigraph_iff hD e).mpr he_red,
          by simpa [revArc_apply] using he2, h1, ?_, ?_⟩
        · rwa [corridorTerm_revDigraph hD he_red, redOutDeg_revDigraph hD]
        · rwa [corridorTerm_revDigraph hD he_red, redInDeg_revDigraph hD]
    obtain ⟨e₁, he₁_red, hcover, hPa, hPb⟩ :=
      exists_separating_arc_of_cond_ii hDr har hbr hne_r hterm_r hdeg_r hcase_r
    have lift : ∀ {z : Arc D}, (∃ Q, IsSTPath (revDigraph D) t s Q ∧ revArc z ∈ Q ∧ e₁ ∉ Q) →
        ∃ P, IsSTPath D s t P ∧ z ∈ P ∧ revArc.symm e₁ ∉ P := fun {z} ⟨Q, hQ, hzQ, he₁Q⟩ ↦
      ⟨revArc.symm '' Q, (isSTPath_revDigraph_iff' hD Q).mp hQ,
        ⟨revArc z, hzQ, revArc.symm_apply_apply z⟩,
        fun ⟨x, hxQ, hxe⟩ ↦ he₁Q ((revArc.symm.injective hxe) ▸ hxQ)⟩
    refine ⟨revArc.symm e₁, ?_, fun P hP he₁P ↦ ?_, lift hPa, lift hPb⟩
    · rwa [← mem_redArcs_revDigraph_iff hD, revArc.apply_symm_apply]
    · have hc := hcover (revArc '' P) ((isSTPath_revDigraph_iff hD P).mpr hP)
        ⟨revArc.symm e₁, he₁P, revArc.apply_symm_apply e₁⟩
      simpa [revArc.injective.mem_set_image] using hc
  · exact exists_separating_arc_of_cond_ii hD ha hb hne hterm hdeg hcase

private lemma not_isAdjacentFacets_of_isNonAdjFacetPair [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} {a b : Arc D} (ha : IsGoodArc D s t a) (hb : IsGoodArc D s t b)
    (hne : arcZeroFace D s t a ≠ arcZeroFace D s t b)
    (hpair : IsNonAdjFacetPair D s t a b) :
    ¬ IsAdjacentFacets (flowPolytope D s t) (arcZeroFace D s t a) (arcZeroFace D s t b) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have ha_red := isGoodArc_mem_redArcs ha
  have hb_red := isGoodArc_mem_redArcs hb
  have hFa := isGoodArc_isPaperFacet hD ha
  have hFb := isGoodArc_isPaperFacet hD hb
  have hcorr_ne : corridorOf D s t a ≠ corridorOf D s t b := fun h ↦
    hne ((lem_AequalB hD ha_red hb_red hFa hFb).mpr h)
  obtain ⟨e₁, he₁_red, hcover, ⟨Pa, hPa, haPa, he₁Pa⟩, ⟨Pb, hPb, hbPb, he₁Pb⟩⟩ :=
    exists_separating_arc_of_isNonAdjFacetPair hD ha_red hb_red hcorr_ne hpair
  have hpoly := isPolytope_flowPolytope hD s t
  have hK_face := isFace_arcZeroFace D s t e₁
  have hK_ne : arcZeroFace D s t e₁ ≠ flowPolytope D s t :=
    mt (arcZeroFace_eq_flowPolytope_iff hD).mp (not_not.mpr he₁_red)
  have hK_nonempty : (arcZeroFace D s t e₁).Nonempty :=
    ⟨charVec Pa, charVec_mem_flowPolytope hPa, by simp [charVec_apply, he₁Pa]⟩
  obtain ⟨K', hK'_facet, hKK'⟩ := Convex.exists_isFacet_superset hpoly hK_face hK_nonempty hK_ne
  have h2 := two_paths_of_ne_arcZeroFace hD ha_red hb_red hne
  have hdim_pos : 1 ≤ Convex.affineDim (flowPolytope D s t) := by
    obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀⟩ := h2
    have hsub : {charVec P₀, charVec Q₀} ⊆ flowPolytope D s t := by
      rintro z (rfl | rfl)
      · exact charVec_mem_flowPolytope hP₀
      · exact charVec_mem_flowPolytope hQ₀
    have h1 := Convex.affineDim_mono hsub
    have hpair_dim : Convex.affineDim ({charVec P₀, charVec Q₀} : Set (Arc D → ℝ)) = 1 := by
      rw [Convex.affineDim_def, vectorSpan_pair]
      exact finrank_span_singleton (sub_ne_zero.mpr fun h ↦ hPQ₀ (charVec_injective h))
    omega
  have hK'_paper : IsPaperFacet (flowPolytope D s t) K' :=
    (isPaperFacet_iff_isFacet hpoly hdim_pos).mpr hK'_facet
  have hK'_ne_a : K' ≠ arcZeroFace D s t a := fun h ↦ by
    have hmem : charVec Pa ∈ arcZeroFace D s t a := h ▸ hKK'
      ⟨charVec_mem_flowPolytope hPa, by simp [charVec_apply, he₁Pa]⟩
    have := hmem.2; simp [charVec_apply, haPa] at this
  have hK'_ne_b : K' ≠ arcZeroFace D s t b := fun h ↦ by
    have hmem : charVec Pb ∈ arcZeroFace D s t b := h ▸ hKK'
      ⟨charVec_mem_flowPolytope hPb, by simp [charVec_apply, he₁Pb]⟩
    have := hmem.2; simp [charVec_apply, hbPb] at this
  have hsub_K' : arcZeroFace D s t a ∩ arcZeroFace D s t b ⊆ K' :=
    ((arcZeroFace_inter_subset_arcZeroFace_iff hD a b e₁).mpr hcover).trans hKK'
  exact (not_isAdjacentFacets_iff_exists_facet hpoly hFa hFb hne).mpr
    ⟨K', hK'_paper, hK'_ne_a, hK'_ne_b, hsub_K'⟩

/-! ### Necessity direction of `PRO_non_adjacency_of_facets` -/

private lemma not_mem_t1_comp_re2 [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t u w : N}
    {x e eₘ f : Arc D} (hx : x ∈ redArcs D s t) (hx_term : corridorTerm D s t x = u)
    (he : e ∈ redArcs D s t) (he_t : e.1.1 = u) (hu_out1 : redOutDeg D s t u = 1)
    (heₘC : eₘ ∈ corridorOf D s t e) (heₘ_h : eₘ.1.2 = w)
    (huw_trans : Relation.TransGen D.Adj u w)
    {t₁ : ArrowWalk D.AdjHom s w} {t₂ : ArrowWalk D.AdjHom w t} {t_walk : ArrowWalk D.AdjHom s t}
    (hT' : IsSTPath D s t (arcSetOfWalk t_walk))
    (hst_w : arcSetOfWalk t_walk = arcSetOfWalk t₁ ∪ arcSetOfWalk t₂)
    (hf_mem : f ∈ arcSetOfWalk t_walk) (hf_h : f.1.2 = w) (hf_ne : f ≠ eₘ)
    {r_e2 : ArrowWalk D.AdjHom w t}
    (hr_e2_reach : ∀ z ∈ arcSetOfWalk r_e2, Relation.ReflTransGen D.Adj w z.1.1) :
    x ∉ arcSetOfWalk (t₁.comp r_e2) := by
  have hx_spec := corridorOf_spec hD hx
  have hce := corridorOf_spec hD he
  obtain ⟨_, ⟨xₘ, hxₘC, hxₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hx_spec.1
  rw [arcSetOfWalk_comp]; rintro (hx1 | hx2)
  · have hsub_x : corridorOf D s t x ⊆ arcSetOfWalk t_walk :=
      isSTPath_subset_of_inter_isCorridorBetween hD hx_spec.1 hT'
        ⟨x, by rw [hst_w]; exact Or.inl hx1, hx_spec.2⟩
    have hxₘ_t : xₘ ∈ arcSetOfWalk t_walk := hsub_x hxₘC
    have hxₘ_h' : xₘ.1.2 = u := hxₘ_h.trans hx_term
    have hu_t1 : u ∈ t₁.vertices := by
      have hxₘ_t1 : xₘ ∈ arcSetOfWalk t₁ := by
        have hmem := hxₘ_t; rw [hst_w, Set.mem_union] at hmem
        refine hmem.resolve_right fun h2 ↦ ?_
        obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc t₂ h2
        have h1 : Relation.ReflTransGen D.Adj w xₘ.1.1 :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩
        exact false_of_cycle_mid hD xₘ.2
          (hxₘ_h' ▸ ((Relation.TransGen.to_reflTransGen huw_trans).trans h1))
      exact hxₘ_h' ▸ (endpoints_mem_walk hxₘ_t1).2
    obtain ⟨t₁₁, t₁₂, _, hst₁⟩ := walk_split_at_vertex t₁ hu_t1
    have huw_ne : u ≠ w := fun heq ↦ hD u (heq ▸ huw_trans)
    obtain ⟨z', f', q', hf'⟩ := walk_uncons_of_ne t₁₂ huw_ne
    let e_t : Arc D := ⟨(u, z'), f'.down⟩
    have he_t_mem : e_t ∈ arcSetOfWalk t_walk := by
      rw [hst_w, hst₁, hf']; exact Or.inl (Or.inr (Set.mem_insert _ _))
    have he_t_red : e_t ∈ redArcs D s t := ⟨arcSetOfWalk t_walk, hT', he_t_mem⟩
    have he_eq : e_t = e := eq_of_redOutDeg_eq_one hu_out1 he_t_red rfl he he_t
    have hKe_t : corridorOf D s t e ⊆ arcSetOfWalk t_walk :=
      isSTPath_subset_of_inter_isCorridorBetween hD hce.1 hT' ⟨e, he_eq ▸ he_t_mem, hce.2⟩
    have heₘ_t : eₘ ∈ arcSetOfWalk t_walk := hKe_t heₘC
    exact hf_ne ((isSTPath_arc_at_vertex hD hT').2.1 f hf_mem eₘ heₘ_t (hf_h.trans heₘ_h.symm))
  · have hwx : Relation.ReflTransGen D.Adj w x.1.1 := hr_e2_reach x hx2
    obtain ⟨pX, _, _, hXeq, _⟩ := hx_spec.1
    have hxu : Relation.ReflTransGen D.Adj x.1.2 u := by
      rw [hXeq] at hx_spec
      exact hx_term ▸ (reach_of_mem_vertices pX (endpoints_mem_walk hx_spec.2).2).2
    exact false_of_cycle_mid hD x.2
      (hxu.trans ((Relation.TransGen.to_reflTransGen huw_trans).trans hwx))

private lemma ne_end_of_mem_walk {D : Digraph N} (hD : D.IsAcyclic) {u v : N}
    {p : ArrowWalk D.AdjHom u v} {c : Arc D} (hc : c ∈ arcSetOfWalk p) : u ≠ v := by
  rintro rfl
  have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u p
  cases p with | nil => simp at hc | cons => simp at h0

private lemma ne_end_of_walk_pos {D : Digraph N} (hD : D.IsAcyclic) {u v : N}
    {p : ArrowWalk D.AdjHom u v} (hp : 0 < p.length) : u ≠ v := by
  rintro rfl
  exact hp.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u p)

private lemma term_eq_and_inDeg_two [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b c : Arc D} (ha : IsGoodArc D s t a) (hb : IsGoodArc D s t b) (hc : IsGoodArc D s t c)
    (hab : corridorOf D s t a ≠ corridorOf D s t b)
    (hcb : corridorOf D s t c ≠ corridorOf D s t b)
    (hcover : ∀ Q, IsSTPath D s t Q → c ∈ Q → a ∈ Q ∨ b ∈ Q)
    {u₀ : N} (hu₀ : u₀ = corridorTerm D s t a)
    (p₂ : ArrowWalk D.AdjHom u₀ t) (hc_p₂ : c ∈ arcSetOfWalk p₂)
    (build_R : ∀ w_arc : Arc D, w_arc ∈ redArcs D s t → w_arc.1.2 = corridorTerm D s t a →
      w_arc ∉ corridorOf D s t a →
      ∃ r : ArrowWalk D.AdjHom s t, IsSTPath D s t (arcSetOfWalk r) ∧
        arcSetOfWalk p₂ ⊆ arcSetOfWalk r ∧ c ∈ arcSetOfWalk r ∧
        a ∉ arcSetOfWalk r ∧ w_arc ∈ arcSetOfWalk r)
    (r : ArrowWalk D.AdjHom s t) (hr_path : IsSTPath D s t (arcSetOfWalk r))
    (hc_r : c ∈ arcSetOfWalk r) (ha_not_r : a ∉ arcSetOfWalk r) :
    corridorTerm D s t a = corridorTerm D s t b ∧
      redInDeg D s t (corridorTerm D s t a) = 2 := by
  let u := corridorTerm D s t a
  let v := corridorTerm D s t b
  have ha_red := isGoodArc_mem_redArcs ha
  have hb_red := isGoodArc_mem_redArcs hb
  have hc_red := isGoodArc_mem_redArcs hc
  have hca_spec := corridorOf_spec hD ha_red
  have hcb_spec := corridorOf_spec hD hb_red
  have hcc_spec := corridorOf_spec hD hc_red
  have ha_good := (isGoodArc_iff hD ha_red).mp ha
  have hb_good := (isGoodArc_iff hD hb_red).mp hb
  obtain ⟨_, ⟨aₘ, haₘC, haₘ_h, haₘ_uniq⟩, _⟩ := isCorridorBetween_endpoints hD hca_spec.1
  obtain ⟨⟨b₁, hb₁C, hb₁_t, hb₁_uniq⟩, ⟨bₘ, hbₘC, hbₘ_h, hbₘ_uniq⟩, _⟩ :=
    isCorridorBetween_endpoints hD hcb_spec.1
  obtain ⟨e', he'_red, he'_h, he'_ne⟩ := exists_ne_redIn_of_two_le ha_good.2 aₘ
  have he'_notC : e' ∉ corridorOf D s t a := fun h ↦ he'_ne (haₘ_uniq e' h he'_h)
  have hb_r : b ∈ arcSetOfWalk r := (hcover (arcSetOfWalk r) hr_path hc_r).resolve_left ha_not_r
  have hKb_r : corridorOf D s t b ⊆ arcSetOfWalk r :=
    isSTPath_subset_of_inter_isCorridorBetween hD hcb_spec.1 hr_path ⟨b, hb_r, hcb_spec.2⟩
  have hKc_r : corridorOf D s t c ⊆ arcSetOfWalk r :=
    isSTPath_subset_of_inter_isCorridorBetween hD hcc_spec.1 hr_path ⟨c, hc_r, hcc_spec.2⟩
  have hbc_disj : Disjoint (corridorOf D s t b) (corridorOf D s t c) :=
    Set.disjoint_left.mpr fun x hxb hxc ↦
      hcb ((corridorOf_eq_of_mem hD ⟨_, _, hcc_spec.1⟩ hxc).symm.trans
        (corridorOf_eq_of_mem hD ⟨_, _, hcb_spec.1⟩ hxb))
  have hord := corridors_ordered_on_path hD hcb_spec.1 hcc_spec.1 hbc_disj r hr_path hKb_r hKc_r
  have hvc1 : Relation.ReflTransGen D.Adj v (corridorInit D s t c) := by
    refine hord.resolve_right fun hc_b ↦ ?_
    obtain ⟨f, hf_red, hf_t, hf_ne⟩ := exists_ne_redOut_of_two_le hb_good.1 b₁
    have hf_notB : f ∉ corridorOf D s t b := fun h ↦ hf_ne (hb₁_uniq f h hf_t)
    have hvb1_vert : corridorInit D s t b ∈ r.vertices :=
      hb₁_t ▸ (endpoints_mem_walk (hKb_r hb₁C)).1
    obtain ⟨r₁', R', hR'_path, _, hr₁'_r, hr₁'_R', hR'_disj, hR'_reach, hR'_after⟩ :=
      exists_path_avoiding_corridor_before hD hcb_spec.1 r hr_path hvb1_vert hf_red hf_t hf_notB
    have hc_R' : c ∈ R' := by
      obtain ⟨pC, _, _, hCeq, _⟩ := hcc_spec.1
      have hc_reach : Relation.ReflTransGen D.Adj c.1.2 (corridorInit D s t b) := by
        have h1 : Relation.ReflTransGen D.Adj c.1.2 (corridorTerm D s t c) := by
          rw [hCeq] at hcc_spec
          exact (reach_of_mem_vertices pC (endpoints_mem_walk hcc_spec.2).2).2
        exact h1.trans hc_b
      exact hr₁'_R' (hR'_reach c hc_r hc_reach)
    have hb_not_R' : b ∉ R' := Set.disjoint_left.mp hR'_disj.symm hcb_spec.2
    have ha_R' : a ∈ R' := (hcover R' hR'_path hc_R').resolve_right hb_not_R'
    have ha_after : Relation.ReflTransGen D.Adj (corridorInit D s t b) a.1.1 :=
      hR'_after a ha_R' fun h ↦ ha_not_r (hr₁'_r h)
    obtain ⟨pA, _, _, hAeq, _⟩ := hca_spec.1
    obtain ⟨pC, _, _, hCeq, _⟩ := hcc_spec.1
    have hau : Relation.ReflTransGen D.Adj a.1.2 u := by
      rw [hAeq] at hca_spec
      exact (reach_of_mem_vertices pA (endpoints_mem_walk hca_spec.2).2).2
    have huc : Relation.ReflTransGen D.Adj u c.1.1 := by
      obtain ⟨t₁, _, _, _⟩ := walk_split_at_arc p₂ hc_p₂
      change Relation.ReflTransGen D.Adj (corridorTerm D s t a) c.1.1
      rw [← hu₀]; exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨t₁⟩
    have hcc : Relation.ReflTransGen D.Adj c.1.2 (corridorTerm D s t c) := by
      rw [hCeq] at hcc_spec
      exact (reach_of_mem_vertices pC (endpoints_mem_walk hcc_spec.2).2).2
    exact false_of_cycle_mid hD a.2
      (hau.trans (huc.trans ((Relation.TransGen.head' c.2 (hcc.trans hc_b)).to_reflTransGen.trans
        ha_after)))
  have huv : u = v := by
    by_contra huv_ne
    obtain ⟨e'', he''_red, he''_h, he''_ne⟩ := exists_ne_redIn_of_two_le hb_good.2 bₘ
    have he''_notB : e'' ∉ corridorOf D s t b := fun h ↦ he''_ne (hbₘ_uniq e'' h he''_h)
    have hv_vert : v ∈ r.vertices := by
      change corridorTerm D s t b ∈ r.vertices
      rw [← hbₘ_h]; exact (endpoints_mem_walk (hKb_r hbₘC)).2
    obtain ⟨r₂, S, hS_path, _, hr₂_r, hr₂_S, hS_disj, hr₂_reach, hS_before⟩ :=
      exists_path_avoiding_corridor_after hD hcb_spec.1 r hr_path hv_vert he''_red he''_h
        he''_notB
    have hc_S : c ∈ S := by
      obtain ⟨pC, _, _, hCeq, _⟩ := hcc_spec.1
      have h1 : Relation.ReflTransGen D.Adj (corridorInit D s t c) c.1.1 := by
        rw [hCeq] at hcc_spec
        exact (reach_of_mem_vertices pC (endpoints_mem_walk hcc_spec.2).1).1
      exact hr₂_S (hr₂_reach c hc_r (hvc1.trans h1))
    have hb_not_S : b ∉ S := Set.disjoint_left.mp hS_disj.symm hcb_spec.2
    have ha_S : a ∈ S := (hcover S hS_path hc_S).resolve_right hb_not_S
    have haₘ_S : aₘ ∈ S :=
      isSTPath_subset_of_inter_isCorridorBetween hD hca_spec.1 hS_path ⟨a, ha_S, hca_spec.2⟩ haₘC
    have haₘ_not_r2 : aₘ ∉ arcSetOfWalk r₂ := fun h ↦ by
      have hsub := isSTPath_subset_of_inter_isCorridorBetween hD hca_spec.1 hr_path
        ⟨aₘ, hr₂_r h, haₘC⟩
      exact ha_not_r (hsub hca_spec.2)
    have huv_reach : Relation.ReflTransGen D.Adj u v := by
      change Relation.ReflTransGen D.Adj (corridorTerm D s t a) v
      rw [← haₘ_h]; exact hS_before aₘ haₘ_S haₘ_not_r2
    have huv_trans : Relation.TransGen D.Adj u v :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp huv_reach).resolve_left (fun h ↦ huv_ne h.symm)
    have hS_path_keep := hS_path
    obtain ⟨s_walk, hs_pos, _, hSeq⟩ := hS_path
    have hS' : IsSTPath D s t (arcSetOfWalk s_walk) :=
      isSTPath_arcSetOfWalk hD (ne_end_of_walk_pos hD hs_pos) s_walk
    have hu_s : u ∈ s_walk.vertices := by
      change corridorTerm D s t a ∈ s_walk.vertices
      rw [← haₘ_h]; exact (endpoints_mem_walk (hSeq ▸ haₘ_S)).2
    obtain ⟨s₂', S', hS'_path, _, hs₂'_s, hs₂'_S', hS'_disj, hs₂'_reach, hS'_before⟩ :=
      exists_path_avoiding_corridor_after hD hca_spec.1 s_walk hS' hu_s he'_red he'_h he'_notC
    have hc_S' : c ∈ S' := by
      obtain ⟨pC, _, _, hCeq, _⟩ := hcc_spec.1
      have h1 : Relation.ReflTransGen D.Adj (corridorInit D s t c) c.1.1 := by
        rw [hCeq] at hcc_spec
        exact (reach_of_mem_vertices pC (endpoints_mem_walk hcc_spec.2).1).1
      exact hs₂'_S' (hs₂'_reach c (hSeq ▸ hc_S) (huv_reach.trans (hvc1.trans h1)))
    have ha_not_S' : a ∉ S' := Set.disjoint_left.mp hS'_disj.symm hca_spec.2
    have hb_S' : b ∈ S' := (hcover S' hS'_path hc_S').resolve_left ha_not_S'
    have hbₘ_S' : bₘ ∈ S' :=
      isSTPath_subset_of_inter_isCorridorBetween hD hcb_spec.1 hS'_path ⟨b, hb_S', hcb_spec.2⟩ hbₘC
    have hbₘ_not_s2' : bₘ ∉ arcSetOfWalk s₂' := fun h ↦ by
      have hsub := isSTPath_subset_of_inter_isCorridorBetween hD hcb_spec.1 hS_path_keep
        ⟨bₘ, hSeq ▸ hs₂'_s h, hbₘC⟩
      exact hb_not_S (hsub hcb_spec.2)
    have hvu_reach : Relation.ReflTransGen D.Adj v u := by
      change Relation.ReflTransGen D.Adj (corridorTerm D s t b) u
      rw [← hbₘ_h]; exact hS'_before bₘ hbₘ_S' hbₘ_not_s2'
    exact hD u (transGen_trans_refl huv_trans hvu_reach)
  refine ⟨huv, ?_⟩
  have hab_disj : Disjoint (corridorOf D s t a) (corridorOf D s t b) :=
    Set.disjoint_left.mpr fun x hxa hxb ↦
      hab ((corridorOf_eq_of_mem hD ⟨_, _, hca_spec.1⟩ hxa).symm.trans
        (corridorOf_eq_of_mem hD ⟨_, _, hcb_spec.1⟩ hxb))
  have ham_ne : aₘ ≠ bₘ := fun h ↦ Set.disjoint_left.mp hab_disj haₘC (h ▸ hbₘC)
  let S : Set (Arc D) := {x | x ∈ redArcs D s t ∧ x.1.2 = u}
  have hpair_sub : ({aₘ, bₘ} : Set (Arc D)) ⊆ S := by
    rintro x (rfl | rfl)
    · exact ⟨hca_spec.1.subset_redArcs haₘC, haₘ_h⟩
    · exact ⟨hcb_spec.1.subset_redArcs hbₘC, hbₘ_h.trans huv.symm⟩
  have hle : 2 ≤ redInDeg D s t u := by
    rw [redInDeg_def]
    calc 2 = ({aₘ, bₘ} : Set (Arc D)).ncard := (Set.ncard_pair ham_ne).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hpair_sub (Set.toFinite S)
  by_contra hne2
  have hne2' : redInDeg D s t u ≠ 2 := hne2
  have hgt : 2 < S.ncard := by rw [← redInDeg_def]; omega
  have hssub : ({aₘ, bₘ} : Set (Arc D)) ⊂ S := by
    refine lt_of_le_of_ne hpair_sub fun heq ↦ ?_
    rw [← heq, Set.ncard_pair ham_ne] at hgt; omega
  obtain ⟨w_arc, hw_S, hw_notPair⟩ := Set.exists_of_ssubset hssub
  have hw_notA : w_arc ∉ corridorOf D s t a := fun h ↦
    hw_notPair (Or.inl (haₘ_uniq w_arc h hw_S.2))
  have hw_notB : w_arc ∉ corridorOf D s t b := fun h ↦
    hw_notPair (Or.inr (hbₘ_uniq w_arc h (hw_S.2.trans huv)))
  obtain ⟨r', hr'_path, _, hc_r', ha_not_r', hw_r'⟩ := build_R w_arc hw_S.1 hw_S.2 hw_notA
  have hb_r' : b ∈ arcSetOfWalk r' :=
    (hcover (arcSetOfWalk r') hr'_path hc_r').resolve_left ha_not_r'
  have hbₘ_r' : bₘ ∈ arcSetOfWalk r' :=
    isSTPath_subset_of_inter_isCorridorBetween hD hcb_spec.1 hr'_path ⟨b, hb_r', hcb_spec.2⟩ hbₘC
  have heq_wb := (isSTPath_arc_at_vertex hD hr'_path).2.1 w_arc hw_r' bₘ hbₘ_r'
    (hw_S.2.trans (hbₘ_h.trans huv.symm).symm)
  exact hw_notB (heq_wb ▸ hbₘC)

private lemma cond_ii_of_after_corridor [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b c : Arc D} (ha : IsGoodArc D s t a) (hb : IsGoodArc D s t b) (hc : IsGoodArc D s t c)
    (hab : corridorOf D s t a ≠ corridorOf D s t b)
    (hcb : corridorOf D s t c ≠ corridorOf D s t b)
    (hcover : ∀ Q, IsSTPath D s t Q → c ∈ Q → a ∈ Q ∨ b ∈ Q)
    {u₀ : N} (hu₀ : u₀ = corridorTerm D s t a)
    (p₂ : ArrowWalk D.AdjHom u₀ t)
    (hp₂_red : arcSetOfWalk p₂ ⊆ redArcs D s t) (hc_p₂ : c ∈ arcSetOfWalk p₂) :
    corridorTerm D s t a = corridorTerm D s t b ∧
      redInDeg D s t (corridorTerm D s t a) = 2 ∧
      (2 ≤ redOutDeg D s t (corridorTerm D s t a) ∨
        ∃ e ∈ redArcs D s t, e.1.1 = corridorTerm D s t a ∧
          redOutDeg D s t (corridorTerm D s t a) = 1 ∧
          2 ≤ redOutDeg D s t (corridorTerm D s t e) ∧
          redInDeg D s t (corridorTerm D s t e) = 1) := by
  let u := corridorTerm D s t a
  have ha_red := isGoodArc_mem_redArcs ha
  have hb_red := isGoodArc_mem_redArcs hb
  have hc_red := isGoodArc_mem_redArcs hc
  have hst : s ≠ t := isSTPath_ne ha_red.choose_spec.1
  have hca_spec := corridorOf_spec hD ha_red
  have hcb_spec := corridorOf_spec hD hb_red
  have hcc_spec := corridorOf_spec hD hc_red
  have ha_good := (isGoodArc_iff hD ha_red).mp ha
  obtain ⟨_, ⟨aₘ, haₘC, haₘ_h, haₘ_uniq⟩, _⟩ := isCorridorBetween_endpoints hD hca_spec.1
  obtain ⟨e', he'_red, he'_h, he'_ne⟩ := exists_ne_redIn_of_two_le ha_good.2 aₘ
  have he'_notC : e' ∉ corridorOf D s t a := fun h ↦ he'_ne (haₘ_uniq e' h he'_h)
  have build_R : ∀ w_arc : Arc D, w_arc ∈ redArcs D s t → w_arc.1.2 = u →
      w_arc ∉ corridorOf D s t a →
      ∃ r : ArrowWalk D.AdjHom s t, IsSTPath D s t (arcSetOfWalk r) ∧
        arcSetOfWalk p₂ ⊆ arcSetOfWalk r ∧ c ∈ arcSetOfWalk r ∧
        a ∉ arcSetOfWalk r ∧ w_arc ∈ arcSetOfWalk r := by
    intro w_arc hw_red hw_h hw_notC
    obtain ⟨W, hW, hwW⟩ := hw_red
    obtain ⟨w_walk, _, _, hWeq⟩ := hW
    have hW' : IsSTPath D s t (arcSetOfWalk w_walk) := isSTPath_arcSetOfWalk hD hst w_walk
    have hu_w : u₀ ∈ w_walk.vertices := by
      change w_arc.1.2 = corridorTerm D s t a at hw_h
      rw [hu₀, ← hw_h]; exact (endpoints_mem_walk (hWeq ▸ hwW)).2
    obtain ⟨w₁, w₂, _, hsw⟩ := walk_split_at_vertex w_walk hu_w
    have hw_w1 : w_arc ∈ arcSetOfWalk w₁ := by
      have hmem := hWeq ▸ hwW; rw [hsw, Set.mem_union] at hmem
      refine hmem.resolve_right fun h2 ↦ ?_
      obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc w₂ h2
      exact false_of_cycle_mid hD w_arc.2
        ((hw_h.trans hu₀.symm) ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩)
    let r := w₁.comp p₂
    have hr_path : IsSTPath D s t (arcSetOfWalk r) := by
      rw [arcSetOfWalk_comp]; exact isSTPath_comp hD hst w₁ p₂
    have ha_not_r : a ∉ arcSetOfWalk r := by
      rw [arcSetOfWalk_comp]; rintro (ha1 | ha2)
      · have hsubW : corridorOf D s t a ⊆ arcSetOfWalk w_walk :=
          isSTPath_subset_of_inter_isCorridorBetween hD hca_spec.1 hW'
            ⟨a, by rw [hsw]; exact Or.inl ha1, hca_spec.2⟩
        have haₘ_eq : aₘ = w_arc :=
          (isSTPath_arc_at_vertex hD hW').2.1 aₘ (hsubW haₘC) w_arc (hWeq ▸ hwW)
            (haₘ_h.trans hw_h.symm)
        exact hw_notC (haₘ_eq ▸ haₘC)
      · obtain ⟨pA, _, _, hAeq, _⟩ := hca_spec.1
        obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ ha2
        have h1 : Relation.ReflTransGen D.Adj a.1.2 u₀ := by
          rw [hAeq] at hca_spec
          exact hu₀ ▸ (reach_of_mem_vertices pA (endpoints_mem_walk hca_spec.2).2).2
        have h2 : Relation.ReflTransGen D.Adj u₀ a.1.1 :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩
        exact false_of_cycle_mid hD a.2 (h1.trans h2)
    refine ⟨r, hr_path, fun x hx ↦ by rw [arcSetOfWalk_comp]; exact Or.inr hx,
      by rw [arcSetOfWalk_comp]; exact Or.inr hc_p₂, ha_not_r,
      by rw [arcSetOfWalk_comp]; exact Or.inl hw_w1⟩
  obtain ⟨r, hr_path, hp₂_r, hc_r, ha_not_r, _⟩ := build_R e' he'_red he'_h he'_notC
  obtain ⟨huv, hdeg_u⟩ := term_eq_and_inDeg_two hD ha hb hc hab hcb hcover hu₀ p₂ hc_p₂ build_R
    r hr_path hc_r ha_not_r
  refine ⟨huv, hdeg_u, ?_⟩
  obtain ⟨z₀, e_raw, _, hpe_eq⟩ := walk_uncons_of_ne p₂ (ne_end_of_mem_walk hD hc_p₂)
  let e : Arc D := ⟨(u₀, z₀), e_raw.down⟩
  have he_p₂ : e ∈ arcSetOfWalk p₂ := by rw [hpe_eq]; exact Set.mem_insert _ _
  have he_red : e ∈ redArcs D s t := hp₂_red he_p₂
  have he_t : e.1.1 = u := hu₀
  have hu_out_pos : 1 ≤ redOutDeg D s t u := by
    rw [redOutDeg_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he_red, he_t⟩
  by_cases hu_out2 : 2 ≤ redOutDeg D s t u
  · exact Or.inl hu_out2
  · right
    have hu_out1 : redOutDeg D s t u = 1 := by omega
    let w := corridorTerm D s t e
    have hce := corridorOf_spec hD he_red
    have hu_init : corridorInit D s t e = u := by
      obtain ⟨p_e, _, _, hEeq, _, hint, _, _⟩ := hce.1
      have hu_vert : u ∈ p_e.vertices := he_t ▸ (endpoints_mem_walk (hEeq ▸ hce.2)).1
      by_contra hne_u
      have hu_term : u ≠ w := fun h ↦ by
        obtain ⟨_, _, hno_out⟩ := isCorridorBetween_endpoints hD hce.1
        exact (hno_out e hce.2).2 (he_t.trans h)
      have h_deg := (hint u hu_vert (fun h ↦ hne_u h.symm) hu_term).1
      change redInDeg D s t u = 2 at hdeg_u; omega
    have he_r : e ∈ arcSetOfWalk r := hp₂_r he_p₂
    have hKe_r : corridorOf D s t e ⊆ arcSetOfWalk r :=
      isSTPath_subset_of_inter_isCorridorBetween hD hce.1 hr_path ⟨e, he_r, hce.2⟩
    have hKc_r : corridorOf D s t c ⊆ arcSetOfWalk r :=
      isSTPath_subset_of_inter_isCorridorBetween hD hcc_spec.1 hr_path ⟨c, hc_r, hcc_spec.2⟩
    have hce_ne_c : corridorOf D s t e ≠ corridorOf D s t c := fun h ↦ by
      obtain ⟨C', hC', hcC', hC'g⟩ := hc
      have he_in_C' : e ∈ C' := by
        rw [← corridorOf_eq_of_mem hD hC' hcC', ← h]; exact hce.2
      have hg : IsGoodArc D s t e := ⟨C', hC', he_in_C', hC'g⟩
      rw [isGoodArc_iff hD he_red, hu_init] at hg
      omega
    have hec_disj : Disjoint (corridorOf D s t e) (corridorOf D s t c) :=
      Set.disjoint_left.mpr fun x hxe hxc ↦
        hce_ne_c ((corridorOf_eq_of_mem hD ⟨_, _, hce.1⟩ hxe).symm.trans
          (corridorOf_eq_of_mem hD ⟨_, _, hcc_spec.1⟩ hxc))
    have hord_ec := corridors_ordered_on_path hD (hu_init ▸ hce.1) hcc_spec.1 hec_disj r hr_path
      hKe_r hKc_r
    have hwc1 : Relation.ReflTransGen D.Adj w (corridorInit D s t c) := by
      refine hord_ec.resolve_right fun hc_u ↦ ?_
      obtain ⟨pC, _, _, hCeq, _⟩ := hcc_spec.1
      have h1 : Relation.ReflTransGen D.Adj c.1.2 (corridorTerm D s t c) := by
        rw [hCeq] at hcc_spec
        exact (reach_of_mem_vertices pC (endpoints_mem_walk hcc_spec.2).2).2
      obtain ⟨t₁, _, _, _⟩ := walk_split_at_arc p₂ hc_p₂
      have h2 : Relation.ReflTransGen D.Adj u c.1.1 := by
        change Relation.ReflTransGen D.Adj (corridorTerm D s t a) c.1.1
        rw [← hu₀]; exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨t₁⟩
      exact false_of_cycle_mid hD c.2 ((h1.trans hc_u).trans h2)
    obtain ⟨r_e1, r_e2, _, _, hr_e_eq, hr_e1_reach, hr_e2_reach⟩ :=
      isSTPath_split_at_corridor hD (hu_init ▸ hce.1) r hr_path hKe_r
    have hc_re2 : c ∈ arcSetOfWalk r_e2 := by
      have hmem := hc_r; rw [hr_e_eq] at hmem
      rcases hmem with (hc1 | hcE) | hc2
      · exfalso
        obtain ⟨t₁, _, _, _⟩ := walk_split_at_arc p₂ hc_p₂
        have h2 : Relation.ReflTransGen D.Adj u c.1.1 := by
          change Relation.ReflTransGen D.Adj (corridorTerm D s t a) c.1.1
          rw [← hu₀]; exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨t₁⟩
        exact false_of_cycle_mid hD c.2 ((hr_e1_reach c hc1).trans h2)
      · exact absurd hcE (Set.disjoint_right.mp hec_disj hcc_spec.2)
      · exact hc2
    obtain ⟨z₁, g_raw, _, hge_eq⟩ := walk_uncons_of_ne r_e2 (ne_end_of_mem_walk hD hc_re2)
    let g : Arc D := ⟨(w, z₁), g_raw.down⟩
    have hg_red : g ∈ redArcs D s t := by
      refine ⟨arcSetOfWalk r, hr_path, ?_⟩
      rw [hr_e_eq, hge_eq]; exact Or.inr (Set.mem_insert _ _)
    have hw_out_pos : 1 ≤ redOutDeg D s t w := by
      rw [redOutDeg_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨g, hg_red, rfl⟩
    have hw_in1 : redInDeg D s t w = 1 := by
      obtain ⟨_, ⟨eₘ, heₘC, heₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hce.1
      have hw_in_pos : 1 ≤ redInDeg D s t w := by
        rw [redInDeg_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨eₘ, hce.1.subset_redArcs heₘC, heₘ_h⟩
      by_contra hne1
      have hw_in2 : 2 ≤ redInDeg D s t w := by omega
      obtain ⟨f, hf_red, hf_h, hf_ne⟩ := exists_ne_redIn_of_two_le hw_in2 eₘ
      obtain ⟨T, hT, hfT⟩ := hf_red
      obtain ⟨t_walk, _, _, hTeq⟩ := hT
      have hT' : IsSTPath D s t (arcSetOfWalk t_walk) := isSTPath_arcSetOfWalk hD hst t_walk
      have hw_t : w ∈ t_walk.vertices := hf_h ▸ (endpoints_mem_walk (hTeq ▸ hfT)).2
      obtain ⟨t₁, t₂, _, hst_w⟩ := walk_split_at_vertex t_walk hw_t
      have huw_trans : Relation.TransGen D.Adj u w := by
        obtain ⟨p_e, hp_pos, _, _⟩ := hce.1
        have hreach : Relation.ReflTransGen D.Adj u w :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨hu_init ▸ p_e⟩
        have hne_uw : u ≠ w := by rw [← hu_init]; exact ne_end_of_walk_pos hD hp_pos
        exact (Relation.reflTransGen_iff_eq_or_transGen.mp hreach).resolve_left hne_uw.symm
      have ha_not_U := not_mem_t1_comp_re2 hD ha_red rfl he_red he_t hu_out1 heₘC heₘ_h
        huw_trans hT' hst_w (hTeq ▸ hfT) hf_h hf_ne hr_e2_reach
      have hb_not_U := not_mem_t1_comp_re2 hD hb_red huv.symm he_red he_t hu_out1 heₘC heₘ_h
        huw_trans hT' hst_w (hTeq ▸ hfT) hf_h hf_ne hr_e2_reach
      have hU_path : IsSTPath D s t (arcSetOfWalk (t₁.comp r_e2)) := by
        rw [arcSetOfWalk_comp]; exact isSTPath_comp hD hst t₁ r_e2
      exact (hcover _ hU_path (by rw [arcSetOfWalk_comp]; exact Or.inr hc_re2)).elim
        ha_not_U hb_not_U
    have hw_out2 : 2 ≤ redOutDeg D s t w := by
      obtain ⟨_, _, _, _, _, _, _, hmax_w⟩ := hce.1
      have hw_in1' : redInDeg D s t (corridorTerm D s t e) = 1 := hw_in1
      have hne1 : redOutDeg D s t w ≠ 1 := hmax_w.resolve_left (not_not.mpr hw_in1')
      omega
    exact ⟨e, he_red, he_t, hu_out1, hw_out2, hw_in1⟩

private lemma nonAdj_of_good_arc_cover [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {x y c : Arc D} (hx : IsGoodArc D s t x) (hy : IsGoodArc D s t y) (hc : IsGoodArc D s t c)
    (hxy : corridorOf D s t x ≠ corridorOf D s t y)
    (hcx : corridorOf D s t c ≠ corridorOf D s t x)
    (hcy : corridorOf D s t c ≠ corridorOf D s t y)
    (hcov : ∀ Q, IsSTPath D s t Q → c ∈ Q → x ∈ Q ∨ y ∈ Q)
    {P : Set (Arc D)} (hP : IsSTPath D s t P) (hcP : c ∈ P) (hxP : x ∈ P) :
    IsNonAdjFacetPair D s t x y := by
  obtain ⟨p, hp_pos, _, hPeq⟩ := hP
  have hP' : IsSTPath D s t (arcSetOfWalk p) :=
    isSTPath_arcSetOfWalk hD (ne_end_of_walk_pos hD hp_pos) p
  have hx_spec := corridorOf_spec hD (isGoodArc_mem_redArcs hx)
  have hKx_p : corridorOf D s t x ⊆ arcSetOfWalk p :=
    isSTPath_subset_of_inter_isCorridorBetween hD hx_spec.1 hP' ⟨x, hPeq ▸ hxP, hx_spec.2⟩
  obtain ⟨p₁, p₂, _, _, hp_eq, _, _⟩ :=
    isSTPath_split_at_corridor hD hx_spec.1 p hP' hKx_p
  have hc_not_Kx : c ∉ corridorOf D s t x := fun h ↦
    hcx (corridorOf_eq_of_mem hD ⟨_, _, hx_spec.1⟩ h)
  have hc_mem : c ∈ arcSetOfWalk p := hPeq ▸ hcP
  rw [hp_eq] at hc_mem
  rcases hc_mem with (hc1 | hcKx) | hc2
  · left
    have hDr : (revDigraph D).IsAcyclic := isAcyclic_revDigraph_iff.mpr hD
    have hxr := (isGoodArc_revDigraph_iff hD x).mpr hx
    have hyr := (isGoodArc_revDigraph_iff hD y).mpr hy
    have hcr := (isGoodArc_revDigraph_iff hD c).mpr hc
    have hcov_r : ∀ Q, IsSTPath (revDigraph D) t s Q →
        revArc c ∈ Q → revArc x ∈ Q ∨ revArc y ∈ Q := fun Q hQ hcQ ↦ by
      have hQ' := (isSTPath_revDigraph_iff' hD Q).mp hQ
      have hc' : c ∈ revArc.symm '' Q := ⟨revArc c, hcQ, revArc.symm_apply_apply c⟩
      rcases hcov _ hQ' hc' with hx' | hy'
      · left; obtain ⟨z, hzQ, hzx⟩ := hx'; rw [← hzx, revArc.apply_symm_apply]; exact hzQ
      · right; obtain ⟨z, hzQ, hzy⟩ := hy'; rw [← hzy, revArc.apply_symm_apply]; exact hzQ
    have hp₁_red : arcSetOfWalk (revWalk p₁) ⊆ redArcs (revDigraph D) t s := by
      intro d hd; rw [arcSetOfWalk_revWalk] at hd; obtain ⟨z, hz, rfl⟩ := hd
      exact (mem_redArcs_revDigraph_iff hD z).mpr
        ⟨arcSetOfWalk p, hP', by rw [hp_eq]; exact Or.inl (Or.inl hz)⟩
    have hcr_p1 : revArc c ∈ arcSetOfWalk (revWalk p₁) := by
      rw [arcSetOfWalk_revWalk]; exact ⟨c, hc1, rfl⟩
    obtain ⟨hterm_r, hdeg_r, hcase_r⟩ := cond_ii_of_after_corridor hDr hxr hyr hcr
      (corridorOf_revDigraph_ne hD (isGoodArc_mem_redArcs hx) (isGoodArc_mem_redArcs hy) hxy)
      (corridorOf_revDigraph_ne hD (isGoodArc_mem_redArcs hc) (isGoodArc_mem_redArcs hy) hcy)
      hcov_r (corridorTerm_revDigraph hD (isGoodArc_mem_redArcs hx)).symm (revWalk p₁)
      hp₁_red hcr_p1
    rw [corridorTerm_revDigraph hD (isGoodArc_mem_redArcs hx),
      corridorTerm_revDigraph hD (isGoodArc_mem_redArcs hy)] at hterm_r
    rw [corridorTerm_revDigraph hD (isGoodArc_mem_redArcs hx), redInDeg_revDigraph hD] at hdeg_r
    rw [corridorTerm_revDigraph hD (isGoodArc_mem_redArcs hx), redOutDeg_revDigraph hD] at hcase_r
    refine ⟨hterm_r, hdeg_r, ?_⟩
    rcases hcase_r with h2 | ⟨e, he_red, he1, h1, h2, h3⟩
    · exact Or.inl h2
    · right
      have he' : revArc.symm e ∈ redArcs D s t := by
        rwa [← mem_redArcs_revDigraph_iff hD, revArc.apply_symm_apply]
      refine ⟨revArc.symm e, he', by simpa [revArc_symm_apply] using he1, h1, ?_, ?_⟩
      · have ht := corridorTerm_revDigraph hD he'
        rw [revArc.apply_symm_apply] at ht
        rwa [ht, redOutDeg_revDigraph hD] at h2
      · have ht := corridorTerm_revDigraph hD he'
        rw [revArc.apply_symm_apply] at ht
        rwa [ht, redInDeg_revDigraph hD] at h3
  · exact absurd hcKx hc_not_Kx
  · right
    have hp₂_red : arcSetOfWalk p₂ ⊆ redArcs D s t := fun z hz ↦
      ⟨arcSetOfWalk p, hP', by rw [hp_eq]; exact Or.inr hz⟩
    exact cond_ii_of_after_corridor hD hx hy hc hxy hcy hcov rfl p₂ hp₂_red hc2

private lemma isNonAdjFacetPair_of_not_isAdjacentFacets [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} {a b : Arc D} (ha : IsGoodArc D s t a) (hb : IsGoodArc D s t b)
    (hne : arcZeroFace D s t a ≠ arcZeroFace D s t b)
    (hnadj : ¬ IsAdjacentFacets (flowPolytope D s t) (arcZeroFace D s t a)
      (arcZeroFace D s t b)) :
    IsNonAdjFacetPair D s t a b := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have ha_red := isGoodArc_mem_redArcs ha
  have hb_red := isGoodArc_mem_redArcs hb
  have hpoly := isPolytope_flowPolytope hD s t
  have hFa := isGoodArc_isPaperFacet hD ha
  have hFb := isGoodArc_isPaperFacet hD hb
  obtain ⟨K, hK, hKFa, hKFb, hsubK⟩ :=
    (not_isAdjacentFacets_iff_exists_facet hpoly hFa hFb hne).mp hnadj
  obtain ⟨c, hc_red, rfl⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope hD hK
  have hnot1 := not_unique_stPath_of_ne_arcZeroFace hD ha_red hb_red hne
  have hc : IsGoodArc D s t c := ((prop_FDI hD c).mp hK).2.resolve_left hnot1
  have hab : corridorOf D s t a ≠ corridorOf D s t b := fun h ↦
    hne ((lem_AequalB hD ha_red hb_red hFa hFb).mpr h)
  have hca : corridorOf D s t c ≠ corridorOf D s t a := fun h ↦
    hKFa ((lem_AequalB hD hc_red ha_red hK hFa).mpr h)
  have hcb : corridorOf D s t c ≠ corridorOf D s t b := fun h ↦
    hKFb ((lem_AequalB hD hc_red hb_red hK hFb).mpr h)
  have hcover := (arcZeroFace_inter_subset_arcZeroFace_iff hD a b c).mp hsubK
  obtain ⟨P, hP, hcP⟩ := hc_red
  rcases hcover P hP hcP with haP | hbP
  · exact nonAdj_of_good_arc_cover hD ha hb hc hab hca hcb hcover hP hcP haP
  · have hp := nonAdj_of_good_arc_cover hD hb ha hc hab.symm hcb hca
      (fun Q hQ hcQ ↦ (hcover Q hQ hcQ).symm) hP hcP hbP
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨h1.symm, h1 ▸ h2, h1 ▸ h3⟩
    · right; exact ⟨h1.symm, h1 ▸ h2, h1 ▸ h3⟩

/-- **Facet adjacency characterization**: for two good arcs `a` and `b` of an acyclic network
`(D, s, t)` defining distinct facets `F_a ≠ F_b` of `flowPolytope D s t`, `F_a` and `F_b` are
non-adjacent if and only if `IsNonAdjFacetPair D s t a b`. -/
theorem pro_non_adjacency_of_facets [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b : Arc D} (ha : IsGoodArc D s t a) (hb : IsGoodArc D s t b)
    (hne : arcZeroFace D s t a ≠ arcZeroFace D s t b) :
    ¬ IsAdjacentFacets (flowPolytope D s t) (arcZeroFace D s t a) (arcZeroFace D s t b) ↔
      IsNonAdjFacetPair D s t a b :=
  ⟨isNonAdjFacetPair_of_not_isAdjacentFacets hD ha hb hne,
    not_isAdjacentFacets_of_isNonAdjFacetPair hD ha hb hne⟩

/-- If no node of `(D, s, t)` has reduced in-degree `2` or reduced out-degree `2`, then any two
distinct facets of `flowPolytope D s t` are adjacent. -/
theorem rem_many_networks [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hnodeg2 : ∀ v : N, redInDeg D s t v ≠ 2 ∧ redOutDeg D s t v ≠ 2)
    {F G : Set (Arc D → ℝ)} (hF : IsPaperFacet (flowPolytope D s t) F)
    (hG : IsPaperFacet (flowPolytope D s t) G) (hne : F ≠ G) :
    IsAdjacentFacets (flowPolytope D s t) F G := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  obtain ⟨a, ha_red, rfl⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope hD hF
  obtain ⟨b, hb_red, rfl⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope hD hG
  have hnot1 := not_unique_stPath_of_ne_arcZeroFace hD ha_red hb_red hne
  have ha : IsGoodArc D s t a := ((prop_FDI hD a).mp hF).2.resolve_left hnot1
  have hb : IsGoodArc D s t b := ((prop_FDI hD b).mp hG).2.resolve_left hnot1
  by_contra hnadj
  have hpair := (pro_non_adjacency_of_facets hD ha hb hne).mp hnadj
  rcases hpair with ⟨_, h2out, _⟩ | ⟨_, h2in, _⟩
  · exact (hnodeg2 _).2 h2out
  · exact (hnodeg2 _).1 h2in

/-! ### Counterexample for the omitted degree-`1` guard in `(i)(2)` / `(ii)(2)` -/

/-- Boolean adjacency predicate for a `6`-node, `8`-arc reduced network (`0=s, 1=p, 2=u, 3=w,
4=y, 5=t`) where `redInDeg (corridorTerm e) = 1` is violated. -/
def nonAdjCounterAdj (i j : Fin 6) : Bool :=
  (i == 0 && j == 2) || (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) ||
  (i == 0 && j == 3) || (i == 3 && j == 5) || (i == 3 && j == 4) || (i == 4 && j == 5)

/-- The `6`-node, `8`-arc counterexample network (`s = 0`, `t = 5`) for the omitted degree-`1`
condition. -/
def nonAdjCounterDigraph : Digraph (Fin 6) where
  Adj i j := nonAdjCounterAdj i j = true

instance : DecidableRel nonAdjCounterDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (nonAdjCounterAdj i j = true))

instance : Fintype (Arc nonAdjCounterDigraph) :=
  Subtype.fintype (fun p : Fin 6 × Fin 6 ↦ nonAdjCounterDigraph.Adj p.1 p.2)

/-- `nonAdjCounterDigraph` is acyclic. -/
theorem nonAdjCounterDigraph_isAcyclic : nonAdjCounterDigraph.IsAcyclic := by
  have hlt : ∀ u v : Fin 6, nonAdjCounterDigraph.Adj u v → u < v := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [nonAdjCounterDigraph, nonAdjCounterAdj]
  have htrans : ∀ {u v : Fin 6}, Relation.TransGen nonAdjCounterDigraph.Adj u v → u < v :=
    fun huv ↦ by
      induction huv with | single h => exact hlt _ _ h | tail _ h ih => exact ih.trans (hlt _ _ h)
  exact fun v hv ↦ lt_irrefl v (htrans hv)

/-- On `nonAdjCounterDigraph` (`s = 0`, `t = 5`), the reduced network is full, the good arcs
`a = (0, 2)` and `b = (0, 1)` define distinct facets with shared terminal `u = 2`,
`redInDeg 2 = 2`, `redOutDeg 2 = 1`, unique reduced out-arc `e = (2, 3)`, and `2 ≤ redOutDeg 3`,
yet `F_a` and `F_b` are adjacent (`affineDim (F_a ∩ F_b) = 1 = 3 - 2`). -/
theorem pro_non_adjacency_counterexample :
    let a : Arc nonAdjCounterDigraph := ⟨(0, 2), by decide⟩
    let b : Arc nonAdjCounterDigraph := ⟨(0, 1), by decide⟩
    let e : Arc nonAdjCounterDigraph := ⟨(2, 3), by decide⟩
    IsReduced nonAdjCounterDigraph 0 5 ∧
    IsGoodArc nonAdjCounterDigraph 0 5 a ∧
    IsGoodArc nonAdjCounterDigraph 0 5 b ∧
    arcZeroFace nonAdjCounterDigraph 0 5 a ≠ arcZeroFace nonAdjCounterDigraph 0 5 b ∧
    corridorTerm nonAdjCounterDigraph 0 5 a = 2 ∧
    corridorTerm nonAdjCounterDigraph 0 5 b = 2 ∧
    redInDeg nonAdjCounterDigraph 0 5 2 = 2 ∧
    redOutDeg nonAdjCounterDigraph 0 5 2 = 1 ∧
    e ∈ redArcs nonAdjCounterDigraph 0 5 ∧
    e.1.1 = 2 ∧
    corridorTerm nonAdjCounterDigraph 0 5 e = 3 ∧
    2 ≤ redOutDeg nonAdjCounterDigraph 0 5 3 ∧
    IsAdjacentFacets (flowPolytope nonAdjCounterDigraph 0 5)
      (arcZeroFace nonAdjCounterDigraph 0 5 a) (arcZeroFace nonAdjCounterDigraph 0 5 b) := by
  intro a b e
  let a12 : Arc nonAdjCounterDigraph := ⟨(1, 2), by decide⟩
  let a03 : Arc nonAdjCounterDigraph := ⟨(0, 3), by decide⟩
  let a35 : Arc nonAdjCounterDigraph := ⟨(3, 5), by decide⟩
  let a34 : Arc nonAdjCounterDigraph := ⟨(3, 4), by decide⟩
  let a45 : Arc nonAdjCounterDigraph := ⟨(4, 5), by decide⟩
  let w1 : ArrowWalk nonAdjCounterDigraph.AdjHom 0 5 :=
    (((ArrowWalk.nil 0).cons ⟨a.2⟩).cons ⟨e.2⟩).cons ⟨a35.2⟩
  let w2 : ArrowWalk nonAdjCounterDigraph.AdjHom 0 5 :=
    (((((ArrowWalk.nil 0).cons ⟨b.2⟩).cons ⟨a12.2⟩).cons ⟨e.2⟩).cons ⟨a34.2⟩).cons ⟨a45.2⟩
  let w3 : ArrowWalk nonAdjCounterDigraph.AdjHom 0 5 :=
    ((ArrowWalk.nil 0).cons ⟨a03.2⟩).cons ⟨a35.2⟩
  let w4 : ArrowWalk nonAdjCounterDigraph.AdjHom 0 5 :=
    (((ArrowWalk.nil 0).cons ⟨a03.2⟩).cons ⟨a34.2⟩).cons ⟨a45.2⟩
  have hp1 : IsSTPath nonAdjCounterDigraph 0 5 (arcSetOfWalk w1) :=
    ⟨w1, by simp [w1], nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hp2 : IsSTPath nonAdjCounterDigraph 0 5 (arcSetOfWalk w2) :=
    ⟨w2, by simp [w2], nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hp3 : IsSTPath nonAdjCounterDigraph 0 5 (arcSetOfWalk w3) :=
    ⟨w3, by simp [w3], nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hp4 : IsSTPath nonAdjCounterDigraph 0 5 (arcSetOfWalk w4) :=
    ⟨w4, by simp [w4], nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hallA : ∀ x : Arc nonAdjCounterDigraph, x ∈ redArcs nonAdjCounterDigraph 0 5 := by
    intro ⟨⟨u, v⟩, huv⟩
    have hc : (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by
      fin_cases u <;> fin_cases v <;> simp_all [nonAdjCounterDigraph, nonAdjCounterAdj]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact ⟨_, hp1, by dsimp only [w1, a, e, a35]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp2, by dsimp only [w2, b, a12, e, a34, a45]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp2, by dsimp only [w2, b, a12, e, a34, a45]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp1, by dsimp only [w1, a, e, a35]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp3, by dsimp only [w3, a03, a35]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp1, by dsimp only [w1, a, e, a35]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp4, by dsimp only [w4, a03, a34, a45]; simp [arcSetOfWalk_cons]⟩;
     exact ⟨_, hp4, by dsimp only [w4, a03, a34, a45]; simp [arcSetOfWalk_cons]⟩]
  have hallN : ∀ v : Fin 6, v ∈ redNodes nonAdjCounterDigraph 0 5 := fun v ↦ by
    fin_cases v <;> [exact ⟨a, hallA a, Or.inl rfl⟩; exact ⟨b, hallA b, Or.inr rfl⟩;
      exact ⟨a12, hallA a12, Or.inr rfl⟩; exact ⟨e, hallA e, Or.inr rfl⟩;
      exact ⟨a34, hallA a34, Or.inr rfl⟩; exact ⟨a35, hallA a35, Or.inr rfl⟩]
  have hA_univ : redArcs nonAdjCounterDigraph 0 5 = Set.univ := Set.eq_univ_of_forall hallA
  have hN_univ : redNodes nonAdjCounterDigraph 0 5 = Set.univ := Set.eq_univ_of_forall hallN
  have hin : ∀ v : Fin 6, redInDeg nonAdjCounterDigraph 0 5 v =
      (Finset.univ.filter fun x : Arc nonAdjCounterDigraph ↦ x.1.2 = v).card := fun v ↦ by
    rw [redInDeg_def, hA_univ, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  have hout : ∀ v : Fin 6, redOutDeg nonAdjCounterDigraph 0 5 v =
      (Finset.univ.filter fun x : Arc nonAdjCounterDigraph ↦ x.1.1 = v).card := fun v ↦ by
    rw [redOutDeg_def, hA_univ, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  have hout0 : redOutDeg nonAdjCounterDigraph 0 5 0 = 3 := by rw [hout]; decide
  have ⟨hin1, hout1⟩ : redInDeg nonAdjCounterDigraph 0 5 1 = 1 ∧
      redOutDeg nonAdjCounterDigraph 0 5 1 = 1 := ⟨by rw [hin]; decide, by rw [hout]; decide⟩
  have ⟨hin2, hout2⟩ : redInDeg nonAdjCounterDigraph 0 5 2 = 2 ∧
      redOutDeg nonAdjCounterDigraph 0 5 2 = 1 := ⟨by rw [hin]; decide, by rw [hout]; decide⟩
  have ⟨hin3, hout3⟩ : redInDeg nonAdjCounterDigraph 0 5 3 = 2 ∧
      redOutDeg nonAdjCounterDigraph 0 5 3 = 2 := ⟨by rw [hin]; decide, by rw [hout]; decide⟩
  have hc_a : IsCorridorBetween nonAdjCounterDigraph 0 5 0 2 {a} :=
    ⟨(ArrowWalk.nil 0).cons ⟨a.2⟩, by simp, nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _,
      by ext x; simp [a, arcSetOfWalk_cons, arcSetOfWalk_nil], fun _ _ ↦ hallA _,
      fun v hv h0 h2 ↦ by simp [ArrowWalk.vertices] at hv; tauto,
      Or.inr (by omega), Or.inl (by omega)⟩
  have hc_b : IsCorridorBetween nonAdjCounterDigraph 0 5 0 2 {b, a12} :=
    ⟨((ArrowWalk.nil 0).cons ⟨b.2⟩).cons ⟨a12.2⟩, by simp,
      nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _,
      by ext x; simp only [b, a12, arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto,
      fun _ _ ↦ hallA _, fun v hv h0 h2 ↦ by
        rcases (by simpa [ArrowWalk.vertices, b, a12] using hv : v = 0 ∨ v = 1 ∨ v = 2) with
          rfl | rfl | rfl <;> [exact absurd rfl h0; exact ⟨hin1, hout1⟩; exact absurd rfl h2],
      Or.inr (by omega), Or.inl (by omega)⟩
  have hc_e : IsCorridorBetween nonAdjCounterDigraph 0 5 2 3 {e} :=
    ⟨(ArrowWalk.nil 2).cons ⟨e.2⟩, by simp, nonAdjCounterDigraph_isAcyclic.isPath_arrowWalk _,
      by ext x; simp [e, arcSetOfWalk_cons, arcSetOfWalk_nil], fun _ _ ↦ hallA _,
      fun v hv h2 h3 ↦ by simp [ArrowWalk.vertices] at hv; tauto,
      Or.inl (by omega), Or.inl (by omega)⟩
  have hga : IsGoodArc nonAdjCounterDigraph 0 5 a :=
    ⟨{a}, ⟨0, 2, hc_a⟩, by simp, 0, 2, hc_a, by omega, by omega⟩
  have hgb : IsGoodArc nonAdjCounterDigraph 0 5 b :=
    ⟨{b, a12}, ⟨0, 2, hc_b⟩, by simp, 0, 2, hc_b, by omega, by omega⟩
  have hterm_a : corridorTerm nonAdjCounterDigraph 0 5 a = 2 :=
    (IsCorridorBetween.endpoints_unique nonAdjCounterDigraph_isAcyclic
      ((corridorOf_eq_of_mem nonAdjCounterDigraph_isAcyclic ⟨0, 2, hc_a⟩ rfl) ▸
        (corridorOf_spec nonAdjCounterDigraph_isAcyclic (hallA a)).1) hc_a).2
  have hterm_b : corridorTerm nonAdjCounterDigraph 0 5 b = 2 :=
    (IsCorridorBetween.endpoints_unique nonAdjCounterDigraph_isAcyclic
      ((corridorOf_eq_of_mem nonAdjCounterDigraph_isAcyclic ⟨0, 2, hc_b⟩
        (by simp : b ∈ ({b, a12} : Set _))) ▸
        (corridorOf_spec nonAdjCounterDigraph_isAcyclic (hallA b)).1) hc_b).2
  have hterm_e : corridorTerm nonAdjCounterDigraph 0 5 e = 3 :=
    (IsCorridorBetween.endpoints_unique nonAdjCounterDigraph_isAcyclic
      ((corridorOf_eq_of_mem nonAdjCounterDigraph_isAcyclic ⟨2, 3, hc_e⟩ rfl) ▸
        (corridorOf_spec nonAdjCounterDigraph_isAcyclic (hallA e)).1) hc_e).2
  have hne_Fab : arcZeroFace nonAdjCounterDigraph 0 5 a ≠
      arcZeroFace nonAdjCounterDigraph 0 5 b := fun h ↦ by
    have hb1 : b ∉ arcSetOfWalk w1 := by
      dsimp only [w1, b, a, e, a35]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]
    have ha1 : a ∈ arcSetOfWalk w1 := by
      dsimp only [w1, a, e, a35]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]
    have hmem : charVec (arcSetOfWalk w1) ∈ arcZeroFace nonAdjCounterDigraph 0 5 b :=
      ⟨charVec_mem_flowPolytope hp1, by simp [charVec_apply, hb1]⟩
    rw [← h] at hmem; have := hmem.2; simp [charVec_apply, ha1] at this
  have hP3_in : charVec (arcSetOfWalk w3) ∈
      arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b :=
    ⟨⟨charVec_mem_flowPolytope hp3, by
        dsimp only [w3, a, a03, a35]; simp [charVec_apply, arcSetOfWalk_cons, arcSetOfWalk_nil]⟩,
     ⟨charVec_mem_flowPolytope hp3, by
        dsimp only [w3, b, a03, a35]; simp [charVec_apply, arcSetOfWalk_cons, arcSetOfWalk_nil]⟩⟩
  have hP4_in : charVec (arcSetOfWalk w4) ∈
      arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b :=
    ⟨⟨charVec_mem_flowPolytope hp4, by
        dsimp only [w4, a, a03, a34, a45]
        simp [charVec_apply, arcSetOfWalk_cons, arcSetOfWalk_nil]⟩,
     ⟨charVec_mem_flowPolytope hp4, by
        dsimp only [w4, b, a03, a34, a45]
        simp [charVec_apply, arcSetOfWalk_cons, arcSetOfWalk_nil]⟩⟩
  have hP34_ne : arcSetOfWalk w3 ≠ arcSetOfWalk w4 := fun h ↦ by
    have : a35 ∈ arcSetOfWalk w4 := h ▸ by
      dsimp only [w3, a35]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]
    dsimp only [w4, a03, a34, a45, a35] at this; simp [arcSetOfWalk_cons, arcSetOfWalk_nil] at this
  have hFa := isGoodArc_isPaperFacet nonAdjCounterDigraph_isAcyclic hga
  have hFb := isGoodArc_isPaperFacet nonAdjCounterDigraph_isAcyclic hgb
  have hpoly := isPolytope_flowPolytope nonAdjCounterDigraph_isAcyclic 0 5
  have hdim_poly : Convex.affineDim (flowPolytope nonAdjCounterDigraph 0 5) = 3 := by
    have hdim := affineDim_flowPolytope_eq nonAdjCounterDigraph_isAcyclic ⟨arcSetOfWalk w1, hp1⟩
    rw [show redArcs nonAdjCounterDigraph 0 5 = Set.univ from hA_univ,
      show redNodes nonAdjCounterDigraph 0 5 = Set.univ from hN_univ, Set.ncard_univ,
      Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      show Fintype.card (Arc nonAdjCounterDigraph) = 8 by decide,
      show Fintype.card (Fin 6) = 6 by decide] at hdim
    exact hdim.trans rfl
  have hdim_Fa : Convex.affineDim (arcZeroFace nonAdjCounterDigraph 0 5 a) = 2 := by
    have h := affineDim_isPaperFacet hpoly (by omega) hFa; omega
  have hdim_inter_ge : 1 ≤ Convex.affineDim
      (arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b) := by
    have h1 := Convex.affineDim_mono (show ({charVec (arcSetOfWalk w3),
        charVec (arcSetOfWalk w4)} : Set (Arc nonAdjCounterDigraph → ℝ)) ⊆
        arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b from
      by rintro z (rfl | rfl) <;> [exact hP3_in; exact hP4_in])
    have hpdim : Convex.affineDim ({charVec (arcSetOfWalk w3),
        charVec (arcSetOfWalk w4)} : Set (Arc nonAdjCounterDigraph → ℝ)) = 1 := by
      rw [Convex.affineDim_def, vectorSpan_pair]
      exact finrank_span_singleton (sub_ne_zero.mpr fun h ↦ hP34_ne (charVec_injective h))
    omega
  have hdim_inter_lt : Convex.affineDim
      (arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b) < 2 := by
    have hface_sub : Convex.IsFace (arcZeroFace nonAdjCounterDigraph 0 5 a)
        (arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b) :=
      (hFa.1.inter hFb.1).mono hFa.1.subset inter_subset_left
    have hne_face : arcZeroFace nonAdjCounterDigraph 0 5 a ∩
        arcZeroFace nonAdjCounterDigraph 0 5 b ≠
        arcZeroFace nonAdjCounterDigraph 0 5 a := fun h ↦ by
      have h2a : a ∉ arcSetOfWalk w2 := by
        dsimp only [w2, a, b, a12, e, a34, a45]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]
      have h2b : b ∈ arcSetOfWalk w2 := by
        dsimp only [w2, b, a12, e, a34, a45]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]
      have hmem : charVec (arcSetOfWalk w2) ∈
          arcZeroFace nonAdjCounterDigraph 0 5 a ∩ arcZeroFace nonAdjCounterDigraph 0 5 b := by
        rw [h]; exact ⟨charVec_mem_flowPolytope hp2, by simp [charVec_apply, h2a]⟩
      have := hmem.2.2; simp [charVec_apply, h2b] at this
    have hlt := Convex.affineDim_lt_of_isFace_ne (hFa.1.convex hpoly.convex) hface_sub
      ⟨_, hP3_in⟩ hne_face
    omega
  have hadj : IsAdjacentFacets (flowPolytope nonAdjCounterDigraph 0 5)
      (arcZeroFace nonAdjCounterDigraph 0 5 a) (arcZeroFace nonAdjCounterDigraph 0 5 b) := by
    refine ⟨hFa, hFb, hne_Fab, ?_⟩
    rw [signedAffineDim_nonempty ⟨_, hP3_in⟩,
      signedAffineDim_nonempty ⟨charVec (arcSetOfWalk w1), charVec_mem_flowPolytope hp1⟩, hdim_poly]
    omega
  exact ⟨⟨hallN, hallA⟩, hga, hgb, hne_Fab, hterm_a, hterm_b, hin2, hout2, hallA e, rfl,
    hterm_e, by omega, hadj⟩

end FacetAdjacency

end Papers.arxiv_2207_06925
