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


public import Papers.arxiv_2207_06925.FlowPolytope

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduced Networks and the Dimension of Flow Polytopes

Formalization of Section 5 (`se_Dimension`, `prop_dim`, `rem_alternate_argument`) of
Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering polytopes and flow
polytopes* (`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».redArcs`, `Papers.«arxiv-2207.06925».redNodes`,
  `Papers.«arxiv-2207.06925».redInDeg`, `Papers.«arxiv-2207.06925».redOutDeg`,
  `Papers.«arxiv-2207.06925».reducedDigraph`, `Papers.«arxiv-2207.06925».IsReduced`,
  `Papers.«arxiv-2207.06925».reducedFlowLinearEquiv`,
  `Papers.«arxiv-2207.06925».extendReducedFlow_image_flowPolytope`: reduction of a network to
  the arcs and nodes on `s`–`t` paths and identification of $\mathcal{F}(\widetilde{D})$
  with $\mathcal{F}(D)$.
- `Papers.«arxiv-2207.06925».conservationMap`, `Papers.«arxiv-2207.06925».prop_dim`,
  `Papers.«arxiv-2207.06925».rem_alternate_argument`: linear independence of the conservation
  equations, spanning green/blue arborescence construction, interior positive flow rank-nullity
  proof, and the dimension formula $\dim \mathcal{F}(D) = |\widetilde{A}| - |\widetilde{N}| + 1$.

## Source correspondence

- `se_Dimension`: `redArcs`, `redNodes`, `reducedDigraph`, `reducedInArcs`, `reducedOutArcs`,
  `redInDeg`, `redOutDeg`, `IsReduced`, `isAcyclic_reducedDigraph`, `reducedFlowLinearEquiv`,
  `extendReducedFlow_image_flowPolytope`, `affineDim_flowPolytope_eq_reduced`.
- `prop_dim`: `surjective_conservationMap_of_isReduced`,
  `exists_affinelyIndependent_stPaths_of_isReduced`, `prop_dim`, `affineDim_flowPolytope_eq`.
- `rem_alternate_argument`: `exists_strictlyPositive_flow_of_isReduced`,
  `vectorSpan_flowPolytope_eq_ker_conservationMap`, `rem_alternate_argument`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Auxiliary `netOutflow` expansion and affine-dimension transfer -/

section Helpers

variable {N : Type*}

private lemma netOutflow_zero [Fintype N] {D : Digraph N} (v : N) :
    netOutflow (0 : Arc D → ℝ) v = 0 := by
  rw [show (0 : Arc D → ℝ) = (0 : ℝ) • (0 : Arc D → ℝ) from by ext; simp, netOutflow_smul, zero_mul]

private lemma netOutflow_sum [Fintype N] {D : Digraph N} {ι : Type*} (S : Finset ι)
    (f : ι → Arc D → ℝ) (v : N) :
    netOutflow (∑ i ∈ S, f i) v = ∑ i ∈ S, netOutflow (f i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [netOutflow_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, netOutflow_add, ih]

private lemma affineDim_image_of_injective_affine {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (f : E₁ →ᵃ[ℝ] E₂) (hf : Injective f.linear) (Q : Set E₁) :
    Convex.affineDim (f '' Q) = Convex.affineDim Q := by
  rw [Convex.affineDim_def, Convex.affineDim_def,
    show vectorSpan ℝ (f '' Q) = (vectorSpan ℝ Q).map f.linear from
      (f.map_vectorSpan (s := Q)).symm,
    show (vectorSpan ℝ Q).map f.linear = LinearMap.range (f.linear.domRestrict (vectorSpan ℝ Q))
      from by ext y; simp]
  exact LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext (hf (by simpa using h))

end Helpers

/-! ### Reduced network and flow-polytope identification -/

section ReducedNetwork

variable {N : Type*}

/-- The set $\widetilde{A}$ of arcs of `D` belonging to at least one `s`–`t` path. -/
def redArcs (D : Digraph N) (s t : N) : Set (Arc D) :=
  {a | ∃ P : Set (Arc D), IsSTPath D s t P ∧ a ∈ P}
lemma redArcs_def (D : Digraph N) (s t : N) :
    redArcs D s t = {a : Arc D | ∃ P : Set (Arc D), IsSTPath D s t P ∧ a ∈ P} := rfl
@[simp, grind =] theorem mem_redArcs_iff {D : Digraph N} {s t : N} {a : Arc D} :
    a ∈ redArcs D s t ↔ ∃ P : Set (Arc D), IsSTPath D s t P ∧ a ∈ P := Iff.rfl

/-- The set $\widetilde{N}$ of nodes of `D` incident to at least one arc in `redArcs D s t`. -/
def redNodes (D : Digraph N) (s t : N) : Set N :=
  {v | ∃ a ∈ redArcs D s t, a.1.1 = v ∨ a.1.2 = v}
lemma redNodes_def (D : Digraph N) (s t : N) :
    redNodes D s t = {v : N | ∃ a ∈ redArcs D s t, a.1.1 = v ∨ a.1.2 = v} := rfl
@[simp, grind =] theorem mem_redNodes_iff {D : Digraph N} {s t : N} {v : N} :
    v ∈ redNodes D s t ↔ ∃ a ∈ redArcs D s t, a.1.1 = v ∨ a.1.2 = v := Iff.rfl

/-- The reduced network $\widetilde{D} = (\widetilde{N}, \widetilde{A}, s, t)$ on
`redNodes D s t` with arc set `redArcs D s t`. -/
def reducedDigraph (D : Digraph N) (s t : N) : Digraph (redNodes D s t) where
  Adj u v := ∃ h : D.Adj u.1 v.1, (⟨(u.1, v.1), h⟩ : Arc D) ∈ redArcs D s t
lemma reducedDigraph_def (D : Digraph N) (s t : N) : reducedDigraph D s t =
    ⟨fun u v ↦ ∃ h : D.Adj u.1 v.1, (⟨(u.1, v.1), h⟩ : Arc D) ∈ redArcs D s t⟩ := rfl
@[simp, grind =] theorem reducedDigraph_adj (D : Digraph N) (s t : N)
    (u v : redNodes D s t) : (reducedDigraph D s t).Adj u v ↔
      ∃ h : D.Adj u.1 v.1, (⟨(u.1, v.1), h⟩ : Arc D) ∈ redArcs D s t := .rfl

/-- Incoming reduced arcs $\tilde{\delta}^-(u)$ with head `u`. -/
def reducedInArcs (D : Digraph N) (s t u : N) : Set (Arc D) :=
  {a ∈ redArcs D s t | a.1.2 = u}
/-- Outgoing reduced arcs $\tilde{\delta}^+(u)$ with tail `u`. -/
def reducedOutArcs (D : Digraph N) (s t u : N) : Set (Arc D) :=
  {a ∈ redArcs D s t | a.1.1 = u}
lemma reducedInArcs_def (D : Digraph N) (s t u : N) :
    reducedInArcs D s t u = {a ∈ redArcs D s t | a.1.2 = u} := rfl
lemma reducedOutArcs_def (D : Digraph N) (s t u : N) :
    reducedOutArcs D s t u = {a ∈ redArcs D s t | a.1.1 = u} := rfl
@[simp, grind =] theorem mem_reducedInArcs_iff (D : Digraph N) (s t u : N) (a : Arc D) :
    a ∈ reducedInArcs D s t u ↔ a ∈ redArcs D s t ∧ a.1.2 = u := .rfl
@[simp, grind =] theorem mem_reducedOutArcs_iff (D : Digraph N) (s t u : N) (a : Arc D) :
    a ∈ reducedOutArcs D s t u ↔ a ∈ redArcs D s t ∧ a.1.1 = u := .rfl

/-- Reduced in-degree $\tilde{d}^-(u) = |\tilde{\delta}^-(u)|$. -/
noncomputable def redInDeg (D : Digraph N) (s t u : N) : ℕ :=
  ({a : Arc D | a ∈ redArcs D s t ∧ a.1.2 = u}).ncard
/-- Reduced out-degree $\tilde{d}^+(u) = |\tilde{\delta}^+(u)|$. -/
noncomputable def redOutDeg (D : Digraph N) (s t u : N) : ℕ :=
  ({a : Arc D | a ∈ redArcs D s t ∧ a.1.1 = u}).ncard
lemma redInDeg_def (D : Digraph N) (s t u : N) :
    redInDeg D s t u = ({a : Arc D | a ∈ redArcs D s t ∧ a.1.2 = u}).ncard := rfl
lemma redOutDeg_def (D : Digraph N) (s t u : N) :
    redOutDeg D s t u = ({a : Arc D | a ∈ redArcs D s t ∧ a.1.1 = u}).ncard := rfl

/-- A network `(D, s, t)` is reduced ($D = \widetilde{D}$) if every node lies in
`redNodes D s t` and every arc lies in `redArcs D s t`. -/
def IsReduced (D : Digraph N) (s t : N) : Prop :=
  (∀ v : N, v ∈ redNodes D s t) ∧ ∀ a : Arc D, a ∈ redArcs D s t
lemma isReduced_def (D : Digraph N) (s t : N) : IsReduced D s t =
    ((∀ v : N, v ∈ redNodes D s t) ∧ ∀ a : Arc D, a ∈ redArcs D s t) := rfl
@[grind =] theorem isReduced_iff (D : Digraph N) (s t : N) : IsReduced D s t ↔
    (∀ v : N, v ∈ redNodes D s t) ∧ ∀ a : Arc D, a ∈ redArcs D s t := .rfl

private lemma endpoints_mem_walk_of_arc {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (hu : u ≠ v) :
    (∃ w e, ⟨u, w, e⟩ ∈ p.arrows) ∧ (∃ w e, ⟨w, v, e⟩ ∈ p.arrows) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, e, ha, hx, _⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton u)
        (by simpa [Set.mem_singleton_iff] using hu.symm)
    obtain rfl : x = u := hx; exact ⟨y, e, ha⟩
  · cases p with | nil => exact absurd rfl hu | @cons w _ q e => exact ⟨w, e, by simp⟩

theorem source_mem_redNodes {D : Digraph N} {s t : N} (hp : ∃ P, IsSTPath D s t P) :
    s ∈ redNodes D s t := by
  obtain ⟨P, p, hp_pos, hp_path, rfl⟩ := hp
  obtain ⟨⟨w, e, he⟩, _⟩ := endpoints_mem_walk_of_arc p (isSTPath_ne ⟨p, hp_pos, hp_path, rfl⟩)
  exact ⟨⟨(s, w), e.down⟩, ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩, he⟩, Or.inl rfl⟩

theorem sink_mem_redNodes {D : Digraph N} {s t : N} (hp : ∃ P, IsSTPath D s t P) :
    t ∈ redNodes D s t := by
  obtain ⟨P, p, hp_pos, hp_path, rfl⟩ := hp
  obtain ⟨_, ⟨w, e, he⟩⟩ := endpoints_mem_walk_of_arc p (isSTPath_ne ⟨p, hp_pos, hp_path, rfl⟩)
  exact ⟨⟨(w, t), e.down⟩, ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩, he⟩, Or.inr rfl⟩

theorem isSTPath_of_isReduced {D : Digraph N} {s t : N} (hred : IsReduced D s t) :
    ∃ P, IsSTPath D s t P := by obtain ⟨_, ⟨P, hP, _⟩, _⟩ := hred.1 s; exact ⟨P, hP⟩

theorem isAcyclic_reducedDigraph {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    (reducedDigraph D s t).IsAcyclic :=
  (hD.induce (redNodes D s t)).anti fun _ _ h ↦ Digraph.induce_adj.mpr h.1

private lemma reach_from_source_and_to_sink_of_mem_redNodes {D : Digraph N} {s t v : N}
    (hv : v ∈ redNodes D s t) :
    Relation.ReflTransGen D.Adj s v ∧ Relation.ReflTransGen D.Adj v t := by
  obtain ⟨a, ⟨P, ⟨p, _, _, rfl⟩, ha⟩, rfl | rfl⟩ := hv
  · obtain ⟨p₁, p₂, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ s t p a.1.1
      (ArrowWalk.source_mem_vertices_of_mem_arrows p ha)
    exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩
  · have hmem : a.1.2 ∈ p.vertices := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)
    obtain ⟨p₁, p₂, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ s t p a.1.2 hmem
    exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩

/-- In an acyclic digraph, `reducedDigraph D s t` equals the digraph induced on
`redNodes D s t`. -/
theorem reducedDigraph_eq_induce {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    reducedDigraph D s t = D.induce (redNodes D s t) := by
  ext u v; refine ⟨fun h ↦ Digraph.induce_adj.mpr h.1, fun h ↦ ?_⟩
  have hadj : D.Adj u.1 v.1 := Digraph.induce_adj.mp h
  obtain ⟨hsu, _⟩ := reach_from_source_and_to_sink_of_mem_redNodes u.2
  obtain ⟨_, hvt⟩ := reach_from_source_and_to_sink_of_mem_redNodes v.2
  obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsu
  obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvt
  have hst : s ≠ t := by obtain ⟨_, ⟨P, hP, _⟩, _⟩ := u.2; exact isSTPath_ne hP
  let q : ArrowWalk D.AdjHom s t := (p₁.cons ⟨hadj⟩).comp p₂
  refine ⟨hadj, arcSetOfWalk q, isSTPath_arcSetOfWalk hD hst q, ?_⟩
  rw [arcSetOfWalk_comp, arcSetOfWalk_cons]; exact Or.inl (Set.mem_insert _ _)

/-- Canonical bijection between arcs of `reducedDigraph D s t` and `redArcs D s t`. -/
def reducedArcEquiv (D : Digraph N) (s t : N) :
    Arc (reducedDigraph D s t) ≃ redArcs D s t where
  toFun a := ⟨⟨(a.1.1.1, a.1.2.1), a.2.1⟩, a.2.2⟩
  invFun a := ⟨(⟨a.1.1.1, ⟨a.1, a.2, Or.inl rfl⟩⟩, ⟨a.1.1.2, ⟨a.1, a.2, Or.inr rfl⟩⟩), ⟨a.1.2, a.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem reducedArcEquiv_apply_val (D : Digraph N) (s t : N)
    (a : Arc (reducedDigraph D s t)) :
    ((reducedArcEquiv D s t a).1 : Arc D) = ⟨(a.1.1.1, a.1.2.1), a.2.1⟩ := rfl

private def reducedHom (D : Digraph N) (s t : N) : (reducedDigraph D s t).Hom D where
  toFun := Subtype.val; map_rel' h := h.1

private lemma arcSetOfWalk_reducedHom {D : Digraph N} {s t : N}
    {u v : redNodes D s t} (q : ArrowWalk (reducedDigraph D s t).AdjHom u v) :
    arcSetOfWalk ((reducedHom D s t).mapArrowWalk q) =
      Subtype.val '' (reducedArcEquiv D s t '' arcSetOfWalk q) := by
  induction q with
  | nil =>
    have hnil : (reducedHom D s t).mapArrowWalk (ArrowWalk.nil u) =
        ArrowWalk.nil ((reducedHom D s t) u) := rfl
    rw [hnil, arcSetOfWalk_nil, arcSetOfWalk_nil, Set.image_empty, Set.image_empty]
  | @cons _ b q e ih =>
    have hcons : (reducedHom D s t).mapArrowWalk (ArrowWalk.cons q e) =
        ArrowWalk.cons ((reducedHom D s t).mapArrowWalk q)
          (⟨e.down.1⟩ : D.AdjHom ((reducedHom D s t) _) ((reducedHom D s t) b)) := rfl
    rw [hcons, arcSetOfWalk_cons, ih, arcSetOfWalk_cons, Set.image_insert_eq, Set.image_insert_eq]
    rfl

private def reducedLiftWalk {D : Digraph N} {s t : N} :
    ∀ {u v : N} (p : ArrowWalk D.AdjHom u v)
      (hverts : ∀ w ∈ ArrowWalk.vertices p, w ∈ redNodes D s t),
      (∀ a ∈ arcSetOfWalk p, a ∈ redArcs D s t) →
      {q : ArrowWalk (reducedDigraph D s t).AdjHom
        ⟨u, hverts u (@Quiver.Path.start_mem_vertices N ⟨D.AdjHom⟩ _ _ p)⟩
        ⟨v, hverts v (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ p)⟩ //
          (reducedHom D s t).mapArrowWalk q = p}
  | _, _, @Quiver.Path.nil _ .(_) _, _, _ => ⟨ArrowWalk.nil _, rfl⟩
  | u, _, @Quiver.Path.cons _ .(_) _ x y p e, hverts, harcs => by
    have hverts_p : ∀ w ∈ ArrowWalk.vertices p, w ∈ redNodes D s t := fun w hw ↦
      hverts w (by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hw)
    have he_red : (⟨(x, y), e.down⟩ : Arc D) ∈ redArcs D s t :=
      harcs _ (by rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _)
    obtain ⟨q, hq⟩ := reducedLiftWalk p hverts_p fun a ha ↦
      harcs a (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ ha)
    refine ⟨ArrowWalk.cons q ⟨⟨e.down, he_red⟩⟩, ?_⟩
    change ArrowWalk.cons ((reducedHom D s t).mapArrowWalk q) e = ArrowWalk.cons p e
    rw [hq]; rfl

theorem isSTPath_reducedDigraph_iff {D : Digraph N} {s t : N}
    (hp₀ : ∃ P₀, IsSTPath D s t P₀) (P : Set (Arc (reducedDigraph D s t))) :
    IsSTPath (reducedDigraph D s t)
        ⟨s, source_mem_redNodes hp₀⟩ ⟨t, sink_mem_redNodes hp₀⟩ P ↔
      IsSTPath D s t (Subtype.val '' (reducedArcEquiv D s t '' P)) := by
  constructor
  · rintro ⟨q, hq_pos, hq_path, rfl⟩
    let p' : ArrowWalk D.AdjHom s t := (reducedHom D s t).mapArrowWalk q
    have hlen : p'.length = q.length := (reducedHom D s t).length_mapArrowWalk q
    have hp'_path : p'.IsPath := by
      rw [ArrowWalk.isPath_def p']
      have hnodup : ((reducedHom D s t).mapArrowWalk q).vertices.Nodup := by
        rw [(reducedHom D s t).vertices_mapArrowWalk]
        exact ((ArrowWalk.isPath_def q).mp hq_path).map Subtype.val_injective
      exact hnodup
    exact ⟨p', hlen ▸ hq_pos, hp'_path, (arcSetOfWalk_reducedHom q).symm⟩
  · rintro ⟨p, hp_pos, hp_path, hp_eq⟩
    have harcs : ∀ a ∈ arcSetOfWalk p, a ∈ redArcs D s t := fun a ha ↦
      ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩, ha⟩
    have hverts : ∀ w ∈ p.vertices, w ∈ redNodes D s t := fun w hw ↦ by
      rcases eq_or_ne w s with rfl | hws
      · exact source_mem_redNodes hp₀
      · rcases eq_or_ne w t with rfl | hwt
        · exact sink_mem_redNodes hp₀
        · obtain ⟨p₁, _, hp_split⟩ :=
            @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hw
          cases hp1 : p₁ with
          | nil => exact absurd (by subst hp1; rfl) hws.symm
          | @cons z _ q' e =>
            have ha_mem : (⟨(z, w), e.down⟩ : Arc D) ∈ arcSetOfWalk p := by
              rw [hp_split, arcSetOfWalk_comp, hp1, arcSetOfWalk_cons]
              exact Or.inl (Set.mem_insert _ _)
            exact ⟨_, harcs _ ha_mem, Or.inr rfl⟩
    obtain ⟨q, hq⟩ := reducedLiftWalk (s := s) (t := t) p hverts harcs
    have hq_pos : 0 < q.length := by
      have hlen : ((reducedHom D s t).mapArrowWalk q).length = p.length :=
        congrArg (fun r ↦ @Quiver.Path.length N ⟨D.AdjHom⟩ s t r) hq
      rw [(reducedHom D s t).length_mapArrowWalk] at hlen; omega
    have hq_path : q.IsPath := by
      rw [ArrowWalk.isPath_def]
      have hnodup : (q.vertices.map (reducedHom D s t)).Nodup := by
        rw [← (reducedHom D s t).vertices_mapArrowWalk q, hq]
        exact (ArrowWalk.isPath_def p).mp hp_path
      exact List.Nodup.of_map Subtype.val hnodup
    refine ⟨q, hq_pos, hq_path, ?_⟩
    have harc_q : arcSetOfWalk p = Subtype.val '' (reducedArcEquiv D s t '' arcSetOfWalk q) := by
      rw [← arcSetOfWalk_reducedHom q]; exact congrArg arcSetOfWalk hq.symm
    have himg : Subtype.val '' (reducedArcEquiv D s t '' P) =
        Subtype.val '' (reducedArcEquiv D s t '' arcSetOfWalk q) := hp_eq.trans harc_q
    exact (Set.image_injective.mpr (reducedArcEquiv D s t).injective)
      ((Set.image_injective.mpr Subtype.val_injective) himg)

theorem isReduced_reducedDigraph {D : Digraph N} {s t : N} (hp₀ : ∃ P₀, IsSTPath D s t P₀) :
    IsReduced (reducedDigraph D s t)
      ⟨s, source_mem_redNodes hp₀⟩ ⟨t, sink_mem_redNodes hp₀⟩ := by
  have hmem : ∀ a : Arc (reducedDigraph D s t),
      a ∈ redArcs (reducedDigraph D s t)
        ⟨s, source_mem_redNodes hp₀⟩ ⟨t, sink_mem_redNodes hp₀⟩ := by
    intro a; obtain ⟨P, hP, haP⟩ := a.2.2
    let P' : Set (Arc (reducedDigraph D s t)) := {b | (reducedArcEquiv D s t b).1 ∈ P}
    have himg : Subtype.val '' (reducedArcEquiv D s t '' P') = P := by
      ext b; constructor
      · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩; exact hb'
      · intro hb; have hred : b ∈ redArcs D s t := ⟨P, hP, hb⟩
        refine ⟨⟨b, hred⟩, ⟨(reducedArcEquiv D s t).symm ⟨b, hred⟩, ?_,
          (reducedArcEquiv D s t).apply_symm_apply ⟨b, hred⟩⟩, rfl⟩
        change ((reducedArcEquiv D s t) ((reducedArcEquiv D s t).symm ⟨b, hred⟩)).1 ∈ P
        simpa using hb
    exact ⟨P', (isSTPath_reducedDigraph_iff hp₀ P').mpr (himg ▸ hP), haP⟩
  refine ⟨fun v ↦ ?_, hmem⟩
  obtain ⟨a, ha, h | h⟩ := v.2
  · have hv1 : v = ⟨a.1.1, ⟨a, ha, Or.inl rfl⟩⟩ := Subtype.ext h.symm
    rw [hv1]; exact ⟨(reducedArcEquiv D s t).symm ⟨a, ha⟩, hmem _, Or.inl rfl⟩
  · have hv1 : v = ⟨a.1.2, ⟨a, ha, Or.inr rfl⟩⟩ := Subtype.ext h.symm
    rw [hv1]; exact ⟨(reducedArcEquiv D s t).symm ⟨a, ha⟩, hmem _, Or.inr rfl⟩

theorem ncard_redArcs (D : Digraph N) (s t : N) :
    (redArcs D s t).ncard = Nat.card (Arc (reducedDigraph D s t)) := by
  rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr (reducedArcEquiv D s t)).symm

theorem ncard_redNodes (D : Digraph N) (s t : N) :
    (redNodes D s t).ncard = Nat.card (redNodes D s t) :=
  Nat.card_coe_set_eq _ |>.symm

theorem inDegree_reducedDigraph (D : Digraph N) (s t : N)
    [Fintype (redNodes D s t)] (u : redNodes D s t) :
    (reducedDigraph D s t).inDegree u = redInDeg D s t u.1 := by
  rw [Digraph.inDegree_def, redInDeg_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨(w.1, u.1), hw.1⟩, hw.2, rfl⟩
      invFun := fun ⟨a, ha, hau⟩ ↦ ⟨⟨a.1.1, ⟨a, ha, Or.inl rfl⟩⟩, ⟨hau ▸ a.2, by
        rwa [show (⟨(a.1.1, u.1), hau ▸ a.2⟩ : Arc D) = a from
          Subtype.ext (Prod.ext rfl hau.symm)]⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by simp_all))) }

theorem outDegree_reducedDigraph (D : Digraph N) (s t : N)
    [Fintype (redNodes D s t)] (u : redNodes D s t) :
    (reducedDigraph D s t).outDegree u = redOutDeg D s t u.1 := by
  rw [Digraph.outDegree_def, redOutDeg_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨(u.1, w.1), hw.1⟩, hw.2, rfl⟩
      invFun := fun ⟨a, ha, hau⟩ ↦ ⟨⟨a.1.2, ⟨a, ha, Or.inr rfl⟩⟩, ⟨hau ▸ a.2, by
        rwa [show (⟨(u.1, a.1.2), hau ▸ a.2⟩ : Arc D) = a from
          Subtype.ext (Prod.ext hau.symm rfl)]⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext (by simp_all) rfl)) }

/-- Every flow `x ∈ flowPolytope D s t` vanishes on arcs outside `redArcs D s t`. -/
theorem flowPolytope_eq_zero_of_notMem_redArcs [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} {x : Arc D → ℝ} (hx : x ∈ flowPolytope D s t)
    {a : Arc D} (ha : a ∉ redArcs D s t) : x a = 0 := by
  have hdec := thm_flow_decomposition hD hx
  have hconv : Convex ℝ {y : Arc D → ℝ | y a = 0} := fun y₁ hy₁ y₂ hy₂ c₁ c₂ _ _ _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    rw [hy₁, hy₂, mul_zero, mul_zero, add_zero]
  refine convexHull_min ?_ hconv hdec
  rintro _ ⟨P, hP, rfl⟩; simp [charVec_apply, show a ∉ P from fun h ↦ ha ⟨P, hP, h⟩]

/-- Subspace of `Arc D → ℝ` supported on `redArcs D s t`. -/
def reducedFlowSubspace (D : Digraph N) (s t : N) : Submodule ℝ (Arc D → ℝ) where
  carrier := {x | ∀ a ∉ redArcs D s t, x a = 0}
  zero_mem' _ _ := rfl; add_mem' hx hy a ha := by simp [hx a ha, hy a ha]
  smul_mem' _ _ hx a ha := by simp [hx a ha]

lemma mem_reducedFlowSubspace_iff (D : Digraph N) (s t : N) (x : Arc D → ℝ) :
    x ∈ reducedFlowSubspace D s t ↔ ∀ a ∉ redArcs D s t, x a = 0 := .rfl

/-- Extension by zero from `Arc (reducedDigraph D s t) → ℝ` to `Arc D → ℝ`. -/
noncomputable def extendReducedFlow (D : Digraph N) (s t : N) :
    (Arc (reducedDigraph D s t) → ℝ) →ₗ[ℝ] (Arc D → ℝ) where
  toFun y a := @dite ℝ (a ∈ redArcs D s t) (Classical.propDecidable _)
    (fun ha ↦ y ((reducedArcEquiv D s t).symm ⟨a, ha⟩)) (fun _ ↦ 0)
  map_add' _ _ := by classical ext a; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    classical ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Restriction of a vector `Arc D → ℝ` to `Arc (reducedDigraph D s t) → ℝ`. -/
def restrictReducedFlow (D : Digraph N) (s t : N) :
    (Arc D → ℝ) →ₗ[ℝ] (Arc (reducedDigraph D s t) → ℝ) where
  toFun x a := x (reducedArcEquiv D s t a).1; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem restrictReducedFlow_extendReducedFlow (D : Digraph N) (s t : N)
    (y : Arc (reducedDigraph D s t) → ℝ) :
    restrictReducedFlow D s t (extendReducedFlow D s t y) = y := by
  ext a; simp only [restrictReducedFlow, extendReducedFlow, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with ha
  · exact congrArg y (Equiv.symm_apply_apply (reducedArcEquiv D s t) a)
  · exact absurd (reducedArcEquiv D s t a).2 ha

theorem extendReducedFlow_injective (D : Digraph N) (s t : N) :
    Injective (extendReducedFlow D s t) :=
  LeftInverse.injective (restrictReducedFlow_extendReducedFlow D s t)

theorem extendReducedFlow_mem_subspace (D : Digraph N) (s t : N)
    (y : Arc (reducedDigraph D s t) → ℝ) :
    extendReducedFlow D s t y ∈ reducedFlowSubspace D s t := by
  classical
  intro a ha; simp only [extendReducedFlow, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceDIte]

theorem extendReducedFlow_restrictReducedFlow (D : Digraph N) (s t : N)
    {x : Arc D → ℝ} (hx : x ∈ reducedFlowSubspace D s t) :
    extendReducedFlow D s t (restrictReducedFlow D s t x) = x := by
  ext a; simp only [extendReducedFlow, restrictReducedFlow, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with ha
  · exact congrArg x (congrArg Subtype.val ((reducedArcEquiv D s t).apply_symm_apply ⟨a, ha⟩))
  · exact (hx a ha).symm

/-- Linear equivalence between `Arc (reducedDigraph D s t) → ℝ` and `reducedFlowSubspace D s t`.
-/
noncomputable def reducedFlowLinearEquiv (D : Digraph N) (s t : N) :
    (Arc (reducedDigraph D s t) → ℝ) ≃ₗ[ℝ] reducedFlowSubspace D s t where
  toFun y := ⟨extendReducedFlow D s t y, extendReducedFlow_mem_subspace D s t y⟩
  invFun x := restrictReducedFlow D s t x.1
  left_inv y := restrictReducedFlow_extendReducedFlow D s t y
  right_inv x := Subtype.ext (extendReducedFlow_restrictReducedFlow D s t x.2)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma extendReducedFlow_eq_sum [Finite N] (D : Digraph N) (s t : N)
    (y : Arc (reducedDigraph D s t) → ℝ) :
    extendReducedFlow D s t y = by
      classical
      let _ : Fintype (Arc (reducedDigraph D s t)) := Fintype.ofFinite _
      exact ∑ b : Arc (reducedDigraph D s t),
        y b • charVec ({(reducedArcEquiv D s t b).1} : Set (Arc D)) := by
  classical
  let _ : Fintype (Arc (reducedDigraph D s t)) := Fintype.ofFinite _
  ext a; simp only [extendReducedFlow, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, charVec_apply, Set.mem_singleton_iff]
  split_ifs with ha
  · rw [Finset.sum_eq_single ((reducedArcEquiv D s t).symm ⟨a, ha⟩)]
    · simp
    · intro b _ hba
      have hne : a ≠ (reducedArcEquiv D s t b).1 := fun h ↦ hba <|
        (reducedArcEquiv D s t).injective (Subtype.ext h.symm)
      rw [reducedArcEquiv_apply_val] at hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]; intro b _
    have hne : a ≠ (reducedArcEquiv D s t b).1 := fun h ↦ ha (h ▸ (reducedArcEquiv D s t b).2)
    rw [reducedArcEquiv_apply_val] at hne; simp [hne]

private lemma netOutflow_extendReducedFlow_of_mem [Fintype N] (D : Digraph N) (s t : N)
    [Fintype (redNodes D s t)] (y : Arc (reducedDigraph D s t) → ℝ)
    (v : redNodes D s t) :
    netOutflow (extendReducedFlow D s t y) v.1 = netOutflow y v := by
  classical
  let _ : Fintype (Arc (reducedDigraph D s t)) := Fintype.ofFinite _
  have hy : y = ∑ b : Arc (reducedDigraph D s t), y b • charVec ({b} : Set _) := by
    ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Set.mem_singleton_iff]
    rw [Finset.sum_eq_single c (fun b _ hbc ↦ by simp [Ne.symm hbc])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]; simp
  rw [extendReducedFlow_eq_sum]; conv_rhs => rw [hy, netOutflow_sum]
  rw [netOutflow_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [netOutflow_smul, netOutflow_smul, netOutflow_charVec_singleton, netOutflow_charVec_singleton]
  simp only [reducedArcEquiv_apply_val]
  by_cases h1 : b.1.1.1 = v.1 <;> by_cases h2 : b.1.2.1 = v.1 <;>
    simp [h1, h2, Subtype.ext_iff]

private lemma netOutflow_extendReducedFlow_of_notMem [Fintype N] (D : Digraph N) (s t : N)
    (y : Arc (reducedDigraph D s t) → ℝ) {v : N} (hv : v ∉ redNodes D s t) :
    netOutflow (extendReducedFlow D s t y) v = 0 := by
  classical
  let _ : Fintype (Arc (reducedDigraph D s t)) := Fintype.ofFinite _
  rw [extendReducedFlow_eq_sum, netOutflow_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [netOutflow_smul, netOutflow_charVec_singleton]
  have h1 : (reducedArcEquiv D s t b).1.1.1 ≠ v :=
    fun h ↦ hv ⟨_, (reducedArcEquiv D s t b).2, Or.inl h⟩
  have h2 : (reducedArcEquiv D s t b).1.1.2 ≠ v :=
    fun h ↦ hv ⟨_, (reducedArcEquiv D s t b).2, Or.inr h⟩
  rw [reducedArcEquiv_apply_val] at h1 h2; simp [h1, h2]

theorem extendReducedFlow_mem_flowPolytope_iff [Fintype N] {D : Digraph N} {s t : N}
    (hp : ∃ P, IsSTPath D s t P) [Fintype (redNodes D s t)]
    (y : Arc (reducedDigraph D s t) → ℝ) :
    extendReducedFlow D s t y ∈ flowPolytope D s t ↔
      y ∈ flowPolytope (reducedDigraph D s t)
        ⟨s, source_mem_redNodes hp⟩ ⟨t, sink_mem_redNodes hp⟩ := by
  rw [flowPolytope_def, flowPolytope_def]; constructor
  · rintro ⟨hy_nn, hy_cons, hy_src⟩; refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
    · have h := hy_nn (reducedArcEquiv D s t a).1
      rwa [← restrictReducedFlow_extendReducedFlow D s t y]
    · rw [← netOutflow_extendReducedFlow_of_mem]
      exact hy_cons v.1 (fun h ↦ hvs (Subtype.ext h)) (fun h ↦ hvt (Subtype.ext h))
    · rw [← netOutflow_extendReducedFlow_of_mem]; exact hy_src
  · rintro ⟨hy_nn, hy_cons, hy_src⟩; refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
    · simp only [extendReducedFlow, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> [exact hy_nn _; exact le_rfl]
    · by_cases hv : v ∈ redNodes D s t
      · rw [netOutflow_extendReducedFlow_of_mem D s t y ⟨v, hv⟩]
        exact hy_cons ⟨v, hv⟩ (fun h ↦ hvs (congrArg Subtype.val h))
          (fun h ↦ hvt (congrArg Subtype.val h))
      · exact netOutflow_extendReducedFlow_of_notMem D s t y hv
    · rw [netOutflow_extendReducedFlow_of_mem D s t y ⟨s, source_mem_redNodes hp⟩]
      exact hy_src

theorem extendReducedFlow_image_flowPolytope [Fintype N] {D : Digraph N} {s t : N}
    (hD : D.IsAcyclic) (hp : ∃ P, IsSTPath D s t P) [Fintype (redNodes D s t)] :
    extendReducedFlow D s t ''
      flowPolytope (reducedDigraph D s t)
        ⟨s, source_mem_redNodes hp⟩ ⟨t, sink_mem_redNodes hp⟩ =
      flowPolytope D s t := by
  ext x; refine ⟨by rintro ⟨y, hy, rfl⟩; exact (extendReducedFlow_mem_flowPolytope_iff hp y).mpr hy,
    fun hx ↦ ?_⟩
  have hsub : x ∈ reducedFlowSubspace D s t := fun _ ha ↦
    flowPolytope_eq_zero_of_notMem_redArcs hD hx ha
  refine ⟨restrictReducedFlow D s t x, ?_, extendReducedFlow_restrictReducedFlow D s t hsub⟩
  rw [← extendReducedFlow_mem_flowPolytope_iff hp,
    extendReducedFlow_restrictReducedFlow D s t hsub]; exact hx

theorem affineDim_flowPolytope_eq_reduced [Fintype N] {D : Digraph N} {s t : N}
    (hD : D.IsAcyclic) (hp : ∃ P, IsSTPath D s t P) [Fintype (redNodes D s t)] :
    Convex.affineDim (flowPolytope D s t) =
      Convex.affineDim (flowPolytope (reducedDigraph D s t)
        ⟨s, source_mem_redNodes hp⟩ ⟨t, sink_mem_redNodes hp⟩) := by
  rw [← extendReducedFlow_image_flowPolytope hD hp]
  exact affineDim_image_of_injective_affine (extendReducedFlow D s t).toAffineMap
    (extendReducedFlow_injective D s t) _

end ReducedNetwork

/-! ### Dimension formula (`prop_dim` and `rem_alternate_argument`) -/

section DimensionFormula

variable {N : Type*}

/-- Linear map evaluating `netOutflow x v` at all nodes `v ≠ t`. -/
noncomputable def conservationMap (D : Digraph N) (t : N) [Fintype N] :
    (Arc D → ℝ) →ₗ[ℝ] ({v : N // v ≠ t} → ℝ) where
  toFun x v := netOutflow x v.1
  map_add' x y := funext fun v ↦ netOutflow_add x y v.1
  map_smul' c x := funext fun v ↦ netOutflow_smul c x v.1

lemma conservationMap_apply (D : Digraph N) (t : N) [Fintype N] (x : Arc D → ℝ)
    (v : {v : N // v ≠ t}) : conservationMap D t x v = netOutflow x v.1 := rfl

/-- Right-hand side of the flow conservation equations on `{v : N // v ≠ t}`: `1` at `s`, `0`
elsewhere. -/
noncomputable def conservationRHS (s t : N) : {v : N // v ≠ t} → ℝ := by
  classical exact fun v ↦ if v.1 = s then 1 else 0

lemma mem_flowPolytope_iff_nonneg_and_conservationMap [Fintype N] {D : Digraph N} {s t : N}
    (hst : s ≠ t) (x : Arc D → ℝ) :
    x ∈ flowPolytope D s t ↔ (∀ a, 0 ≤ x a) ∧ conservationMap D t x = conservationRHS s t := by
  classical
  rw [flowPolytope_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hcons, hsrc⟩ ↦ funext fun ⟨v, hvt⟩ ↦ ?_, fun heq ↦ ?_⟩
  · by_cases hvs : v = s
    · subst hvs; simp [conservationMap_apply, conservationRHS, hsrc]
    · simp [conservationMap_apply, conservationRHS, hvs, hcons v hvs hvt]
  · refine ⟨fun v hvs hvt ↦ ?_, ?_⟩
    · have h := congrFun heq ⟨v, hvt⟩; simpa [conservationMap_apply, conservationRHS, hvs] using h
    · have h := congrFun heq ⟨s, hst⟩; simpa [conservationMap_apply, conservationRHS] using h

/-- On a reduced network, the `|N| - 1` conservation equations are linearly independent
(equivalently, `conservationMap D t` is surjective). -/
theorem surjective_conservationMap_of_isReduced [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    Surjective (conservationMap D t) := by
  classical
  obtain ⟨P₀, hP₀⟩ := isSTPath_of_isReduced hred
  have hst : s ≠ t := isSTPath_ne hP₀; let s' : {v : N // v ≠ t} := ⟨s, hst⟩
  have hs_img : conservationMap D t (charVec P₀) = Pi.single s' 1 := by
    obtain ⟨p₀, _, hp₀_path, rfl⟩ := hP₀; ext ⟨v, hvt⟩
    rw [conservationMap_apply, netOutflow_charVec_arrowWalk p₀ hp₀_path.nodup_arrows v]
    by_cases hvs : v = s
    · have hse : (⟨v, hvt⟩ : {v : N // v ≠ t}) = s' := Subtype.ext hvs
      rw [hse, hvs]; simp [hst.symm]
    · have hne : (⟨v, hvt⟩ : {v : N // v ≠ t}) ≠ s' := fun h ↦ hvs (congrArg Subtype.val h)
      simp [hne, Ne.symm hvs, Ne.symm hvt]
  have hsingle : ∀ w : {v : N // v ≠ t},
      Pi.single w (1 : ℝ) ∈ LinearMap.range (conservationMap D t) := by
    intro w; by_cases hws : w = s'
    · rw [hws]; exact ⟨charVec P₀, hs_img⟩
    · have hws' : w.1 ≠ s := fun h ↦ hws (Subtype.ext h)
      obtain ⟨a, ⟨P, ⟨p, _, hp_path, rfl⟩, ha⟩, hor⟩ := hred.1 w.1
      have hw_mem : w.1 ∈ p.vertices := by
        rcases hor with h | h
        · rw [← h]; exact ArrowWalk.source_mem_vertices_of_mem_arrows p ha
        · rw [← h, ArrowWalk.vertices_eq_cons_map_target_arrows]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)
      obtain ⟨p₁, p₂, hp_split⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hw_mem
      have hp₁_nd : (ArrowWalk.arrows p₁).Nodup := by
        have hnd := hp_path.nodup_arrows; rw [hp_split, ArrowWalk.arrows_comp] at hnd
        exact hnd.of_append_left
      have hu_img : conservationMap D t (charVec (arcSetOfWalk p₁)) =
          Pi.single s' 1 - Pi.single w 1 := by
        ext ⟨v, hvt⟩
        rw [conservationMap_apply, Pi.sub_apply, netOutflow_charVec_arrowWalk p₁ hp₁_nd v]
        by_cases hvs : v = s
        · have hse : (⟨v, hvt⟩ : {v : N // v ≠ t}) = s' := Subtype.ext hvs
          have hvw : s' ≠ w := fun h ↦ hws h.symm
          rw [hse, hvs]; simp [hvw, hws']
        · by_cases hvw : v = w.1
          · have hwe : (⟨v, hvt⟩ : {v : N // v ≠ t}) = w := Subtype.ext hvw
            have hvs' : w ≠ s' := hws
            rw [hwe, hvw]; simp [hvs', hws'.symm]
          · have hv1 : (⟨v, hvt⟩ : {v : N // v ≠ t}) ≠ s' := fun h ↦ hvs (congrArg Subtype.val h)
            have hv2 : (⟨v, hvt⟩ : {v : N // v ≠ t}) ≠ w := fun h ↦ hvw (congrArg Subtype.val h)
            simp [hv1, hv2, Ne.symm hvs, Ne.symm hvw]
      refine ⟨charVec P₀ - charVec (arcSetOfWalk p₁), ?_⟩
      rw [map_sub, hs_img, hu_img, sub_sub_cancel]
  intro y
  have hy : y = ∑ w : {v : N // v ≠ t}, y w • Pi.single w 1 := by
    ext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single w (fun u _ huw ↦ by simp [Ne.symm huw])
      (fun h ↦ (h (Finset.mem_univ w)).elim)]; simp
  rw [hy]; exact Submodule.sum_mem (LinearMap.range (conservationMap D t)) fun w _ ↦
    Submodule.smul_mem _ _ (hsingle w)

private lemma card_ne_sink [Fintype N] [DecidableEq N] (t : N) :
    Fintype.card {v : N // v ≠ t} = Fintype.card N - 1 := by
  have h := Fintype.card_subtype_compl (fun v : N ↦ v = t)
  simpa only [Fintype.card_subtype_eq] using h

private lemma finrank_ker_conservationMap_of_isReduced [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    Module.finrank ℝ (LinearMap.ker (conservationMap D t)) + (Fintype.card N - 1) =
      Nat.card (Arc D) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have hrg : LinearMap.range (conservationMap D t) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_conservationMap_of_isReduced hred)
  have hrk := LinearMap.finrank_range_add_finrank_ker (conservationMap D t)
  rw [hrg, finrank_top, Module.finrank_pi, Module.finrank_pi, card_ne_sink t] at hrk
  rw [Nat.card_eq_fintype_card]; omega

private lemma vectorSpan_flowPolytope_le_ker_conservationMap [Fintype N] {D : Digraph N}
    {s t : N} (hst : s ≠ t) :
    vectorSpan ℝ (flowPolytope D s t) ≤ LinearMap.ker (conservationMap D t) := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
  change conservationMap D t (x - y) = 0; rw [map_sub]
  rw [mem_flowPolytope_iff_nonneg_and_conservationMap hst] at hx hy; rw [hx.2, hy.2, sub_self]

private lemma affineDim_flowPolytope_le_of_isReduced [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    Convex.affineDim (flowPolytope D s t) + Fintype.card N ≤ Nat.card (Arc D) + 1 := by
  obtain ⟨P₀, hP₀⟩ := isSTPath_of_isReduced hred
  have hst : s ≠ t := isSTPath_ne hP₀
  have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨s⟩
  have hle : Convex.affineDim (flowPolytope D s t) ≤
      Module.finrank ℝ (LinearMap.ker (conservationMap D t)) :=
    Submodule.finrank_mono (vectorSpan_flowPolytope_le_ker_conservationMap hst)
  have hrk := finrank_ker_conservationMap_of_isReduced hred; omega

/-- **Argument 1 (`prop_dim` lower bound)**: on a reduced acyclic network, topological sort and a
green spanning arborescence yield `1 + |A| - (|N| - 1)` affinely independent `s`–`t` paths. -/
theorem exists_affinelyIndependent_stPaths_of_isReduced [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} (hred : IsReduced D s t) :
    ∃ (n : ℕ) (P : Option (Fin n) → Set (Arc D)),
      n + (Fintype.card N - 1) = Nat.card (Arc D) ∧
      (∀ i, IsSTPath D s t (P i)) ∧
      AffineIndependent ℝ (fun i ↦ charVec (P i)) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  obtain ⟨P₀, hP₀⟩ := isSTPath_of_isReduced hred; have hst : s ≠ t := isSTPath_ne hP₀
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin (D := D)).mp hD
  have hpred : ∀ u : N, u ≠ s → ∃ w : N, D.Adj w u := by
    intro u hus; obtain ⟨a, ⟨_, ⟨p, _, _, rfl⟩, ha⟩, hor⟩ := hred.1 u
    have hu_mem : u ∈ p.vertices := by
      rcases hor with h | h
      · rw [← h]; exact ArrowWalk.source_mem_vertices_of_mem_arrows p ha
      · rw [← h, ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)
    obtain ⟨p₁, _, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hu_mem
    cases p₁ with | nil => exact absurd rfl hus | @cons w _ _ e => exact ⟨w, e.down⟩
  let greenParent (u : N) (hu : u ≠ s) : N := Classical.choose (hpred u hu)
  have hgreenParent (u : N) (hu : u ≠ s) : D.Adj (greenParent u hu) u :=
    Classical.choose_spec (hpred u hu)
  let greenArc (u : N) (hu : u ≠ s) : Arc D := ⟨(greenParent u hu, u), hgreenParent u hu⟩
  let greenArcSet : Set (Arc D) := {a | ∃ hu : a.1.2 ≠ s, a = greenArc a.1.2 hu}
  let B := {a : Arc D // a ∉ greenArcSet}
  let _ : Fintype B := Fintype.ofFinite B
  have hgreen_card : Fintype.card greenArcSet = Fintype.card N - 1 := by
    have e : greenArcSet ≃ {u : N // u ≠ s} :=
      { toFun := fun a ↦ ⟨a.1.1.2, a.2.choose⟩
        invFun := fun u ↦ ⟨greenArc u.1 u.2, u.2, rfl⟩
        left_inv := fun a ↦ Subtype.ext a.2.choose_spec.symm
        right_inv := fun u ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hblue_card : Fintype.card B + (Fintype.card N - 1) = Nat.card (Arc D) := by
    have hsplit := Fintype.card_subtype_compl (fun a : Arc D ↦ a ∈ greenArcSet)
    have hle : Fintype.card greenArcSet ≤ Fintype.card (Arc D) := Fintype.card_subtype_le _
    rw [Nat.card_eq_fintype_card]
    change Fintype.card B = Fintype.card (Arc D) - Fintype.card greenArcSet at hsplit
    rw [hgreen_card] at hsplit; omega
  have hex_green : ∀ (n : ℕ) (u : N), (σ u).1 = n →
      ∃ w : ArrowWalk D.AdjHom s u, ∀ a ∈ arcSetOfWalk w, a ∈ greenArcSet := by
    intro n; induction n using Nat.strong_induction_on with
    | ind m ih =>
      intro u hum; by_cases hus : u = s
      · exact ⟨hus.symm ▸ ArrowWalk.nil s, by subst hus; simp⟩
      · obtain ⟨prev, hprev⟩ := ih (σ (greenParent u hus)).1 (hum ▸ hσ (hgreenParent u hus))
          (greenParent u hus) rfl
        refine ⟨prev.cons ⟨hgreenParent u hus⟩, fun a ha ↦ ?_⟩
        rw [arcSetOfWalk_cons, Set.mem_insert_iff] at ha
        exact ha.elim (fun h ↦ h ▸ ⟨hus, rfl⟩) (hprev a)
  let greenWalk (u : N) : ArrowWalk D.AdjHom s u := Classical.choose (hex_green (σ u).1 u rfl)
  have hgreenWalk (u : N) : ∀ a ∈ arcSetOfWalk (greenWalk u), a ∈ greenArcSet :=
    Classical.choose_spec (hex_green (σ u).1 u rfl)
  let toSinkWalk (u : N) : ArrowWalk D.AdjHom u t :=
    Classical.choice (Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      (reach_from_source_and_to_sink_of_mem_redNodes (hred.1 u)).2)
  let PG : Set (Arc D) := arcSetOfWalk (greenWalk t)
  let PB (a : B) : Set (Arc D) :=
    arcSetOfWalk (((greenWalk a.1.1.1).cons ⟨a.1.2⟩).comp (toSinkWalk a.1.1.2))
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let P : Option (Fin (Fintype.card B)) → Set (Arc D) := fun i ↦ Option.elim i PG (PB ∘ eB)
  have hσ_le : ∀ {x y : N}, Relation.ReflTransGen D.Adj x y → (σ x).1 ≤ (σ y).1 := fun h ↦ by
    induction h with
    | refl => exact le_rfl
    | tail _ hadj ih => exact ih.trans (Nat.le_of_lt (hσ hadj))
  have htri : ∀ (a b : B), b ≠ a → (σ a.1.1.1).1 ≤ (σ b.1.1.1).1 → a.1 ∉ PB b := by
    intro a b hba hle ha
    simp only [PB, arcSetOfWalk_comp, arcSetOfWalk_cons, Set.mem_union, Set.mem_insert_iff] at ha
    rcases ha with (ha_eq | haG) | haT
    · exact hba (Subtype.ext ha_eq.symm)
    · exact a.2 (hgreenWalk _ _ haG)
    · rw [mem_arcSetOfWalk_iff] at haT
      obtain ⟨q₁, _, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows haT
      have h1 := hσ b.1.2; have h2 := hσ_le (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩)
      change (σ b.1.1.1).1 < (σ b.1.1.2).1 at h1; omega
  refine ⟨Fintype.card B, P, hblue_card, fun i ↦ ?_, ?_⟩
  · cases i with
    | none => exact isSTPath_arcSetOfWalk hD hst (greenWalk t)
    | some _ => exact isSTPath_arcSetOfWalk hD hst _
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i ↦ charVec (P i)) none,
      Fintype.linearIndependent_iff]; intro c hc i; by_contra hci
    let S : Finset {x : Option (Fin (Fintype.card B)) // x ≠ none} :=
      Finset.univ.filter fun x ↦ c x ≠ 0
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
    let ord (x : {x : Option (Fin (Fintype.card B)) // x ≠ none}) : ℕ :=
      match x.1 with | none => 0 | some k => (σ (eB k).1.1.1).1
    obtain ⟨m, hmS, hm_min⟩ := S.exists_min_image ord hSne
    cases hm1 : m.1 with
    | none => exact m.2 hm1
    | some k₀ =>
      let a := eB k₀; have hsum_eval := congrFun hc a.1
      simp only [Finset.sum_apply, Pi.smul_apply, vsub_eq_sub, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul] at hsum_eval
      have hnotG : a.1 ∉ PG := fun h ↦ a.2 (hgreenWalk t a.1 h)
      have hnone : charVec (P none) a.1 = 0 := by simp [P, charVec_apply, hnotG]
      have ha_self : charVec (P (some k₀)) a.1 = 1 := by
        have ha_in : a.1 ∈ PB a := by simp [PB, arcSetOfWalk_comp, arcSetOfWalk_cons]
        simp [P, charVec_apply, ha_in, a]
      have hsingle : (∑ x : {x : Option (Fin (Fintype.card B)) // x ≠ none},
          c x * (charVec (P x.1) a.1 - charVec (P none) a.1)) = c m := by
        rw [Finset.sum_eq_single m]
        · rw [hm1, hnone, ha_self, sub_zero, mul_one]
        · intro x _ hxm; by_cases hcx : c x = 0
          · simp [hcx]
          · have hord := hm_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩)
            cases hx1 : x.1 with
            | none => exact absurd hx1 x.2
            | some k₁ =>
              have hba : eB k₁ ≠ a := fun h ↦ hxm (Subtype.ext (by
                rw [hm1, hx1, congrArg Fin.val (eB.injective h) |> Fin.ext]))
              have hle : (σ a.1.1.1).1 ≤ (σ (eB k₁).1.1.1).1 := by
                simpa [ord, hm1, hx1, a] using hord
              have hnot : a.1 ∉ PB (eB k₁) := htri a (eB k₁) hba hle
              simp [P, hnotG, charVec_apply, hnot]
        · intro h; exact (h (Finset.mem_univ m)).elim
      rw [hsingle] at hsum_eval; exact (Finset.mem_filter.mp hmS).2 hsum_eval

private lemma affineDim_flowPolytope_ge_of_isReduced [Fintype N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} (hred : IsReduced D s t) :
    Nat.card (Arc D) + 1 ≤ Convex.affineDim (flowPolytope D s t) + Fintype.card N := by
  obtain ⟨n, P, hcard, hP, hind⟩ := exists_affinelyIndependent_stPaths_of_isReduced hD hred
  have hsub : Set.range (fun i ↦ charVec (P i)) ⊆ flowPolytope D s t := by
    rintro _ ⟨i, rfl⟩; exact charVec_mem_flowPolytope (hP i)
  have hle := Convex.affineDim_mono hsub
  have hfin := hind.finrank_vectorSpan_add_one (ι := Option (Fin n))
  rw [Fintype.card_option, Fintype.card_fin] at hfin
  change Convex.affineDim (Set.range (fun i ↦ charVec (P i))) + 1 = n + 1 at hfin
  have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨s⟩; omega

/-- **Argument 2 (`rem_alternate_argument`)**: every reduced network admits a flow strictly
positive on every arc. -/
theorem exists_strictlyPositive_flow_of_isReduced [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    ∃ x₀ ∈ flowPolytope D s t, ∀ a : Arc D, 0 < x₀ a := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  obtain ⟨a₀, _, _⟩ := hred.1 s
  have hpos : (0 : ℝ) < Fintype.card (Arc D) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a₀⟩)
  let P (a : Arc D) : Set (Arc D) := Classical.choose (hred.2 a)
  have hP (a : Arc D) : IsSTPath D s t (P a) ∧ a ∈ P a := Classical.choose_spec (hred.2 a)
  let x₀ : Arc D → ℝ := ((Fintype.card (Arc D) : ℝ)⁻¹) • ∑ a : Arc D, charVec (P a)
  have hconv : Convex ℝ (flowPolytope D s t) := fun x hx y hy c d hc hd _ ↦
    ⟨fun e ↦ add_nonneg (mul_nonneg hc (hx.1 e)) (mul_nonneg hd (hy.1 e)),
     fun v hvs hvt ↦ by simp only [netOutflow_add, netOutflow_smul, hx.2.1 v hvs hvt,
       hy.2.1 v hvs hvt, mul_zero, add_zero],
     by simp only [netOutflow_add, netOutflow_smul, hx.2.2, hy.2.2]; linarith⟩
  have hmem : x₀ ∈ flowPolytope D s t := by
    have hsum1 : ∑ _a : Arc D, ((Fintype.card (Arc D) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    rw [show x₀ = ∑ a : Arc D, ((Fintype.card (Arc D) : ℝ)⁻¹) • charVec (P a) by
      simp [x₀, Finset.smul_sum]]
    exact hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) hsum1
      fun a _ ↦ charVec_mem_flowPolytope (hP a).1
  refine ⟨x₀, hmem, fun b ↦ ?_⟩; simp only [x₀, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h1 : (1 : ℝ) ≤ ∑ a : Arc D, charVec (P a) b := by
    have hle := Finset.single_le_sum (fun a _ ↦ charVec_nonneg (P a) b) (Finset.mem_univ b)
    simpa [charVec_apply, (hP b).2] using hle
  calc (0 : ℝ) < (Fintype.card (Arc D) : ℝ)⁻¹ * 1 := mul_pos (inv_pos.mpr hpos) zero_lt_one
    _ ≤ (Fintype.card (Arc D) : ℝ)⁻¹ * ∑ a : Arc D, charVec (P a) b :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)

/-- On a reduced network, the vector span of `flowPolytope D s t` equals
`LinearMap.ker (conservationMap D t)`. -/
theorem vectorSpan_flowPolytope_eq_ker_conservationMap [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    vectorSpan ℝ (flowPolytope D s t) = LinearMap.ker (conservationMap D t) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  obtain ⟨P₀, hP₀⟩ := isSTPath_of_isReduced hred; have hst : s ≠ t := isSTPath_ne hP₀
  refine le_antisymm (vectorSpan_flowPolytope_le_ker_conservationMap hst) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; exact (vectorSpan ℝ (flowPolytope D s t)).zero_mem
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := exists_strictlyPositive_flow_of_isReduced hred
  have hne : (Finset.univ : Finset (Arc D)).Nonempty := by
    obtain ⟨a₀, _, _⟩ := hred.1 s; exact ⟨a₀, Finset.mem_univ a₀⟩
  let m : ℝ := Finset.univ.sup' hne fun a ↦ |z a|
  let δ : ℝ := Finset.univ.inf' hne fun a ↦ x₀ a
  have hm_pos : 0 < m := by
    have hex : ∃ a : Arc D, z a ≠ 0 := by by_contra hall; push Not at hall; exact hz0 (funext hall)
    obtain ⟨a, ha⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr ha) (Finset.le_sup' (fun b ↦ |z b|) (Finset.mem_univ a))
  have hδ_pos : 0 < δ := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ x₀ a)
    dsimp only [δ]; rw [ha]; exact hx₀_pos a
  let ε : ℝ := δ / m; have hε_pos : 0 < ε := div_pos hδ_pos hm_pos
  have hy_mem : x₀ + ε • z ∈ flowPolytope D s t := by
    have hx₀ := (mem_flowPolytope_iff_nonneg_and_conservationMap hst x₀).mp hx₀_mem
    rw [mem_flowPolytope_iff_nonneg_and_conservationMap hst]; refine ⟨fun a ↦ ?_, ?_⟩
    · have hle_m : |z a| ≤ m := Finset.le_sup' (fun b ↦ |z b|) (Finset.mem_univ a)
      have hle_δ : δ ≤ x₀ a := Finset.inf'_le (fun b ↦ x₀ b) (Finset.mem_univ a)
      have hmul : ε * |z a| ≤ δ := by
        calc ε * |z a| = (δ / m) * |z a| := rfl
          _ ≤ (δ / m) * m := mul_le_mul_of_nonneg_left hle_m (div_nonneg hδ_pos.le hm_pos.le)
          _ = δ := div_mul_cancel₀ δ hm_pos.ne'
      have hneg : -(ε * |z a|) ≤ ε * z a := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le (z a)) hε_pos.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · rw [map_add, map_smul, LinearMap.mem_ker.mp hz, smul_zero, add_zero, hx₀.2]
  have hvsub : ε • z ∈ vectorSpan ℝ (flowPolytope D s t) := by
    simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hy_mem hx₀_mem
  simpa [inv_smul_smul₀ hε_pos.ne'] using
    (vectorSpan ℝ (flowPolytope D s t)).smul_mem ε⁻¹ hvsub

theorem prop_dim_of_isReduced [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hred : IsReduced D s t) :
    Convex.affineDim (flowPolytope D s t) + Fintype.card N = Nat.card (Arc D) + 1 := by
  have h1 := affineDim_flowPolytope_le_of_isReduced hred
  have h2 := affineDim_flowPolytope_ge_of_isReduced hD hred; omega

theorem rem_alternate_argument_of_isReduced [Fintype N] {D : Digraph N}
    {s t : N} (hred : IsReduced D s t) :
    Convex.affineDim (flowPolytope D s t) + Fintype.card N = Nat.card (Arc D) + 1 := by
  have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨s⟩
  rw [Convex.affineDim_def, vectorSpan_flowPolytope_eq_ker_conservationMap hred]
  have hrk := finrank_ker_conservationMap_of_isReduced hred; omega

/-- **Dimension of a flow polytope**: for an acyclic network `(D, s, t)` having at least one
`s`–`t` path, $\dim \mathcal{F}(D) + |\widetilde{N}| = |\widetilde{A}| + 1$. -/
theorem prop_dim [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hp : ∃ P, IsSTPath D s t P) :
    Convex.affineDim (flowPolytope D s t) + (redNodes D s t).ncard =
      (redArcs D s t).ncard + 1 := by
  classical
  let _ : Fintype (redNodes D s t) := Fintype.ofFinite _
  rw [affineDim_flowPolytope_eq_reduced hD hp, ncard_redNodes, ncard_redArcs,
    Nat.card_eq_fintype_card]
  exact prop_dim_of_isReduced (isAcyclic_reducedDigraph hD s t) (isReduced_reducedDigraph hp)

/-- Alternate rank-nullity proof of the dimension formula via a strictly positive flow in
$\mathcal{F}(\widetilde{D})$. -/
theorem rem_alternate_argument [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hp : ∃ P, IsSTPath D s t P) :
    Convex.affineDim (flowPolytope D s t) + (redNodes D s t).ncard =
      (redArcs D s t).ncard + 1 := by
  classical
  let _ : Fintype (redNodes D s t) := Fintype.ofFinite _
  rw [affineDim_flowPolytope_eq_reduced hD hp, ncard_redNodes, ncard_redArcs,
    Nat.card_eq_fintype_card]
  exact rem_alternate_argument_of_isReduced (isReduced_reducedDigraph hp)

theorem two_le_ncard_redNodes [Finite N] {D : Digraph N} {s t : N}
    (hp : ∃ P, IsSTPath D s t P) :
    2 ≤ (redNodes D s t).ncard := by
  obtain ⟨P, hP⟩ := hp; have hst : s ≠ t := isSTPath_ne hP
  have hs := source_mem_redNodes ⟨P, hP⟩; have ht := sink_mem_redNodes ⟨P, hP⟩
  have hsub : ({s, t} : Set N) ⊆ redNodes D s t := fun _ hv ↦ hv.elim (· ▸ hs) (· ▸ ht)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _); rwa [Set.ncard_pair hst] at hle

theorem ncard_redNodes_sub_one_le_ncard_redArcs [Finite N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N} (hp : ∃ P, IsSTPath D s t P) :
    (redNodes D s t).ncard - 1 ≤ (redArcs D s t).ncard := by
  have _ := Fintype.ofFinite N; have hdim := prop_dim hD hp; omega

/-- Subtraction form in `ℕ` (`|Ã| + 1 - |Ñ|`, safe against `ℕ` truncation even when
`|Ã| = |Ñ| - 1`). -/
theorem affineDim_flowPolytope_eq [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hp : ∃ P, IsSTPath D s t P) :
    Convex.affineDim (flowPolytope D s t) =
      (redArcs D s t).ncard + 1 - (redNodes D s t).ncard := by
  have hdim := prop_dim hD hp; omega

/-- Integer dimension formula `dim F(D) = |Ã| - |Ñ| + 1`. -/
theorem affineDim_flowPolytope_int_eq [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hp : ∃ P, IsSTPath D s t P) :
    (Convex.affineDim (flowPolytope D s t) : ℤ) =
      ((redArcs D s t).ncard : ℤ) - ((redNodes D s t).ncard : ℤ) + 1 := by
  have hdim := prop_dim hD hp; omega

end DimensionFormula

end Papers.arxiv_2207_06925
