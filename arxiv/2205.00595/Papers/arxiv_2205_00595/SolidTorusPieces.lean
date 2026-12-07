module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ComplexSubdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Ball.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Homeomorph.CompactQuotient


/-!
# Solid Torus Pieces $B_{14}'$ and $B_{14}''$

This module formalizes the pieces of the decomposition $B_{14} = B_{14}' \cup B_{14}''$ used in
Lemma 5.2 (`\label{lem}`: "$B_{14}$ is a solid torus") of Section 5 of Richard Evan Schwartz's
*Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`):

1. $B_{14}'$, the $3$-tetrahedron join of the $3$-edge path $5\text{--}2\text{--}3\text{--}6$
   with the segment $8\text{--}9$, homeomorphic to the closed $3$-ball and to the triangular
   prism `prismSet`;
2. $B_{14}''$, the $10$-tetrahedron cone with apex `[14]` over the $10$-triangle $2$-sphere
   link $L_{14}$, homeomorphic to the closed $3$-ball;
3. their intersection $B_{14}' \cap B_{14}''$, the disjoint union of the two grey triangles
   `{2, 5, 9}` (`{.orig 1, .orig 4, .orig 8}`) and `{3, 6, 8}` (`{.orig 2, .orig 5, .orig 7}`),
   together with orientation compatibility on both grey triangles.
-/

@[expose] public section

namespace Papers.arxiv_2205_00595.SolidTorus

open Finset Metric Set Topology
open Papers.arxiv_2205_00595.CP2Nine
open TauCeti

/-! ### Section 1: Realized decomposition $B_{14} = B_{14}' \cup B_{14}''$ and grey triangles -/

/-- The realized subset $B_{14}' \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$
($3$ tetrahedra). -/
def B14PrimeSet : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ B14Prime}

/-- The realized subset $B_{14}'' \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$
($10$ tetrahedra). -/
def B14DoublePrimeSet : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ B14DoublePrime}

/-- The first grey triangle `{2, 5, 9}` (`{.orig 1, .orig 4, .orig 8}` in 0-based indexing). -/
def greyTriangle1 : Finset CP2SubdivVertex := {.orig 1, .orig 4, .orig 8}

/-- The second grey triangle `{3, 6, 8}` (`{.orig 2, .orig 5, .orig 7}` in 0-based indexing). -/
def greyTriangle2 : Finset CP2SubdivVertex := {.orig 2, .orig 5, .orig 7}

/-- The realized closed triangle `{2, 5, 9}` in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def greyTriangle1Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ⊆ greyTriangle1}

/-- The realized closed triangle `{3, 6, 8}` in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def greyTriangle2Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ⊆ greyTriangle2}

/-- Membership in `SolidTorus.B14PrimeSet`. -/
@[simp, grind =] theorem mem_B14PrimeSet_iff
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B14PrimeSet ↔ x.1.support ∈ B14Prime := Iff.rfl

/-- Membership in `SolidTorus.B14DoublePrimeSet`. -/
@[simp, grind =] theorem mem_B14DoublePrimeSet_iff
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B14DoublePrimeSet ↔ x.1.support ∈ B14DoublePrime := Iff.rfl

/-- Membership in `SolidTorus.greyTriangle1Set`. -/
@[simp, grind =] theorem mem_greyTriangle1Set_iff
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ greyTriangle1Set ↔ x.1.support ⊆ greyTriangle1 := Iff.rfl

/-- Membership in `SolidTorus.greyTriangle2Set`. -/
@[simp, grind =] theorem mem_greyTriangle2Set_iff
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ greyTriangle2Set ↔ x.1.support ⊆ greyTriangle2 := Iff.rfl

theorem greyTriangle1_def : greyTriangle1 = {.orig 1, .orig 4, .orig 8} := rfl
theorem greyTriangle2_def : greyTriangle2 = {.orig 2, .orig 5, .orig 7} := rfl

/-- The $3$ tetrahedron facets of $B_{14}'$ in local vertex coordinates. -/
def b14PrimeFacetsLocal : Finset (Finset CP2SubdivVertex) :=
  {{.orig 4, .orig 1, .orig 7, .orig 8}, {.orig 1, .orig 2, .orig 7, .orig 8},
    {.orig 2, .orig 5, .orig 7, .orig 8}}

theorem b14PrimeFacetsLocal_def :
    b14PrimeFacetsLocal = {{.orig 4, .orig 1, .orig 7, .orig 8},
      {.orig 1, .orig 2, .orig 7, .orig 8}, {.orig 2, .orig 5, .orig 7, .orig 8}} := rfl

private lemma b14PrimeFacets_eq : B14PrimeFacets = b14PrimeFacetsLocal := by decide
lemma b14Prime_eq : B14Prime = ofFacetsFinset b14PrimeFacetsLocal :=
  B14Prime_def.trans (congrArg ofFacetsFinset b14PrimeFacets_eq)

/-- `B14` is a subprecomplex of `cp2NineSubdiv`. -/
theorem b14_le_cp2NineSubdiv : B14 ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex :=
  fun _ hσ => cp2B_le 0 (mem_B14_iff.mp hσ).1

/-- `B14Prime` is a subprecomplex of `cp2NineSubdiv`. -/
theorem b14Prime_le_cp2NineSubdiv : B14Prime ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex :=
  fun _ hσ => b14_le_cp2NineSubdiv (B14_eq_B14Prime_sup_B14DoublePrime ▸ Or.inl hσ)

/-- `B14DoublePrime` is a subprecomplex of `cp2NineSubdiv`. -/
theorem b14DoublePrime_le_cp2NineSubdiv :
    B14DoublePrime ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex :=
  fun _ hσ => b14_le_cp2NineSubdiv (B14_eq_B14Prime_sup_B14DoublePrime ▸ Or.inr hσ)

/-- `B14PrimeSet` is contained in `B14Set`. -/
theorem b14PrimeSet_subset_b14Set : B14PrimeSet ⊆ B14Set := fun _ hx => by
  rw [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime]; exact Or.inl hx

/-- `B14DoublePrimeSet` is contained in `B14Set`. -/
theorem b14DoublePrimeSet_subset_b14Set : B14DoublePrimeSet ⊆ B14Set := fun _ hx => by
  rw [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime]; exact Or.inr hx

/-- Decomposition $B_{14} = B_{14}' \cup B_{14}''$ on realized sets. -/
theorem b14Set_eq_union : B14Set = B14PrimeSet ∪ B14DoublePrimeSet := by
  ext x; simp only [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime, Set.mem_union,
    mem_B14PrimeSet_iff, mem_B14DoublePrimeSet_iff]; rfl

/-- Intersection $B_{14}' \cap B_{14}'' = \{2, 5, 9\} \cup \{3, 6, 8\}$ on realized sets. -/
theorem b14PrimeSet_inter_b14DoublePrimeSet :
    B14PrimeSet ∩ B14DoublePrimeSet = greyTriangle1Set ∪ greyTriangle2Set := by
  ext x
  have hne := cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv x)
  simp only [Set.mem_inter_iff, mem_B14PrimeSet_iff, mem_B14DoublePrimeSet_iff,
    Set.mem_union, mem_greyTriangle1Set_iff, mem_greyTriangle2Set_iff]
  change x.1.support ∈ B14Prime ⊓ B14DoublePrime ↔
    x.1.support ⊆ greyTriangle1 ∨ x.1.support ⊆ greyTriangle2
  rw [B14Prime_inf_B14DoublePrime_eq, mem_ofFacetsFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hne, h⟩⟩

/-- The two grey triangles `{2, 5, 9}` and `{3, 6, 8}` are disjoint. -/
theorem disjoint_greyTriangleSet : Disjoint greyTriangle1Set greyTriangle2Set := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  obtain ⟨v, hv⟩ := cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv x)
  exact Finset.disjoint_left.mp (by decide : Disjoint greyTriangle1 greyTriangle2) (hx1 hv) (hx2 hv)

/-- `B14PrimeSet` is compact. -/
theorem isCompact_b14PrimeSet : IsCompact B14PrimeSet :=
  cp2NineSubdiv.isCompact_setOf_support_mem b14Prime_le_cp2NineSubdiv (Set.toFinite _)

/-- `B14DoublePrimeSet` is compact. -/
theorem isCompact_b14DoublePrimeSet : IsCompact B14DoublePrimeSet :=
  cp2NineSubdiv.isCompact_setOf_support_mem b14DoublePrime_le_cp2NineSubdiv (Set.toFinite _)

/-- `B14Set` is compact. -/
theorem isCompact_b14Set : IsCompact B14Set :=
  cp2NineSubdiv.isCompact_setOf_support_mem b14_le_cp2NineSubdiv (Set.toFinite _)

private lemma greyTriangle_le_cp2NineSubdiv {tri facet : Finset CP2SubdivVertex}
    (hfacet : facet ∈ b14PrimeFacetsLocal) (hsub : tri ⊆ facet) :
    PreAbstractSimplicialComplex.simplex tri ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex :=
  fun _ hσ => b14Prime_le_cp2NineSubdiv ⟨(PreAbstractSimplicialComplex.mem_simplex.mp hσ).1, facet,
    b14PrimeFacets_eq ▸ hfacet, (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2.trans hsub⟩

private lemma isCompact_triangleSet {tri facet : Finset CP2SubdivVertex}
    (hfacet : facet ∈ b14PrimeFacetsLocal) (hsub : tri ⊆ facet) :
    IsCompact {x : AbstractSimplicialComplex.Realization cp2NineSubdiv | x.1.support ⊆ tri} := by
  have heq : {x : AbstractSimplicialComplex.Realization cp2NineSubdiv | x.1.support ⊆ tri} =
      {x | x.1.support ∈ PreAbstractSimplicialComplex.simplex tri} := by
    ext x; simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_simplex]
    exact ⟨fun h => ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
      (AbstractSimplicialComplex.support_mem cp2NineSubdiv x), h⟩, fun h => h.2⟩
  rw [heq]; exact cp2NineSubdiv.isCompact_setOf_support_mem
    (greyTriangle_le_cp2NineSubdiv hfacet hsub) (Set.toFinite _)

/-- `greyTriangle1Set` is compact. -/
theorem isCompact_greyTriangle1Set : IsCompact greyTriangle1Set :=
  isCompact_triangleSet (by decide)
    (by decide : greyTriangle1 ⊆ {.orig 4, .orig 1, .orig 7, .orig 8})

/-- `greyTriangle2Set` is compact. -/
theorem isCompact_greyTriangle2Set : IsCompact greyTriangle2Set :=
  isCompact_triangleSet (by decide)
    (by decide : greyTriangle2 ⊆ {.orig 2, .orig 5, .orig 7, .orig 8})

/-- Vertex enumeration `(0, 1, 2) ↦ (2, 5, 9)` of `greyTriangle1`. -/
def greyTriangle1Embed : Fin 3 ↪ CP2SubdivVertex where
  toFun := ![.orig 1, .orig 4, .orig 8]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl

/-- Vertex enumeration `(0, 1, 2) ↦ (3, 6, 8)` of `greyTriangle2`. -/
def greyTriangle2Embed : Fin 3 ↪ CP2SubdivVertex where
  toFun := ![.orig 2, .orig 5, .orig 7]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl

/-- Homeomorphism from the closed $2$-disk to any triangle face of $B_{14}'$. -/
noncomputable def triangleEmbedHomeomorphDisk (emb : Fin 3 ↪ CP2SubdivVertex)
    {tri facet : Finset CP2SubdivVertex} (himg : Finset.univ.map emb = tri)
    (htri : tri.Nonempty) (hfacet : facet ∈ b14PrimeFacetsLocal) (hsub : tri ⊆ facet) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {x : AbstractSimplicialComplex.Realization cp2NineSubdiv | x.1.support ⊆ tri} :=
  have hmem : Finset.univ.image emb ∈ cp2NineSubdiv := by
    rw [← Finset.map_eq_image, himg]
    exact greyTriangle_le_cp2NineSubdiv hfacet hsub
      (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨htri, Finset.Subset.refl _⟩)
  have hset : {x : AbstractSimplicialComplex.Realization cp2NineSubdiv |
      x.1.support ⊆ Finset.univ.image emb} =
      {x : AbstractSimplicialComplex.Realization cp2NineSubdiv | x.1.support ⊆ tri} := by
    ext x; simp only [Set.mem_ofPred_eq, ← Finset.map_eq_image, himg]
  (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall 2).symm.trans
    ((AbstractSimplicialComplex.realizationTopHomeomorphFace cp2NineSubdiv emb hmem).trans
      (Homeomorph.setCongr hset))

/-- The first grey triangle `{2, 5, 9}` is homeomorphic to the Euclidean closed $2$-disk. -/
noncomputable def greyTriangle1HomeomorphDisk :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ greyTriangle1Set :=
  triangleEmbedHomeomorphDisk greyTriangle1Embed (by decide) (by decide) (by decide)
    (by decide : greyTriangle1 ⊆ {.orig 4, .orig 1, .orig 7, .orig 8})

/-- The second grey triangle `{3, 6, 8}` is homeomorphic to the Euclidean closed $2$-disk. -/
noncomputable def greyTriangle2HomeomorphDisk :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ greyTriangle2Set :=
  triangleEmbedHomeomorphDisk greyTriangle2Embed (by decide) (by decide) (by decide)
    (by decide : greyTriangle2 ⊆ {.orig 2, .orig 5, .orig 7, .orig 8})

/-! ### Section 2: Join structure of $B_{14}'$ and $3$-ball homeomorphism -/

/-- The $3$-edge path $5\text{--}2\text{--}3\text{--}6$ (`orig 4 - orig 1 - orig 2 - orig 5`). -/
def b14Path : PreAbstractSimplicialComplex CP2SubdivVertex :=
  ofFacetsFinset {{.orig 4, .orig 1}, {.orig 1, .orig 2}, {.orig 2, .orig 5}}

/-- The segment $8\text{--}9$ (`orig 7 - orig 8`). -/
def b14Segment : PreAbstractSimplicialComplex CP2SubdivVertex :=
  ofFacetsFinset {{.orig 7, .orig 8}}

/-- Combinatorial join characterization: $B_{14}'$ is the join of the $3$-edge path
$5\text{--}2\text{--}3\text{--}6$ with the segment $8\text{--}9$. -/
theorem B14Prime_eq_join_faces (σ : Finset CP2SubdivVertex) :
    σ ∈ B14Prime ↔ σ.Nonempty ∧
      (σ ∈ b14Path ∨ σ ∈ b14Segment ∨ ∃ σ₁ ∈ b14Path, ∃ σ₂ ∈ b14Segment, σ = σ₁ ∪ σ₂) := by
  rw [b14Prime_eq, b14Path, b14Segment]
  simp only [mem_ofFacetsFinset_iff, b14PrimeFacetsLocal, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hσne, τ, hτ, hστ⟩; refine ⟨hσne, ?_⟩
    set σ₁ := σ ∩ {.orig 4, .orig 1, .orig 2, .orig 5}; set σ₂ := σ ∩ {.orig 7, .orig 8}
    have hunion : σ = σ₁ ∪ σ₂ := by
      ext v; simp only [σ₁, σ₂, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hv => by have hvτ := hστ hv; rcases hτ with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvτ <;> tauto,
        by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    have hedge {a b : CP2SubdivVertex} (hsub : τ ⊆ {a, b, .orig 7, .orig 8}) :
        σ₁ ⊆ {a, b} := fun v hv => by
      have h2 := (Finset.mem_inter.mp hv).2; have ht := hsub (hστ (Finset.mem_inter.mp hv).1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ht ⊢
      rcases ht with rfl | rfl | rfl | rfl <;> simp at h2 ⊢
    by_cases h1 : σ₁.Nonempty
    · have hp : σ₁.Nonempty ∧ ∃ τ, (τ = {.orig 4, .orig 1} ∨ τ = {.orig 1, .orig 2} ∨
          τ = {.orig 2, .orig 5}) ∧ σ₁ ⊆ τ := ⟨h1, by
        rcases hτ with rfl | rfl | rfl
        · exact ⟨{.orig 4, .orig 1}, Or.inl rfl, hedge (by decide)⟩
        · exact ⟨{.orig 1, .orig 2}, Or.inr (Or.inl rfl), hedge (by decide)⟩
        · exact ⟨{.orig 2, .orig 5}, Or.inr (Or.inr rfl), hedge (by decide)⟩⟩
      by_cases h2 : σ₂.Nonempty
      · exact Or.inr (Or.inr ⟨σ₁, hp, σ₂, ⟨h2, {.orig 7, .orig 8}, rfl,
          Finset.inter_subset_right⟩, hunion⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at h2; rw [hunion, h2, Finset.union_empty]
        exact Or.inl hp
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have hσ2 : σ = σ₂ := by rw [hunion, h1, Finset.empty_union]
      rw [hσ2] at hσne ⊢
      exact Or.inr (Or.inl ⟨hσne, {.orig 7, .orig 8}, rfl, Finset.inter_subset_right⟩)
  · rintro ⟨hσne, ⟨_, e, he, hσe⟩ | ⟨_, e, rfl, hσe⟩ |
      ⟨σ₁, ⟨_, e₁, he₁, h1⟩, σ₂, ⟨_, e₂, rfl, h2⟩, rfl⟩⟩
    · rcases he with rfl | rfl | rfl
      · exact ⟨hσne, {.orig 4, .orig 1, .orig 7, .orig 8}, Or.inl rfl, hσe.trans (by decide)⟩
      · exact ⟨hσne, {.orig 1, .orig 2, .orig 7, .orig 8}, Or.inr (Or.inl rfl),
          hσe.trans (by decide)⟩
      · exact ⟨hσne, {.orig 2, .orig 5, .orig 7, .orig 8}, Or.inr (Or.inr rfl),
          hσe.trans (by decide)⟩
    · exact ⟨hσne, {.orig 4, .orig 1, .orig 7, .orig 8}, Or.inl rfl, hσe.trans (by decide)⟩
    · rcases he₁ with rfl | rfl | rfl
      · exact ⟨hσne, {.orig 4, .orig 1, .orig 7, .orig 8}, Or.inl rfl,
          Finset.union_subset (h1.trans (by decide)) (h2.trans (by decide))⟩
      · exact ⟨hσne, {.orig 1, .orig 2, .orig 7, .orig 8}, Or.inr (Or.inl rfl),
          Finset.union_subset (h1.trans (by decide)) (h2.trans (by decide))⟩
      · exact ⟨hσne, {.orig 2, .orig 5, .orig 7, .orig 8}, Or.inr (Or.inr rfl),
          Finset.union_subset (h1.trans (by decide)) (h2.trans (by decide))⟩

/-- Vertex embedding $(0, 1, 2, 3, 4, 5) \mapsto (5, 9, 2, 8, 6, 3)$ of the $6$ vertices of
$B_{14}'$. -/
def octVertexEmbed : Fin 6 ↪ CP2SubdivVertex where
  toFun := ![.orig 4, .orig 8, .orig 1, .orig 7, .orig 5, .orig 2]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl

@[simp, grind =] theorem octVertexEmbed_apply (i : Fin 6) :
    octVertexEmbed i = ![.orig 4, .orig 8, .orig 1, .orig 7, .orig 5, .orig 2] i := rfl

/-- Initial $3$-simplex `{0, 4, 3, 1}` before stellar subdivisions forming $B_{14}'$. -/
def b14PrimeFin0 : PreAbstractSimplicialComplex (Fin 6) :=
  PreAbstractSimplicialComplex.simplex {0, 4, 3, 1}
/-- First stellar subdivision of `b14PrimeFin0` along edge `{0, 4}` at vertex `2`. -/
def b14PrimeFin1 : PreAbstractSimplicialComplex (Fin 6) := b14PrimeFin0.stellarSubdivision {0, 4} 2
/-- Second stellar subdivision of `b14PrimeFin1` along edge `{2, 4}` at vertex `5`. -/
def b14PrimeFin2 : PreAbstractSimplicialComplex (Fin 6) := b14PrimeFin1.stellarSubdivision {2, 4} 5

lemma b14PrimeFin2_map_eq : b14PrimeFin2.map octVertexEmbed = B14Prime := by
  have hfin : b14PrimeFin2 = ofFacetsFinset { {0, 2, 3, 1}, {2, 5, 3, 1}, {5, 4, 3, 1} } := by
    refine SetLike.ext fun τ => ?_
    simp only [b14PrimeFin2, b14PrimeFin1, b14PrimeFin0,
      PreAbstractSimplicialComplex.mem_stellarSubdivision_iff,
      PreAbstractSimplicialComplex.mem_simplex, mem_ofFacetsFinset_iff]
    revert τ; decide
  rw [hfin, map_ofFacetsFinset, b14Prime_eq]; exact congrArg ofFacetsFinset (by decide)

/-- Vertex embedding $(0, 1, 2, 3) \mapsto (0, 4, 3, 1)$ of the base $3$-simplex of $B_{14}'$. -/
def b14PrimeBaseEmbed : Fin 4 ↪ Fin 6 where
  toFun := ![0, 4, 3, 1]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl

/-- $B_{14}'$ is homeomorphic to the Euclidean closed $3$-ball. -/
noncomputable def b14PrimeHomeomorphBall :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B14PrimeSet :=
  let A := (⊤ : AbstractSimplicialComplex (Fin 6))
  have hle (P : PreAbstractSimplicialComplex (Fin 6)) : P ≤ A.toPreAbstractSimplicialComplex :=
    fun _ hτ => AbstractSimplicialComplex.mem_top_iff.mpr (P.isRelLowerSet_faces.prop_of_mem hτ)
  have h0 : ({0, 4} : Finset (Fin 6)) ∈ b14PrimeFin0 := by
    rw [b14PrimeFin0, PreAbstractSimplicialComplex.mem_simplex]; decide
  have h0n : ({2} : Finset (Fin 6)) ∉ b14PrimeFin0 := by
    rw [b14PrimeFin0, PreAbstractSimplicialComplex.mem_simplex]; decide
  have h1 : ({2, 4} : Finset (Fin 6)) ∈ b14PrimeFin1 := by
    rw [b14PrimeFin1, PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]; right
    exact ⟨by decide, by decide,
      by rw [b14PrimeFin0, PreAbstractSimplicialComplex.mem_simplex]; decide⟩
  have h1n : ({5} : Finset (Fin 6)) ∉ b14PrimeFin1 := by
    rw [b14PrimeFin1, PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]
    rintro (⟨_, h, _⟩ | ⟨h, _⟩)
    · rw [b14PrimeFin0, PreAbstractSimplicialComplex.mem_simplex] at h; revert h; decide
    · revert h; decide
  let e1 := Classical.choose (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) h0 h0n (hle _) (hle _))
  let e2 := Classical.choose (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) h1 h1n (hle _) (hle _))
  have hset0 : {x : AbstractSimplicialComplex.Realization A |
      x.1.support ⊆ Finset.univ.image b14PrimeBaseEmbed} =
      {x : AbstractSimplicialComplex.Realization A | x.1.support ∈ b14PrimeFin0} := by
    ext x; simp only [Set.mem_ofPred_eq, b14PrimeFin0, PreAbstractSimplicialComplex.mem_simplex]
    have hne := A.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem A x)
    have hmap : Finset.univ.image b14PrimeBaseEmbed = ({0, 4, 3, 1} : Finset (Fin 6)) := by decide
    rw [hmap]; exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
  have hset2 : {y : AbstractSimplicialComplex.Realization cp2NineSubdiv |
      y.1.support ∈ b14PrimeFin2.map octVertexEmbed} = B14PrimeSet := by
    ext x; simp only [Set.mem_ofPred_eq, b14PrimeFin2_map_eq, mem_B14PrimeSet_iff]
  let hbase := ((AbstractSimplicialComplex.realizationTopHomeomorphFace A b14PrimeBaseEmbed
    (AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).trans
    (Homeomorph.setCongr hset0)).symm.trans
    (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall 3)
  let hrel := (b14PrimeFin2.relabelingHomeomorph octVertexEmbed (hle _)
    (b14PrimeFin2_map_eq ▸ b14Prime_le_cp2NineSubdiv)).trans (Homeomorph.setCongr hset2)
  hbase.symm.trans (e1.symm.trans (e2.symm.trans hrel))

/-- Existence form: $B_{14}'$ is homeomorphic to the Euclidean closed $3$-ball. -/
theorem nonempty_b14PrimeHomeomorphBall :
    Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B14PrimeSet) :=
  ⟨b14PrimeHomeomorphBall⟩

/-! ### Section 3: Cone structure of $B_{14}''$ over $L_{14}$ and $3$-ball homeomorphism -/

/-- Vertex embedding $(0, 1, 2, 3, 4, 5, 6) \mapsto ([147], 2, 6, 8, 3, 5, 9)$ of the $7$ vertices
of the link $L_{14}$. -/
def l14VertexEmbed : Fin 7 ↪ CP2SubdivVertex where
  toFun := ![.center147, .orig 1, .orig 5, .orig 7, .orig 2, .orig 4, .orig 8]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl

@[simp, grind =] theorem l14VertexEmbed_apply (i : Fin 7) :
    l14VertexEmbed i = ![.center147, .orig 1, .orig 5, .orig 7, .orig 2, .orig 4, .orig 8] i := rfl

/-- The $10$ triangles of the link $L_{14}$ indexed on `Fin 7`. -/
def l14Triangles7 : Finset (Finset (Fin 7)) :=
  { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {0, 6, 1},
    {1, 6, 5}, {1, 5, 2}, {2, 5, 4}, {4, 3, 2} }

theorem l14Triangles7_def : l14Triangles7 =
    { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {0, 6, 1},
      {1, 6, 5}, {1, 5, 2}, {2, 5, 4}, {4, 3, 2} } := rfl

/-- The $7$-vertex, $10$-triangle abstract simplicial complex $L_{14}$. -/
def l14Complex : AbstractSimplicialComplex (Fin 7) where
  faces := (ofFacetsFinset l14Triangles7).faces
  isRelLowerSet_faces := (ofFacetsFinset l14Triangles7).isRelLowerSet_faces
  singleton_mem i := by
    fin_cases i <;> first
      | exact ⟨Finset.singleton_nonempty _, {0, 1, 2}, by simp [l14Triangles7], by decide⟩
      | exact ⟨Finset.singleton_nonempty _, {0, 2, 3}, by simp [l14Triangles7], by decide⟩
      | exact ⟨Finset.singleton_nonempty _, {0, 3, 4}, by simp [l14Triangles7], by decide⟩
      | exact ⟨Finset.singleton_nonempty _, {0, 4, 5}, by simp [l14Triangles7], by decide⟩
      | exact ⟨Finset.singleton_nonempty _, {0, 5, 6}, by simp [l14Triangles7], by decide⟩

/-- The realized link $|L_{14}| \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def L14Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ ofFacetsFinset L14Triangles}

private lemma l14Complex_map_eq :
    l14Complex.toPreAbstractSimplicialComplex.map l14VertexEmbed = ofFacetsFinset L14Triangles := by
  change (ofFacetsFinset l14Triangles7).map l14VertexEmbed = ofFacetsFinset L14Triangles
  rw [map_ofFacetsFinset]; exact congrArg ofFacetsFinset (by decide)

/-- Initial boundary of $3$-simplex `{0, 1, 2, 5}` before stellar subdivisions forming $L_{14}$. -/
def l14Step0 : PreAbstractSimplicialComplex (Fin 7) :=
  PreAbstractSimplicialComplex.simplexBoundary {0, 1, 2, 5}
/-- First stellar subdivision of `l14Step0` along triangle `{0, 2, 5}` at vertex `4`. -/
def l14Step1 : PreAbstractSimplicialComplex (Fin 7) := l14Step0.stellarSubdivision {0, 2, 5} 4
/-- Second stellar subdivision of `l14Step1` along triangle `{0, 2, 4}` at vertex `3`. -/
def l14Step2 : PreAbstractSimplicialComplex (Fin 7) := l14Step1.stellarSubdivision {0, 2, 4} 3
/-- Third stellar subdivision of `l14Step2` along triangle `{0, 5, 1}` at vertex `6`. -/
def l14Step3 : PreAbstractSimplicialComplex (Fin 7) := l14Step2.stellarSubdivision {0, 5, 1} 6

private def ofBits7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Finset (Fin 7) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪ (if b2 then {2} else ∅) ∪
  (if b3 then {3} else ∅) ∪ (if b4 then {4} else ∅) ∪ (if b5 then {5} else ∅) ∪
  (if b6 then {6} else ∅)

private lemma eq_ofBits7 (σ : Finset (Fin 7)) :
    σ = ofBits7 (decide (0 ∈ σ)) (decide (1 ∈ σ)) (decide (2 ∈ σ))
      (decide (3 ∈ σ)) (decide (4 ∈ σ)) (decide (5 ∈ σ)) (decide (6 ∈ σ)) := by
  have h (j i : Fin 7) (p : Prop) [Decidable p] :
      i ∈ (if p then ({j} : Finset (Fin 7)) else ∅) ↔ p ∧ i = j := by
    split_ifs <;> simp [*]
  ext i; fin_cases i <;> simp [ofBits7, h]

private lemma forall_finset7_of_bits {f g : Finset (Fin 7) → Bool}
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      f (ofBits7 b0 b1 b2 b3 b4 b5 b6) = g (ofBits7 b0 b1 b2 b3 b4 b5 b6))
    (σ : Finset (Fin 7)) : f σ = g σ := by
  rw [eq_ofBits7 σ]; exact h _ _ _ _ _ _ _

private def memFacets7 (F : List (Finset (Fin 7))) (σ : Finset (Fin 7)) : Bool :=
  decide (σ ≠ ∅) && F.any (fun t => decide (σ ⊆ t))

private lemma mem_ofFacetsFinset_iff_memFacets7 {F : List (Finset (Fin 7))} (σ : Finset (Fin 7)) :
    σ ∈ ofFacetsFinset F.toFinset ↔ memFacets7 F σ = true := by
  simp [mem_ofFacetsFinset_iff, memFacets7, Finset.nonempty_iff_ne_empty]

private def memStellar7 (f : Finset (Fin 7) → Bool) (P : Finset (Fin 7)) (v : Fin 7)
    (σ : Finset (Fin 7)) : Bool :=
  (!decide (v ∈ σ) && f σ && !decide (P ⊆ σ)) ||
  (decide (v ∈ σ) && !decide (P ⊆ σ.erase v) && f (σ.erase v ∪ P))

private lemma mem_stellarSubdivision_iff_memStellar7 {K : PreAbstractSimplicialComplex (Fin 7)}
    {f : Finset (Fin 7) → Bool} (hf : ∀ σ, σ ∈ K ↔ f σ = true)
    (P : Finset (Fin 7)) (v : Fin 7) (σ : Finset (Fin 7)) :
    σ ∈ K.stellarSubdivision P v ↔ memStellar7 f P v σ = true := by
  simp only [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff, memStellar7, hf,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  tauto

private def l14Facets0L : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {0, 2, 5}, {0, 5, 1}, {1, 2, 5}]
private def l14Facets1L : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {0, 2, 4}, {2, 5, 4}, {0, 5, 4}]
private def l14Facets2L : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {2, 5, 4}, {0, 5, 4}, {0, 2, 3}, {2, 4, 3}, {0, 4, 3}]
private def l14Facets3L : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {0, 6, 1},
    {1, 6, 5}, {1, 5, 2}, {2, 5, 4}, {4, 3, 2}]

private lemma mem_l14Step0_iff (σ : Finset (Fin 7)) :
    σ ∈ l14Step0 ↔ memFacets7 l14Facets0L σ = true := by
  have h0 : σ ∈ l14Step0 ↔
      (decide (σ ≠ ∅) && decide (σ ⊂ ({0, 1, 2, 5} : Finset (Fin 7)))) = true := by
    simp [l14Step0, PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.nonempty_iff_ne_empty]
  rw [h0]
  exact iff_of_eq (congrArg (· = true) (forall_finset7_of_bits
    (f := fun τ => decide (τ ≠ ∅) && decide (τ ⊂ ({0, 1, 2, 5} : Finset (Fin 7))))
    (g := memFacets7 l14Facets0L) (by decide) σ))

private lemma mem_l14Step1_iff (σ : Finset (Fin 7)) :
    σ ∈ l14Step1 ↔ memFacets7 l14Facets1L σ = true := by
  rw [l14Step1, mem_stellarSubdivision_iff_memStellar7 mem_l14Step0_iff]
  exact iff_of_eq (congrArg (· = true) (forall_finset7_of_bits
    (f := memStellar7 (memFacets7 l14Facets0L) {0, 2, 5} 4)
    (g := memFacets7 l14Facets1L) (by decide) σ))

private lemma mem_l14Step2_iff (σ : Finset (Fin 7)) :
    σ ∈ l14Step2 ↔ memFacets7 l14Facets2L σ = true := by
  rw [l14Step2, mem_stellarSubdivision_iff_memStellar7 mem_l14Step1_iff]
  exact iff_of_eq (congrArg (· = true) (forall_finset7_of_bits
    (f := memStellar7 (memFacets7 l14Facets1L) {0, 2, 4} 3)
    (g := memFacets7 l14Facets2L) (by decide) σ))

private lemma mem_l14Step3_iff (σ : Finset (Fin 7)) :
    σ ∈ l14Step3 ↔ memFacets7 l14Facets3L σ = true := by
  rw [l14Step3, mem_stellarSubdivision_iff_memStellar7 mem_l14Step2_iff]
  exact iff_of_eq (congrArg (· = true) (forall_finset7_of_bits
    (f := memStellar7 (memFacets7 l14Facets2L) {0, 5, 1} 6)
    (g := memFacets7 l14Facets3L) (by decide) σ))

lemma l14Step0_eq : l14Step0 = ofFacetsFinset { {0, 1, 2}, {0, 2, 5}, {0, 5, 1}, {1, 2, 5} } := by
  have hF : ({ {0, 1, 2}, {0, 2, 5}, {0, 5, 1}, {1, 2, 5} } : Finset (Finset (Fin 7))) =
      l14Facets0L.toFinset := by decide
  rw [hF]; exact SetLike.ext fun τ => (mem_l14Step0_iff τ).trans
    (mem_ofFacetsFinset_iff_memFacets7 τ).symm

lemma l14Step1_eq : l14Step1 =
    ofFacetsFinset { {0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {0, 2, 4}, {2, 5, 4}, {0, 5, 4} } := by
  have hF : ({ {0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {0, 2, 4}, {2, 5, 4}, {0, 5, 4} } :
      Finset (Finset (Fin 7))) = l14Facets1L.toFinset := by decide
  rw [hF]; exact SetLike.ext fun τ => (mem_l14Step1_iff τ).trans
    (mem_ofFacetsFinset_iff_memFacets7 τ).symm

lemma l14Step2_eq : l14Step2 = ofFacetsFinset
    { {0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {2, 5, 4}, {0, 5, 4}, {0, 2, 3}, {2, 4, 3}, {0, 4, 3} } := by
  have hF : ({ {0, 1, 2}, {0, 5, 1}, {1, 2, 5}, {2, 5, 4}, {0, 5, 4},
      {0, 2, 3}, {2, 4, 3}, {0, 4, 3} } : Finset (Finset (Fin 7))) = l14Facets2L.toFinset := by
    decide
  rw [hF]; exact SetLike.ext fun τ => (mem_l14Step2_iff τ).trans
    (mem_ofFacetsFinset_iff_memFacets7 τ).symm

lemma l14Step3_eq : l14Step3 = l14Complex.toPreAbstractSimplicialComplex := by
  change l14Step3 = ofFacetsFinset l14Triangles7
  have hF : l14Triangles7 = l14Facets3L.toFinset := by decide
  rw [hF]; exact SetLike.ext fun τ => (mem_l14Step3_iff τ).trans
    (mem_ofFacetsFinset_iff_memFacets7 τ).symm

/-- The link $L_{14}$ of vertex `[14]` in $B_{14}''$ is homeomorphic to the $2$-sphere $S^2$. -/
noncomputable def l14RealizationHomeomorphSphere :
    AbstractSimplicialComplex.Realization l14Complex ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let A := (⊤ : AbstractSimplicialComplex (Fin 7))
  have hle (P : PreAbstractSimplicialComplex (Fin 7)) : P ≤ A.toPreAbstractSimplicialComplex :=
    fun _ hτ => AbstractSimplicialComplex.mem_top_iff.mpr (P.isRelLowerSet_faces.prop_of_mem hτ)
  have hs0 : ({0, 2, 5} : Finset (Fin 7)) ∈ l14Step0 := by
    rw [l14Step0_eq, mem_ofFacetsFinset_iff]; decide
  have hs0n : ({4} : Finset (Fin 7)) ∉ l14Step0 := by
    rw [l14Step0_eq, mem_ofFacetsFinset_iff]; decide
  have hs1 : ({0, 2, 4} : Finset (Fin 7)) ∈ l14Step1 := by
    rw [l14Step1_eq, mem_ofFacetsFinset_iff]; decide
  have hs1n : ({3} : Finset (Fin 7)) ∉ l14Step1 := by
    rw [l14Step1_eq, mem_ofFacetsFinset_iff]; decide
  have hs2 : ({0, 5, 1} : Finset (Fin 7)) ∈ l14Step2 := by
    rw [l14Step2_eq, mem_ofFacetsFinset_iff]; decide
  have hs2n : ({6} : Finset (Fin 7)) ∉ l14Step2 := by
    rw [l14Step2_eq, mem_ofFacetsFinset_iff]; decide
  let e1 := Classical.choose (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) hs0 hs0n (hle _) (hle _))
  let e2 := Classical.choose (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) hs1 hs1n (hle _) (hle _))
  let e3 := Classical.choose (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := A) hs2 hs2n (hle _) (hle _))
  let hsph := Classical.choice
    (PreAbstractSimplicialComplex.nonempty_homeomorph_simplexBoundary_sphere
      (A := A) (V := ({0, 1, 2, 5} : Finset (Fin 7))) (n := 2) (by decide) (hle _))
  have hmap3 : l14Complex.toPreAbstractSimplicialComplex.map (Function.Embedding.refl (Fin 7)) =
      l14Step3 := SetLike.ext fun σ => by
    simp only [PreAbstractSimplicialComplex.mem_map_iff, Function.Embedding.coe_refl,
      Finset.image_id, exists_eq_right, l14Step3_eq]
  let hid := l14Complex.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.refl (Fin 7)) hmap3 rfl (hle _)
  hid.trans (e3.trans (e2.trans (e1.trans hsph)))

/-- Vertex embedding of the cone over `l14Complex` into `cp2NineSubdiv` with apex `[14]`. -/
def l14ConeEmbed : Fin 7 ⊕ PUnit.{1} ↪ CP2SubdivVertex where
  toFun | Sum.inl i => l14VertexEmbed i | Sum.inr _ => .mid14
  inj' a b h := by
    cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl (l14VertexEmbed.injective h)
      | inr _ => fin_cases i <;> cases h
    | inr _ => cases b with | inl j => fin_cases j <;> cases h | inr _ => rfl

lemma cone_l14Complex_map_eq :
    (AbstractSimplicialComplex.cone l14Complex).toPreAbstractSimplicialComplex.map
      l14ConeEmbed = B14DoublePrime := by
  rw [AbstractSimplicialComplex.cone_toPreAbstractSimplicialComplex, B14DoublePrime_def]
  have hcone : PreAbstractSimplicialComplex.cone (ofFacetsFinset l14Triangles7) =
      ofFacetsFinset (l14Triangles7.image (fun t => t.disjSum {PUnit.unit})) := by
    refine SetLike.ext_iff.mpr fun σ => ?_
    simp only [PreAbstractSimplicialComplex.mem_cone_iff, mem_ofFacetsFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨hσne, hempty | ⟨_, t, ht, hsub⟩⟩
      · refine ⟨hσne, _, ⟨{0, 1, 2}, by simp [l14Triangles7], rfl⟩, fun w hw => ?_⟩
        cases w with
        | inl i => exfalso; have : i ∈ σ.toLeft := Finset.mem_toLeft.mpr hw
                   rw [hempty] at this; exact Finset.notMem_empty i this
        | inr u => cases u; simp [Finset.disjSum]
      · refine ⟨hσne, _, ⟨t, ht, rfl⟩, fun w hw => ?_⟩
        cases w with
        | inl i => exact Finset.inl_mem_disjSum.mpr (hsub (Finset.mem_toLeft.mpr hw))
        | inr u => cases u; simp [Finset.disjSum]
    · rintro ⟨hσne, _, ⟨t, ht, rfl⟩, hsub⟩; refine ⟨hσne, ?_⟩
      by_cases hemp : σ.toLeft = ∅
      · exact Or.inl hemp
      · right; refine ⟨Finset.nonempty_iff_ne_empty.mpr hemp, t, ht, fun i hi => ?_⟩
        simpa using hsub (Finset.mem_toLeft.mp hi)
  have hbase : l14Complex.toPreAbstractSimplicialComplex = ofFacetsFinset l14Triangles7 := rfl
  rw [hbase, hcone, map_ofFacetsFinset]; exact congrArg ofFacetsFinset (by decide)

/-- Homeomorphism from the realization of `cone l14Complex` onto $B_{14}''$. -/
noncomputable def coneRealizationHomeomorphB14DoublePrime :
    AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) ≃ₜ
      B14DoublePrimeSet :=
  ((AbstractSimplicialComplex.cone
    l14Complex).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      l14ConeEmbed cone_l14Complex_map_eq rfl b14DoublePrime_le_cp2NineSubdiv).trans
    (Homeomorph.setCongr (rfl : {x | x.1.support ∈ B14DoublePrime} = B14DoublePrimeSet))

lemma coneRealizationHomeomorphB14DoublePrime_val
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex)) :
    (coneRealizationHomeomorphB14DoublePrime z).1.1 =
      Finsupp.mapDomain l14ConeEmbed z.1 := by
  change (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (AbstractSimplicialComplex.cone l14Complex).toPreAbstractSimplicialComplex
    l14ConeEmbed cone_l14Complex_map_eq rfl b14DoublePrime_le_cp2NineSubdiv
    z : AbstractSimplicialComplex.Realization cp2NineSubdiv).1 = _
  exact PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ z

/-- Homeomorphism identifying the geometric link of the cone apex with $|L_{14}|$. -/
noncomputable def linkConeHomeomorphL14 :
    AbstractSimplicialComplex.geometricLink
        (AbstractSimplicialComplex.cone l14Complex) (Sum.inr PUnit.unit) ≃ₜ
      AbstractSimplicialComplex.Realization l14Complex := by
  have hlink : PreAbstractSimplicialComplex.link
      (AbstractSimplicialComplex.cone l14Complex).toPreAbstractSimplicialComplex
      {Sum.inr PUnit.unit} =
      l14Complex.toPreAbstractSimplicialComplex.map
        (Function.Embedding.inl (α := Fin 7) (β := PUnit.{1})) := by
    refine SetLike.ext_iff.mpr fun σ => ?_; rw [PreAbstractSimplicialComplex.mem_link_nonempty]
    simp only [Finset.disjoint_singleton_right, Finset.union_singleton,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_cone_iff, PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨hσne, hnot, _, hempty | hleft⟩
      · exfalso; obtain ⟨w, hw⟩ := hσne; cases w with
        | inl i => have : i ∈ (insert (Sum.inr PUnit.unit) σ).toLeft :=
                     Finset.mem_toLeft.mpr (Finset.mem_insert_of_mem hw)
                   rw [hempty] at this; exact Finset.notMem_empty i this
        | inr u => cases u; exact hnot hw
      · have htoLeft : (insert (Sum.inr PUnit.unit) σ).toLeft = σ.toLeft := by
          ext i; simp [Finset.mem_toLeft]
        rw [htoLeft] at hleft; refine ⟨σ.toLeft, hleft, ?_⟩
        ext w; cases w with | inl i => simp [Finset.mem_toLeft] | inr u => cases u; simp [hnot]
    · rintro ⟨s, hs, rfl⟩
      have htoLeft : (insert (Sum.inr PUnit.unit)
          (s.image (Function.Embedding.inl (α := Fin 7) (β := PUnit.{1})))).toLeft = s := by
        ext i; simp [Finset.mem_toLeft]
      have hsne : s.Nonempty := l14Complex.isRelLowerSet_faces.prop_of_mem hs
      have hsub : ∃ τ ∈ l14Triangles7, s ⊆ τ := ((mem_ofFacetsFinset_iff).mp hs).2
      rw [htoLeft]
      exact ⟨Finset.Nonempty.image hsne _, by simp, Finset.insert_nonempty _ _, Or.inr ⟨hsne, hsub⟩⟩
  have hset :
      {y : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) |
        y.1.support ∈ l14Complex.toPreAbstractSimplicialComplex.map
          (Function.Embedding.inl (α := Fin 7) (β := PUnit.{1}))} =
      AbstractSimplicialComplex.geometricLink
        (AbstractSimplicialComplex.cone l14Complex) (Sum.inr PUnit.unit) := by
    ext x; rw [AbstractSimplicialComplex.mem_geometricLink_iff, hlink]; rfl
  exact ((l14Complex.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (Function.Embedding.inl (α := Fin 7) (β := PUnit.{1})) rfl rfl
      (fun _ h => by
        obtain ⟨s, hs, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
        rw [← Finset.map_eq_image, AbstractSimplicialComplex.cone_toPreAbstractSimplicialComplex]
        exact PreAbstractSimplicialComplex.map_inl_mem_cone_iff.mpr hs)).trans
    (Homeomorph.setCongr hset)).symm

/-- $B_{14}''$ is homeomorphic to the Euclidean closed $3$-ball. -/
noncomputable def b14DoublePrimeHomeomorphBall :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B14DoublePrimeSet :=
  have huniv : AbstractSimplicialComplex.closedStarRealization
      (AbstractSimplicialComplex.cone l14Complex) {Sum.inr PUnit.unit.{1}} = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true,
      AbstractSimplicialComplex.mem_closedStarRealization_iff, Finset.union_singleton]
    exact (AbstractSimplicialComplex.isCone_cone l14Complex).insert_mem
      (AbstractSimplicialComplex.support_mem _ x)
  have hcomp : IsCompact (AbstractSimplicialComplex.closedStarRealization
      (AbstractSimplicialComplex.cone l14Complex) {Sum.inr PUnit.unit.{1}}) := by
    rw [huniv]; exact isCompact_univ
  (AbstractSimplicialComplex.closedStarHomeomorphClosedBall hcomp
    (linkConeHomeomorphL14.trans l14RealizationHomeomorphSphere)).symm.trans
    ((Homeomorph.setCongr huniv).trans
      ((Homeomorph.Set.univ _).trans coneRealizationHomeomorphB14DoublePrime))

/-- Existence form: $B_{14}''$ is homeomorphic to the Euclidean closed $3$-ball. -/
theorem nonempty_b14DoublePrimeHomeomorphBall :
    Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B14DoublePrimeSet) :=
  ⟨b14DoublePrimeHomeomorphBall⟩

/-! ### Section 4: Orientation compatibility and Lemma 5.2 ($B_{14}$ is a solid torus) -/

/-- An oriented $2$-simplex represented by an ordered triple of vertices. -/
abbrev OrderedSimplex2 := CP2SubdivVertex × CP2SubdivVertex × CP2SubdivVertex

/-- An oriented $3$-simplex represented by an ordered $4$-tuple of vertices. -/
abbrev OrderedSimplex3 :=
  CP2SubdivVertex × CP2SubdivVertex × CP2SubdivVertex × CP2SubdivVertex

/-- Simplicial boundary $1$-chain
$\partial[v_0, v_1, v_2] = [v_1, v_2] - [v_0, v_2] + [v_0, v_1]$. -/
def bdry2 (t : OrderedSimplex2) : List (ℤ × (CP2SubdivVertex × CP2SubdivVertex)) :=
  [(1, (t.2.1, t.2.2)), (-1, (t.1, t.2.2)), (1, (t.1, t.2.1))]

/-- Simplicial boundary $2$-chain
$\partial[v_0, v_1, v_2, v_3] =
  [v_1, v_2, v_3] - [v_0, v_2, v_3] + [v_0, v_1, v_3] - [v_0, v_1, v_2]$. -/
def bdry3 (τ : OrderedSimplex3) : List (ℤ × OrderedSimplex2) :=
  [(1, (τ.2.1, τ.2.2.1, τ.2.2.2)), (-1, (τ.1, τ.2.2.1, τ.2.2.2)),
   (1, (τ.1, τ.2.1, τ.2.2.2)), (-1, (τ.1, τ.2.1, τ.2.2.1))]

/-- Signed multiplicity of the oriented edge `(u, v)` in a simplicial $1$-chain. -/
def edgeCoeff (c : List (ℤ × (CP2SubdivVertex × CP2SubdivVertex)))
    (u v : CP2SubdivVertex) : ℤ :=
  (c.filterMap fun p =>
    if p.2 = (u, v) then some p.1
    else if p.2 = (v, u) then some (-p.1)
    else none).sum

/-- Signed multiplicity of the oriented triangle `(a, b, c)` in a simplicial $2$-chain. -/
def triCoeff (c : List (ℤ × OrderedSimplex2)) (a b d : CP2SubdivVertex) : ℤ :=
  (c.filterMap fun p =>
    if p.2 = (a, b, d) ∨ p.2 = (b, d, a) ∨ p.2 = (d, a, b) then some p.1
    else if p.2 = (b, a, d) ∨ p.2 = (a, d, b) ∨ p.2 = (d, b, a) then some (-p.1)
    else none).sum

/-- Coherently oriented $3$-chain of the three tetrahedra `5289`, `2389`, `3689` of $B_{14}'$. -/
def b14PrimeChain : List OrderedSimplex3 :=
  [(.orig 4, .orig 1, .orig 7, .orig 8),
   (.orig 1, .orig 2, .orig 7, .orig 8),
   (.orig 2, .orig 5, .orig 7, .orig 8)]

/-- Boundary $2$-chain $\partial B_{14}'$ of the three coherently oriented tetrahedra. -/
def b14PrimeBoundary : List (ℤ × OrderedSimplex2) :=
  b14PrimeChain.flatMap bdry3

/-- Coherently oriented fundamental $2$-cycle of the $2$-sphere link
$L_{14} = \partial B_{14}''$. -/
def l14Cycle : List (ℤ × OrderedSimplex2) :=
  [(1, (.center147, .orig 1, .orig 5)), (1, (.center147, .orig 5, .orig 7)),
   (1, (.center147, .orig 7, .orig 2)), (1, (.center147, .orig 2, .orig 4)),
   (1, (.center147, .orig 4, .orig 8)), (1, (.center147, .orig 8, .orig 1)),
   (1, (.orig 1, .orig 8, .orig 4)), (1, (.orig 1, .orig 4, .orig 5)),
   (1, (.orig 5, .orig 4, .orig 2)), (1, (.orig 5, .orig 2, .orig 7))]

/-- Boundary $1$-chain $\partial L_{14}$ of the fundamental $2$-cycle of $L_{14}$. -/
def l14Boundary : List (ℤ × (CP2SubdivVertex × CP2SubdivVertex)) :=
  l14Cycle.flatMap fun p => (bdry2 p.2).map fun q => (p.1 * q.1, q.2)

/-- Orientation compatibility on the two grey triangles:
1. the interior triangles `{2, 8, 9}` and `{3, 8, 9}` cancel in $\partial B_{14}'$;
2. every edge cancels in $\partial L_{14} = 0$, so `l14Cycle` is a genuine $2$-cycle on $L_{14}$;
3. $\partial B_{14}'$ and $L_{14} = \partial B_{14}''$ induce matching signs `(-1, -1)` on the
   two grey triangles `(2, 5, 9)` and `(3, 6, 8)`, so gluing $B_{14}'$ and $B_{14}''$ along
   both disks yields the orientable solid torus $S^1 \times D^2$ rather than a solid Klein
   bottle. -/
theorem b14Prime_b14DoublePrime_orientation_compatible :
    triCoeff b14PrimeBoundary (.orig 1) (.orig 7) (.orig 8) = 0 ∧
    triCoeff b14PrimeBoundary (.orig 2) (.orig 7) (.orig 8) = 0 ∧
    (∀ u v : CP2SubdivVertex, edgeCoeff l14Boundary u v = 0) ∧
    triCoeff b14PrimeBoundary (.orig 1) (.orig 4) (.orig 8) = -1 ∧
    triCoeff l14Cycle (.orig 1) (.orig 4) (.orig 8) = -1 ∧
    triCoeff b14PrimeBoundary (.orig 2) (.orig 5) (.orig 7) = -1 ∧
    triCoeff l14Cycle (.orig 2) (.orig 5) (.orig 7) = -1 := by
  refine ⟨by decide, by decide, fun u v => ?_, by decide, by decide, by decide, by decide⟩
  cases u with
  | orig i =>
    cases v with
    | orig j => fin_cases i <;> fin_cases j <;> decide
    | mid14 | mid17 | mid47 | center147 => fin_cases i <;> decide
  | mid14 | mid17 | mid47 | center147 =>
    cases v with
    | orig j => fin_cases j <;> decide
    | mid14 | mid17 | mid47 | center147 => decide

/-- Coordinate model $\mathbb{R}^3$ for the triangular prism realization. -/
abbrev R3 := ℝ × ℝ × ℝ

/-- Primitive cube root of unity $\omega_3 = (-1 + i\sqrt{3})/2$. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
/-- Conjugate cube root of unity $\omega_3^2 = (-1 - i\sqrt{3})/2$. -/
noncomputable def omega3Sq : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

theorem omega3_def : omega3 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma omega3_mul_omega3Sq : omega3 * omega3Sq = 1 := by
  apply Complex.ext <;> simp [omega3, omega3Sq] <;> nlinarith [sq_sqrt3]
private lemma omega3Sq_mul_omega3Sq : omega3Sq * omega3Sq = omega3 := by
  apply Complex.ext <;> simp [omega3, omega3Sq] <;> nlinarith [sq_sqrt3]

lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk]; simp only [omega3]
  rw [show (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 by
    nlinarith [sq_sqrt3], Real.sqrt_one]

private lemma norm_omega3Sq : ‖omega3Sq‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk]; simp only [omega3Sq]
  rw [show (-1 / 2 : ℝ) * (-1 / 2) + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) = 1 by
    nlinarith [sq_sqrt3], Real.sqrt_one]

/-- Minkowski gauge of the equilateral triangle with vertices $1, \omega_3, \omega_3^2$. -/
noncomputable def triGauge (z : ℂ) : ℝ :=
  max (-2 * z.re) (max (-2 * (omega3Sq * z).re) (-2 * (omega3 * z).re))

private lemma triGauge_bounds (z : ℂ) : ‖z‖ ≤ triGauge z ∧ triGauge z ≤ 2 * ‖z‖ := by
  set a := -2 * z.re; set b := -2 * (omega3Sq * z).re; set c := -2 * (omega3 * z).re
  set M := triGauge z
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcM : c ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have habc : a + b + c = 0 := by simp [a, b, c, omega3, omega3Sq]; ring
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ M ^ 2 := by
    have hb : b = z.re - Real.sqrt 3 * z.im := by simp [b, omega3Sq]; ring
    have h6 : 6 * (z.re ^ 2 + z.im ^ 2) = 2 * (a ^ 2 + a * b + b ^ 2) := by nlinarith [sq_sqrt3]
    have hf1 : 0 ≤ (M - a) * (M + a + b) := mul_nonneg (by linarith) (by linarith)
    have hf2 : 0 ≤ (M - b) * (2 * M + b) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hM0 : 0 ≤ M := by linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg M]
  refine ⟨?_, max_le ?_ (max_le ?_ ?_)⟩
  · rw [Complex.norm_def, Complex.normSq_apply]; exact Real.sqrt_le_iff.mpr ⟨hM0, by nlinarith⟩
  · linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  · have hr := (abs_le.mp (Complex.abs_re_le_norm (omega3Sq * z))).1
    rw [norm_mul, norm_omega3Sq, one_mul] at hr; linarith
  · have hr := (abs_le.mp (Complex.abs_re_le_norm (omega3 * z))).1
    rw [norm_mul, norm_omega3, one_mul] at hr; linarith

private lemma triGauge_nonneg (z : ℂ) : 0 ≤ triGauge z :=
  le_trans (norm_nonneg z) (triGauge_bounds z).1

private lemma triGauge_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    triGauge (r • z) = r * triGauge z := by
  simp only [triGauge, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, zero_mul, sub_zero, add_zero]
  rw [show -2 * (r * z.re) = r * (-2 * z.re) by ring,
    show -2 * (omega3Sq.re * (r * z.re) - omega3Sq.im * (r * z.im)) =
      r * (-2 * (omega3Sq.re * z.re - omega3Sq.im * z.im)) by ring,
    show -2 * (omega3.re * (r * z.re) - omega3.im * (r * z.im)) =
      r * (-2 * (omega3.re * z.re - omega3.im * z.im)) by ring,
    ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]

private lemma triGauge_omega3Sq_mul (z : ℂ) : triGauge (omega3Sq * z) = triGauge z := by
  have h1 : omega3Sq * (omega3Sq * z) = omega3 * z := by rw [← mul_assoc, omega3Sq_mul_omega3Sq]
  have h2 : omega3 * (omega3Sq * z) = z := by rw [← mul_assoc, omega3_mul_omega3Sq, one_mul]
  simp only [triGauge, h1, h2]
  exact le_antisymm
    (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)))
    (max_le (le_trans (le_max_right _ _) (le_max_right _ _))
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))

/-- Affine map sending the standard $2$-simplex `delta2Set` onto the equilateral triangle. -/
noncomputable def delta2ToEqTri (p : ℝ × ℝ) : ℂ :=
  ⟨1 - 3 * (p.1 + p.2) / 2, Real.sqrt 3 / 2 * (p.1 - p.2)⟩
/-- Affine inverse map sending the equilateral triangle back to `delta2Set`. -/
noncomputable def eqTriToDelta2 (z : ℂ) : ℝ × ℝ :=
  ((1 - z.re) / 3 + z.im / Real.sqrt 3, (1 - z.re) / 3 - z.im / Real.sqrt 3)

private lemma eqTriToDelta2_left_inv (p : ℝ × ℝ) : eqTriToDelta2 (delta2ToEqTri p) = p := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext <;> simp [eqTriToDelta2, delta2ToEqTri] <;> field_simp <;> ring

private lemma delta2ToEqTri_right_inv (z : ℂ) : delta2ToEqTri (eqTriToDelta2 z) = z := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Complex.ext <;> simp [eqTriToDelta2, delta2ToEqTri] <;> field_simp <;> ring

private lemma delta2ToEqTri_omega3Sq (p : ℝ × ℝ) :
    omega3Sq * delta2ToEqTri p = delta2ToEqTri (p.2, 1 - p.1 - p.2) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3Sq, delta2ToEqTri]; ring_nf; rw [hs]; ring
  · simp [omega3Sq, delta2ToEqTri]; ring

private lemma omega3_mul_delta2ToEqTri (p : ℝ × ℝ) :
    omega3 * delta2ToEqTri p = delta2ToEqTri (1 - p.1 - p.2, p.1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, delta2ToEqTri]; ring_nf; rw [hs]; ring
  · simp [omega3, delta2ToEqTri]; ring

/-- Standard $2$-simplex $\{(u, v) \in \mathbb{R}^2 \mid u \ge 0, v \ge 0, u + v \le 1\}$. -/
def delta2Set : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
/-- Triangular prism $\Delta^2 \times [-1, 1] \subseteq \mathbb{R}^3$. -/
def prismSet : Set R3 :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.1 + q.2.1 ≤ 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 ≤ 1}

@[simp, grind =] theorem mem_prismSet_iff {q : R3} :
    q ∈ prismSet ↔ 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.1 + q.2.1 ≤ 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 := Iff.rfl

lemma mem_delta2Set_iff_triGauge (p : ℝ × ℝ) : p ∈ delta2Set ↔ triGauge (delta2ToEqTri p) ≤ 1 := by
  have h1 : -2 * (delta2ToEqTri p).re = 3 * (p.1 + p.2) - 2 := by simp [delta2ToEqTri]; ring
  have h2 : -2 * (omega3Sq * delta2ToEqTri p).re = 1 - 3 * p.1 := by
    rw [delta2ToEqTri_omega3Sq]; simp [delta2ToEqTri]; ring
  have h3 : -2 * (omega3 * delta2ToEqTri p).re = 1 - 3 * p.2 := by
    rw [omega3_mul_delta2ToEqTri]; simp [delta2ToEqTri]; ring
  simp only [delta2Set, Set.mem_ofPred_eq, triGauge, h1, h2, h3, max_le_iff]
  exact ⟨fun hp => ⟨by linarith, by linarith, by linarith⟩,
    fun hg => ⟨by linarith, by linarith, by linarith⟩⟩

/-- Radial rescaling from the closed unit complex disk to the equilateral triangle. -/
noncomputable def diskToTriRaw (w : ℂ) : ℂ := if w = 0 then 0 else (‖w‖ / triGauge w) • w
/-- Radial rescaling from the equilateral triangle to the closed unit complex disk. -/
noncomputable def triToDiskRaw (z : ℂ) : ℂ := if z = 0 then 0 else (triGauge z / ‖z‖) • z

private lemma triGauge_diskToTriRaw (w : ℂ) : triGauge (diskToTriRaw w) = ‖w‖ := by
  by_cases hw : w = 0
  · simp [diskToTriRaw, hw, triGauge]
  · have hg : 0 < triGauge w := lt_of_lt_of_le (norm_pos_iff.mpr hw) (triGauge_bounds w).1
    simp only [diskToTriRaw, eq_false hw, ↓reduceIte,
      triGauge_smul_nonneg (div_nonneg (norm_nonneg w) hg.le), div_mul_cancel₀ _ hg.ne']

private lemma norm_triToDiskRaw (z : ℂ) : ‖triToDiskRaw z‖ = triGauge z := by
  by_cases hz : z = 0
  · simp [triToDiskRaw, hz, triGauge]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [triToDiskRaw, eq_false hz, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg (div_nonneg (triGauge_nonneg z) hn.le), div_mul_cancel₀ _ hn.ne']

private lemma diskToTriRaw_left_inv (w : ℂ) : triToDiskRaw (diskToTriRaw w) = w := by
  by_cases hw : w = 0
  · simp [diskToTriRaw, triToDiskRaw, hw]
  · have hg : 0 < triGauge w := lt_of_lt_of_le (norm_pos_iff.mpr hw) (triGauge_bounds w).1
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hd0 : diskToTriRaw w ≠ 0 := by
      simp only [diskToTriRaw, eq_false hw, ↓reduceIte]
      exact smul_ne_zero (div_ne_zero hn.ne' hg.ne') hw
    have hnrm : ‖(‖w‖ / triGauge w) • w‖ = ‖w‖ / triGauge w * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hn.le hg.le)]
    simp only [triToDiskRaw, eq_false hd0, ↓reduceIte, triGauge_diskToTriRaw]
    simp only [diskToTriRaw, eq_false hw, ↓reduceIte, hnrm, smul_smul]
    rw [show ‖w‖ / (‖w‖ / triGauge w * ‖w‖) * (‖w‖ / triGauge w) = 1 by field_simp, one_smul]

private lemma triToDiskRaw_right_inv (z : ℂ) : diskToTriRaw (triToDiskRaw z) = z := by
  by_cases hz : z = 0
  · simp [diskToTriRaw, triToDiskRaw, hz]
  · have hg : 0 < triGauge z := lt_of_lt_of_le (norm_pos_iff.mpr hz) (triGauge_bounds z).1
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have ht0 : triToDiskRaw z ≠ 0 := by
      simp only [triToDiskRaw, eq_false hz, ↓reduceIte]
      exact smul_ne_zero (div_ne_zero hg.ne' hn.ne') hz
    have htg : triGauge ((triGauge z / ‖z‖) • z) = triGauge z / ‖z‖ * triGauge z :=
      triGauge_smul_nonneg (div_nonneg hg.le hn.le) z
    simp only [diskToTriRaw, eq_false ht0, ↓reduceIte, norm_triToDiskRaw]
    simp only [triToDiskRaw, eq_false hz, ↓reduceIte, htg, smul_smul]
    rw [show triGauge z / (triGauge z / ‖z‖ * triGauge z) * (triGauge z / ‖z‖) = 1 by field_simp,
      one_smul]

private lemma triGauge_omega3_mul (z : ℂ) : triGauge (omega3 * z) = triGauge z := by
  rw [show omega3 * z = omega3Sq * (omega3Sq * z) by rw [← mul_assoc, omega3Sq_mul_omega3Sq],
    triGauge_omega3Sq_mul, triGauge_omega3Sq_mul]

private lemma diskToTriRaw_omega3 (w : ℂ) :
    diskToTriRaw (omega3 * w) = omega3 * diskToTriRaw w := by
  by_cases hw : w = 0
  · simp [diskToTriRaw, hw]
  · have hw' : omega3 * w ≠ 0 :=
      mul_ne_zero (fun h => by have hn := norm_omega3; simp [h] at hn) hw
    simp only [diskToTriRaw, eq_false hw', eq_false hw, ↓reduceIte, norm_mul, norm_omega3,
      one_mul, triGauge_omega3_mul, Complex.real_smul]; ring

private lemma continuous_triGauge : Continuous triGauge :=
  (continuous_const.mul Complex.continuous_re).max
    ((continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id))).max
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id))))

private lemma continuous_radialRescale {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z, ‖if z = 0 then (0 : ℂ) else (f z / g z) • z‖ ≤ 2 * ‖z‖)
    (hg0 : ∀ z ≠ 0, g z ≠ 0) :
    Continuous (fun z : ℂ => if z = 0 then (0 : ℂ) else (f z / g z) • z) := by
  rw [continuous_iff_continuousAt]; intro z; by_cases hz : z = 0
  · subst hz
    have hc : Continuous (fun n : ℂ => (2 : ℝ) * ‖n‖) := continuous_const.mul continuous_norm
    have ht : Filter.Tendsto (fun u : ℂ => if u = 0 then (0 : ℂ) else (f u / g u) • u)
        (𝓝 0) (𝓝 0) := squeeze_zero_norm hfg (by simpa using hc.tendsto (0 : ℂ))
    rw [ContinuousAt]; simp only [↓reduceIte]; exact ht
  · exact ((hf.continuousAt.div₀ hg.continuousAt (hg0 z hz)).smul continuous_id.continuousAt).congr
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) fun u hu => by
        change (f u / g u) • u = if u = 0 then 0 else (f u / g u) • u
        simp only [eq_false hu, ↓reduceIte])

/-- Homeomorphism from the closed unit complex disk to the standard $2$-simplex `delta2Set`. -/
noncomputable def diskToDelta2 : Metric.closedBall (0 : ℂ) 1 ≃ₜ delta2Set where
  toFun w := ⟨eqTriToDelta2 (diskToTriRaw w.1), (mem_delta2Set_iff_triGauge _).mpr (by
    rw [delta2ToEqTri_right_inv, triGauge_diskToTriRaw]; exact mem_closedBall_zero_iff.mp w.2)⟩
  invFun p := ⟨triToDiskRaw (delta2ToEqTri p.1), mem_closedBall_zero_iff.mpr (by
    rw [norm_triToDiskRaw]; exact (mem_delta2Set_iff_triGauge p.1).mp p.2)⟩
  left_inv w := Subtype.ext (by dsimp only; rw [delta2ToEqTri_right_inv, diskToTriRaw_left_inv])
  right_inv p := Subtype.ext (by dsimp only; rw [triToDiskRaw_right_inv, eqTriToDelta2_left_inv])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc := continuous_radialRescale continuous_norm continuous_triGauge (fun u => by
      by_cases hu : u = 0
      · simp [hu]
      · have hg : 0 < triGauge u := lt_of_lt_of_le (norm_pos_iff.mpr hu) (triGauge_bounds u).1
        simp only [eq_false hu, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (div_nonneg (norm_nonneg u) hg.le)]
        have h1 : ‖u‖ / triGauge u * ‖u‖ ≤ 1 * ‖u‖ :=
          mul_le_mul_of_nonneg_right ((div_le_one hg).mpr (triGauge_bounds u).1) (norm_nonneg u)
        linarith [norm_nonneg u])
      (fun u hu => (lt_of_lt_of_le (norm_pos_iff.mpr hu) (triGauge_bounds u).1).ne')
    have heq : Continuous eqTriToDelta2 := by unfold eqTriToDelta2; fun_prop
    exact heq.comp (hc.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hc := continuous_radialRescale continuous_triGauge continuous_norm (fun u => by
      by_cases hu : u = 0
      · simp [hu]
      · simp only [eq_false hu, ↓reduceIte, norm_smul, Real.norm_of_nonneg (div_nonneg
          (triGauge_nonneg u) (norm_nonneg u)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
        exact (triGauge_bounds u).2) (fun _ hz => norm_ne_zero_iff.mpr hz)
    have hform : delta2ToEqTri = fun p : ℝ × ℝ =>
        (1 - 3 * (p.1 + p.2) / 2 : ℝ) + (Real.sqrt 3 / 2 * (p.1 - p.2) : ℝ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [delta2ToEqTri]
    have hdeq : Continuous delta2ToEqTri := by
      rw [hform]; exact (Complex.continuous_ofReal.comp (by fun_prop)).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
    exact hc.comp (hdeq.comp continuous_subtype_val)

lemma diskToDelta2_omega3 (w : Metric.closedBall (0 : ℂ) 1) :
    (diskToDelta2 ⟨omega3 * w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_mul, norm_omega3, one_mul]; exact mem_closedBall_zero_iff.mp w.2)⟩).1 =
    (1 - (diskToDelta2 w).1.1 - (diskToDelta2 w).1.2, (diskToDelta2 w).1.1) := by
  change eqTriToDelta2 (diskToTriRaw (omega3 * w.1)) = _
  rw [diskToTriRaw_omega3, ← delta2ToEqTri_right_inv (diskToTriRaw w.1),
    omega3_mul_delta2ToEqTri, eqTriToDelta2_left_inv]; rfl

lemma diskToDelta2_sphere_iff (w : Metric.closedBall (0 : ℂ) 1) :
    (w : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ↔
      (diskToDelta2 w).1.1 = 0 ∨ (diskToDelta2 w).1.2 = 0 ∨
        (diskToDelta2 w).1.1 + (diskToDelta2 w).1.2 = 1 := by
  obtain ⟨hu0, hv0, huv1⟩ := (diskToDelta2 w).2
  have hg : triGauge (delta2ToEqTri (diskToDelta2 w).1) = ‖(w : ℂ)‖ := by
    change triGauge (delta2ToEqTri (eqTriToDelta2 (diskToTriRaw w.1))) = _
    rw [delta2ToEqTri_right_inv, triGauge_diskToTriRaw]
  have h1 : -2 * (delta2ToEqTri (diskToDelta2 w).1).re =
      3 * ((diskToDelta2 w).1.1 + (diskToDelta2 w).1.2) - 2 := by simp [delta2ToEqTri]; ring
  have h2 : -2 * (omega3Sq * delta2ToEqTri (diskToDelta2 w).1).re =
      1 - 3 * (diskToDelta2 w).1.1 := by rw [delta2ToEqTri_omega3Sq]; simp [delta2ToEqTri]; ring
  have h3 : -2 * (omega3 * delta2ToEqTri (diskToDelta2 w).1).re =
      1 - 3 * (diskToDelta2 w).1.2 := by
    rw [omega3_mul_delta2ToEqTri]; simp [delta2ToEqTri]; ring
  rw [mem_sphere_zero_iff_norm, ← hg]; simp only [triGauge, h1, h2, h3]
  constructor
  · intro hm
    rcases le_total (3 * ((diskToDelta2 w).1.1 + (diskToDelta2 w).1.2) - 2)
        (max (1 - 3 * (diskToDelta2 w).1.1) (1 - 3 * (diskToDelta2 w).1.2)) with hle | hle
    · rw [max_eq_right hle] at hm
      rcases le_total (1 - 3 * (diskToDelta2 w).1.1) (1 - 3 * (diskToDelta2 w).1.2) with hbc | hbc
      · rw [max_eq_right hbc] at hm; exact Or.inr (Or.inl (by linarith))
      · rw [max_eq_left hbc] at hm; exact Or.inl (by linarith)
    · rw [max_eq_left hle] at hm; exact Or.inr (Or.inr (by linarith))
  · rintro (h0 | h0 | h0)
    · have hmax : max (1 - 3 * (diskToDelta2 w).1.1) (1 - 3 * (diskToDelta2 w).1.2) = 1 := by
        rw [max_eq_left (by linarith)]; linarith
      rw [hmax]; exact max_eq_right (by linarith)
    · have hmax : max (1 - 3 * (diskToDelta2 w).1.1) (1 - 3 * (diskToDelta2 w).1.2) = 1 := by
        rw [max_eq_right (by linarith)]; linarith
      rw [hmax]; exact max_eq_right (by linarith)
    · have : max (1 - 3 * (diskToDelta2 w).1.1) (1 - 3 * (diskToDelta2 w).1.2) ≤ 1 :=
        max_le (by linarith) (by linarith)
      rw [max_eq_left (by linarith)]; linarith

lemma convex_prismSet : Convex ℝ prismSet := fun _ hx _ hy _ _ _ _ _ => by
  simp only [prismSet, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma isCompact_prismSet : IsCompact prismSet := by
  let h : R3 ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun q => ((q.1, q.2.1), q.2.2), invFun := fun r => (r.1.1, r.1.2, r.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hpre : h ⁻¹' (delta2Set ×ˢ Icc (-1 : ℝ) 1) = prismSet := by
    ext q; simp [h, prismSet, delta2Set, and_assoc]
  have hd : IsCompact delta2Set := IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
    (fun z hz => ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩, ⟨hz.2.1, by linarith [hz.1, hz.2.2]⟩⟩)
  rw [← hpre]; exact h.isCompact_preimage.mpr (hd.prod isCompact_Icc)

lemma center_mem_interior_prismSet :
    ((1 / 4 : ℝ), (1 / 4 : ℝ), (0 : ℝ)) ∈ interior prismSet := by
  refine mem_interior.mpr ⟨Ioo (1 / 8 : ℝ) (3 / 8) ×ˢ Ioo (1 / 8 : ℝ) (3 / 8) ×ˢ
    Ioo (-1 / 2 : ℝ) (1 / 2), fun q hq => ?_,
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), ⟨by norm_num, by norm_num, by norm_num⟩⟩
  simp only [Set.mem_prod, Set.mem_Ioo, prismSet, Set.mem_ofPred_eq] at hq ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma frontier_prismSet :
    frontier prismSet =
      {q ∈ prismSet | q.1 = 0 ∨ q.2.1 = 0 ∨ q.1 + q.2.1 = 1 ∨ q.2.2 = 1 ∨ q.2.2 = -1} := by
  rw [frontier, isCompact_prismSet.isClosed.closure_eq]
  ext q; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hq, hnot⟩ => ⟨hq, ?_⟩, fun ⟨hq, hbdry⟩ => ⟨hq, fun hint => ?_⟩⟩
  · by_contra hnone; push Not at hnone; obtain ⟨h1, h2, h3, h4, h5⟩ := hnone
    refine hnot (mem_interior.mpr ⟨{p : R3 | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 + p.2.1 < 1 ∧
      -1 < p.2.2 ∧ p.2.2 < 1}, fun p hp =>
        ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.le⟩, ?_,
      ⟨lt_of_le_of_ne hq.1 (Ne.symm h1), lt_of_le_of_ne hq.2.1 (Ne.symm h2),
        lt_of_le_of_ne hq.2.2.1 h3, lt_of_le_of_ne hq.2.2.2.1 (Ne.symm h5),
        lt_of_le_of_ne hq.2.2.2.2 h4⟩⟩)
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt (continuous_fst.add (continuous_fst.comp continuous_snd))
            continuous_const).inter
          ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
            (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))))
  · obtain ⟨U, hUsub, hUopen, hqU⟩ := mem_interior.mp hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen q hqU
    have hh : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have h0 : |0| < ε := by simpa using hε
    have hn : |-(ε / 2)| < ε := by rw [abs_neg]; exact hh
    have hd {a b c : ℝ} (ha : |a| < ε) (hb : |b| < ε) (hc : |c| < ε) :
        dist (q.1 + a, q.2.1 + b, q.2.2 + c) q < ε := by
      simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, max_lt_iff]; exact ⟨ha, hb, hc⟩
    have h1 := hUsub (hball (hd hn h0 h0)); have h2 := hUsub (hball (hd h0 hn h0))
    have h3 := hUsub (hball (hd hh h0 h0)); have h4 := hUsub (hball (hd h0 h0 hh))
    have h5 := hUsub (hball (hd h0 h0 hn))
    simp only [prismSet, Set.mem_ofPred_eq] at h1 h2 h3 h4 h5
    rcases hbdry with h | h | h | h | h <;> linarith

/-- Prism coordinates of the $6$ vertices of $B_{14}'$. -/
noncomputable def cOct : Fin 6 → R3 :=
  ![(0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, -1), (1, 0, -1), (0, 1, -1)]
/-- Piecewise linear map from $B_{14}'$ to `prismSet`. -/
noncomputable def b14PrimeToPrismRaw (x : B14PrimeSet) : R3 :=
  ∑ i : Fin 6, x.1.1 (octVertexEmbed i) • cOct i

/-- Barycentric weights on the $6$ vertices of $B_{14}'$ for a point of `prismSet`. -/
noncomputable def prismToB14PrimeWeights (q : R3) : Fin 6 → ℝ :=
  let u := q.1; let v := q.2.1; let s := (q.2.2 + 1) / 2
  if u + v ≤ s then ![s - u - v, u, v, 1 - s, 0, 0]
  else if u ≤ s then ![0, u, s - u, 1 - u - v, 0, u + v - s]
  else ![0, s, 0, 1 - u - v, u - s, v]

theorem cOct_def :
    cOct = ![(0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, -1), (1, 0, -1), (0, 1, -1)] := rfl

theorem b14PrimeToPrismRaw_def (x : B14PrimeSet) :
    b14PrimeToPrismRaw x = ∑ i : Fin 6, x.1.1 (octVertexEmbed i) • cOct i := rfl

theorem prismToB14PrimeWeights_def (q : R3) :
    prismToB14PrimeWeights q =
      let u := q.1; let v := q.2.1; let s := (q.2.2 + 1) / 2
      if u + v ≤ s then ![s - u - v, u, v, 1 - s, 0, 0]
      else if u ≤ s then ![0, u, s - u, 1 - u - v, 0, u + v - s]
      else ![0, s, 0, 1 - u - v, u - s, v] := rfl

lemma b14Prime_apply_eq_zero_of_notMem_range (x : B14PrimeSet)
    {v : CP2SubdivVertex} (hv : v ∉ Set.range octVertexEmbed) : x.1.1 v = 0 := by
  by_contra hne
  have hmem := x.2; rw [mem_B14PrimeSet_iff, b14Prime_eq, mem_ofFacetsFinset_iff] at hmem
  obtain ⟨_, τ, hτ, hsub⟩ := hmem
  have hvτ := hsub (Finsupp.mem_support_iff.mpr hne)
  simp only [b14PrimeFacetsLocal, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hvτ <;>
    rcases hvτ with rfl | rfl | rfl | rfl
  all_goals exact hv (by first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)

lemma b14Prime_support_oct (x : B14PrimeSet) :
    ∃ t ∈ ({ {0, 1, 2, 3}, {1, 2, 3, 5}, {1, 3, 4, 5} } : Finset (Finset (Fin 6))),
      (∀ i : Fin 6, i ∉ t → x.1.1 (octVertexEmbed i) = 0) ∧
      (∑ i : Fin 6, x.1.1 (octVertexEmbed i) = 1) := by
  have hsupp := x.2; rw [mem_B14PrimeSet_iff, b14Prime_eq, mem_ofFacetsFinset_iff] at hsupp
  obtain ⟨_, τ, hτ, hsub⟩ := hsupp
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
  have h0 (v : CP2SubdivVertex) (hv : v ∉ τ) : x.1.1 v = 0 := by
    by_contra hne; exact hv (hsub (Finsupp.mem_support_iff.mpr hne))
  have hs6 : ∑ i : Fin 6, x.1.1 (octVertexEmbed i) = x.1.1.sum (fun _ r => r) := by
    rw [← Finset.sum_image (fun a _ b _ h => octVertexEmbed.injective h)]
    refine (Finset.sum_subset (fun v hv => ?_)
      (fun _ _ hv => Finsupp.notMem_support_iff.mp hv)).symm
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hv (b14Prime_apply_eq_zero_of_notMem_range x fun ⟨i, hi⟩ =>
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
  simp only [b14PrimeFacetsLocal, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl
  · exact ⟨{0, 1, 2, 3}, by simp, fun i hi => h0 _ (by revert i hi; decide), hs6.trans hsum⟩
  · exact ⟨{1, 2, 3, 5}, by simp, fun i hi => h0 _ (by revert i hi; decide), hs6.trans hsum⟩
  · exact ⟨{1, 3, 4, 5}, by simp, fun i hi => h0 _ (by revert i hi; decide), hs6.trans hsum⟩

lemma b14PrimeToPrismRaw_mem (x : B14PrimeSet) : b14PrimeToPrismRaw x ∈ prismSet := by
  obtain ⟨_, _, hsum⟩ := b14Prime_support_oct x
  have hx0 (i : Fin 6) : 0 ≤ x.1.1 (octVertexEmbed i) :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 _
  rw [Fin.sum_univ_six] at hsum
  have h0 := hx0 0; have h1 := hx0 1; have h2 := hx0 2
  have h3 := hx0 3; have h4 := hx0 4; have h5 := hx0 5
  simp only [prismSet, Set.mem_ofPred_eq, b14PrimeToPrismRaw, Fin.sum_univ_six, cOct,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Fin.isValue, Matrix.cons_val]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma prismToB14PrimeWeights_left_inv (x : B14PrimeSet) (i : Fin 6) :
    prismToB14PrimeWeights (b14PrimeToPrismRaw x) i = x.1.1 (octVertexEmbed i) := by
  obtain ⟨t, ht, hxz, hsum⟩ := b14Prime_support_oct x
  have hx0 (j : Fin 6) : 0 ≤ x.1.1 (octVertexEmbed j) :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 _
  rw [Fin.sum_univ_six] at hsum
  let w : Fin 6 → ℝ := fun j => x.1.1 (octVertexEmbed j)
  change prismToB14PrimeWeights (∑ j : Fin 6, w j • cOct j) i = w i
  have h0 : 0 ≤ w 0 := hx0 0; have h1 : 0 ≤ w 1 := hx0 1; have h2 : 0 ≤ w 2 := hx0 2
  have h3 : 0 ≤ w 3 := hx0 3; have h4 : 0 ≤ w 4 := hx0 4; have h5 : 0 ≤ w 5 := hx0 5
  have hsum' : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 := hsum
  simp only [prismToB14PrimeWeights, Fin.sum_univ_six, cOct,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Fin.isValue, Matrix.cons_val]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · have ha : w 4 = 0 := hxz 4 (by decide); have hb : w 5 = 0 := hxz 5 (by decide)
    split_ifs <;> fin_cases i <;> simp <;> linarith
  · have ha : w 0 = 0 := hxz 0 (by decide); have hb : w 4 = 0 := hxz 4 (by decide)
    split_ifs <;> fin_cases i <;> simp <;> linarith
  · have ha : w 0 = 0 := hxz 0 (by decide); have hb : w 2 = 0 := hxz 2 (by decide)
    split_ifs <;> fin_cases i <;> simp <;> linarith

private lemma mkB14PrimeFromOct (w : Fin 6 → ℝ) (t : Finset (Fin 6))
    (ht : t ∈ ({ {0, 1, 2, 3}, {1, 2, 3, 5}, {1, 3, 4, 5} } : Finset (Finset (Fin 6))))
    (hw0 : ∀ i : Fin 6, 0 ≤ w i) (hsum : ∑ i : Fin 6, w i = 1)
    (hsupp : ∀ i : Fin 6, i ∉ t → w i = 0) :
    ∃ x : B14PrimeSet, (∀ i : Fin 6, x.1.1 (octVertexEmbed i) = w i) ∧
      b14PrimeToPrismRaw x = ∑ i : Fin 6, w i • cOct i := by
  classical
  let g : Fin 6 →₀ ℝ := Finsupp.onFinset Finset.univ w (fun _ _ => Finset.mem_univ _)
  let f : CP2SubdivVertex →₀ ℝ := Finsupp.mapDomain octVertexEmbed g
  have hgsum : g.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact hsum
  have hf_eq (i : Fin 6) : f (octVertexEmbed i) = w i := by
    dsimp only [f]
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single i
      (fun j _ hj => Finsupp.single_eq_of_ne (octVertexEmbed.injective.ne hj.symm))
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [g, Finsupp.onFinset_apply]
  have hsupp_in : f.support ∈ B14Prime := by
    have hne : f.support.Nonempty := by
      have hgne : g.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]; intro h0; rw [h0] at hgsum; simp at hgsum
      obtain ⟨i, hi⟩ := hgne
      exact ⟨octVertexEmbed i, Finsupp.mem_support_iff.mpr
        (by rw [hf_eq]; exact Finsupp.mem_support_iff.mp hi)⟩
    rw [b14Prime_eq, mem_ofFacetsFinset_iff]; refine ⟨hne, ?_⟩
    have hsub6 : f.support ⊆ t.image octVertexEmbed := by
      intro v hv; rw [Finsupp.mem_support_iff] at hv
      obtain ⟨i, rfl⟩ : ∃ i, octVertexEmbed i = v := by
        by_contra hno
        exact hv (Finsupp.mapDomain_of_notMem_range
          (f := octVertexEmbed) (a := v) g (fun ⟨i, hi⟩ => hno ⟨i, hi⟩))
      rw [hf_eq] at hv
      exact Finset.mem_image_of_mem _ (by by_contra hnt; exact hv (hsupp i hnt))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨{.orig 4, .orig 1, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal],
        hsub6.trans (by decide)⟩
    · exact ⟨{.orig 1, .orig 2, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal],
        hsub6.trans (by decide)⟩
    · exact ⟨{.orig 2, .orig 5, .orig 7, .orig 8}, by simp [b14PrimeFacetsLocal],
        hsub6.trans (by decide)⟩
  have hx_mem : f ∈ (AbstractSimplicialComplex.standardGeometricComplex cp2NineSubdiv).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨f.support, b14Prime_le_cp2NineSubdiv hsupp_in, ?_⟩
    simpa only [Finset.coe_image] using
      (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := f.support)).2
        ⟨fun v => by
          by_cases hv : v ∈ Set.range octVertexEmbed
          · obtain ⟨i, rfl⟩ := hv; rw [hf_eq]; exact hw0 i
          · exact le_of_eq
              (Finsupp.mapDomain_of_notMem_range (f := octVertexEmbed) (a := v) g hv).symm,
        by rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact hgsum,
        Finset.Subset.refl _⟩
  exact ⟨⟨⟨f, hx_mem⟩, hsupp_in⟩, hf_eq, by simp only [b14PrimeToPrismRaw, hf_eq]⟩

private lemma range_b14PrimeToPrismRaw : Set.range b14PrimeToPrismRaw = prismSet := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact b14PrimeToPrismRaw_mem x
  · intro q ⟨hu0, hv0, huv1, hz1, hz2⟩
    let w := prismToB14PrimeWeights q
    have hcases : ∃ t ∈ ({ {0, 1, 2, 3}, {1, 2, 3, 5}, {1, 3, 4, 5} } :
        Finset (Finset (Fin 6))),
        (∀ i : Fin 6, 0 ≤ w i) ∧ (∑ i : Fin 6, w i = 1) ∧
        (∀ i : Fin 6, i ∉ t → w i = 0) ∧ (∑ i : Fin 6, w i • cOct i = q) := by
      dsimp only [w, prismToB14PrimeWeights]; split_ifs with h1 h2
      · exact ⟨{0, 1, 2, 3}, by simp, fun i => by fin_cases i <;> simp <;> linarith,
          by simp [Fin.sum_univ_six]; ring, fun i hi => by fin_cases i <;> simp at hi ⊢,
          by ext <;> simp [Fin.sum_univ_six, cOct, Fin.isValue, Matrix.cons_val]; linarith⟩
      · exact ⟨{1, 2, 3, 5}, by simp, fun i => by fin_cases i <;> simp <;> linarith,
          by simp [Fin.sum_univ_six]; ring, fun i hi => by fin_cases i <;> simp at hi ⊢,
          by ext <;> simp [Fin.sum_univ_six, cOct, Fin.isValue, Matrix.cons_val]; linarith⟩
      · exact ⟨{1, 3, 4, 5}, by simp, fun i => by fin_cases i <;> simp <;> linarith,
          by simp [Fin.sum_univ_six]; ring, fun i hi => by fin_cases i <;> simp at hi ⊢,
          by ext <;> simp [Fin.sum_univ_six, cOct, Fin.isValue, Matrix.cons_val]; linarith⟩
    obtain ⟨t, ht, hw0, hsum, hsupp, hrec⟩ := hcases
    obtain ⟨x, _, hx⟩ := mkB14PrimeFromOct w t ht hw0 hsum hsupp
    exact ⟨x, hx.trans hrec⟩

/-- Homeomorphism from $B_{14}'$ to `prismSet`. -/
noncomputable def b14PrimeToPrism : B14PrimeSet ≃ₜ prismSet :=
  have : CompactSpace B14PrimeSet := isCompact_iff_compactSpace.mp isCompact_b14PrimeSet
  let hc : Continuous (fun x : B14PrimeSet =>
      (⟨b14PrimeToPrismRaw x, b14PrimeToPrismRaw_mem x⟩ : prismSet)) := by
    refine Continuous.subtype_mk ?_ _
    have hcoord (i : Fin 6) : Continuous (fun x : B14PrimeSet => x.1.1 (octVertexEmbed i)) :=
      (continuous_apply (octVertexEmbed i)).comp
        ((AbstractSimplicialComplex.continuous_realization_coe cp2NineSubdiv).comp
          continuous_subtype_val)
    unfold b14PrimeToPrismRaw; simp_rw [Fin.sum_univ_six]; fun_prop
  let hb : Function.Bijective (fun x : B14PrimeSet =>
      (⟨b14PrimeToPrismRaw x, b14PrimeToPrismRaw_mem x⟩ : prismSet)) :=
    ⟨fun x y h => Subtype.ext (Subtype.ext (Finsupp.ext fun v => by
        by_cases hv : v ∈ Set.range octVertexEmbed
        · obtain ⟨i, rfl⟩ := hv
          rw [← prismToB14PrimeWeights_left_inv x i, ← prismToB14PrimeWeights_left_inv y i]
          exact congrArg (fun p : prismSet => prismToB14PrimeWeights p.1 i) h
        · rw [b14Prime_apply_eq_zero_of_notMem_range x hv,
            b14Prime_apply_eq_zero_of_notMem_range y hv])),
     fun ⟨q, hq⟩ => by obtain ⟨x, rfl⟩ := range_b14PrimeToPrismRaw.symm ▸ hq; exact ⟨x, rfl⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc

/-- Homeomorphism from `prismSet` to $B_{14}'$. -/
noncomputable def prismToB14Prime : prismSet ≃ₜ B14PrimeSet := b14PrimeToPrism.symm

lemma prismToB14Prime_apply_oct (q : prismSet) (i : Fin 6) :
    (prismToB14Prime q).1.1 (octVertexEmbed i) = prismToB14PrimeWeights q.1 i := by
  have hq : b14PrimeToPrismRaw (prismToB14Prime q) = q.1 :=
    congrArg Subtype.val (b14PrimeToPrism.apply_symm_apply q)
  rw [← prismToB14PrimeWeights_left_inv (prismToB14Prime q) i, hq]


end Papers.arxiv_2205_00595.SolidTorus
