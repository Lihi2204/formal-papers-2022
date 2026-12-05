module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2208_14917.Multigraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Multigraph Coverings, Quotients, Crystals, and Crystal Lattices

Morphisms, automorphisms, coverings, and group quotients of symmetric directed multigraphs,
together with crystals, crystal lattices, rank of the translation group, and the $d$-dimensional
Euclidean crystal lattice $\mathbb{Z}^d$.

## Main declarations

- `Papers.arxiv_2208_14917.SymMultigraph.Hom`, `SymMultigraph.Aut`, `SymMultigraph.IsCovering`,
  `SymMultigraph.isLocallyFinite_iff_of_isCovering`.
- `Papers.arxiv_2208_14917.SymMultigraph.quotient`, `SymMultigraph.quotientProj`,
  `SymMultigraph.isCovering_quotientProj`, `SymMultigraph.isConnected_quotient`,
  `SymMultigraph.IsCrystal`.
- `Papers.arxiv_2208_14917.finrank_additive_eq_free_rank`,
  `Papers.arxiv_2208_14917.infinite_of_finrank_additive_pos`.
- `Papers.arxiv_2208_14917.CrystalLattice`, `CrystalLattice.dim`,
  `CrystalLattice.isLocallyFinite`, `CrystalLattice.isLocale`, `CrystalLattice.infinite_V`,
  `CrystalLattice.quotient_isConnected`, `CrystalLattice.isStrictlySymmetric`.
- `Papers.arxiv_2208_14917.euclideanMultigraph`, `edist_euclideanMultigraph`,
  `euclideanCrystalLattice`, `dim_euclideanCrystalLattice`.

## Source correspondence

- `\label{subsec: graphs}` (`arXiv:2208.14917v1`, Section 2.1): multigraph morphisms,
  automorphisms, coverings, `\label{prop: covering}` (`SymMultigraph.isCovering_quotientProj`),
  crystals (`SymMultigraph.IsCrystal`), crystal lattices (`CrystalLattice`), and Example 2.7(i)
  (`euclideanCrystalLattice`, `edist_euclideanMultigraph`, `dim_euclideanCrystalLattice`).
-/

@[expose] public section

universe u v w u' v'

namespace Papers.arxiv_2208_14917

namespace SymMultigraph

variable (X : SymMultigraph.{u, v})

/-! ### Morphisms and automorphisms -/

/-- A morphism of symmetric directed multigraphs compatible with origin, target, and inversion. -/
structure Hom (X : SymMultigraph.{u, v}) (Y : SymMultigraph.{u', v'}) where
  /-- The map on vertices. -/
  mapV : X.V → Y.V
  /-- The map on directed edges. -/
  mapE : X.E → Y.E
  /-- Compatibility with origin. -/
  map_o : ∀ e, Y.o (mapE e) = mapV (X.o e)
  /-- Compatibility with target. -/
  map_t : ∀ e, Y.t (mapE e) = mapV (X.t e)
  /-- Compatibility with inversion. -/
  map_inv : ∀ e, mapE (X.inv e) = Y.inv (mapE e)

namespace Hom
variable {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} {Z : SymMultigraph.{w, w}}

@[simp, grind =] theorem map_o_apply (u : X.Hom Y) (e : X.E) :
    Y.o (u.mapE e) = u.mapV (X.o e) := u.map_o e
@[simp, grind =] theorem map_t_apply (u : X.Hom Y) (e : X.E) :
    Y.t (u.mapE e) = u.mapV (X.t e) := u.map_t e
@[simp, grind =] theorem map_inv_apply (u : X.Hom Y) (e : X.E) :
    u.mapE (X.inv e) = Y.inv (u.mapE e) := u.map_inv e

@[ext] theorem ext {u v : X.Hom Y} (hV : ∀ x, u.mapV x = v.mapV x)
    (hE : ∀ e, u.mapE e = v.mapE e) : u = v := by
  cases u; cases v; congr 1
  · exact funext hV
  · exact funext hE

/-- The identity morphism on a multigraph. -/
def id (X : SymMultigraph.{u, v}) : X.Hom X where
  mapV x := x; mapE e := e; map_o _ := rfl; map_t _ := rfl; map_inv _ := rfl

@[simp, grind =] theorem id_mapV (x : X.V) : (Hom.id X).mapV x = x := rfl
@[simp, grind =] theorem id_mapE (e : X.E) : (Hom.id X).mapE e = e := rfl

/-- Composition of multigraph morphisms. -/
def comp (v : Y.Hom Z) (u : X.Hom Y) : X.Hom Z where
  mapV x := v.mapV (u.mapV x); mapE e := v.mapE (u.mapE e)
  map_o e := by simp
  map_t e := by simp
  map_inv e := by simp

@[simp, grind =] theorem comp_mapV (v : Y.Hom Z) (u : X.Hom Y) (x : X.V) :
    (v.comp u).mapV x = v.mapV (u.mapV x) := rfl
@[simp, grind =] theorem comp_mapE (v : Y.Hom Z) (u : X.Hom Y) (e : X.E) :
    (v.comp u).mapE e = v.mapE (u.mapE e) := rfl

/-- Push a path forward along a multigraph morphism. -/
def mapPath (u : X.Hom Y) : ∀ {x y : X.V}, X.Path x y → Y.Path (u.mapV x) (u.mapV y)
  | _, _, .nil => Path.nil
  | _, _, .cons e ho ht p => Path.cons (u.mapE e) (by simp [ho]) (by simp [ht]) (u.mapPath p)

@[simp, grind =] theorem length_mapPath (u : X.Hom Y) :
    ∀ {x y : X.V} (p : X.Path x y), (u.mapPath p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ p => congrArg (· + 1) (length_mapPath u p)

/-- Multigraph morphisms do not increase extended graph distance. -/
theorem edist_le (u : X.Hom Y) (x y : X.V) : Y.edist (u.mapV x) (u.mapV y) ≤ X.edist x y := by
  rw [edist_def]; exact le_iInf fun p ↦ length_mapPath u p ▸ edist_le_length (u.mapPath p)

end Hom

/-- An automorphism of a symmetric multigraph. -/
structure Aut (X : SymMultigraph.{u, v}) where
  /-- The vertex bijection. -/
  equivV : X.V ≃ X.V
  /-- The edge bijection. -/
  equivE : X.E ≃ X.E
  /-- Compatibility with origin. -/
  map_o : ∀ e, X.o (equivE e) = equivV (X.o e)
  /-- Compatibility with target. -/
  map_t : ∀ e, X.t (equivE e) = equivV (X.t e)
  /-- Compatibility with inversion. -/
  map_inv : ∀ e, equivE (X.inv e) = X.inv (equivE e)

namespace Aut
variable {X : SymMultigraph.{u, v}}

@[ext] theorem ext {φ ψ : X.Aut} (hV : ∀ x, φ.equivV x = ψ.equivV x)
    (hE : ∀ e, φ.equivE e = ψ.equivE e) : φ = ψ := by
  obtain ⟨φV, φE, _, _, _⟩ := φ; obtain ⟨ψV, ψE, _, _, _⟩ := ψ
  obtain rfl : φV = ψV := Equiv.ext hV; obtain rfl : φE = ψE := Equiv.ext hE; rfl

/-- Automorphisms of a symmetric multigraph form a group under composition. -/
instance : Group X.Aut where
  mul φ ψ :=
    { equivV := ψ.equivV.trans φ.equivV
      equivE := ψ.equivE.trans φ.equivE
      map_o e := by simp [φ.map_o, ψ.map_o]
      map_t e := by simp [φ.map_t, ψ.map_t]
      map_inv e := by simp [φ.map_inv, ψ.map_inv] }
  one :=
    { equivV := Equiv.refl _
      equivE := Equiv.refl _
      map_o _ := rfl
      map_t _ := rfl
      map_inv _ := rfl }
  inv φ :=
    { equivV := φ.equivV.symm
      equivE := φ.equivE.symm
      map_o e := by rw [Equiv.eq_symm_apply, ← φ.map_o, Equiv.apply_symm_apply]
      map_t e := by rw [Equiv.eq_symm_apply, ← φ.map_t, Equiv.apply_symm_apply]
      map_inv e := by rw [Equiv.symm_apply_eq, φ.map_inv, Equiv.apply_symm_apply] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := ext (fun x ↦ φ.equivV.symm_apply_apply x)
    (fun e ↦ φ.equivE.symm_apply_apply e)

/-- Automorphisms act on vertices. -/
instance instMulActionV : MulAction X.Aut X.V where
  smul φ x := φ.equivV x; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Automorphisms act on edges. -/
instance instMulActionE : MulAction X.Aut X.E where
  smul φ e := φ.equivE e; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Definitional action of an automorphism on a vertex. -/
theorem smul_vertex_def (φ : X.Aut) (x : X.V) : φ • x = φ.equivV x := rfl

/-- Definitional action of an automorphism on a directed edge. -/
theorem smul_edge_def (φ : X.Aut) (e : X.E) : φ • e = φ.equivE e := rfl

@[simp, grind =] theorem o_smul (φ : X.Aut) (e : X.E) : X.o (φ • e) = φ • X.o e := φ.map_o e
@[simp, grind =] theorem t_smul (φ : X.Aut) (e : X.E) : X.t (φ • e) = φ • X.t e := φ.map_t e
@[simp, grind =] theorem inv_smul (φ : X.Aut) (e : X.E) : X.inv (φ • e) = φ • X.inv e :=
  (φ.map_inv e).symm

/-- The underlying multigraph morphism of an automorphism. -/
def toHom (φ : X.Aut) : X.Hom X where
  mapV x := φ • x; mapE e := φ • e
  map_o := o_smul φ; map_t := t_smul φ; map_inv e := (inv_smul φ e).symm

@[simp, grind =] theorem toHom_mapV (φ : X.Aut) (x : X.V) : φ.toHom.mapV x = φ • x := rfl
@[simp, grind =] theorem toHom_mapE (φ : X.Aut) (e : X.E) : φ.toHom.mapE e = φ • e := rfl

/-- Automorphisms preserve extended graph distances. -/
@[simp] theorem edist_smul (φ : X.Aut) (x y : X.V) : X.edist (φ • x) (φ • y) = X.edist x y :=
  le_antisymm (φ.toHom.edist_le x y)
    (by simpa [toHom_mapV, inv_smul_smul] using φ⁻¹.toHom.edist_le (φ • x) (φ • y))

/-- Automorphisms preserve natural-number graph distances. -/
@[simp] theorem dist_smul (φ : X.Aut) (x y : X.V) : X.dist (φ • x) (φ • y) = X.dist x y := by
  simp [dist_def]

end Aut

/-! ### Coverings and quotient multigraphs -/

/-- A morphism `u : X.Hom Y` is a covering if `u.mapV` and `u.mapE` are surjective and for every
vertex `x : X.V`, `u.mapE` restricts to a bijection from `X.outEdges x` onto
`Y.outEdges (u.mapV x)`. -/
def IsCovering {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} (u : X.Hom Y) : Prop :=
  Function.Surjective u.mapV ∧ Function.Surjective u.mapE ∧
    ∀ x : X.V, Set.BijOn u.mapE (X.outEdges x) (Y.outEdges (u.mapV x))

/-- Definitional expansion of `SymMultigraph.IsCovering`. -/
theorem isCovering_def {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} (u : X.Hom Y) :
    IsCovering u ↔ Function.Surjective u.mapV ∧ Function.Surjective u.mapE ∧
      ∀ x : X.V, Set.BijOn u.mapE (X.outEdges x) (Y.outEdges (u.mapV x)) := Iff.rfl

/-- If `u : X.Hom Y` is a covering, then `X` is locally finite iff `Y` is locally finite. -/
theorem isLocallyFinite_iff_of_isCovering {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    {u : X.Hom Y} (hu : IsCovering u) : X.IsLocallyFinite ↔ Y.IsLocallyFinite := by
  rcases hu with ⟨hV, _, hbij⟩
  refine ⟨fun hX y ↦ let ⟨x, hx⟩ := hV y; hx ▸ ((hX x).image u.mapE).subset (hbij x).surjOn,
    fun hY x ↦ ((hY (u.mapV x)).subset (hbij x).mapsTo.image_subset).of_finite_image (hbij x).injOn⟩

section Quotient
variable {G : Type w} [Group G]

/-- The orbit equivalence relation on vertices induced by a group action `α : G →* X.Aut`. -/
def vertexOrbitSetoid (X : SymMultigraph.{u, v}) (α : G →* X.Aut) : Setoid X.V :=
  @MulAction.orbitRel G X.V _ (MulAction.compHom X.V α)

/-- The orbit equivalence relation on edges induced by a group action `α : G →* X.Aut`. -/
def edgeOrbitSetoid (X : SymMultigraph.{u, v}) (α : G →* X.Aut) : Setoid X.E :=
  @MulAction.orbitRel G X.E _ (MulAction.compHom X.E α)

/-- The quotient multigraph `X / G` for a group action `α : G →* X.Aut`. -/
def quotient (X : SymMultigraph.{u, v}) (α : G →* X.Aut) : SymMultigraph.{u, v} where
  V := Quotient (X.vertexOrbitSetoid α); E := Quotient (X.edgeOrbitSetoid α)
  o := Quotient.lift (fun e ↦ Quotient.mk (X.vertexOrbitSetoid α) (X.o e)) fun _ e₂ ⟨g, hg⟩ ↦
    hg ▸ Quotient.sound ⟨g, by change α g • X.o e₂ = X.o (α g • e₂); simp⟩
  t := Quotient.lift (fun e ↦ Quotient.mk (X.vertexOrbitSetoid α) (X.t e)) fun _ e₂ ⟨g, hg⟩ ↦
    hg ▸ Quotient.sound ⟨g, by change α g • X.t e₂ = X.t (α g • e₂); simp⟩
  inv := Quotient.lift (fun e ↦ Quotient.mk (X.edgeOrbitSetoid α) (X.inv e)) fun _ e₂ ⟨g, hg⟩ ↦
    hg ▸ Quotient.sound ⟨g, by change α g • X.inv e₂ = X.inv (α g • e₂); simp⟩
  inv_inv e := Quotient.inductionOn e fun e ↦
    congrArg (Quotient.mk (X.edgeOrbitSetoid α)) (X.inv_inv e)
  o_inv e := Quotient.inductionOn e fun e ↦
    congrArg (Quotient.mk (X.vertexOrbitSetoid α)) (X.o_inv e)
  t_inv e := Quotient.inductionOn e fun e ↦
    congrArg (Quotient.mk (X.vertexOrbitSetoid α)) (X.t_inv e)

/-- The canonical quotient morphism `X → X / G`. -/
def quotientProj (X : SymMultigraph.{u, v}) (α : G →* X.Aut) : X.Hom (X.quotient α) where
  mapV := Quotient.mk (X.vertexOrbitSetoid α); mapE := Quotient.mk (X.edgeOrbitSetoid α)
  map_o _ := rfl; map_t _ := rfl; map_inv _ := rfl

@[simp, grind =] theorem quotientProj_mapV_smul (X : SymMultigraph.{u, v}) (α : G →* X.Aut)
    (g : G) (x : X.V) : (X.quotientProj α).mapV (α g • x) = (X.quotientProj α).mapV x :=
  Quotient.sound (s := X.vertexOrbitSetoid α) ⟨g, rfl⟩

@[simp, grind =] theorem quotientProj_mapE_smul (X : SymMultigraph.{u, v}) (α : G →* X.Aut)
    (g : G) (e : X.E) : (X.quotientProj α).mapE (α g • e) = (X.quotientProj α).mapE e :=
  Quotient.sound (s := X.edgeOrbitSetoid α) ⟨g, rfl⟩

/-- Two vertices have equal images in `X / G` iff they lie in the same `G`-orbit. -/
theorem quotientProj_mapV_eq_iff (X : SymMultigraph.{u, v}) (α : G →* X.Aut) {x y : X.V} :
    (X.quotientProj α).mapV x = (X.quotientProj α).mapV y ↔ ∃ g : G, α g • y = x :=
  Quotient.eq (r := X.vertexOrbitSetoid α)

/-- Two edges have equal images in `X / G` iff they lie in the same `G`-orbit. -/
theorem quotientProj_mapE_eq_iff (X : SymMultigraph.{u, v}) (α : G →* X.Aut) {e₁ e₂ : X.E} :
    (X.quotientProj α).mapE e₁ = (X.quotientProj α).mapE e₂ ↔ ∃ g : G, α g • e₂ = e₁ :=
  Quotient.eq (r := X.edgeOrbitSetoid α)

/-- If a group `G` acts freely on the vertices of `X`, then the quotient map `X → X / G` is a
covering of multigraphs. -/
theorem isCovering_quotientProj (X : SymMultigraph.{u, v}) (α : G →* X.Aut)
    (hfree : ∀ (g : G) (x : X.V), α g • x = x → g = 1) : IsCovering (X.quotientProj α) := by
  refine ⟨Quotient.mk_surjective, Quotient.mk_surjective, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · intro e he; simp only [mem_outEdges] at he ⊢; rw [(X.quotientProj α).map_o, he]
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨g, hg⟩ := (X.quotientProj_mapE_eq_iff α).mp heq
    have hg1 : g = 1 := hfree g x <| by
      simpa [mem_outEdges.mp he₁, mem_outEdges.mp he₂] using congrArg X.o hg
    subst hg1; simpa using hg.symm
  · intro e₀ he₀
    obtain ⟨e', rfl⟩ := Quotient.mk_surjective e₀
    obtain ⟨g, hg⟩ :=
      (X.quotientProj_mapV_eq_iff α).mp (he₀ : (X.quotientProj α).mapV (X.o e') = _)
    refine ⟨α g⁻¹ • e', ?_, X.quotientProj_mapE_smul α g⁻¹ e'⟩
    simp only [mem_outEdges, Aut.o_smul, map_inv]; rw [← hg, inv_smul_smul]

/-- If `X` is connected, then any quotient multigraph `X / G` is connected. -/
theorem isConnected_quotient (X : SymMultigraph.{u, v}) (α : G →* X.Aut)
    (h : X.IsConnected) : (X.quotient α).IsConnected := by
  refine ⟨let ⟨x⟩ := h.1; ⟨(X.quotientProj α).mapV x⟩, fun x₀ y₀ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x₀; obtain ⟨y, rfl⟩ := Quotient.mk_surjective y₀
  obtain ⟨p⟩ := h.2 x y; exact ⟨(X.quotientProj α).mapPath p⟩

/-- If `X / G` is strictly symmetric, then `X` is strictly symmetric. -/
theorem isStrictlySymmetric_of_quotient (X : SymMultigraph.{u, v}) (α : G →* X.Aut)
    (h : (X.quotient α).IsStrictlySymmetric) : X.IsStrictlySymmetric := fun e he ↦
  h ((X.quotientProj α).mapE e) (by rw [← (X.quotientProj α).map_inv, he])

end Quotient

/-! ### Crystals -/

/-- A crystal is a strictly symmetric finite multigraph. -/
def IsCrystal : Prop := X.IsStrictlySymmetric ∧ X.IsFinite

/-- Definitional expansion of `SymMultigraph.IsCrystal`. -/
theorem isCrystal_def : X.IsCrystal ↔ X.IsStrictlySymmetric ∧ X.IsFinite := Iff.rfl

end SymMultigraph

/-! ### Rank of finitely generated abelian groups -/

private lemma isTorsion_of_finite_addCommGroup (M : Type*) [AddCommGroup M] [Finite M] :
    Module.IsTorsion ℤ M := fun x ↦ by
  have hNpos : 0 < Nat.card M := Nat.card_pos
  refine ⟨⟨(Nat.card M : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Nat.card M : ℤ) • x = 0; rw [natCast_zsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)

/-- For an abelian group `G` isomorphic to `(Fin d → Multiplicative ℤ)` times a finite abelian
torsion factor, `Module.finrank ℤ (Additive G)` equals `d`. -/
theorem finrank_additive_eq_free_rank {G : Type w} [CommGroup G]
    {ι : Type*} [Finite ι] {d : ℕ} {p : ι → ℕ} {e : ι → ℕ} (hp : ∀ i, Nat.Prime (p i))
    (φ : G ≃* (Fin d → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :
    Module.finrank ℤ (Additive G) = d := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e₁ : Additive (Fin d → Multiplicative ℤ) ≃+ (Fin d → ℤ) :=
    (AddEquiv.piAdditive _).trans
      { toFun := fun f i ↦ Multiplicative.toAdd (Additive.toMul (f i))
        invFun := fun f i ↦ Additive.ofMul (Multiplicative.ofAdd (f i))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  let e₂ : Additive ((i : ι) → Multiplicative (ZMod (p i ^ e i))) ≃+
      ((i : ι) → ZMod (p i ^ e i)) :=
    (AddEquiv.piAdditive _).trans
      { toFun := fun f i ↦ Multiplicative.toAdd (Additive.toMul (f i))
        invFun := fun f i ↦ Additive.ofMul (Multiplicative.ofAdd (f i))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  let eLin : Additive G ≃ₗ[ℤ] (Fin d → ℤ) × ((i : ι) → ZMod (p i ^ e i)) :=
    ((MulEquiv.toAdditive φ).trans
      ((AddEquiv.prodAdditive _ _).trans (e₁.prodCongr e₂))).toIntLinearEquiv
  rw [eLin.finrank_eq]
  have _ : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have _ : Module.Finite ℤ ((i : ι) → ZMod (p i ^ e i)) := Module.Finite.of_finite
  have hTorsZero : Module.finrank ℤ ((i : ι) → ZMod (p i ^ e i)) = 0 :=
    (isTorsion_of_finite_addCommGroup _).finrank_eq_zero
  let pr := LinearMap.fst ℤ (Fin d → ℤ) ((i : ι) → ZMod (p i ^ e i))
  let hker : LinearMap.ker pr ≃ₗ[ℤ] ((i : ι) → ZMod (p i ^ e i)) :=
    { toFun := fun x ↦ x.1.2
      invFun := fun y ↦ ⟨(0, y), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)
      right_inv := fun _ ↦ rfl }
  let hquot := (pr.quotKerEquivRange).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr fun x ↦ ⟨(x, 0), rfl⟩))
  have hsum := (LinearMap.ker pr).finrank_quotient_add_finrank
  rw [hquot.finrank_eq, hker.finrank_eq, hTorsZero, add_zero] at hsum
  rw [← hsum, Module.finrank_pi, Fintype.card_fin]

/-- An abelian group with positive `ℤ`-finrank is infinite. -/
theorem infinite_of_finrank_additive_pos {G : Type w} [CommGroup G]
    (hpos : 0 < Module.finrank ℤ (Additive G)) : Infinite G := by
  by_contra hnot; rw [not_infinite_iff_finite] at hnot
  have hFinAdd : Finite (Additive G) := hnot
  have hzero : Module.finrank ℤ (Additive G) = 0 :=
    (isTorsion_of_finite_addCommGroup (Additive G)).finrank_eq_zero
  omega

/-! ### Crystal lattices -/

/-- A crystal lattice: a connected symmetric multigraph equipped with a free action of a finitely
generated abelian group `G` of positive rank whose quotient `X / G` is a crystal (a strictly
symmetric finite multigraph). -/
structure CrystalLattice (G : Type w) [CommGroup G] [Group.FG G] where
  /-- The underlying symmetric multigraph. -/
  toSymMultigraph : SymMultigraph.{u, v}
  /-- The group action of `G` by multigraph automorphisms. -/
  action : G →* toSymMultigraph.Aut
  /-- The multigraph is connected. -/
  isConnected : toSymMultigraph.IsConnected
  /-- The action of `G` on vertices is free. -/
  isFree : ∀ (g : G) (x : toSymMultigraph.V), action g • x = x → g = 1
  /-- The translation group `G` has positive rank. -/
  rank_pos : 0 < Module.finrank ℤ (Additive G)
  /-- The quotient multigraph (seed crystal) is a crystal. -/
  quotient_isCrystal : (toSymMultigraph.quotient action).IsCrystal

namespace CrystalLattice
variable {G : Type w} [CommGroup G] [Group.FG G]

/-- The dimension of a crystal lattice, defined as the rank of its translation group `G`. -/
noncomputable def dim (_ : CrystalLattice.{u, v, w} G) : ℕ := Module.finrank ℤ (Additive G)

/-- Definitional expansion of `CrystalLattice.dim`. -/
theorem dim_def (L : CrystalLattice.{u, v, w} G) : L.dim = Module.finrank ℤ (Additive G) := rfl

variable (L : CrystalLattice.{u, v, w} G)

/-- The quotient projection from a crystal lattice to its seed crystal is a covering. -/
theorem isCovering_quotientProj :
    SymMultigraph.IsCovering (L.toSymMultigraph.quotientProj L.action) :=
  L.toSymMultigraph.isCovering_quotientProj L.action L.isFree

/-- Every crystal lattice is locally finite. -/
theorem isLocallyFinite : L.toSymMultigraph.IsLocallyFinite := by
  rw [SymMultigraph.isLocallyFinite_iff_of_isCovering L.isCovering_quotientProj]
  have hfinE : Finite (L.toSymMultigraph.quotient L.action).E := L.quotient_isCrystal.2.2
  exact fun _ ↦ Set.toFinite _

/-- Every crystal lattice is a locale (connected and locally finite). -/
theorem isLocale : L.toSymMultigraph.IsLocale := ⟨L.isConnected, L.isLocallyFinite⟩

/-- Every crystal lattice has infinitely many vertices. -/
theorem infinite_V : Infinite L.toSymMultigraph.V := by
  have hInfG : Infinite G := infinite_of_finrank_additive_pos L.rank_pos
  obtain ⟨x₀⟩ := L.isConnected.1
  refine Infinite.of_injective (fun g : G ↦ L.action g • x₀) fun g₁ g₂ h ↦ ?_
  have hfix : L.action (g₂⁻¹ * g₁) • x₀ = x₀ := by
    rw [map_mul, map_inv, mul_smul]; change (L.action g₂)⁻¹ • (L.action g₁ • x₀) = x₀
    dsimp only at h; rw [h, inv_smul_smul]
  exact (eq_of_inv_mul_eq_one (L.isFree (g₂⁻¹ * g₁) x₀ hfix)).symm

/-- The seed crystal (quotient multigraph) of a crystal lattice is connected. -/
theorem quotient_isConnected : (L.toSymMultigraph.quotient L.action).IsConnected :=
  L.toSymMultigraph.isConnected_quotient L.action L.isConnected

/-- Every crystal lattice is strictly symmetric. -/
theorem isStrictlySymmetric : L.toSymMultigraph.IsStrictlySymmetric :=
  L.toSymMultigraph.isStrictlySymmetric_of_quotient L.action L.quotient_isCrystal.1

end CrystalLattice

/-! ### The Euclidean lattice `ℤᵈ` -/

/-- The `d`-dimensional Euclidean lattice as a symmetric directed multigraph, with vertices
`Fin d → ℤ` and directed edges between vertices at `ℓ¹` distance `1`. -/
def euclideanMultigraph (d : ℕ) : SymMultigraph.{0, 0} where
  V := Fin d → ℤ
  E := {p : (Fin d → ℤ) × (Fin d → ℤ) // ∑ i : Fin d, Int.natAbs (p.1 i - p.2 i) = 1}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1), by
    have h : ∀ i : Fin d, Int.natAbs (p.1.2 i - p.1.1 i) = Int.natAbs (p.1.1 i - p.1.2 i) :=
      fun i ↦ by rw [← Int.natAbs_neg, neg_sub]
    simpa [h] using p.2⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl

private noncomputable def euclideanPath {d : ℕ} :
    ∀ (n : ℕ) (x y : Fin d → ℤ), ∑ i : Fin d, Int.natAbs (x i - y i) = n →
      {p : (euclideanMultigraph d).Path x y // p.length = n}
  | 0, x, y, h => by
      have hxy : x = y := funext fun i ↦ by
        have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i); omega
      subst hxy; exact ⟨SymMultigraph.Path.nil, rfl⟩
  | n + 1, x, y, h => by
      classical
      have hex : ∃ i : Fin d, x i ≠ y i := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin d, Int.natAbs (x i - y i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        omega
      let i₀ := hex.choose; have hi₀ : x i₀ ≠ y i₀ := hex.choose_spec
      let step : ℤ := if x i₀ < y i₀ then 1 else -1
      let x' := Function.update x i₀ (x i₀ + step)
      have hstep_edge : ∑ i : Fin d, Int.natAbs (x i - x' i) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp only [x', Function.update_self, sub_add_cancel_left, Int.natAbs_neg]
          by_cases hlt : x i₀ < y i₀ <;> simp [step, hlt]
        · intro j _ hj; simp [x', Function.update_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      have hdec : Int.natAbs (x' i₀ - y i₀) + 1 = Int.natAbs (x i₀ - y i₀) := by
        simp only [x', Function.update_self]
        by_cases hlt : x i₀ < y i₀ <;> simp only [step, hlt, ↓reduceIte] <;> omega
      have hrem : ∑ i : Fin d, Int.natAbs (x' i - y i) = n := by
        have hrest : ∑ i ∈ Finset.univ.erase i₀, Int.natAbs (x' i - y i) =
            ∑ i ∈ Finset.univ.erase i₀, Int.natAbs (x i - y i) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [x', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ Int.natAbs (x' i - y i))
          (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ Int.natAbs (x i - y i))
          (Finset.mem_univ i₀)
        omega
      let ⟨q, hq⟩ := euclideanPath n x' y hrem
      exact ⟨SymMultigraph.Path.cons ⟨(x, x'), hstep_edge⟩ rfl rfl q, congrArg (· + 1) hq⟩

private lemma l1_le_length_euclideanPath {d : ℕ} :
    ∀ {x y : Fin d → ℤ} (p : (euclideanMultigraph d).Path x y),
      ∑ i : Fin d, Int.natAbs (x i - y i) ≤ p.length
  | _, _, .nil => by change ∑ i : Fin d, Int.natAbs (_ - _) ≤ 0; simp
  | x, z, .cons e ho ht p => by
      have ih := l1_le_length_euclideanPath p
      have htri : ∑ i : Fin d, Int.natAbs (x i - z i) ≤
          ∑ i : Fin d, Int.natAbs (e.1.1 i - e.1.2 i) +
            ∑ i : Fin d, Int.natAbs (e.1.2 i - z i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hx : e.1.1 i = x i := congrFun ho i; rw [hx]
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (x i - e.1.2 i) (e.1.2 i - z i)
      have he1 : ∑ i : Fin d, Int.natAbs (e.1.1 i - e.1.2 i) = 1 := e.2
      have hy : e.1.2 = _ := ht
      rw [he1, hy] at htri; change ∑ i : Fin d, Int.natAbs (x i - z i) ≤ p.length + 1; omega

/-- The extended graph distance in `euclideanMultigraph d` equals the `ℓ¹` distance. -/
@[simp] theorem edist_euclideanMultigraph {d : ℕ} (x y : Fin d → ℤ) :
    (euclideanMultigraph d).edist x y = (∑ i : Fin d, Int.natAbs (x i - y i) : ℕ) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := euclideanPath (∑ i : Fin d, Int.natAbs (x i - y i)) x y rfl
    have hle : (euclideanMultigraph d).edist x y ≤ (p.length : ℕ∞) :=
      SymMultigraph.edist_le_length p
    simpa [hp] using hle
  · exact le_iInf (α := ℕ∞) fun p ↦ by exact_mod_cast l1_le_length_euclideanPath p

/-- Translation by `g : Multiplicative (Fin d → ℤ)` on `euclideanMultigraph d`. -/
def euclideanTranslation (d : ℕ) :
    Multiplicative (Fin d → ℤ) →* (euclideanMultigraph d).Aut where
  toFun g :=
    { equivV :=
        { toFun := fun (x : Fin d → ℤ) ↦ Multiplicative.toAdd g + x
          invFun := fun (x : Fin d → ℤ) ↦ -Multiplicative.toAdd g + x
          left_inv := fun x ↦ neg_add_cancel_left (Multiplicative.toAdd g) x
          right_inv := fun x ↦ add_neg_cancel_left (Multiplicative.toAdd g) x }
      equivE :=
        { toFun := fun (e : {p : (Fin d → ℤ) × (Fin d → ℤ) // _}) ↦
            ⟨(Multiplicative.toAdd g + e.1.1, Multiplicative.toAdd g + e.1.2), by
              simpa [add_sub_add_left_eq_sub] using e.2⟩
          invFun := fun (e : {p : (Fin d → ℤ) × (Fin d → ℤ) // _}) ↦
            ⟨(-Multiplicative.toAdd g + e.1.1, -Multiplicative.toAdd g + e.1.2), by
              simpa [add_sub_add_left_eq_sub] using e.2⟩
          left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext
            (neg_add_cancel_left _ a) (neg_add_cancel_left _ b))
          right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext
            (add_neg_cancel_left _ a) (add_neg_cancel_left _ b)) }
      map_o _ := rfl
      map_t _ := rfl
      map_inv _ := rfl }
  map_one' := by
    ext x
    · let x' : Fin d → ℤ := x; change (0 : Fin d → ℤ) + x' = x'; exact zero_add x'
    · apply Subtype.ext; apply Prod.ext
      · change (0 : Fin d → ℤ) + x.1.1 = x.1.1; exact zero_add x.1.1
      · change (0 : Fin d → ℤ) + x.1.2 = x.1.2; exact zero_add x.1.2
  map_mul' g₁ g₂ := by
    ext x
    · exact add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) (x : Fin d → ℤ)
    · apply Subtype.ext; apply Prod.ext
      · exact add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) (x.1.1 : Fin d → ℤ)
      · exact add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) (x.1.2 : Fin d → ℤ)

@[simp] theorem euclideanTranslation_smul_V {d : ℕ} (g : Multiplicative (Fin d → ℤ))
    (x : (euclideanMultigraph d).V) :
    euclideanTranslation d g • x =
      show (euclideanMultigraph d).V from
        fun i ↦ Multiplicative.toAdd g i + (x : Fin d → ℤ) i := rfl

@[simp] theorem euclideanTranslation_smul_E_fst {d : ℕ} (g : Multiplicative (Fin d → ℤ))
    (e : (euclideanMultigraph d).E) :
    ((euclideanTranslation d g • e).1).1 = Multiplicative.toAdd g + (e.1.1 : Fin d → ℤ) := rfl

@[simp] theorem euclideanTranslation_smul_E_snd {d : ℕ} (g : Multiplicative (Fin d → ℤ))
    (e : (euclideanMultigraph d).E) :
    ((euclideanTranslation d g • e).1).2 = Multiplicative.toAdd g + (e.1.2 : Fin d → ℤ) := rfl

private lemma euclideanEdge_unique_coord {d : ℕ}
    (e : {p : (Fin d → ℤ) × (Fin d → ℤ) // ∑ i : Fin d, Int.natAbs (p.1 i - p.2 i) = 1}) :
    ∃! i : Fin d, e.1.1 i ≠ e.1.2 i := by
  have hex : ∃ i : Fin d, e.1.1 i ≠ e.1.2 i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin d, Int.natAbs (e.1.1 i - e.1.2 i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    have := e.2; omega
  obtain ⟨i, hi⟩ := hex; refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hne
  let f : Fin d → ℕ := fun k ↦ Int.natAbs (e.1.1 k - e.1.2 k)
  have hpair := (Finset.sum_pair (Ne.symm hne) (f := f)).symm
  have hle : ∑ k ∈ ({i, j} : Finset (Fin d)), f k ≤ ∑ k : Fin d, f k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have he2 : ∑ k : Fin d, f k = 1 := e.2
  have hi1 : 1 ≤ f i := by dsimp only [f]; omega
  have hj1 : 1 ≤ f j := by dsimp only [f]; omega
  omega

private lemma finrank_additive_multiplicative_pi (d : ℕ) :
    Module.finrank ℤ (Additive (Multiplicative (Fin d → ℤ))) = d := by
  let e : Additive (Multiplicative (Fin d → ℤ)) ≃ₗ[ℤ] (Fin d → ℤ) :=
    (AddEquiv.additiveMultiplicative (Fin d → ℤ)).toIntLinearEquiv
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma euclideanQuotient_isCrystal (d : ℕ) :
    ((euclideanMultigraph d).quotient (euclideanTranslation d)).IsCrystal := by
  refine ⟨?_, ?_, ?_⟩
  · intro e₀ he₀; obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
    obtain ⟨g, hg⟩ := ((euclideanMultigraph d).quotientProj_mapE_eq_iff
      (euclideanTranslation d)).mp he₀
    have h1 : Multiplicative.toAdd g + (e.1.1 : Fin d → ℤ) = e.1.2 := by
      have h := congrArg (fun x : (euclideanMultigraph d).E ↦ x.1.1) hg
      rw [euclideanTranslation_smul_E_fst] at h; exact h
    have h2 : Multiplicative.toAdd g + (e.1.2 : Fin d → ℤ) = e.1.1 := by
      have h := congrArg (fun x : (euclideanMultigraph d).E ↦ x.1.2) hg
      rw [euclideanTranslation_smul_E_snd] at h; exact h
    have hg0 : Multiplicative.toAdd g = 0 := by
      ext i; have := congrFun h1 i; have := congrFun h2 i
      dsimp only [Pi.add_apply, Pi.zero_apply] at *; omega
    have heq : (e.1.1 : Fin d → ℤ) = e.1.2 := by simpa [hg0] using h1
    have h0 : ∑ i : Fin d, Int.natAbs (e.1.1 i - e.1.2 i) = 0 := by simp [heq]
    have he2 : ∑ i : Fin d, Int.natAbs (e.1.1 i - e.1.2 i) = 1 := e.2; omega
  · have : Subsingleton ((euclideanMultigraph d).quotient (euclideanTranslation d)).V :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective a; obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        let x' : Fin d → ℤ := x; let y' : Fin d → ℤ := y
        exact Quotient.sound
          (s := (euclideanMultigraph d).vertexOrbitSetoid (euclideanTranslation d))
          ⟨Multiplicative.ofAdd (x' - y'), by
            change euclideanTranslation d (Multiplicative.ofAdd (x' - y')) • y = x
            rw [euclideanTranslation_smul_V]
            exact funext fun i ↦ by change (x' i - y' i) + y' i = x' i; omega⟩⟩
    exact Finite.of_subsingleton
  · let disp : ((euclideanMultigraph d).quotient (euclideanTranslation d)).E → (Fin d → ℤ) :=
      Quotient.lift (fun (e : {p : (Fin d → ℤ) × (Fin d → ℤ) // _}) ↦ e.1.2 - e.1.1)
        fun e₁ e₂ ⟨g, hg⟩ ↦ by
          have hg' : euclideanTranslation d g • e₂ = e₁ := hg
          have hf1 := congrArg (fun x : (euclideanMultigraph d).E ↦ x.1.1) hg'
          have hf2 := congrArg (fun x : (euclideanMultigraph d).E ↦ x.1.2) hg'
          rw [euclideanTranslation_smul_E_fst] at hf1; rw [euclideanTranslation_smul_E_snd] at hf2
          ext i; have := congrFun hf1 i; have := congrFun hf2 i
          dsimp only [Pi.add_apply, Pi.sub_apply] at *; omega
    have hdisp_inj : Function.Injective disp := fun a b hab ↦ by
      obtain ⟨e₁, rfl⟩ := Quotient.mk_surjective a; obtain ⟨e₂, rfl⟩ := Quotient.mk_surjective b
      let p₁ : (Fin d → ℤ) × (Fin d → ℤ) := e₁.1; let p₂ : (Fin d → ℤ) × (Fin d → ℤ) := e₂.1
      apply Quotient.sound (s := (euclideanMultigraph d).edgeOrbitSetoid (euclideanTranslation d))
      refine ⟨Multiplicative.ofAdd (p₁.1 - p₂.1), Subtype.ext (Prod.ext ?_ ?_)⟩
      · change ((euclideanTranslation d (Multiplicative.ofAdd (p₁.1 - p₂.1)) • e₂).1).1 = p₁.1
        rw [euclideanTranslation_smul_E_fst]; simp [p₁, p₂]
      · change ((euclideanTranslation d (Multiplicative.ofAdd (p₁.1 - p₂.1)) • e₂).1).2 = p₁.2
        rw [euclideanTranslation_smul_E_snd]; ext i
        have hi : (e₁.1.2 - e₁.1.1) i = (e₂.1.2 - e₂.1.1) i := congrFun hab i
        dsimp only [Pi.add_apply, Pi.sub_apply, toAdd_ofAdd] at hi ⊢
        change (e₁.1.1 i - e₂.1.1 i) + e₂.1.2 i = e₁.1.2 i; omega
    have hrange_fin : (Set.range disp).Finite := by
      refine (Set.finite_range (fun p : Fin d × Bool ↦
        Function.update (0 : Fin d → ℤ) p.1 (if p.2 then 1 else -1))).subset ?_
      rintro _ ⟨a, rfl⟩; obtain ⟨e, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨i, hi, huniq⟩ := euclideanEdge_unique_coord e
      let q : (Fin d → ℤ) × (Fin d → ℤ) := e.1
      have hq : ∑ k : Fin d, Int.natAbs (q.1 k - q.2 k) = 1 := e.2
      have habs : Int.natAbs (q.1 i - q.2 i) = 1 := by
        rw [← hq, Finset.sum_eq_single i]
        · intro j _ hj; simp [show q.1 j = q.2 j by by_contra hne; exact hj (huniq j hne)]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      refine ⟨(i, decide (q.1 i < q.2 i)), funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
        change (if decide (q.1 j < q.2 j) = true then (1 : ℤ) else -1) = q.2 j - q.1 j
        by_cases hlt : q.1 j < q.2 j <;> simp [hlt] <;> omega
      · have hjeq : q.1 j = q.2 j := by by_contra hne; exact hj (huniq j hne)
        simp only [Function.update_of_ne hj, Pi.zero_apply]; change 0 = q.2 j - q.1 j; omega
    have _ : Finite (Set.range disp) := hrange_fin.to_subtype
    exact Finite.of_injective_finite_range hdisp_inj

/-- The `d`-dimensional Euclidean lattice `ℤᵈ` (`d > 0`) as a `CrystalLattice`. -/
def euclideanCrystalLattice (d : ℕ) (hd : 0 < d) :
    CrystalLattice.{0, 0, 0} (Multiplicative (Fin d → ℤ)) where
  toSymMultigraph := euclideanMultigraph d
  action := euclideanTranslation d
  isConnected := ⟨⟨(0 : Fin d → ℤ)⟩, fun x y ↦
    SymMultigraph.edist_lt_top_iff.mp (by
      rw [edist_euclideanMultigraph (x : Fin d → ℤ) (y : Fin d → ℤ)]; exact WithTop.coe_lt_top _)⟩
  isFree := by
    intro g x h; rw [euclideanTranslation_smul_V] at h; apply Multiplicative.toAdd.injective; ext i
    have hi := congrFun h i
    change Multiplicative.toAdd g i + (x : Fin d → ℤ) i = (x : Fin d → ℤ) i at hi
    change Multiplicative.toAdd g i = 0; omega
  rank_pos := by rw [finrank_additive_multiplicative_pi]; exact hd
  quotient_isCrystal := by exact euclideanQuotient_isCrystal d

/-- The dimension of the `d`-dimensional Euclidean crystal lattice is `d`. -/
@[simp] theorem dim_euclideanCrystalLattice (d : ℕ) (hd : 0 < d) :
    CrystalLattice.dim (euclideanCrystalLattice d hd) = d := by
  rw [CrystalLattice.dim_def, finrank_additive_multiplicative_pi]

end Papers.arxiv_2208_14917
