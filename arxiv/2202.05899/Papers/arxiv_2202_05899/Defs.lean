module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua L. Faber, "Sheaves over complexes of
   groups and developability", arXiv:2202.05899, https://arxiv.org/abs/2202.05899. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Geometric.ComplexOfGroups.Developability
public import PaperLib.GroupTheory.Geometric.ComplexOfGroups.FundamentalGroup
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

/-!
# Sheaves over Categories and Complexes of Groups: Core Definitions

This module defines the paper-specific objects from Sections 1–3 of Joshua L. Faber,
*Sheaves over complexes of groups and developability* (`arXiv:2202.05899v1`):

- `Sheaf` and `SheafOnComplexOfGroups`: functors from a category (in particular, the B.H.
  category of a complex of groups) to `ModuleCat K`.
- `polyhedralComplexToScwol`: the barycentric face-poset scwol associated to a finite rational
  polyhedral complex (`TauCeti.FinitePolyhedralComplex`), with arrows directed from higher cells
  to their faces.
- `FriedmanSheaf`: Joel Friedman's sheaf of finite-dimensional vector spaces over a directed graph.
- `pi1EquivBH`: Bridson–Haefliger's isomorphism `π₁(Λ) ≃* π₁(CΛ)`.
- `catToHat` and `localCatToHat`: the cat-to-hat and local cat-to-hat functors from a morphism
  `φ : Λ → Θ(G)`.
- `WitnessesDevelopability`: a group `G` witnessing developability of a complex of groups `Λ`.
- `pullbackSheaf`, `HasRank`, `HasConstantRank`, `AllMorphismsInvertible`,
  `IsInjectiveOnLocalGroups`, `SatisfiesDevProperties`, `SatisfiesDevPropertiesWithRank`,
  `SatisfiesDevPropertiesOfSpace`, and `tautologicalSheaf`.

All proofs use only standard Lean axioms.
-/

open CategoryTheory GeometricGroupTheory

namespace Papers.arxiv_2202_05899

universe uK u v w w' u' v'

public section

/-! ### Sheaves over categories and complexes of groups -/

/-- A sheaf of `K`-vector spaces over a category `C` is a functor `C ⥤ ModuleCat K`. -/
abbrev Sheaf (K : Type uK) [Field K] (C : Type u) [Category.{v} C] :
    Type (max u v uK (w' + 1)) :=
  C ⥤ ModuleCat.{w'} K

/-- A sheaf of `K`-vector spaces over a complex of groups `Λ` is a sheaf over its B.H. category. -/
abbrev SheafOnComplexOfGroups (K : Type uK) [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) :
    Type (max u v w uK (w' + 1)) :=
  Sheaf.{uK, u, max v w, w'} K (ComplexOfGroups.BHCategory Λ)

/-! ### Polyhedral complex to scwol construction -/

/-- The scwol associated to a finite rational polyhedral complex `M` via its dual face poset:
objects are cells of `M`, and there is a unique arrow from a cell `P` to a cell `Q` precisely
when `Q` is a face of `P` (`Q ⊆ P`). -/
abbrev polyhedralComplexToScwol {N V : Type*} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    {h : TauCeti.Toric.IsIntegralLattice i}
    (M : TauCeti.FinitePolyhedralComplex h) : Type _ :=
  PosetScwol ({ P : Set V // P ∈ M.cells }ᵒᵈ)

/-- Arrows in `polyhedralComplexToScwol M` correspond to cell inclusions `y ⊆ x`. -/
theorem polyhedralComplexToScwol_hom_iff_subset {N V : Type*} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    {h : TauCeti.Toric.IsIntegralLattice i}
    (M : TauCeti.FinitePolyhedralComplex h)
    (x y : polyhedralComplexToScwol M) :
    Nonempty (x ⟶ y) ↔ (OrderDual.ofDual y.val).1 ⊆ (OrderDual.ofDual x.val).1 := by
  constructor
  · rintro ⟨a⟩
    exact PosetScwol.leOfHom a
  · intro hsub
    exact ⟨PosetScwol.homOfLE hsub⟩

/-- Arrows in `polyhedralComplexToScwol M` correspond to polyhedral face relations: there is an
arrow from `x` to `y` if and only if the cell `y` is a face of the cell `x`. -/
theorem polyhedralComplexToScwol_hom_iff_isPolyhedralFace {N V : Type*} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    {h : TauCeti.Toric.IsIntegralLattice i}
    (M : TauCeti.FinitePolyhedralComplex h)
    (x y : polyhedralComplexToScwol M) :
    Nonempty (x ⟶ y) ↔
      TauCeti.IsPolyhedralFace (OrderDual.ofDual x.val).1 (OrderDual.ofDual y.val).1 := by
  rw [polyhedralComplexToScwol_hom_iff_subset]
  constructor
  · intro hsub
    exact M.isPolyhedralFace_of_subset (OrderDual.ofDual y.val).2 (OrderDual.ofDual x.val).2 hsub
  · intro hface
    exact hface.isExposed.subset

/-! ### Friedman's sheaf over a directed graph -/

/-- Friedman's definition of a sheaf of finite-dimensional `K`-vector spaces over a directed
graph `Γ`: finite-dimensional stalks at vertices and edges together with tail and head restriction
maps from each edge stalk to its endpoint vertex stalks. -/
structure FriedmanSheaf (K : Type uK) [Field K] {V : Type u} {E : Type v}
    (Γ : Digraph V E) where
  /-- Stalk at each vertex of `Γ`. -/
  vertexObj : V → ModuleCat.{w'} K
  /-- Stalk at each edge of `Γ`. -/
  edgeObj : E → ModuleCat.{w'} K
  /-- Each vertex stalk is finite-dimensional over `K`. -/
  vertexFinDim : ∀ v : V, FiniteDimensional K (vertexObj v)
  /-- Each edge stalk is finite-dimensional over `K`. -/
  edgeFinDim : ∀ e : E, FiniteDimensional K (edgeObj e)
  /-- Linear restriction map from an edge stalk to its tail (source) vertex stalk. -/
  tailMap : ∀ e : E, edgeObj e ⟶ vertexObj (Γ.src e)
  /-- Linear restriction map from an edge stalk to its head (target) vertex stalk. -/
  headMap : ∀ e : E, edgeObj e ⟶ vertexObj (Γ.tgt e)

/-! ### Fundamental group isomorphism -/

/-- Bridson–Haefliger's isomorphism between the fundamental group of a complex of groups `Λ` and
the fundamental group of its B.H. category `CΛ` at a base object `σ₀`. -/
def pi1EquivBH {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) :
    Λ.fundamentalGroup σ₀ ≃* Λ.bhFundamentalGroup σ₀ :=
  ComplexOfGroups.fundamentalGroupEquivBH Λ σ₀

/-! ### Cat-to-hat and local cat-to-hat functors -/

/-- The cat-to-hat functor `CΛ ⥤ SingleObj G` induced by a morphism `φ : Λ → Θ(G)` of complexes
of groups, obtained by composing the induced B.H. functor with `bhToHat G`. -/
@[expose]
def catToHat {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) :
    ComplexOfGroups.BHCategory Λ ⥤ SingleObj G :=
  φ.toBHFunctor ⋙ ComplexOfGroups.bhToHat.{u', w'} G

theorem catToHat_def {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) :
    catToHat φ = φ.toBHFunctor ⋙ ComplexOfGroups.bhToHat.{u', w'} G :=
  rfl

@[simp]
theorem catToHat_obj {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : ComplexOfGroups.BHCategory Λ) :
    (catToHat φ).obj σ = SingleObj.star G :=
  rfl

@[simp]
theorem catToHat_map {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G))
    {σ τ : ComplexOfGroups.BHCategory Λ} (f : σ ⟶ τ) :
    (catToHat φ).map f =
      (ComplexOfGroups.ofGroupLocalHom φ τ.obj f.elem * ComplexOfGroups.ofGroupElem φ f.arrow :
        G) := by
  change (ComplexOfGroups.bhToHat.{u', w'} G).map (φ.toBHFunctor.map f) = _
  rw [ComplexOfGroups.bhToHat_map, ComplexOfGroups.Hom.toBHFunctor_map_elem]
  rfl

/-- Evaluation of `catToHat φ` on a local-group morphism `localHom σ g`. -/
theorem catToHat_map_localHom {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X) (g : Λ.localGroup σ) :
    (catToHat φ).map (ComplexOfGroups.BHCategory.localHom σ g) =
      (ComplexOfGroups.ofGroupLocalHom φ σ g : G) := by
  rw [catToHat_map]
  have h1 : ComplexOfGroups.ofGroupElem φ (𝟙 σ) = (1 : G) := by
    have h := φ.elem_id σ
    exact h
  simp [h1]

/-- Evaluation of `catToHat φ` on a scwol-arrow morphism `arrowHom a`. -/
theorem catToHat_map_arrowHom {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) {σ τ : X} (a : σ ⟶ τ) :
    (catToHat φ).map (ComplexOfGroups.BHCategory.arrowHom a) =
      (ComplexOfGroups.ofGroupElem φ a : G) := by
  rw [catToHat_map]
  simp

/-- The local cat-to-hat functor `S_σ ⥤ SingleObj G` at an object `σ`, obtained by mapping the
full subcategory `S_σ` to `CΘ(G_σ)`, applying the functor induced by `φ_σ : G_σ →* G`, and
composing with `bhToHat G`. -/
@[expose]
def localCatToHat {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X) :
    ComplexOfGroups.localSubcategory Λ σ ⥤ SingleObj G :=
  ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, u'} Λ σ ⋙
    (ComplexOfGroups.ofGroupMap.{u', w, u', w'}
      (ComplexOfGroups.ofGroupLocalHom φ σ)).toBHFunctor ⋙
    ComplexOfGroups.bhToHat.{u', w'} G

theorem localCatToHat_def {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X) :
    localCatToHat φ σ =
      ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, u'} Λ σ ⋙
        (ComplexOfGroups.ofGroupMap.{u', w, u', w'}
          (ComplexOfGroups.ofGroupLocalHom φ σ)).toBHFunctor ⋙
        ComplexOfGroups.bhToHat.{u', w'} G :=
  rfl

@[simp]
theorem localCatToHat_obj {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X)
    (x : ComplexOfGroups.localSubcategory Λ σ) :
    (localCatToHat φ σ).obj x = SingleObj.star G :=
  rfl

@[simp]
theorem localCatToHat_map_self {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X)
    (f : ComplexOfGroups.localSubcategoryObj Λ σ ⟶ ComplexOfGroups.localSubcategoryObj Λ σ) :
    (localCatToHat φ σ).map f = (ComplexOfGroups.ofGroupLocalHom φ σ f.hom.elem : G) := by
  change (ComplexOfGroups.bhToHat.{u', w'} G).map
      ((ComplexOfGroups.ofGroupMap.{u', w, u', w'}
        (ComplexOfGroups.ofGroupLocalHom φ σ)).toBHFunctor.map
        ((ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, u'} Λ σ).map f)) = _
  rw [ComplexOfGroups.bhToHat_map, ComplexOfGroups.Hom.toBHFunctor_map_elem,
    ComplexOfGroups.ofGroupMap_localHom, ComplexOfGroups.ofGroupMap_elem,
    ComplexOfGroups.localSubcategoryToBHLocal_map_elem]
  exact mul_one _

/-! ### Groups witnessing developability -/

/-- A group `G` witnesses the developability of a complex of groups `Λ` if `Λ` is developable
and admits a morphism `φ : Λ → Θ(G)` that is injective on local groups. -/
def WitnessesDevelopability {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) (G : Type w') [Group G] : Prop :=
  Λ.IsDevelopable ∧
    ∃ φ : Λ.Hom (ComplexOfGroups.ofGroup.{0} G), φ.IsInjectiveOnLocalGroups

theorem witnessesDevelopability_def {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) (G : Type w') [Group G] :
    WitnessesDevelopability Λ G ↔
      Λ.IsDevelopable ∧
        ∃ φ : Λ.Hom (ComplexOfGroups.ofGroup.{0} G), φ.IsInjectiveOnLocalGroups :=
  Iff.rfl

/-- If `G` witnesses the developability of `Λ`, then `Λ` is developable. -/
theorem WitnessesDevelopability.isDevelopable {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (h : WitnessesDevelopability Λ G) : Λ.IsDevelopable :=
  h.1

private theorem ofGroupMap_id_isInjectiveOnLocalGroups (G : Type w') [Group G] :
    (ComplexOfGroups.ofGroupMap.{u', w', u, w'} (MonoidHom.id G)).IsInjectiveOnLocalGroups := by
  rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
  intro σ g₁ g₂ h
  have h1 : (((ComplexOfGroups.ofGroupMap.{u', w', u, w'} (MonoidHom.id G)).localHom σ g₁ : G)) =
      g₁ := ComplexOfGroups.ofGroupMap_localHom.{u', w', u, w'} (MonoidHom.id G) σ g₁
  have h2 : (((ComplexOfGroups.ofGroupMap.{u', w', u, w'} (MonoidHom.id G)).localHom σ g₂ : G)) =
      g₂ := ComplexOfGroups.ofGroupMap_localHom.{u', w', u, w'} (MonoidHom.id G) σ g₂
  exact h1.symm.trans (Eq.trans h h2)

/-- Any morphism `φ : Λ → Θ(G)` (at any universe level for the trivial scwol) that is injective
on local groups certifies that `G` witnesses the developability of `Λ`. -/
theorem witnessesDevelopability_of_hom {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (hφ : φ.IsInjectiveOnLocalGroups) :
    WitnessesDevelopability Λ G := by
  refine ⟨ComplexOfGroups.isDevelopable_of_hom_injective φ hφ, ?_⟩
  refine ⟨φ.comp (ComplexOfGroups.ofGroupMap.{u', w', 0, w'} (MonoidHom.id G)), ?_⟩
  exact hφ.comp (ofGroupMap_id_isInjectiveOnLocalGroups.{0, w', u'} G)

/-- `G` witnesses the developability of `Λ` if and only if there exists a morphism
`φ : Λ → Θ(G)` (at any chosen universe level for the trivial scwol) that is injective on local
groups. -/
theorem witnessesDevelopability_iff_exists_hom {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) (G : Type w') [Group G] :
    WitnessesDevelopability Λ G ↔
      ∃ φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G), φ.IsInjectiveOnLocalGroups := by
  constructor
  · rintro ⟨_, φ, hφ⟩
    refine ⟨φ.comp (ComplexOfGroups.ofGroupMap.{0, w', u', w'} (MonoidHom.id G)), ?_⟩
    exact hφ.comp (ofGroupMap_id_isInjectiveOnLocalGroups.{u', w', 0} G)
  · rintro ⟨φ, hφ⟩
    exact witnessesDevelopability_of_hom φ hφ

/-! ### Pullback sheaves and the dev properties -/

/-- The pullback sheaf `φ* F = φ ⋙ F` of a sheaf `F` along a functor `φ : C ⥤ D`. -/
@[expose]
def pullbackSheaf {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    (φ : C ⥤ D) (F : Sheaf.{uK, u', v', w'} K D) :
    Sheaf.{uK, u, v, w'} K C :=
  φ ⋙ F

theorem pullbackSheaf_def {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    (φ : C ⥤ D) (F : Sheaf.{uK, u', v', w'} K D) :
    pullbackSheaf φ F = φ ⋙ F :=
  rfl

@[simp]
theorem pullbackSheaf_obj {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    (φ : C ⥤ D) (F : Sheaf.{uK, u', v', w'} K D) (σ : C) :
    (pullbackSheaf φ F).obj σ = F.obj (φ.obj σ) :=
  rfl

@[simp]
theorem pullbackSheaf_map {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    (φ : C ⥤ D) (F : Sheaf.{uK, u', v', w'} K D) {σ τ : C} (f : σ ⟶ τ) :
    (pullbackSheaf φ F).map f = F.map (φ.map f) :=
  rfl

/-- A sheaf `F` has rank `n : ℕ` if every stalk has `K`-vector-space dimension (`Module.rank`)
equal to `(n : Cardinal)`. Using `Module.rank` ensures finite-dimensionality and avoids
totalization of `Module.finrank` on infinite-dimensional stalks. -/
def HasRank {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) (n : ℕ) : Prop :=
  ∀ σ : C, Module.rank K (F.obj σ) = (n : Cardinal)

theorem hasRank_iff {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) (n : ℕ) :
    HasRank F n ↔ ∀ σ : C, Module.rank K (F.obj σ) = (n : Cardinal) :=
  Iff.rfl

/-- A sheaf `F` has constant rank if there exists a natural number `n` such that every stalk of
`F` has `K`-vector-space dimension `n`. -/
def HasConstantRank {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) : Prop :=
  ∃ n : ℕ, HasRank F n

theorem hasConstantRank_iff {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) :
    HasConstantRank F ↔ ∃ n : ℕ, HasRank F n :=
  Iff.rfl

/-- A sheaf of rank `n` has constant rank. -/
theorem HasRank.hasConstantRank {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    {F : Sheaf.{uK, u, v, w'} K C} {n : ℕ} (h : HasRank F n) :
    HasConstantRank F :=
  ⟨n, h⟩

/-- `HasRank F n` holds if and only if every stalk of `F` is finite-dimensional over `K` with
`Module.finrank` equal to `n`. -/
theorem hasRank_iff_finiteDimensional_finrank {K : Type uK} [Field K]
    {C : Type u} [Category.{v} C] (F : Sheaf.{uK, u, v, w'} K C) (n : ℕ) :
    HasRank F n ↔
      ∀ σ : C, FiniteDimensional K (F.obj σ) ∧ Module.finrank K (F.obj σ) = n := by
  constructor
  · intro h σ
    have hrank : Module.rank K (F.obj σ) = (n : Cardinal) := h σ
    have hfin : FiniteDimensional K (F.obj σ) :=
      Module.finite_of_rank_eq_nat hrank
    exact ⟨hfin, Module.finrank_eq_of_rank_eq hrank⟩
  · intro h σ
    obtain ⟨hfin, hdim⟩ := h σ
    rw [← Module.finrank_eq_rank, hdim]

/-- `HasConstantRank F` holds if and only if there exists `n : ℕ` such that every stalk of `F` is
finite-dimensional over `K` with `Module.finrank` equal to `n`. -/
theorem hasConstantRank_iff_finiteDimensional_finrank {K : Type uK} [Field K]
    {C : Type u} [Category.{v} C] (F : Sheaf.{uK, u, v, w'} K C) :
    HasConstantRank F ↔
      ∃ n : ℕ, ∀ σ : C, FiniteDimensional K (F.obj σ) ∧ Module.finrank K (F.obj σ) = n := by
  simp only [hasConstantRank_iff, hasRank_iff_finiteDimensional_finrank]

/-- A sheaf `F` has all morphisms invertible if `F.map f` is an isomorphism in `ModuleCat K` for
every morphism `f`. -/
def AllMorphismsInvertible {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) : Prop :=
  ∀ {σ τ : C} (f : σ ⟶ τ), IsIso (F.map f)

theorem allMorphismsInvertible_iff {K : Type uK} [Field K] {C : Type u} [Category.{v} C]
    (F : Sheaf.{uK, u, v, w'} K C) :
    AllMorphismsInvertible F ↔ ∀ {σ τ : C} (f : σ ⟶ τ), IsIso (F.map f) :=
  Iff.rfl

/-- A sheaf `F` over a complex of groups `Λ` is injective on local groups if its restriction to
each local full subcategory `S_σ ⊆ CΛ` is a faithful functor. -/
def IsInjectiveOnLocalGroups {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) : Prop :=
  ∀ σ : X, (ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ F).Faithful

theorem isInjectiveOnLocalGroups_iff {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) :
    IsInjectiveOnLocalGroups F ↔
      ∀ σ : X, (ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ F).Faithful :=
  Iff.rfl

/-- A sheaf `F` over a complex of groups `Λ` satisfies the dev properties if it has constant
rank, maps every morphism to an isomorphism, and is injective on local groups. -/
def SatisfiesDevProperties {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) : Prop :=
  HasConstantRank F ∧ AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F

theorem satisfiesDevProperties_iff {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) :
    SatisfiesDevProperties F ↔
      HasConstantRank F ∧ AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F :=
  Iff.rfl

/-- A sheaf `F` over `Λ` satisfies the dev properties with fixed rank `n : ℕ`. -/
def SatisfiesDevPropertiesWithRank {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (n : ℕ) : Prop :=
  HasRank F n ∧ AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F

theorem satisfiesDevPropertiesWithRank_iff {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (n : ℕ) :
    SatisfiesDevPropertiesWithRank F n ↔
      HasRank F n ∧ AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F :=
  Iff.rfl

/-- A sheaf `F` over `Λ` satisfies the dev properties modeled on a `K`-vector space `V`
(possibly infinite-dimensional) if every stalk is isomorphic to `V`, every morphism is mapped to
an isomorphism, and `F` is injective on local groups. -/
def SatisfiesDevPropertiesOfSpace {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (V : Type w') [AddCommGroup V] [Module K V] : Prop :=
  (∀ σ : X, Nonempty (F.obj (ComplexOfGroups.BHCategory.mk σ) ≅ ModuleCat.of K V)) ∧
    AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F

theorem satisfiesDevPropertiesOfSpace_iff {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (V : Type w') [AddCommGroup V] [Module K V] :
    SatisfiesDevPropertiesOfSpace F V ↔
      (∀ σ : X, Nonempty (F.obj (ComplexOfGroups.BHCategory.mk σ) ≅ ModuleCat.of K V)) ∧
        AllMorphismsInvertible F ∧ IsInjectiveOnLocalGroups F :=
  Iff.rfl

/-- Satisfying the dev properties with rank `n` implies satisfying the dev properties. -/
theorem SatisfiesDevPropertiesWithRank.satisfiesDevProperties {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    {F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ} {n : ℕ}
    (h : SatisfiesDevPropertiesWithRank F n) :
    SatisfiesDevProperties F :=
  ⟨h.1.hasConstantRank, h.2.1, h.2.2⟩

/-- When `V` is finite-dimensional over `K`, a sheaf satisfying `SatisfiesDevPropertiesOfSpace F V`
satisfies `SatisfiesDevPropertiesWithRank F (Module.finrank K V)`. -/
theorem SatisfiesDevPropertiesOfSpace.satisfiesDevPropertiesWithRank {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    {F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ}
    {V : Type w'} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : SatisfiesDevPropertiesOfSpace F V) :
    SatisfiesDevPropertiesWithRank F (Module.finrank K V) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  intro σ
  obtain ⟨e⟩ := h.1 σ.obj
  have heq : Module.rank K (F.obj σ) = Module.rank K V :=
    e.toLinearEquiv.rank_eq
  rw [heq, ← Module.finrank_eq_rank]

/-- When `V` is finite-dimensional over `K`, a sheaf satisfying `SatisfiesDevPropertiesOfSpace F V`
satisfies `SatisfiesDevProperties F`. -/
theorem SatisfiesDevPropertiesOfSpace.satisfiesDevProperties {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    {F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ}
    {V : Type w'} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : SatisfiesDevPropertiesOfSpace F V) :
    SatisfiesDevProperties F :=
  h.satisfiesDevPropertiesWithRank.satisfiesDevProperties

/-! ### The tautological sheaf on `GL(V)` -/

/-- The tautological sheaf `Z_taut^V : SingleObj (GL(V)) ⥤ ModuleCat K` sending the unique object
to `V` and each invertible linear map `ρ ∈ GL(V)` to itself. -/
@[expose]
def tautologicalSheaf (K : Type uK) [Field K] (V : Type w')
    [AddCommGroup V] [Module K V] :
    Sheaf.{uK, 0, w', w'} K (SingleObj (LinearMap.GeneralLinearGroup K V)) where
  obj _ := ModuleCat.of K V
  map ρ :=
    let g : LinearMap.GeneralLinearGroup K V := ρ
    ModuleCat.ofHom (g : V →ₗ[K] V)
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

@[simp]
theorem tautologicalSheaf_obj (K : Type uK) [Field K] (V : Type w')
    [AddCommGroup V] [Module K V]
    (x : SingleObj (LinearMap.GeneralLinearGroup K V)) :
    (tautologicalSheaf K V).obj x = ModuleCat.of K V :=
  rfl

@[simp]
theorem tautologicalSheaf_map (K : Type uK) [Field K] (V : Type w')
    [AddCommGroup V] [Module K V]
    {x y : SingleObj (LinearMap.GeneralLinearGroup K V)}
    (ρ : x ⟶ y) :
    (tautologicalSheaf K V).map ρ =
      ModuleCat.ofHom (Units.val (ρ : LinearMap.GeneralLinearGroup K V)) :=
  rfl

/-- The tautological sheaf acts injectively on `GL(V)`. -/
theorem tautologicalSheaf_map_injective (K : Type uK) [Field K] (V : Type w')
    [AddCommGroup V] [Module K V] :
    Function.Injective
      (fun ρ : LinearMap.GeneralLinearGroup K V =>
        (tautologicalSheaf K V).map
          (X := SingleObj.star (LinearMap.GeneralLinearGroup K V))
          (Y := SingleObj.star (LinearMap.GeneralLinearGroup K V)) ρ) := by
  intro ρ₁ ρ₂ h
  apply Units.ext
  ext x
  have h' : ModuleCat.ofHom ρ₁.val = ModuleCat.ofHom ρ₂.val := h
  exact congrArg (fun f => f x) h'

/-- Every morphism in `SingleObj G` is mapped by any functor to an isomorphism. -/
theorem singleObj_functor_map_isIso {G : Type w} [Group G]
    {D : Type u} [Category.{v} D] (F : SingleObj G ⥤ D)
    {x y : SingleObj G} (g : x ⟶ y) :
    IsIso (F.map g) := by
  have : IsIso g := ⟨⟨(g : G)⁻¹, by change (g : G)⁻¹ * (g : G) = 1; simp,
    by change (g : G) * (g : G)⁻¹ = 1; simp⟩⟩
  exact Functor.map_isIso F g

/-- Every morphism in `SingleObj (GL(V))` is mapped by the tautological sheaf to an
isomorphism. -/
theorem tautologicalSheaf_allMorphismsInvertible (K : Type uK) [Field K] (V : Type w')
    [AddCommGroup V] [Module K V] :
    AllMorphismsInvertible (tautologicalSheaf K V) :=
  fun f => singleObj_functor_map_isIso (tautologicalSheaf K V) f

end

end Papers.arxiv_2202_05899
