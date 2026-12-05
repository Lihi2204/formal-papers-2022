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

public import Mathlib.RepresentationTheory.Rep.Basic
public import Papers.arxiv_2202_05899.Defs

/-!
# Sheaves over Complexes of Groups: Equivalences and the Forward Direction

This module establishes the foundational results on sheaves over categories and complexes of
groups from Sections 2–3 of Joshua L. Faber, *Sheaves over complexes of groups and developability*
(`arXiv:2202.05899v1`):

- `catToHat_restrict_eq_localCatToHat`: the restriction of the cat-to-hat functor `Ψ̂` to the
  local full subcategory `S_σ` equals the local cat-to-hat functor `Ψ̂_σ`.
- `friedmanSheafEquiv`: explicit equivalence between Friedman's sheaves of finite-dimensional
  vector spaces over a directed graph `Γ` and finite-dimensional sheaves over the barycentric
  scwol `DigraphBarycentric Γ`.
- `sheafOnGroupCatEquivRep`: categorical equivalence between sheaves over `SingleObj G` and
  `K`-linear representations `Rep K G`.
- `isInjectiveOnLocalGroups_sheaf_iff`: characterization of `IsInjectiveOnLocalGroups F` via
  injectivity of `g ↦ F.map (localHom σ g)` on each local group `G_σ`.
- `onedirection_general`, `onedirection_withRank`, and `onedirection`: Lemma 3.7 showing that
  pulling back the tautological sheaf on `GL(V)` along `catToHat φ` yields a sheaf satisfying
  the dev properties whenever `φ : Λ → Θ(GL(V))` is injective on local groups.

All proofs use only standard Lean axioms.
-/

open CategoryTheory GeometricGroupTheory

namespace Papers.arxiv_2202_05899

universe uK u v w w' u'

public section

/-! ### Restriction of the cat-to-hat functor to local subcategories -/

/-- Restricting the cat-to-hat functor `Ψ̂ : CΛ ⥤ SingleObj G` to the full subcategory `S_σ`
over an object `σ` agrees strictly with the local cat-to-hat functor `Ψ̂_σ`. -/
theorem catToHat_restrict_eq_localCatToHat {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X} {G : Type w'} [Group G]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} G)) (σ : X) :
    ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ catToHat φ = localCatToHat φ σ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rcases x with ⟨⟨x₀⟩, hx⟩
  rcases y with ⟨⟨y₀⟩, hy⟩
  dsimp only at hx hy
  subst x₀
  subst y₀
  have h1 : (ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ catToHat φ).map f =
      (ComplexOfGroups.ofGroupLocalHom φ σ f.hom.elem : G) := by
    change (catToHat φ).map f.hom = _
    rw [catToHat_map]
    have ha : f.hom.arrow = 𝟙 σ := IsScwol.hom_self_eq_id f.hom.arrow
    rw [ha]
    have hid : ComplexOfGroups.ofGroupElem φ (𝟙 σ) = (1 : G) := φ.elem_id σ
    rw [hid, mul_one]
  have h2 : (localCatToHat φ σ).map f =
      (ComplexOfGroups.ofGroupLocalHom φ σ f.hom.elem : G) :=
    localCatToHat_map_self φ σ f
  simpa using h1.trans h2.symm

/-! ### Equivalence with Friedman's sheaves over directed graphs -/

/-- Underlying functor `DigraphBarycentric Γ ⥤ ModuleCat K` associated to a `FriedmanSheaf`. -/
def toBarycentricFunctor {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E} (F : FriedmanSheaf.{uK, u, v, w'} K Γ) :
    Sheaf.{uK, max u v, max u v, w'} K (DigraphBarycentric Γ) where
  obj
    | .vertex v => F.vertexObj v
    | .edge e => F.edgeObj e
  map
    | .id x => 𝟙 _
    | .toSrc e => F.tailMap e
    | .toTgt e => F.headMap e
  map_id _ := rfl
  map_comp f g := by
    cases f with
    | id _ =>
      change _ = 𝟙 _ ≫ _
      rw [Category.id_comp]
      rfl
    | toSrc _ =>
      cases g with
      | id _ =>
        change _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        rfl
    | toTgt _ =>
      cases g with
      | id _ =>
        change _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        rfl

@[simp]
theorem toBarycentricFunctor_obj_vertex {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E} (F : FriedmanSheaf.{uK, u, v, w'} K Γ) (v : V) :
    (toBarycentricFunctor F).obj (.vertex v) = F.vertexObj v := by
  dsimp only [toBarycentricFunctor]

@[simp]
theorem toBarycentricFunctor_obj_edge {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E} (F : FriedmanSheaf.{uK, u, v, w'} K Γ) (e : E) :
    (toBarycentricFunctor F).obj (.edge e) = F.edgeObj e := by
  dsimp only [toBarycentricFunctor]

/-- Convert a `FriedmanSheaf` over a digraph `Γ` into a finite-dimensional sheaf over the
barycentric scwol `DigraphBarycentric Γ`. -/
def toBarycentricSheaf {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E} (F : FriedmanSheaf.{uK, u, v, w'} K Γ) :
    { G : Sheaf.{uK, max u v, max u v, w'} K (DigraphBarycentric Γ) //
        ∀ x, FiniteDimensional K (G.obj x) } :=
  ⟨toBarycentricFunctor F, fun x => by
    cases x with
    | vertex v => exact F.vertexFinDim v
    | edge e => exact F.edgeFinDim e⟩

/-- Convert a finite-dimensional sheaf over `DigraphBarycentric Γ` into a `FriedmanSheaf` over
the digraph `Γ`. -/
def ofBarycentricSheaf {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E}
    (G : { G : Sheaf.{uK, max u v, max u v, w'} K (DigraphBarycentric Γ) //
        ∀ x, FiniteDimensional K (G.obj x) }) :
    FriedmanSheaf.{uK, u, v, w'} K Γ where
  vertexObj v := G.1.obj (.vertex v)
  edgeObj e := G.1.obj (.edge e)
  vertexFinDim v := G.2 (.vertex v)
  edgeFinDim e := G.2 (.edge e)
  tailMap e := G.1.map (.toSrc e)
  headMap e := G.1.map (.toTgt e)

/-- Equivalence between Friedman's sheaves of finite-dimensional `K`-vector spaces over a directed
graph `Γ` and finite-dimensional sheaves over its barycentric scwol `DigraphBarycentric Γ`. -/
def friedmanSheafEquiv (K : Type uK) [Field K] {V : Type u} {E : Type v}
    (Γ : Digraph V E) :
    FriedmanSheaf.{uK, u, v, w'} K Γ ≃
      { G : Sheaf.{uK, max u v, max u v, w'} K (DigraphBarycentric Γ) //
          ∀ x, FiniteDimensional K (G.obj x) } where
  toFun := toBarycentricSheaf
  invFun := ofBarycentricSheaf
  left_inv F := by
    cases F
    rfl
  right_inv G := by
    rcases G with ⟨G, hG⟩
    apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases f with
    | id =>
      cases x with
      | vertex v =>
        change 𝟙 (G.obj (.vertex v)) = eqToHom rfl ≫ G.map (𝟙 (.vertex v)) ≫ eqToHom rfl
        simp
      | edge e =>
        change 𝟙 (G.obj (.edge e)) = eqToHom rfl ≫ G.map (𝟙 (.edge e)) ≫ eqToHom rfl
        simp
    | toSrc e =>
      change G.map (.toSrc e) = eqToHom rfl ≫ G.map (.toSrc e) ≫ eqToHom rfl
      simp
    | toTgt e =>
      change G.map (.toTgt e) = eqToHom rfl ≫ G.map (.toTgt e) ≫ eqToHom rfl
      simp

@[simp]
theorem friedmanSheafEquiv_apply {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E} (F : FriedmanSheaf.{uK, u, v, w'} K Γ) :
    friedmanSheafEquiv K Γ F = toBarycentricSheaf F := by
  dsimp only [friedmanSheafEquiv]
  rfl

@[simp]
theorem friedmanSheafEquiv_symm_apply {K : Type uK} [Field K] {V : Type u} {E : Type v}
    {Γ : Digraph V E}
    (G : { G : Sheaf.{uK, max u v, max u v, w'} K (DigraphBarycentric Γ) //
        ∀ x, FiniteDimensional K (G.obj x) }) :
    (friedmanSheafEquiv K Γ).symm G = ofBarycentricSheaf G := by
  dsimp only [friedmanSheafEquiv]
  rfl

/-! ### Sheaves over a group category as linear representations -/

/-- A sheaf of `K`-vector spaces over the one-object category `SingleObj G` is canonically
equivalent to a `K`-linear representation of `G` (`Rep K G`). -/
noncomputable def sheafOnGroupCatEquivRep (K : Type uK) [Field K]
    (G : Type w) [Group G] :
    Sheaf.{uK, 0, w, w'} K (SingleObj G) ≌ Rep.{w'} K G :=
  (Action.functorCategoryEquivalence (ModuleCat.{w'} K) G).symm.trans
    (Rep.repIsoAction.{w'} K G).symm

/-! ### Characterization of injectivity on local groups for sheaves -/

/-- A sheaf `F` over a complex of groups `Λ` is injective on local groups if and only if for
every object `σ`, the map `g ↦ F.map (localHom σ g)` from `G_σ` is injective. -/
theorem isInjectiveOnLocalGroups_sheaf_iff {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) :
    IsInjectiveOnLocalGroups F ↔
      ∀ σ : X, Function.Injective
        (fun g : Λ.localGroup σ => F.map (ComplexOfGroups.BHCategory.localHom σ g)) := by
  rw [isInjectiveOnLocalGroups_iff]
  constructor
  · intro hF σ g₁ g₂ hEq
    have := hF σ
    let f₁ : ComplexOfGroups.localSubcategoryObj Λ σ ⟶ ComplexOfGroups.localSubcategoryObj Λ σ :=
      ObjectProperty.homMk (ComplexOfGroups.BHCategory.localHom σ g₁)
    let f₂ : ComplexOfGroups.localSubcategoryObj Λ σ ⟶ ComplexOfGroups.localSubcategoryObj Λ σ :=
      ObjectProperty.homMk (ComplexOfGroups.BHCategory.localHom σ g₂)
    have hmap : (ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ F).map f₁ =
        (ComplexOfGroups.localSubcategoryIncl Λ σ ⋙ F).map f₂ :=
      hEq
    have hf : f₁ = f₂ := this.map_injective hmap
    have hhom : ComplexOfGroups.BHCategory.localHom σ g₁ =
        ComplexOfGroups.BHCategory.localHom σ g₂ :=
      congrArg (fun u => u.hom) hf
    simpa only [ComplexOfGroups.BHCategory.localHom_elem] using
      congrArg ComplexOfGroups.BHHom.elem hhom
  · intro hinj σ
    refine ⟨?_⟩
    intro x y f₁ f₂ hEq
    rcases x with ⟨⟨x₀⟩, hx⟩
    rcases y with ⟨⟨y₀⟩, hy⟩
    dsimp only at hx hy
    subst x₀
    subst y₀
    have h1 : f₁.hom = ComplexOfGroups.BHCategory.localHom σ f₁.hom.elem :=
      ComplexOfGroups.BHCategory.end_eq_localHom f₁.hom
    have h2 : f₂.hom = ComplexOfGroups.BHCategory.localHom σ f₂.hom.elem :=
      ComplexOfGroups.BHCategory.end_eq_localHom f₂.hom
    have hmap : F.map (ComplexOfGroups.BHCategory.localHom σ f₁.hom.elem) =
        F.map (ComplexOfGroups.BHCategory.localHom σ f₂.hom.elem) := by
      rw [← h1, ← h2]
      exact hEq
    have helem : f₁.hom.elem = f₂.hom.elem := hinj σ hmap
    have hhom : f₁.hom = f₂.hom := by rw [h1, h2, helem]
    cases f₁; cases f₂
    congr

/-! ### Forward direction: pullback of the tautological sheaf -/

/-- Given a morphism `φ : Λ → Θ(GL(V))` injective on local groups, the pullback of the
tautological sheaf on `GL(V)` along `catToHat φ` satisfies `SatisfiesDevPropertiesOfSpace _ V`
(for an arbitrary, possibly infinite-dimensional `K`-vector space `V`). -/
theorem onedirection_general {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w') [AddCommGroup V] [Module K V]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} (LinearMap.GeneralLinearGroup K V)))
    (hφ : φ.IsInjectiveOnLocalGroups) :
    SatisfiesDevPropertiesOfSpace
      (pullbackSheaf (catToHat φ) (tautologicalSheaf K V)) V := by
  rw [satisfiesDevPropertiesOfSpace_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    exact ⟨Iso.refl (ModuleCat.of K V)⟩
  · rw [allMorphismsInvertible_iff]
    intro σ τ f
    exact singleObj_functor_map_isIso (tautologicalSheaf K V) ((catToHat φ).map f)
  · rw [isInjectiveOnLocalGroups_iff]
    intro σ
    have hrest : ComplexOfGroups.localSubcategoryIncl Λ σ ⋙
        pullbackSheaf (catToHat φ) (tautologicalSheaf K V) =
        localCatToHat φ σ ⋙ tautologicalSheaf K V := by
      rw [pullbackSheaf_def, ← Functor.assoc, catToHat_restrict_eq_localCatToHat]
    rw [hrest]
    refine ⟨?_⟩
    intro x y f₁ f₂ hEq
    rcases x with ⟨⟨x₀⟩, hx⟩
    rcases y with ⟨⟨y₀⟩, hy⟩
    dsimp only at hx hy
    subst x₀
    subst y₀
    have hmap :
        (tautologicalSheaf K V).map
          (X := SingleObj.star (LinearMap.GeneralLinearGroup K V))
          (Y := SingleObj.star (LinearMap.GeneralLinearGroup K V))
          (ComplexOfGroups.ofGroupLocalHom φ σ f₁.hom.elem) =
        (tautologicalSheaf K V).map
          (X := SingleObj.star (LinearMap.GeneralLinearGroup K V))
          (Y := SingleObj.star (LinearMap.GeneralLinearGroup K V))
          (ComplexOfGroups.ofGroupLocalHom φ σ f₂.hom.elem) := by
      have h1 := localCatToHat_map_self φ σ f₁
      have h2 := localCatToHat_map_self φ σ f₂
      rw [← h1, ← h2]
      exact hEq
    have hgl : ComplexOfGroups.ofGroupLocalHom φ σ f₁.hom.elem =
        ComplexOfGroups.ofGroupLocalHom φ σ f₂.hom.elem :=
      tautologicalSheaf_map_injective K V hmap
    have helem : f₁.hom.elem = f₂.hom.elem :=
      (ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff φ).mp hφ σ hgl
    have hhom : f₁.hom = f₂.hom := by
      rw [ComplexOfGroups.BHCategory.end_eq_localHom f₁.hom,
        ComplexOfGroups.BHCategory.end_eq_localHom f₂.hom, helem]
    cases f₁; cases f₂
    congr

/-- When `V` is finite-dimensional over `K` and `φ : Λ → Θ(GL(V))` is injective on local groups,
the pullback sheaf `(catToHat φ)* Z_taut^V` satisfies the dev properties with rank
`Module.finrank K V`. -/
theorem onedirection_withRank {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w') [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} (LinearMap.GeneralLinearGroup K V)))
    (hφ : φ.IsInjectiveOnLocalGroups) :
    SatisfiesDevPropertiesWithRank
      (pullbackSheaf (catToHat φ) (tautologicalSheaf K V)) (Module.finrank K V) :=
  (onedirection_general V φ hφ).satisfiesDevPropertiesWithRank

/-- When `V` is finite-dimensional over `K` and `φ : Λ → Θ(GL(V))` is injective on local groups,
the pullback sheaf `(catToHat φ)* Z_taut^V` satisfies the dev properties. -/
theorem onedirection {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w') [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Λ.Hom (ComplexOfGroups.ofGroup.{u'} (LinearMap.GeneralLinearGroup K V)))
    (hφ : φ.IsInjectiveOnLocalGroups) :
    SatisfiesDevProperties (pullbackSheaf (catToHat φ) (tautologicalSheaf K V)) :=
  (onedirection_withRank V φ hφ).satisfiesDevProperties

/-- If `GL(V)` (for a finite-dimensional `K`-vector space `V`) witnesses the developability of
`Λ`, then there exists a sheaf over `Λ` satisfying the dev properties with rank
`Module.finrank K V`. -/
theorem exists_sheaf_devProperties_of_witnesses {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w') [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hw : WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V)) :
    ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ,
      SatisfiesDevPropertiesWithRank F (Module.finrank K V) := by
  rw [witnessesDevelopability_def] at hw
  obtain ⟨_, φ, hφ⟩ := hw
  exact ⟨pullbackSheaf (catToHat φ) (tautologicalSheaf K V), onedirection_withRank V φ hφ⟩

end

end Papers.arxiv_2202_05899
