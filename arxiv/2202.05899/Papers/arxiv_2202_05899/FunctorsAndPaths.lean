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

public import Papers.arxiv_2202_05899.Sheaves

/-!
# Conjugation Functors, Sheaf Paths, and the Developability Morphism

This module formalizes Subsections 4.2 and 4.3 of Joshua L. Faber, *Sheaves over complexes of
groups and developability* (`arXiv:2202.05899v1`):

- `conjGLFunctor` ($\widehat{L}$) and `conjGLNatIso` ($\eta^L_{\mathrm{GL}(V)}$): the functor
  between single-object categories of general linear groups induced by conjugation by a linear
  equivalence `L : V ≃ₗ[K] W`, together with the induced natural isomorphism on tautological
  sheaves.
- `localGLFunctor` ($\widehat{I}_\sigma$), `localGLFunctor_pullback_eq`, and `localGLNatIso`:
  the functor from the local full subcategory `S_σ ⊆ CΛ` to `SingleObj (GL(F(σ)))` and the
  commuting pullback diagram with the tautological sheaf.
- `arrowEquiv`, `sheafPath`, and `treeSheafPath` ($M_w$): linear equivalences between stalks
  obtained by composing invertible arrow maps along edge paths and unique paths in a maximal
  tree, together with functoriality under path concatenation, reversal, backtracking reduction,
  and tree-edge extension, as well as `sheafPathNatIso` ($\eta^{M_w}$).
- `localGroupFunctor` ($\widehat{\phi}_\sigma$), `localGroupHom` ($\phi_\sigma$),
  `arrowGLElem` ($\phi_g(a)$), `comp_relation_a`, `comp_relation_b`, `sheafDevelopabilityHom`,
  `sheafDevelopabilityHom_elem_mem_tree_eq_one`, and
  `sheafDevelopabilityHom_isInjectiveOnLocalGroups`: construction of a morphism
  `φ : Λ → Θ(GL(V))` from a sheaf with invertible morphisms and a family of stalk
  identifications, sending all arrows of a chosen maximal tree to `1` and injecting on local
  groups whenever the sheaf is injective on local groups.

All proofs use only standard Lean axioms.
-/

open CategoryTheory GeometricGroupTheory

namespace Papers.arxiv_2202_05899

universe uK u v w w' w₁ w₂

public section

/-! ### Conjugation functors on `GL(V)` and natural isomorphisms -/

/-- The functor `L̂ : SingleObj (GL(V)) ⥤ SingleObj (GL(W))` induced by conjugation
`ρ ↦ L ∘ ρ ∘ L⁻¹` by a linear equivalence `L : V ≃ₗ[K] W`. -/
def conjGLFunctor {K : Type uK} [Field K]
    {V : Type w₁} [AddCommGroup V] [Module K V]
    {W : Type w₂} [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) :
    SingleObj (LinearMap.GeneralLinearGroup K V) ⥤
      SingleObj (LinearMap.GeneralLinearGroup K W) :=
  SingleObj.mapHom (LinearMap.GeneralLinearGroup K V) (LinearMap.GeneralLinearGroup K W)
    (LinearMap.GeneralLinearGroup.congrLinearEquiv L).toMonoidHom

theorem conjGLFunctor_def {K : Type uK} [Field K]
    {V : Type w₁} [AddCommGroup V] [Module K V]
    {W : Type w₂} [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) :
    conjGLFunctor L =
      SingleObj.mapHom (LinearMap.GeneralLinearGroup K V) (LinearMap.GeneralLinearGroup K W)
        (LinearMap.GeneralLinearGroup.congrLinearEquiv L).toMonoidHom := by
  rfl

@[simp]
theorem conjGLFunctor_obj {K : Type uK} [Field K]
    {V : Type w₁} [AddCommGroup V] [Module K V]
    {W : Type w₂} [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) (x : SingleObj (LinearMap.GeneralLinearGroup K V)) :
    (conjGLFunctor L).obj x = SingleObj.star (LinearMap.GeneralLinearGroup K W) := by
  rfl

@[simp]
theorem conjGLFunctor_map {K : Type uK} [Field K]
    {V : Type w₁} [AddCommGroup V] [Module K V]
    {W : Type w₂} [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) {x y : SingleObj (LinearMap.GeneralLinearGroup K V)} (ρ : x ⟶ y) :
    (conjGLFunctor L).map ρ =
      LinearMap.GeneralLinearGroup.congrLinearEquiv L
        (ρ : LinearMap.GeneralLinearGroup K V) := by
  rfl

/-- Evaluation of `(conjGLFunctor L).map ρ` on a vector `w : W`. -/
theorem conjGLFunctor_map_apply {K : Type uK} [Field K]
    {V : Type w₁} [AddCommGroup V] [Module K V]
    {W : Type w₂} [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) {x y : SingleObj (LinearMap.GeneralLinearGroup K V)}
    (ρ : x ⟶ y) (w : W) :
    Units.val ((conjGLFunctor L).map ρ : LinearMap.GeneralLinearGroup K W) w =
      L (Units.val (ρ : LinearMap.GeneralLinearGroup K V) (L.symm w)) := by
  rfl

/-- The natural isomorphism `η^L_{GL(V)} : Z_taut^V ≅ (L̂)* Z_taut^W` whose component at the
unique object is `L`. -/
def conjGLNatIso {K : Type uK} [Field K]
    {V W : Type w'} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) :
    tautologicalSheaf K V ≅ pullbackSheaf (conjGLFunctor L) (tautologicalSheaf K W) :=
  NatIso.ofComponents (fun _ => L.toModuleIso) fun ρ => by
    ext v
    let v' : V := v
    change L (Units.val (ρ : LinearMap.GeneralLinearGroup K V) v') =
      Units.val ((conjGLFunctor L).map ρ : LinearMap.GeneralLinearGroup K W) (L v')
    rw [conjGLFunctor_map_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem conjGLNatIso_hom_app {K : Type uK} [Field K]
    {V W : Type w'} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) (x : SingleObj (LinearMap.GeneralLinearGroup K V)) :
    (conjGLNatIso L).hom.app x = L.toModuleIso.hom := by
  rfl

@[simp]
theorem conjGLNatIso_inv_app {K : Type uK} [Field K]
    {V W : Type w'} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V ≃ₗ[K] W) (x : SingleObj (LinearMap.GeneralLinearGroup K V)) :
    (conjGLNatIso L).inv.app x = L.toModuleIso.inv := by
  rfl

/-! ### The local general-linear functor `Î_σ` -/

/-- The invertible endomorphism of the stalk `F(σ)` induced by a local group element `g ∈ G_σ`. -/
def localGroupGL {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) (g : Λ.localGroup σ) :
    LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ)) where
  val := (F.map (ComplexOfGroups.BHCategory.localHom σ g)).hom
  inv := (F.map (ComplexOfGroups.BHCategory.localHom σ g⁻¹)).hom
  val_inv := by
    ext v
    have hcomp :
        F.map (ComplexOfGroups.BHCategory.localHom σ g⁻¹) ≫
          F.map (ComplexOfGroups.BHCategory.localHom σ g) =
          𝟙 (F.obj (ComplexOfGroups.BHCategory.mk σ)) := by
      rw [← F.map_comp, ComplexOfGroups.BHCategory.localHom_mul, mul_inv_cancel,
        ComplexOfGroups.BHCategory.localHom_one, F.map_id]
    exact congrArg (fun f => f v) hcomp
  inv_val := by
    ext v
    have hcomp :
        F.map (ComplexOfGroups.BHCategory.localHom σ g) ≫
          F.map (ComplexOfGroups.BHCategory.localHom σ g⁻¹) =
          𝟙 (F.obj (ComplexOfGroups.BHCategory.mk σ)) := by
      rw [← F.map_comp, ComplexOfGroups.BHCategory.localHom_mul, inv_mul_cancel,
        ComplexOfGroups.BHCategory.localHom_one, F.map_id]
    exact congrArg (fun f => f v) hcomp

@[simp]
theorem localGroupGL_val {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) (g : Λ.localGroup σ) :
    (localGroupGL F σ g).val = (F.map (ComplexOfGroups.BHCategory.localHom σ g)).hom := by
  rfl

@[simp]
theorem localGroupGL_one {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    localGroupGL F σ 1 = 1 := by
  apply Units.ext
  change (F.map (ComplexOfGroups.BHCategory.localHom σ 1)).hom = LinearMap.id
  rw [ComplexOfGroups.BHCategory.localHom_one, F.map_id]
  rfl

@[simp]
theorem localGroupGL_mul {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) (g h : Λ.localGroup σ) :
    localGroupGL F σ (g * h) = localGroupGL F σ g * localGroupGL F σ h := by
  apply Units.ext
  change (F.map (ComplexOfGroups.BHCategory.localHom σ (g * h))).hom =
    (F.map (ComplexOfGroups.BHCategory.localHom σ g)).hom.comp
      (F.map (ComplexOfGroups.BHCategory.localHom σ h)).hom
  rw [← ComplexOfGroups.BHCategory.localHom_mul, F.map_comp]
  rfl

/-- The local group representation `G_σ →* GL(F(σ))` induced by a sheaf `F`. -/
def localGroupGLHom {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    Λ.localGroup σ →* LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ)) where
  toFun := localGroupGL F σ
  map_one' := localGroupGL_one F σ
  map_mul' := localGroupGL_mul F σ

@[simp]
theorem localGroupGLHom_apply {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) (g : Λ.localGroup σ) :
    localGroupGLHom F σ g = localGroupGL F σ g := by
  rfl

/-- The local general-linear functor `Î_σ : S_σ ⥤ SingleObj (GL(F(σ)))` sending the local full
subcategory `S_σ` to the group category of `GL(F(σ))`. -/
def localGLFunctor {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    ComplexOfGroups.localSubcategory Λ σ ⥤
      SingleObj (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ))) :=
  ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ ⋙
    ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ) ⋙
    SingleObj.mapHom (Λ.localGroup σ)
      (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ)))
      (localGroupGLHom F σ)

theorem localGLFunctor_def {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    localGLFunctor F σ =
      ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ ⋙
        ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ) ⋙
        SingleObj.mapHom (Λ.localGroup σ)
          (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ)))
          (localGroupGLHom F σ) := by
  rfl

@[simp]
theorem localGLFunctor_obj {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X)
    (x : ComplexOfGroups.localSubcategory Λ σ) :
    (localGLFunctor F σ).obj x =
      SingleObj.star
        (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk σ))) := by
  rfl

@[simp]
theorem localGLFunctor_map_self {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X)
    (f : ComplexOfGroups.localSubcategoryObj Λ σ ⟶ ComplexOfGroups.localSubcategoryObj Λ σ) :
    (localGLFunctor F σ).map f = localGroupGL F σ f.hom.elem := by
  change localGroupGLHom F σ
      ((ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ)).map
        ((ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ).map f)) = _
  rw [ComplexOfGroups.bhToHat_map, ComplexOfGroups.localSubcategoryToBHLocal_map_elem]
  rfl

/-- Strict equality of pullback sheaves `i_σ* F = Î_σ* Z_taut^{F(σ)}` on the local subcategory
`S_σ`. -/
theorem localGLFunctor_pullback_eq {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    pullbackSheaf (ComplexOfGroups.localSubcategoryIncl Λ σ) F =
      pullbackSheaf (localGLFunctor F σ)
        (tautologicalSheaf K (F.obj (ComplexOfGroups.BHCategory.mk σ))) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro x
    rcases x with ⟨⟨x₀⟩, hx⟩
    dsimp only at hx
    subst x₀
    rfl
  · intro x y f
    rcases x with ⟨⟨x₀⟩, hx⟩
    rcases y with ⟨⟨y₀⟩, hy⟩
    dsimp only at hx hy
    subst x₀
    subst y₀
    change F.map f.hom =
      eqToHom rfl ≫
        (tautologicalSheaf K (F.obj (ComplexOfGroups.BHCategory.mk σ))).map
          ((localGLFunctor F σ).map f) ≫
        eqToHom rfl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, tautologicalSheaf_map]
    have hmap : (localGLFunctor F σ).map f = localGroupGL F σ f.hom.elem :=
      localGLFunctor_map_self F σ f
    have hf : f.hom = ComplexOfGroups.BHCategory.localHom σ f.hom.elem :=
      ComplexOfGroups.BHCategory.end_eq_localHom f.hom
    rw [hmap, localGroupGL_val]
    conv_lhs => rw [hf]
    rfl

/-- Natural isomorphism `i_σ* F ≅ Î_σ* Z_taut^{F(σ)}` expressing the commuting diagram for the
local general-linear functor `Î_σ`. -/
def localGLNatIso {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    pullbackSheaf (ComplexOfGroups.localSubcategoryIncl Λ σ) F ≅
      pullbackSheaf (localGLFunctor F σ)
        (tautologicalSheaf K (F.obj (ComplexOfGroups.BHCategory.mk σ))) :=
  eqToIso (localGLFunctor_pullback_eq F σ)

@[simp]
theorem localGLNatIso_hom_app_obj {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ) (σ : X) :
    (localGLNatIso F σ).hom.app (ComplexOfGroups.localSubcategoryObj Λ σ) =
      𝟙 (F.obj (ComplexOfGroups.BHCategory.mk σ)) := by
  dsimp only [localGLNatIso]
  rw [eqToIso.hom, eqToHom_app]
  exact eqToHom_refl _ rfl

/-! ### Sheaf paths along edge paths and maximal trees -/

/-- The linear equivalence `F(σ) ≃ₗ[K] F(τ)` induced by an arrow `a : σ ⟶ τ` when all morphisms
of the sheaf `F` are invertible. -/
noncomputable def arrowEquiv {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {σ τ : X} (a : σ ⟶ τ) :
    F.obj (ComplexOfGroups.BHCategory.mk σ) ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk τ) :=
  let _ : IsIso (F.map (ComplexOfGroups.BHCategory.arrowHom a)) :=
    (allMorphismsInvertible_iff F).mp hinv (ComplexOfGroups.BHCategory.arrowHom a)
  (asIso (F.map (ComplexOfGroups.BHCategory.arrowHom a))).toLinearEquiv

@[simp]
theorem arrowEquiv_apply {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {σ τ : X} (a : σ ⟶ τ)
    (x : F.obj (ComplexOfGroups.BHCategory.mk σ)) :
    arrowEquiv F hinv a x = F.map (ComplexOfGroups.BHCategory.arrowHom a) x := by
  rfl

/-- The linear equivalence `F(v) ≃ₗ[K] F(w)` induced by an oriented edge
`e : OrientedEdge X v w`. -/
noncomputable def orientedEdgeEquiv {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) :
    {v w : X} → OrientedEdge X v w →
      (F.obj (ComplexOfGroups.BHCategory.mk v) ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk w))
  | _, _, .fwd a => arrowEquiv F hinv a
  | _, _, .bwd a => (arrowEquiv F hinv a).symm

@[simp]
theorem orientedEdgeEquiv_fwd {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v w : X} (a : v ⟶ w) :
    orientedEdgeEquiv F hinv (.fwd a) = arrowEquiv F hinv a := by
  rfl

@[simp]
theorem orientedEdgeEquiv_bwd {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v w : X} (a : w ⟶ v) :
    orientedEdgeEquiv F hinv (.bwd a) = (arrowEquiv F hinv a).symm := by
  rfl

@[simp]
theorem orientedEdgeEquiv_rev {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v w : X} (e : OrientedEdge X v w) :
    orientedEdgeEquiv F hinv e.rev = (orientedEdgeEquiv F hinv e).symm := by
  cases e with
  | fwd a =>
    rw [OrientedEdge.rev_fwd, orientedEdgeEquiv_bwd, orientedEdgeEquiv_fwd]
  | bwd a =>
    rw [OrientedEdge.rev_bwd, orientedEdgeEquiv_fwd, orientedEdgeEquiv_bwd,
      LinearEquiv.symm_symm]

/-- The sheaf path `M_p : F(v) ≃ₗ[K] F(w)` obtained by composing the invertible linear maps
induced by `F` along an edge path `p : EdgePath X v w`. -/
noncomputable def sheafPath {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) :
    {v w : X} → EdgePath X v w →
      (F.obj (ComplexOfGroups.BHCategory.mk v) ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk w))
  | v, _, .nil _ => LinearEquiv.refl K (F.obj (ComplexOfGroups.BHCategory.mk v))
  | _, _, .cons e p => (orientedEdgeEquiv F hinv e).trans (sheafPath F hinv p)

@[simp]
theorem sheafPath_nil {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) (v : X) :
    sheafPath F hinv (.nil v) = LinearEquiv.refl K (F.obj (ComplexOfGroups.BHCategory.mk v)) := by
  rfl

@[simp]
theorem sheafPath_cons {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v u w : X}
    (e : OrientedEdge X v u) (p : EdgePath X u w) :
    sheafPath F hinv (.cons e p) = (orientedEdgeEquiv F hinv e).trans (sheafPath F hinv p) := by
  rfl

theorem sheafPath_cons_fwd {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v u w : X}
    (a : v ⟶ u) (p : EdgePath X u w) :
    sheafPath F hinv (.cons (.fwd a) p) = (arrowEquiv F hinv a).trans (sheafPath F hinv p) := by
  rfl

theorem sheafPath_cons_bwd {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v u w : X}
    (a : u ⟶ v) (p : EdgePath X u w) :
    sheafPath F hinv (.cons (.bwd a) p) =
      (arrowEquiv F hinv a).symm.trans (sheafPath F hinv p) := by
  rfl

@[simp]
theorem sheafPath_append {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v u w : X}
    (p : EdgePath X v u) (q : EdgePath X u w) :
    sheafPath F hinv (p.append q) = (sheafPath F hinv p).trans (sheafPath F hinv q) := by
  induction p with
  | nil _ =>
    rw [EdgePath.nil_append, sheafPath_nil, LinearEquiv.refl_trans]
  | cons e p ih =>
    rw [EdgePath.cons_append, sheafPath_cons, sheafPath_cons, ih, LinearEquiv.trans_assoc]

@[simp]
theorem sheafPath_reverse {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v w : X} (p : EdgePath X v w) :
    sheafPath F hinv p.reverse = (sheafPath F hinv p).symm := by
  induction p with
  | nil _ =>
    rw [EdgePath.reverse_nil, sheafPath_nil, LinearEquiv.refl_symm]
  | cons e p ih =>
    rw [EdgePath.reverse_cons, sheafPath_append, ih, sheafPath_cons, sheafPath_cons,
      sheafPath_nil, LinearEquiv.trans_refl, orientedEdgeEquiv_rev]
    ext x
    rfl

/-- Backtracking reduction does not change the linear equivalence induced by a sheaf path. -/
@[simp]
theorem sheafPath_reduce {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {v w : X} (p : EdgePath X v w) :
    sheafPath F hinv p.reduce = sheafPath F hinv p := by
  induction p with
  | nil _ =>
    rw [EdgePath.reduce_nil]
  | cons e p ih =>
    have hsplit : EdgePath.cons e p = (EdgePath.cons e (.nil _)).append p := by
      rw [EdgePath.cons_append, EdgePath.nil_append]
    rw [hsplit, EdgePath.reduce_append_right]
    have hr : p.reduce.IsReduced := EdgePath.reduce_isReduced p
    have hstep :
        sheafPath F hinv ((EdgePath.cons e (.nil _)).append p.reduce).reduce =
          (orientedEdgeEquiv F hinv e).trans (sheafPath F hinv p.reduce) := by
      generalize hq : p.reduce = q at hr ⊢
      cases q with
      | nil _ =>
        rw [EdgePath.cons_append, EdgePath.nil_append,
          EdgePath.reduce_eq_self (EdgePath.isReduced_singleton e), sheafPath_cons]
      | cons e' q' =>
        rw [EdgePath.cons_append, EdgePath.nil_append]
        by_cases hc : OrientedEdge.IsCancel e e'
        · rcases (OrientedEdge.isCancel_iff e e').mp hc with ⟨rfl, rfl⟩
          let s : EdgePath X _ _ := EdgePath.cons e.rev (.nil _)
          have hsrev : s.reverse = EdgePath.cons e (.nil _) := by
            simp [s, EdgePath.reverse_cons, EdgePath.reverse_nil, EdgePath.nil_append,
              OrientedEdge.rev_rev]
          have hcat : EdgePath.cons e (EdgePath.cons e.rev q') =
              (s.reverse.append s).append q' := by
            rw [hsrev, EdgePath.cons_append, EdgePath.nil_append, EdgePath.cons_append,
              EdgePath.cons_append, EdgePath.nil_append]
          rw [hcat, EdgePath.reduce_append_left, EdgePath.reduce_reverse_append,
            EdgePath.nil_append, EdgePath.reduce_eq_self (EdgePath.isReduced_tail hr)]
          rw [sheafPath_cons, ← LinearEquiv.trans_assoc, orientedEdgeEquiv_rev,
            LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
        · have hred : (EdgePath.cons e (EdgePath.cons e' q')).IsReduced :=
            (EdgePath.isReduced_cons_cons e e' q').mpr ⟨hc, hr⟩
          rw [EdgePath.reduce_eq_self hred, sheafPath_cons]
    rw [hstep, ih, sheafPath_append, sheafPath_cons, sheafPath_nil, LinearEquiv.trans_refl]

/-- The sheaf path `M_w : F(v) ≃ₗ[K] F(w)` along the unique reduced path `p_T(v, w)` in a
maximal tree `T`. -/
noncomputable def treeSheafPath {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    (T : ScwolTree X) (hT : T.IsMaximal) (v w : X) :
    F.obj (ComplexOfGroups.BHCategory.mk v) ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk w) :=
  sheafPath F hinv (T.uniqueTreePath (ScwolTree.mem_of_isMaximal hT v)
    (ScwolTree.mem_of_isMaximal hT w))

@[simp]
theorem treeSheafPath_self {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    (T : ScwolTree X) (hT : T.IsMaximal) (v : X) :
    treeSheafPath F hinv T hT v v =
      LinearEquiv.refl K (F.obj (ComplexOfGroups.BHCategory.mk v)) := by
  simp [treeSheafPath]

/-- Along any arrow `a : σ ⟶ τ` lying in a maximal tree `T`, the tree sheaf path to `τ` is
obtained by extending the tree sheaf path to `σ` by `arrowEquiv F hinv a`. -/
theorem treeSheafPath_edge_eq {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    (T : ScwolTree X) (hT : T.IsMaximal) (v : X) {σ τ : X}
    {a : σ ⟶ τ} (ha : a ∈ T.arrows σ τ) :
    treeSheafPath F hinv T hT v τ =
      (treeSheafPath F hinv T hT v σ).trans (arrowEquiv F hinv a) := by
  have hcases := T.uniqueTreePath_edge_cases (ScwolTree.mem_of_isMaximal hT v) ha
  rcases hcases with h1 | h2
  · change sheafPath F hinv
      (T.uniqueTreePath (ScwolTree.mem_of_isMaximal hT v) (T.tgt_mem ha)) = _
    rw [h1, sheafPath_append, sheafPath_cons_fwd, sheafPath_nil, LinearEquiv.trans_refl]
    rfl
  · have hσ : treeSheafPath F hinv T hT v σ =
        (treeSheafPath F hinv T hT v τ).trans (arrowEquiv F hinv a).symm := by
      change sheafPath F hinv
        (T.uniqueTreePath (ScwolTree.mem_of_isMaximal hT v) (T.src_mem ha)) = _
      rw [h2, sheafPath_append, sheafPath_cons_bwd, sheafPath_nil, LinearEquiv.trans_refl]
      rfl
    rw [hσ, LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

/-- The natural isomorphism `η^{M_w} : Z_taut^{F(v)} ≅ (M̂_w)* Z_taut^{F(w)}` induced by a tree
sheaf path `M_w`. -/
noncomputable def sheafPathNatIso {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    (T : ScwolTree X) (hT : T.IsMaximal) (v w : X) :
    tautologicalSheaf K (F.obj (ComplexOfGroups.BHCategory.mk v)) ≅
      pullbackSheaf (conjGLFunctor (treeSheafPath F hinv T hT v w))
        (tautologicalSheaf K (F.obj (ComplexOfGroups.BHCategory.mk w))) :=
  conjGLNatIso (treeSheafPath F hinv T hT v w)

/-! ### Local group functors, group homomorphisms, and the developability morphism -/

/-- The local group homomorphism `φ_σ : G_σ →* GL(V)` given by `g ↦ M_σ⁻¹ ∘ F(g, 1_σ) ∘ M_σ`. -/
def localGroupHom {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X) :
    Λ.localGroup σ →* LinearMap.GeneralLinearGroup K V :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv (M σ).symm).toMonoidHom.comp
    (localGroupGLHom F σ)

@[simp]
theorem localGroupHom_apply_vec {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X)
    (g : Λ.localGroup σ) (v : V) :
    Units.val (localGroupHom F M σ g) v =
      (M σ).symm (F.map (ComplexOfGroups.BHCategory.localHom σ g) (M σ v)) := by
  rfl

/-- The local group functor `φ̂_σ : CΘ(G_σ) ⥤ SingleObj (GL(V))` induced by a sheaf `F` and a
family of stalk identifications `M : ∀ σ, V ≃ₗ[K] F(σ)`. -/
def localGroupFunctor {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X) :
    ComplexOfGroups.BHCategory (ComplexOfGroups.ofGroup.{0} (Λ.localGroup σ)) ⥤
      SingleObj (LinearMap.GeneralLinearGroup K V) :=
  ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ) ⋙
    SingleObj.mapHom (Λ.localGroup σ) (LinearMap.GeneralLinearGroup K V)
      (localGroupHom F M σ)

theorem localGroupFunctor_def {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X) :
    localGroupFunctor F M σ =
      ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ) ⋙
        SingleObj.mapHom (Λ.localGroup σ) (LinearMap.GeneralLinearGroup K V)
          (localGroupHom F M σ) := by
  rfl

@[simp]
theorem localGroupFunctor_obj {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X)
    (x : ComplexOfGroups.BHCategory (ComplexOfGroups.ofGroup.{0} (Λ.localGroup σ))) :
    (localGroupFunctor F M σ).obj x = SingleObj.star (LinearMap.GeneralLinearGroup K V) := by
  rfl

@[simp]
theorem localGroupFunctor_map {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X)
    {x y : ComplexOfGroups.BHCategory (ComplexOfGroups.ofGroup.{0} (Λ.localGroup σ))}
    (f : x ⟶ y) :
    (localGroupFunctor F M σ).map f = localGroupHom F M σ f.elem := by
  change localGroupHom F M σ ((ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ)).map f) = _
  rw [ComplexOfGroups.bhToHat_map]

/-- The local group functor factors as the equivalence `CΘ(G_σ) ⥤ S_σ` followed by
`localGLFunctor F σ` and conjugation by `(M σ).symm`. -/
theorem localGroupFunctor_eq_comp {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X) :
    localGroupFunctor F M σ =
      ComplexOfGroups.bhLocalToLocalSubcategory.{u, v, w, 0} Λ σ ⋙
        localGLFunctor F σ ⋙
        conjGLFunctor (M σ).symm := by
  have hcomp :
      ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ ⋙ localGroupFunctor F M σ =
        localGLFunctor F σ ⋙ conjGLFunctor (M σ).symm := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [localGroupFunctor_map, conjGLFunctor_map]
    change localGroupHom F M σ
        ((ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ).map f).elem =
      LinearMap.GeneralLinearGroup.congrLinearEquiv (M σ).symm
        (localGroupGLHom F σ
          ((ComplexOfGroups.bhToHat.{0, w} (Λ.localGroup σ)).map
            ((ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ).map f)))
    rw [ComplexOfGroups.bhToHat_map]
    rfl
  calc
    localGroupFunctor F M σ
      = 𝟭 _ ⋙ localGroupFunctor F M σ := (Functor.id_comp _).symm
    _ = (ComplexOfGroups.bhLocalToLocalSubcategory.{u, v, w, 0} Λ σ ⋙
          ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ) ⋙
          localGroupFunctor F M σ := by
        rw [ComplexOfGroups.inv_comp_localSubcategoryToBHLocal]
    _ = ComplexOfGroups.bhLocalToLocalSubcategory.{u, v, w, 0} Λ σ ⋙
          (ComplexOfGroups.localSubcategoryToBHLocal.{u, v, w, 0} Λ σ ⋙
            localGroupFunctor F M σ) := by
        rw [Functor.assoc]
    _ = ComplexOfGroups.bhLocalToLocalSubcategory.{u, v, w, 0} Λ σ ⋙
          localGLFunctor F σ ⋙ conjGLFunctor (M σ).symm := by
        rw [hcomp]

/-- If `F` is injective on local groups, then each local group homomorphism `φ_σ : G_σ →* GL(V)`
is injective. -/
theorem localGroupHom_injective {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    (hinj : IsInjectiveOnLocalGroups F) (σ : X) :
    Function.Injective (localGroupHom F M σ) := by
  intro g₁ g₂ hEq
  have hgl : localGroupGL F σ g₁ = localGroupGL F σ g₂ :=
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (M σ).symm).injective hEq
  have hmap : F.map (ComplexOfGroups.BHCategory.localHom σ g₁) =
      F.map (ComplexOfGroups.BHCategory.localHom σ g₂) := by
    ext v
    exact congrArg (fun u => u.val v) hgl
  exact (isInjectiveOnLocalGroups_sheaf_iff F).mp hinj σ hmap

/-- If `F` is injective on local groups, then each local group functor `φ̂_σ` is faithful. -/
theorem localGroupFunctor_faithful {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    (hinj : IsInjectiveOnLocalGroups F) (σ : X) :
    (localGroupFunctor F M σ).Faithful := by
  refine ⟨?_⟩
  intro x y f₁ f₂ hEq
  rw [localGroupFunctor_map, localGroupFunctor_map] at hEq
  have helem : f₁.elem = f₂.elem := localGroupHom_injective F M hinj σ hEq
  rcases x with ⟨sx⟩
  rcases y with ⟨sy⟩
  have hsx := TrivialScwol.eq_pt sx
  have hsy := TrivialScwol.eq_pt sy
  subst hsx
  subst hsy
  apply ComplexOfGroups.BHHom.ext
  · rw [IsScwol.hom_self_eq_id f₁.arrow, IsScwol.hom_self_eq_id f₂.arrow]
  · exact helem

/-- The element `φ_g(a) = M_{t(a)}⁻¹ ∘ F(g, a) ∘ M_{i(a)} ∈ GL(V)` associated to an arrow
`a : σ ⟶ τ` and a group element `g ∈ G_τ`. -/
noncomputable def arrowGLElem {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup τ) :
    LinearMap.GeneralLinearGroup K V :=
  let f : (ComplexOfGroups.BHCategory.mk σ : ComplexOfGroups.BHCategory Λ) ⟶
      ComplexOfGroups.BHCategory.mk τ := ⟨a, g⟩
  let _ : IsIso (F.map f) := (allMorphismsInvertible_iff F).mp hinv f
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (((M σ).trans (asIso (F.map f)).toLinearEquiv).trans (M τ).symm)

@[simp]
theorem arrowGLElem_apply_vec {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup τ) (v : V) :
    Units.val (arrowGLElem F hinv M a g) v =
      (M τ).symm
        (F.map (⟨a, g⟩ : (ComplexOfGroups.BHCategory.mk σ : ComplexOfGroups.BHCategory Λ) ⟶
          ComplexOfGroups.BHCategory.mk τ) (M σ v)) := by
  rfl

/-- Evaluation of `arrowGLElem F hinv M a 1` on a vector `v : V`. -/
theorem arrowGLElem_one_apply_vec {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ : X} (a : σ ⟶ τ) (v : V) :
    Units.val (arrowGLElem F hinv M a 1) v =
      (M τ).symm (F.map (ComplexOfGroups.BHCategory.arrowHom a) (M σ v)) := by
  have ha :
      (⟨a, 1⟩ : (ComplexOfGroups.BHCategory.mk σ : ComplexOfGroups.BHCategory Λ) ⟶
          ComplexOfGroups.BHCategory.mk τ) =
        ComplexOfGroups.BHCategory.arrowHom a := by
    apply ComplexOfGroups.BHHom.ext
    · exact (ComplexOfGroups.BHCategory.arrowHom_arrow a).symm
    · exact (ComplexOfGroups.BHCategory.arrowHom_elem a).symm
  rw [arrowGLElem_apply_vec, ha]

/-- Conjugation compatibility in `ModuleCat K` for a sheaf with invertible morphisms:
`F(g, 1_{i(a)}) = F(1, a) ≫ F(ψ_a(g), 1_{t(a)}) ≫ F(1, a)⁻¹` (written in categorical order). -/
theorem comp_relation_a {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ) :
    let _ : IsIso (F.map (ComplexOfGroups.BHCategory.arrowHom a)) :=
      (allMorphismsInvertible_iff F).mp hinv (ComplexOfGroups.BHCategory.arrowHom a)
    F.map (ComplexOfGroups.BHCategory.localHom σ g) =
      F.map (ComplexOfGroups.BHCategory.arrowHom a) ≫
        F.map (ComplexOfGroups.BHCategory.localHom τ (Λ.hom a g)) ≫
        inv (F.map (ComplexOfGroups.BHCategory.arrowHom a)) := by
  let _ : IsIso (F.map (ComplexOfGroups.BHCategory.arrowHom a)) :=
    (allMorphismsInvertible_iff F).mp hinv (ComplexOfGroups.BHCategory.arrowHom a)
  have hcomm :
      F.map (ComplexOfGroups.BHCategory.localHom σ g) ≫
          F.map (ComplexOfGroups.BHCategory.arrowHom a) =
        F.map (ComplexOfGroups.BHCategory.arrowHom a) ≫
          F.map (ComplexOfGroups.BHCategory.localHom τ (Λ.hom a g)) := by
    rw [← F.map_comp, ← F.map_comp, ComplexOfGroups.BHCategory.localHom_comp_arrowHom]
  rw [← Category.comp_id (F.map (ComplexOfGroups.BHCategory.localHom σ g)),
    ← IsIso.hom_inv_id (F.map (ComplexOfGroups.BHCategory.arrowHom a)),
    ← Category.assoc, hcomm, Category.assoc]

/-- Composition twist compatibility in `ModuleCat K` for a sheaf `F`:
`F(1, b) ≫ F(1, a) = F(1, b ≫ a) ≫ F(g_{a,b}, 1_{t(a)})` (written in categorical order). -/
theorem comp_relation_b {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ) :
    F.map (ComplexOfGroups.BHCategory.arrowHom b) ≫
        F.map (ComplexOfGroups.BHCategory.arrowHom a) =
      F.map (ComplexOfGroups.BHCategory.arrowHom (b ≫ a)) ≫
        F.map (ComplexOfGroups.BHCategory.localHom ρ (Λ.twist a b)) := by
  rw [← F.map_comp, ← F.map_comp, ComplexOfGroups.BHCategory.arrowHom_comp_arrowHom]

private theorem sheafDevelopabilityHom_ad_eq {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ : X} (a : σ ⟶ τ) (g : Λ.localGroup σ) :
    arrowGLElem F hinv M a 1 * localGroupHom F M σ g * (arrowGLElem F hinv M a 1)⁻¹ =
      localGroupHom F M τ (Λ.hom a g) := by
  have hmul :
      arrowGLElem F hinv M a 1 * localGroupHom F M σ g =
        localGroupHom F M τ (Λ.hom a g) * arrowGLElem F hinv M a 1 := by
    apply Units.ext
    ext v
    have hcomm :
        F.map (ComplexOfGroups.BHCategory.localHom σ g) ≫
            F.map (ComplexOfGroups.BHCategory.arrowHom a) =
          F.map (ComplexOfGroups.BHCategory.arrowHom a) ≫
            F.map (ComplexOfGroups.BHCategory.localHom τ (Λ.hom a g)) := by
      rw [← F.map_comp, ← F.map_comp, ComplexOfGroups.BHCategory.localHom_comp_arrowHom]
    have hv :
        F.map (ComplexOfGroups.BHCategory.arrowHom a)
            (F.map (ComplexOfGroups.BHCategory.localHom σ g) (M σ v)) =
          F.map (ComplexOfGroups.BHCategory.localHom τ (Λ.hom a g))
            (F.map (ComplexOfGroups.BHCategory.arrowHom a) (M σ v)) :=
      congrArg (fun f => f (M σ v)) hcomm
    change
      Units.val (arrowGLElem F hinv M a 1) (Units.val (localGroupHom F M σ g) v) =
      Units.val (localGroupHom F M τ (Λ.hom a g)) (Units.val (arrowGLElem F hinv M a 1) v)
    rw [arrowGLElem_one_apply_vec, localGroupHom_apply_vec, localGroupHom_apply_vec,
      arrowGLElem_one_apply_vec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      hv]
  rw [hmul, mul_inv_cancel_right]

private theorem sheafDevelopabilityHom_comp_eq {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ ρ : X} (a : τ ⟶ ρ) (b : σ ⟶ τ) :
    localGroupHom F M ρ (Λ.twist a b) * arrowGLElem F hinv M (b ≫ a) 1 =
      arrowGLElem F hinv M a 1 * arrowGLElem F hinv M b 1 := by
  apply Units.ext
  ext v
  have hcomp := comp_relation_b F a b
  have hv :
      F.map (ComplexOfGroups.BHCategory.arrowHom a)
          (F.map (ComplexOfGroups.BHCategory.arrowHom b) (M σ v)) =
        F.map (ComplexOfGroups.BHCategory.localHom ρ (Λ.twist a b))
          (F.map (ComplexOfGroups.BHCategory.arrowHom (b ≫ a)) (M σ v)) :=
    congrArg (fun f => f (M σ v)) hcomp
  change
    Units.val (localGroupHom F M ρ (Λ.twist a b))
      (Units.val (arrowGLElem F hinv M (b ≫ a) 1) v) =
    Units.val (arrowGLElem F hinv M a 1)
      (Units.val (arrowGLElem F hinv M b 1) v)
  rw [localGroupHom_apply_vec, arrowGLElem_one_apply_vec, arrowGLElem_one_apply_vec,
    arrowGLElem_one_apply_vec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    hv]

/-- The morphism of complexes of groups `φ : Λ → Θ(GL(V))` constructed from a sheaf `F` with
invertible morphisms and a family of stalk identifications `M : ∀ σ, V ≃ₗ[K] F(σ)`. -/
noncomputable def sheafDevelopabilityHom {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) :
    Λ.Hom (ComplexOfGroups.ofGroup.{0} (LinearMap.GeneralLinearGroup K V)) :=
  ComplexOfGroups.ofGroupHomMk
    (localGroupHom F M)
    (fun a => arrowGLElem F hinv M a 1)
    (sheafDevelopabilityHom_ad_eq F hinv M)
    (sheafDevelopabilityHom_comp_eq F hinv M)

@[simp]
theorem sheafDevelopabilityHom_localHom {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ)) (σ : X) :
    (sheafDevelopabilityHom F hinv M).localHom σ = localGroupHom F M σ := by
  exact ComplexOfGroups.ofGroupHomMk_localHom (localGroupHom F M)
    (fun a => arrowGLElem F hinv M a 1) (sheafDevelopabilityHom_ad_eq F hinv M)
    (sheafDevelopabilityHom_comp_eq F hinv M) σ

@[simp]
theorem sheafDevelopabilityHom_elem {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    {σ τ : X} (a : σ ⟶ τ) :
    (sheafDevelopabilityHom F hinv M).elem a = arrowGLElem F hinv M a 1 := by
  exact ComplexOfGroups.ofGroupHomMk_elem (localGroupHom F M)
    (fun a => arrowGLElem F hinv M a 1) (sheafDevelopabilityHom_ad_eq F hinv M)
    (sheafDevelopabilityHom_comp_eq F hinv M) a

/-- When the stalk identifications are given by `treeSheafPath` along a maximal tree `T`, the
developability morphism sends every arrow `a` of `T` to the identity `1 ∈ GL(F(v₀))`. -/
theorem sheafDevelopabilityHom_elem_mem_tree_eq_one {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    (T : ScwolTree X) (hT : T.IsMaximal) (v₀ : X)
    {σ τ : X} {a : σ ⟶ τ} (ha : a ∈ T.arrows σ τ) :
    (sheafDevelopabilityHom F hinv (treeSheafPath F hinv T hT v₀)).elem a = 1 := by
  rw [sheafDevelopabilityHom_elem]
  apply Units.ext
  ext v
  change Units.val (arrowGLElem F hinv (treeSheafPath F hinv T hT v₀) a 1) v = v
  rw [arrowGLElem_one_apply_vec, treeSheafPath_edge_eq F hinv T hT v₀ ha]
  have h1 :
      F.map (ComplexOfGroups.BHCategory.arrowHom a) (treeSheafPath F hinv T hT v₀ σ v) =
        arrowEquiv F hinv a (treeSheafPath F hinv T hT v₀ σ v) := rfl
  change (treeSheafPath F hinv T hT v₀ σ).symm
      ((arrowEquiv F hinv a).symm
        (F.map (ComplexOfGroups.BHCategory.arrowHom a) (treeSheafPath F hinv T hT v₀ σ v))) = v
  rw [h1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- If `F` is injective on local groups, then the morphism `sheafDevelopabilityHom F hinv M` is
injective on local groups. -/
theorem sheafDevelopabilityHom_isInjectiveOnLocalGroups {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F)
    {V : Type w₁} [AddCommGroup V] [Module K V]
    (M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ))
    (hinj : IsInjectiveOnLocalGroups F) :
    (sheafDevelopabilityHom F hinv M).IsInjectiveOnLocalGroups := by
  rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
  intro σ
  rw [sheafDevelopabilityHom_localHom]
  exact localGroupHom_injective F M hinj σ

end

end Papers.arxiv_2202_05899
