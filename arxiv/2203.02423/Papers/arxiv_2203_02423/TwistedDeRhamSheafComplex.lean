module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import PaperLib.AlgebraicGeometry.Cohomology.AffineDifferentials
public import Papers.arxiv_2203_02423.TwistedDeRham

import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import PaperLib.LinearAlgebra.Alternating.Basis
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Twisted de Rham Sheaf Complex on `𝔸^n_ℂ`

This module constructs the algebraic twisted de Rham complex of sheaves
`(Ω_X^•, d + ℏ⁻¹ dW ∧ -)` on `X = 𝔸^n_ℂ = Spec ℂ[x_0, …, x_{n-1}]` (`Section 2`, `Eq. (2.2)`),
together with the canonical `ℂ`-linear identification between global sections `Γ(X, Ω_X^p)` and
algebraic polynomial `p`-forms compatible with the twisted differential.
-/

public section

namespace Papers.arxiv_2203_02423

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry KaehlerDifferential
open AlgebraicGeometry.Cohomology.AffineDifferentials

/-! ### 1. The Affine `ℂ`-Scheme `X = Spec ℂ[x_0, ..., x_{n-1}]` and Relative Differentials -/

/-- The affine `n`-space `𝔸^n_ℂ = Spec ℂ[x_0, ..., x_{n-1}]` over `ℂ`. -/
noncomputable abbrev fermatScheme (n : ℕ) : Scheme.{0} :=
  Spec (.of (MvPolynomial (Fin n) ℂ))

/-- Canonical structure morphism `fermatScheme n ⟶ Spec ℂ`. -/
noncomputable scoped instance instOverFermatScheme (n : ℕ) :
    (fermatScheme n).Over (Spec (.of ℂ)) where
  hom := Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ))

lemma fermatScheme_over_hom (n : ℕ) :
    (fermatScheme n ↘ Spec (.of ℂ)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)) :=
  rfl

/-- `fermatScheme n ⟶ Spec ℂ` is smooth of relative dimension `n`. -/
scoped instance instSmoothOfRelativeDimensionFermatScheme (n : ℕ) :
    SmoothOfRelativeDimension n (fermatScheme n ↘ Spec (.of ℂ)) := by
  rw [fermatScheme_over_hom, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  simpa only [ConcreteCategory.hom_ofHom, ← MvPolynomial.algebraMap_eq,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap] using
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin (R := ℂ) (n := n)

scoped instance instSmoothFermatScheme (n : ℕ) : Smooth (fermatScheme n ↘ Spec (.of ℂ)) :=
  SmoothOfRelativeDimension.smooth n _

/-! ### 2. `ℂ`-Linear Sheaves of Differential Forms and Affine-Basis Gluing -/

/-- Sheaves of `ℂ`-vector spaces on `fermatScheme n`. -/
noncomputable abbrev CSheaf (n : ℕ) : Type 1 :=
  TopCat.Sheaf (ModuleCat.{0} ℂ) (fermatScheme n).toTopCat

/-- Global sections functor on sheaves of `ℂ`-vector spaces over `fermatScheme n`. -/
noncomputable abbrev ΓX (n : ℕ) : CSheaf n ⥤ ModuleCat.{0} ℂ :=
  Sheaf.Γ (Opens.grothendieckTopology (fermatScheme n).toTopCat) (ModuleCat.{0} ℂ)

/-- Underlying `ℂ`-module structure on sections `Γ(M, U)` of an `𝒪_X`-module `M` on a `ℂ`-scheme
`X`. -/
@[instance_reducible]
private noncomputable def schemeModuleCStruct {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (U : (Opens X.toTopCat)ᵒᵖ) : Module ℂ (M.val.obj U) :=
  Module.compHom (M.val.obj U) ((X.baseRingToStructurePresheaf ℂ).app U).hom

/-- `Γ(M, U)` packaged as an object of `ModuleCat.{0} ℂ`. -/
private noncomputable abbrev schemeModuleObjC {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) (U : (Opens X.toTopCat)ᵒᵖ) : ModuleCat.{0} ℂ :=
  @ModuleCat.of ℂ _ (M.val.obj U) _ (schemeModuleCStruct M U)

private noncomputable def schemeModuleCStructMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {M N : X.Modules} {U V : (Opens X.toTopCat)ᵒᵖ}
    (f : M.val.obj U →+ N.val.obj V)
    (hsmul : ∀ (c : ℂ) (x : M.val.obj U),
      f (((X.baseRingToStructurePresheaf ℂ).app U).hom c • x) =
        ((X.baseRingToStructurePresheaf ℂ).app V).hom c • f x) :
    schemeModuleObjC M U ⟶ schemeModuleObjC N V :=
  @ModuleCat.ofHom ℂ _ (M.val.obj U) (N.val.obj V)
    _ (schemeModuleCStruct M U) _ (schemeModuleCStruct N V)
    (@LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) (M.val.obj U) (N.val.obj V)
      _ _ (schemeModuleCStruct M U) (schemeModuleCStruct N V)
      f.toAddHom hsmul)

/-- Restriction map `Γ(M, U) →ₗ[ℂ] Γ(M, V)` in `ModuleCat.{0} ℂ`. -/
private noncomputable def schemeModuleMapC {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (M : X.Modules) {U V : (Opens X.toTopCat)ᵒᵖ} (i : U ⟶ V) :
    schemeModuleObjC M U ⟶ schemeModuleObjC M V :=
  schemeModuleCStructMap (M.val.map i).hom.toAddMonoidHom fun c x => by
    have hms := (M.val.map i).hom.map_smul (((X.baseRingToStructurePresheaf ℂ).app U).hom c) x
    have hn := congrArg (fun f => f.hom c)
      ((X.baseRingToStructurePresheaf ℂ).naturality i)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      CommRingCat.hom_comp, RingHom.comp_apply] at hn
    change (M.val.map i).hom (((X.baseRingToStructurePresheaf ℂ).app U).hom c • x) =
      ((X.baseRingToStructurePresheaf ℂ).app V).hom c • (M.val.map i).hom x
    rw [hn]
    exact hms

/-- Forgetful functor from `𝒪_X`-modules to sheaves of `ℂ`-vector spaces on `X`. -/
noncomputable def schemeModulesToCSheaf (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat.{0} ℂ) X.toTopCat where
  obj M :=
    { obj :=
        { obj := schemeModuleObjC M
          map := fun i => schemeModuleMapC M i
          map_id := fun U => by
            apply ModuleCat.hom_ext
            ext x
            change (M.val.map (𝟙 U)).hom x = x
            rw [M.val.map_id]
            rfl
          map_comp := fun f g => by
            apply ModuleCat.hom_ext
            ext x
            change (M.val.map (f ≫ g)).hom x = (M.val.map g).hom ((M.val.map f).hom x)
            rw [M.val.map_comp]
            rfl }
      property :=
        (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}) _).mpr M.isSheaf }
  map {M N} f :=
    ⟨{ app := fun U =>
        schemeModuleCStructMap (f.app U.unop).hom fun c x => by
          exact f.app_smul _ _
       naturality := fun {U V} i => by
         apply ModuleCat.hom_ext
         ext x
         exact ConcreteCategory.congr_hom (f.val.naturality i) x }⟩
  map_id M := by
    ext U
    rfl
  map_comp f g := by
    ext U
    rfl

/-- The sheaf of Kähler `p`-forms `Ω^p_{fermatScheme n / ℂ}` viewed as a sheaf of
`ℂ`-vector spaces on `fermatScheme n`. -/
noncomputable def extDiffCSheaf (n p : ℕ) : CSheaf n :=
  (schemeModulesToCSheaf (fermatScheme n)).obj (extDiff ℂ (fermatScheme n) p)

/-- Canonical isomorphism between the underlying abelian sheaf of `(schemeModulesToCSheaf _).obj M`
and `(SheafOfModules.toSheaf _).obj M`. -/
private noncomputable def forgetSchemeModulesIso (n : ℕ) (M : (fermatScheme n).Modules) :
    (sheafCompose (Opens.grothendieckTopology (fermatScheme n).toTopCat)
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((schemeModulesToCSheaf (fermatScheme n)).obj M) ≅
      (SheafOfModules.toSheaf (fermatScheme n).ringCatSheaf).obj M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

/-- Canonical isomorphism between the underlying abelian sheaf of `extDiffCSheaf n p` and
`extDiff ℂ (fermatScheme n) p`. -/
noncomputable def forgetExtDiffIso (n p : ℕ) :
    (sheafCompose (Opens.grothendieckTopology (fermatScheme n).toTopCat)
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj (extDiffCSheaf n p) ≅
      (SheafOfModules.toSheaf (fermatScheme n).ringCatSheaf).obj
        (extDiff ℂ (fermatScheme n) p) :=
  forgetSchemeModulesIso n (extDiff ℂ (fermatScheme n) p)

lemma isZero_extDiffCSheaf_of_lt {n p : ℕ} (hnp : n < p) :
    IsZero (extDiffCSheaf n p) := by
  have hz : IsZero (extDiff ℂ (fermatScheme n) p) := isZero_extDiff_of_lt ℂ (fermatScheme n) hnp
  rw [IsZero.iff_id_eq_zero]
  have hid : (𝟙 (extDiff ℂ (fermatScheme n) p)) = 0 := hz.eq_of_src _ _
  have hmap := congrArg (schemeModulesToCSheaf (fermatScheme n)).map hid
  rw [CategoryTheory.Functor.map_id] at hmap
  refine hmap.trans ?_
  ext U s
  rfl

/-- Gluing a morphism of sheaves of `ℂ`-vector spaces on a scheme `X` from a compatible family of
`ℂ`-linear maps on affine open subsets `U : X.affineOpens`. -/
private lemma sheafHomOfAffineOpens_gluing {X : Scheme.{0}}
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) X.toTopCat}
    (f : ∀ U : X.affineOpens, F.obj.obj (op U.1) ⟶ G.obj.obj (op U.1))
    (hnat : ∀ (U V : X.affineOpens) (hVU : V.1 ≤ U.1),
      f U ≫ G.obj.map (homOfLE hVU).op = F.obj.map (homOfLE hVU).op ≫ f V)
    (W : Opens X.toTopCat) (s : F.obj.obj (op W)) :
    ∃! t : G.obj.obj (op W),
      ∀ (V : X.affineOpens) (hVW : V.1 ≤ W),
        G.obj.map (homOfLE hVW).op t = f V (F.obj.map (homOfLE hVW).op s) := by
  let ι := { V : X.affineOpens // V.1 ≤ W }
  let Vfn : ι → Opens X.toTopCat := fun i => i.1.1
  have hcover : W ≤ iSup Vfn := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  let iVW : ∀ i : ι, Vfn i ⟶ W := fun i => homOfLE i.2
  have hu : ∃! t : G.obj.obj (op W),
      ∀ i : ι, G.obj.map (iVW i).op t = f i.1 (F.obj.map (iVW i).op s) := by
    refine G.existsUnique_gluing' Vfn W iVW hcover
      (fun i => f i.1 (F.obj.map (iVW i).op s)) ?_
    intro i j
    let ι' := { U : X.affineOpens // U.1 ≤ Vfn i ⊓ Vfn j }
    let Ufn : ι' → Opens X.toTopCat := fun k => k.1.1
    have hcov' : Vfn i ⊓ Vfn j ≤ iSup Ufn := by
      intro x hx
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx (Vfn i ⊓ Vfn j).isOpen
      exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hxU⟩
    refine G.eq_of_locally_eq' Ufn (Vfn i ⊓ Vfn j) (fun k => homOfLE k.2) hcov' _ _ fun k => ?_
    have hk1 : Ufn k ≤ Vfn i := k.2.trans inf_le_left
    have hk2 : Ufn k ≤ Vfn j := k.2.trans inf_le_right
    have hl : homOfLE k.2 ≫ (Vfn i).infLELeft (Vfn j) = homOfLE hk1 := rfl
    have hr : homOfLE k.2 ≫ (Vfn i).infLERight (Vfn j) = homOfLE hk2 := rfl
    rw [← G.obj.map_comp_apply, ← op_comp, hl,
      ← G.obj.map_comp_apply, ← op_comp, hr]
    change G.obj.map (homOfLE hk1).op (f i.1 (F.obj.map (iVW i).op s)) =
      G.obj.map (homOfLE hk2).op (f j.1 (F.obj.map (iVW j).op s))
    have h1 := ConcreteCategory.congr_hom (hnat i.1 k.1 hk1) (F.obj.map (iVW i).op s)
    have h2 := ConcreteCategory.congr_hom (hnat j.1 k.1 hk2) (F.obj.map (iVW j).op s)
    simp only [ConcreteCategory.comp_apply] at h1 h2
    rw [h1, h2, ← F.obj.map_comp_apply, ← op_comp, ← F.obj.map_comp_apply, ← op_comp]
    rfl
  obtain ⟨t, ht, huniq⟩ := hu
  refine ⟨t, fun V hVW => ht ⟨V, hVW⟩, fun t' ht' => huniq t' fun i => ht' i.1 i.2⟩

/-- Gluing a morphism of sheaves of `ℂ`-vector spaces on a scheme `X` from a compatible family of
`ℂ`-linear maps on affine open subsets `U : X.affineOpens`. -/
private noncomputable def sheafHomOfAffineOpens {X : Scheme.{0}}
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) X.toTopCat}
    (f : ∀ U : X.affineOpens, F.obj.obj (op U.1) ⟶ G.obj.obj (op U.1))
    (hnat : ∀ (U V : X.affineOpens) (hVU : V.1 ≤ U.1),
      f U ≫ G.obj.map (homOfLE hVU).op = F.obj.map (homOfLE hVU).op ≫ f V) :
    F ⟶ G where
  hom :=
    { app := fun W =>
        ModuleCat.ofHom
          { toFun := fun s => (sheafHomOfAffineOpens_gluing f hnat W.unop s).choose
            map_add' := fun s₁ s₂ => by
              refine (sheafHomOfAffineOpens_gluing f hnat W.unop (s₁ + s₂)).unique
                (sheafHomOfAffineOpens_gluing f hnat W.unop (s₁ + s₂)).choose_spec.1
                fun V hVW => ?_
              rw [map_add, map_add, map_add,
                (sheafHomOfAffineOpens_gluing f hnat W.unop s₁).choose_spec.1 V hVW,
                (sheafHomOfAffineOpens_gluing f hnat W.unop s₂).choose_spec.1 V hVW]
            map_smul' := fun c s => by
              refine (sheafHomOfAffineOpens_gluing f hnat W.unop (c • s)).unique
                (sheafHomOfAffineOpens_gluing f hnat W.unop (c • s)).choose_spec.1
                fun V hVW => ?_
              simp only [RingHom.id_apply, map_smul,
                (sheafHomOfAffineOpens_gluing f hnat W.unop s).choose_spec.1 V hVW] }
      naturality := fun {W₁ W₂} g => by
        ext s
        have hle : W₂.unop ≤ W₁.unop := leOfHom g.unop
        let ι₂ := { V : X.affineOpens // V.1 ≤ W₂.unop }
        let Vfn₂ : ι₂ → Opens X.toTopCat := fun i => i.1.1
        have hcov₂ : W₂.unop ≤ iSup Vfn₂ := by
          intro x hx
          obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
            X.isBasis_affineOpens.exists_subset_of_mem_open hx W₂.unop.isOpen
          exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
        refine G.eq_of_locally_eq' Vfn₂ W₂.unop (fun i => homOfLE i.2) hcov₂ _ _ fun i => ?_
        have hi1 : Vfn₂ i ≤ W₁.unop := i.2.trans hle
        simp only [ConcreteCategory.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [← G.obj.map_comp_apply]
        have h_eq : g ≫ (homOfLE i.2).op = (homOfLE hi1).op := rfl
        rw [h_eq, (sheafHomOfAffineOpens_gluing f hnat W₁.unop s).choose_spec.1 i.1 hi1,
          (sheafHomOfAffineOpens_gluing f hnat W₂.unop (F.obj.map g s)).choose_spec.1 i.1 i.2,
          ← F.obj.map_comp_apply]
        rfl }

private lemma sheafHomOfAffineOpens_app_affine {X : Scheme.{0}}
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) X.toTopCat}
    (f : ∀ U : X.affineOpens, F.obj.obj (op U.1) ⟶ G.obj.obj (op U.1))
    (hnat : ∀ (U V : X.affineOpens) (hVU : V.1 ≤ U.1),
      f U ≫ G.obj.map (homOfLE hVU).op = F.obj.map (homOfLE hVU).op ≫ f V)
    (U : X.affineOpens) :
    (sheafHomOfAffineOpens f hnat).hom.app (op U.1) = f U := by
  ext s
  have h := (sheafHomOfAffineOpens_gluing f hnat U.1 s).choose_spec.1 U le_rfl
  simpa [sheafHomOfAffineOpens] using h

private lemma sheafHom_ext_affineOpens {X : Scheme.{0}}
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) X.toTopCat} (φ ψ : F ⟶ G)
    (h : ∀ U : X.affineOpens, φ.hom.app (op U.1) = ψ.hom.app (op U.1)) :
    φ = ψ := by
  ext W s
  let ι := { V : X.affineOpens // V.1 ≤ W.unop }
  let Vfn : ι → Opens X.toTopCat := fun i => i.1.1
  have hcov : W.unop ≤ iSup Vfn := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.unop.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  refine G.eq_of_locally_eq' Vfn W.unop (fun i => homOfLE i.2) hcov _ _ fun i => ?_
  change G.obj.map (homOfLE i.2).op (φ.hom.app W s) =
    G.obj.map (homOfLE i.2).op (ψ.hom.app W s)
  simp only [← ConcreteCategory.comp_apply, ← φ.hom.naturality, ← ψ.hom.naturality]
  simp only [ConcreteCategory.comp_apply, h i.1]

/-! ### 3. Twisted de Rham Sheaf Differential and Complex -/

/-- The Fermat potential `W = ∑ i, x_i^{r_i}` viewed as a global section on `fermatScheme n`. -/
private noncomputable def fermatPotentialTop (n : ℕ) (r : Fin n → ℕ) : Γ(fermatScheme n, ⊤) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv (fermatPotential n r)

/-- Restriction of `fermatPotentialTop n r` to any Zariski open subset `U` of `fermatScheme n`. -/
private noncomputable def fermatPotentialOn (n : ℕ) (r : Fin n → ℕ)
    (U : (fermatScheme n).Opens) : Γ(fermatScheme n, U) :=
  (fermatScheme n).presheaf.map (homOfLE le_top).op (fermatPotentialTop n r)

private lemma fermatPotentialOn_top (n : ℕ) (r : Fin n → ℕ) :
    fermatPotentialOn n r ⊤ = fermatPotentialTop n r := by
  dsimp [fermatPotentialOn]
  change (fermatScheme n).presheaf.map (𝟙 (op ⊤)) (fermatPotentialTop n r) =
    fermatPotentialTop n r
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma resAlgHom_fermatPotentialOn (n : ℕ) (r : Fin n → ℕ)
    (U V : (fermatScheme n).Opens) (hVU : V ≤ U) :
    let _ : Algebra ℂ Γ(fermatScheme n, U) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
    let _ : Algebra ℂ Γ(fermatScheme n, V) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V)).hom.toAlgebra
    resAlgHom ℂ (fermatScheme n) U V hVU (fermatPotentialOn n r U) =
      fermatPotentialOn n r V := by
  dsimp [resAlgHom, fermatPotentialOn]
  rw [← ConcreteCategory.comp_apply, ← (fermatScheme n).presheaf.map_comp]
  rfl

/-- Algebraic twisted differential `d + ℏ⁻¹ dW ∧ -` on Kähler `p`-forms over an open `U`. -/
private noncomputable def algTwistedDiff (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U : (fermatScheme n).Opens) :
    let _ : Algebra ℂ Γ(fermatScheme n, U) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
    ↥(⋀[Γ(fermatScheme n, U)]^p Ω[Γ(fermatScheme n, U)⁄ℂ]) →ₗ[ℂ]
      ↥(⋀[Γ(fermatScheme n, U)]^(p + 1) Ω[Γ(fermatScheme n, U)⁄ℂ]) :=
  let _ : Algebra ℂ Γ(fermatScheme n, U) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
  { toFun := fun ω =>
      deRhamGradedDiff ℂ Γ(fermatScheme n, U) p ω +
        (algebraMap ℂ Γ(fermatScheme n, U) ℏ⁻¹) •
          ⟨ExteriorAlgebra.ι Γ(fermatScheme n, U)
              (KaehlerDifferential.D ℂ Γ(fermatScheme n, U) (fermatPotentialOn n r U)) * ω.1,
            TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ ω.2⟩
    map_add' := fun ω₁ ω₂ => by
      ext
      simp [map_add, mul_add, smul_add]
      abel
    map_smul' := fun c ω => by
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, RingHom.id_apply,
        coe_deRhamGradedDiff_apply, map_smul, IsScalarTower.algebraMap_smul, smul_add,
        mul_smul_comm]
      rw [smul_comm ℏ⁻¹ c] }

private lemma coe_algTwistedDiff_apply (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U : (fermatScheme n).Opens)
    (ω : let _ : Algebra ℂ Γ(fermatScheme n, U) :=
        (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
      ↥(⋀[Γ(fermatScheme n, U)]^p Ω[Γ(fermatScheme n, U)⁄ℂ])) :
    let _ : Algebra ℂ Γ(fermatScheme n, U) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
    (algTwistedDiff n r ℏ p U ω : ExteriorAlgebra Γ(fermatScheme n, U) Ω[Γ(fermatScheme n, U)⁄ℂ])
      = deRhamDiff ℂ Γ(fermatScheme n, U) ω.1 +
          (algebraMap ℂ Γ(fermatScheme n, U) ℏ⁻¹) •
            (ExteriorAlgebra.ι Γ(fermatScheme n, U)
              (KaehlerDifferential.D ℂ Γ(fermatScheme n, U) (fermatPotentialOn n r U)) * ω.1) :=
  rfl

private lemma deRhamDiff_twisted_sq_zero {S : Type} [CommRing S] [Algebra ℂ S]
    (w : S) (ℏ : ℂ) {p : ℕ} (ω : ↥(⋀[S]^p Ω[S⁄ℂ])) :
    let θ : ExteriorAlgebra S Ω[S⁄ℂ] := ExteriorAlgebra.ι S (D ℂ S w)
    deRhamDiff ℂ S (deRhamDiff ℂ S ω.1 + (algebraMap ℂ S ℏ⁻¹) • (θ * ω.1)) +
      (algebraMap ℂ S ℏ⁻¹) •
        (θ * (deRhamDiff ℂ S ω.1 + (algebraMap ℂ S ℏ⁻¹) • (θ * ω.1))) = 0 := by
  intro θ
  have hθ_mem : θ ∈ ⋀[S]^1 Ω[S⁄ℂ] := TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
  have hθ_sq : θ * θ = 0 := ExteriorAlgebra.ι_sq_zero _
  have hdθ : deRhamDiff ℂ S θ = 0 := deRhamDiff_ι_D _
  have hleib : deRhamDiff ℂ S (θ * ω.1) = -(θ * deRhamDiff ℂ S ω.1) := by
    rw [deRhamDiff_mul_of_mem_exteriorPower hθ_mem ω.1, hdθ, zero_mul, zero_add, pow_one,
      neg_one_smul]
  simp only [IsScalarTower.algebraMap_smul]
  rw [map_add, deRhamDiff_deRhamDiff, zero_add, map_smul, hleib, smul_neg, mul_add, mul_smul_comm,
    ← mul_assoc θ θ ω.1, hθ_sq, zero_mul, smul_zero, add_zero, neg_add_cancel]

private lemma algTwistedDiff_succ_apply (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U : (fermatScheme n).Opens)
    (ω : let _ : Algebra ℂ Γ(fermatScheme n, U) :=
        (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
      ↥(⋀[Γ(fermatScheme n, U)]^p Ω[Γ(fermatScheme n, U)⁄ℂ])) :
    algTwistedDiff n r ℏ (p + 1) U (algTwistedDiff n r ℏ p U ω) = 0 := by
  let _ : Algebra ℂ Γ(fermatScheme n, U) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
  apply Subtype.ext
  rw [coe_algTwistedDiff_apply, coe_algTwistedDiff_apply]
  exact deRhamDiff_twisted_sq_zero (fermatPotentialOn n r U) ℏ ω

private lemma mapExterior_twisted_aux {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (wS : S) (wT : T) (hw : f wS = wT)
    (ℏ : ℂ) {p : ℕ} (ω : ↥(⋀[S]^p Ω[S⁄ℂ])) :
    mapExterior f
        (deRhamDiff ℂ S ω.1 +
          (algebraMap ℂ S ℏ⁻¹) • (ExteriorAlgebra.ι S (D ℂ S wS) * ω.1)) =
      deRhamDiff ℂ T (mapExterior f ω.1) +
        (algebraMap ℂ T ℏ⁻¹) •
          (ExteriorAlgebra.ι T (D ℂ T wT) * mapExterior f ω.1) := by
  rw [map_add, mapExterior_deRhamDiff, mapExterior_smul, map_mul, mapExterior_ι,
    mapSemilinear_D, hw, AlgHom.commutes]

private lemma algTwistedDiff_naturality (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U V : (fermatScheme n).Opens) (hVU : V ≤ U)
    (ω : let _ : Algebra ℂ Γ(fermatScheme n, U) :=
        (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
      ↥(⋀[Γ(fermatScheme n, U)]^p Ω[Γ(fermatScheme n, U)⁄ℂ])) :
    let _ : Algebra ℂ Γ(fermatScheme n, U) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
    let _ : Algebra ℂ Γ(fermatScheme n, V) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V)).hom.toAlgebra
    mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U V hVU) (p + 1)
        (algTwistedDiff n r ℏ p U ω) =
      algTwistedDiff n r ℏ p V
        (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U V hVU) p ω) := by
  let _ : Algebra ℂ Γ(fermatScheme n, U) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
  let _ : Algebra ℂ Γ(fermatScheme n, V) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V)).hom.toAlgebra
  apply Subtype.ext
  exact mapExterior_twisted_aux (resAlgHom ℂ (fermatScheme n) U V hVU)
    (fermatPotentialOn n r U) (fermatPotentialOn n r V)
    (resAlgHom_fermatPotentialOn n r U V hVU) ℏ ω

/-- `ℂ`-linear isomorphism between `⋀^p Ω[Γ(X, U)⁄ℂ]` and sections of `extDiffCSheaf n p` over an
affine open `U`. -/
private noncomputable def exteriorDiffCSectionsEquiv (n p : ℕ)
    (U : (fermatScheme n).affineOpens) :
    let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
    ↥(⋀[Γ(fermatScheme n, U.1)]^p Ω[Γ(fermatScheme n, U.1)⁄ℂ]) ≃ₗ[ℂ]
      (extDiffCSheaf n p).obj.obj (op U.1) :=
  let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
  let e := exteriorDifferentialsSectionsEquiv ℂ (fermatScheme n) p U
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add'
    map_smul' := fun c x => by
      rw [← IsScalarTower.algebraMap_smul Γ(fermatScheme n, U.1) c x, e.map_smul]
      rfl }

/-- Local twisted differential `δ : Γ(Ω^p_X, U) ⟶ Γ(Ω^{p+1}_X, U)` on an affine open `U`. -/
private noncomputable def twistedDiffAffine (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U : (fermatScheme n).affineOpens) :
    (extDiffCSheaf n p).obj.obj (op U.1) ⟶ (extDiffCSheaf n (p + 1)).obj.obj (op U.1) :=
  let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
  @ModuleCat.ofHom ℂ _ _ _ _ (schemeModuleCStruct (extDiff ℂ (fermatScheme n) p) (op U.1))
    _ (schemeModuleCStruct (extDiff ℂ (fermatScheme n) (p + 1)) (op U.1))
    ((exteriorDiffCSectionsEquiv n (p + 1) U).toLinearMap.comp
      ((algTwistedDiff n r ℏ p U.1).comp
        (exteriorDiffCSectionsEquiv n p U).symm.toLinearMap))

private lemma twistedDiffAffine_apply (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U : (fermatScheme n).affineOpens) (s : (extDiffCSheaf n p).obj.obj (op U.1)) :
    let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
    (twistedDiffAffine n r ℏ p U) s =
      (exteriorDiffCSectionsEquiv n (p + 1) U)
        (algTwistedDiff n r ℏ p U.1 ((exteriorDiffCSectionsEquiv n p U).symm s)) :=
  rfl

private lemma extDiffCSheaf_map_apply (n p : ℕ) (U V : (fermatScheme n).affineOpens)
    (hVU : V.1 ≤ U.1) (s : (extDiffCSheaf n p).obj.obj (op U.1)) :
    ((extDiffCSheaf n p).obj.map (homOfLE hVU).op) s =
      (extDiff ℂ (fermatScheme n) p).presheaf.map (homOfLE hVU).op s :=
  rfl

private lemma exteriorDiffCSectionsEquiv_apply (n p : ℕ) (U : (fermatScheme n).affineOpens)
    (ω : let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
        (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
      ↥(⋀[Γ(fermatScheme n, U.1)]^p Ω[Γ(fermatScheme n, U.1)⁄ℂ])) :
    (exteriorDiffCSectionsEquiv n p U) ω =
      exteriorDifferentialsSectionsEquiv ℂ (fermatScheme n) p U ω :=
  rfl

private lemma exteriorDiffCSectionsEquiv_naturality' (n p : ℕ)
    (U V : (fermatScheme n).affineOpens) (hVU : V.1 ≤ U.1)
    (ω : let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
        (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
      ↥(⋀[Γ(fermatScheme n, U.1)]^p Ω[Γ(fermatScheme n, U.1)⁄ℂ])) :
    let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
    let _ : Algebra ℂ Γ(fermatScheme n, V.1) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V.1)).hom.toAlgebra
    (extDiffCSheaf n p).obj.map (homOfLE hVU).op
        ((exteriorDiffCSectionsEquiv n p U) ω) =
      exteriorDiffCSectionsEquiv n p V
        (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) p ω) := by
  let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
  let _ : Algebra ℂ Γ(fermatScheme n, V.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V.1)).hom.toAlgebra
  rw [extDiffCSheaf_map_apply, exteriorDiffCSectionsEquiv_apply, exteriorDiffCSectionsEquiv_apply]
  exact exteriorDifferentialsSectionsEquiv_naturality ℂ (fermatScheme n) p U V hVU ω

private lemma twistedDiffAffine_naturality (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (U V : (fermatScheme n).affineOpens) (hVU : V.1 ≤ U.1) :
    twistedDiffAffine n r ℏ p U ≫ (extDiffCSheaf n (p + 1)).obj.map (homOfLE hVU).op =
      (extDiffCSheaf n p).obj.map (homOfLE hVU).op ≫ twistedDiffAffine n r ℏ p V := by
  let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
  let _ : Algebra ℂ Γ(fermatScheme n, V.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op V.1)).hom.toAlgebra
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  obtain ⟨ω, rfl⟩ := (exteriorDiffCSectionsEquiv n p U).surjective s
  have hL1 :
      (twistedDiffAffine n r ℏ p U ≫ (extDiffCSheaf n (p + 1)).obj.map (homOfLE hVU).op)
          ((exteriorDiffCSectionsEquiv n p U) ω) =
        ((extDiffCSheaf n (p + 1)).obj.map (homOfLE hVU).op)
          ((twistedDiffAffine n r ℏ p U) ((exteriorDiffCSectionsEquiv n p U) ω)) :=
    ConcreteCategory.comp_apply _ _ _
  have hL2 :
      (twistedDiffAffine n r ℏ p U) ((exteriorDiffCSectionsEquiv n p U) ω) =
        (exteriorDiffCSectionsEquiv n (p + 1) U) (algTwistedDiff n r ℏ p U.1 ω) :=
    (twistedDiffAffine_apply n r ℏ p U ((exteriorDiffCSectionsEquiv n p U) ω)).trans
      (congrArg (fun x => exteriorDiffCSectionsEquiv n (p + 1) U (algTwistedDiff n r ℏ p U.1 x))
        ((exteriorDiffCSectionsEquiv n p U).symm_apply_apply ω))
  have hL3 :
      ((extDiffCSheaf n (p + 1)).obj.map (homOfLE hVU).op)
          ((exteriorDiffCSectionsEquiv n (p + 1) U) (algTwistedDiff n r ℏ p U.1 ω)) =
        exteriorDiffCSectionsEquiv n (p + 1) V
          (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) (p + 1)
            (algTwistedDiff n r ℏ p U.1 ω)) :=
    exteriorDiffCSectionsEquiv_naturality' n (p + 1) U V hVU (algTwistedDiff n r ℏ p U.1 ω)
  have hL4 :
      exteriorDiffCSectionsEquiv n (p + 1) V
          (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) (p + 1)
            (algTwistedDiff n r ℏ p U.1 ω)) =
        exteriorDiffCSectionsEquiv n (p + 1) V
          (algTwistedDiff n r ℏ p V.1
            (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) p ω)) :=
    congrArg (exteriorDiffCSectionsEquiv n (p + 1) V)
      (algTwistedDiff_naturality n r ℏ p U.1 V.1 hVU ω)
  have hR1 :
      ((extDiffCSheaf n p).obj.map (homOfLE hVU).op ≫ twistedDiffAffine n r ℏ p V)
          ((exteriorDiffCSectionsEquiv n p U) ω) =
        (twistedDiffAffine n r ℏ p V)
          (((extDiffCSheaf n p).obj.map (homOfLE hVU).op)
            ((exteriorDiffCSectionsEquiv n p U) ω)) :=
    ConcreteCategory.comp_apply _ _ _
  have hR2 :
      ((extDiffCSheaf n p).obj.map (homOfLE hVU).op)
          ((exteriorDiffCSectionsEquiv n p U) ω) =
        exteriorDiffCSectionsEquiv n p V
          (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) p ω) :=
    exteriorDiffCSectionsEquiv_naturality' n p U V hVU ω
  have hR3 :
      (twistedDiffAffine n r ℏ p V)
          (exteriorDiffCSectionsEquiv n p V
            (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) p ω)) =
        exteriorDiffCSectionsEquiv n (p + 1) V
          (algTwistedDiff n r ℏ p V.1
            (mapExteriorGraded (resAlgHom ℂ (fermatScheme n) U.1 V.1 hVU) p ω)) :=
    (twistedDiffAffine_apply n r ℏ p V _).trans
      (congrArg (fun x => exteriorDiffCSectionsEquiv n (p + 1) V (algTwistedDiff n r ℏ p V.1 x))
        ((exteriorDiffCSectionsEquiv n p V).symm_apply_apply _))
  exact (hL1.trans ((congrArg ((extDiffCSheaf n (p + 1)).obj.map (homOfLE hVU).op) hL2).trans
    (hL3.trans hL4))).trans
    ((hR1.trans ((congrArg (twistedDiffAffine n r ℏ p V) hR2).trans hR3)).symm)

/-- The algebraic twisted de Rham sheaf differential `δ_p : Ω^p_X ⟶ Ω^{p+1}_X` on
`X = fermatScheme n`. -/
noncomputable def twistedSheafDiff (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ) :
    extDiffCSheaf n p ⟶ extDiffCSheaf n (p + 1) :=
  sheafHomOfAffineOpens (twistedDiffAffine n r ℏ p)
    (twistedDiffAffine_naturality n r ℏ p)

@[simp]
theorem twistedSheafDiff_comp_succ (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ) :
    twistedSheafDiff n r ℏ p ≫ twistedSheafDiff n r ℏ (p + 1) = 0 := by
  refine sheafHom_ext_affineOpens _ _ fun U => ?_
  change (twistedSheafDiff n r ℏ p).hom.app (op U.1) ≫
      (twistedSheafDiff n r ℏ (p + 1)).hom.app (op U.1) = 0
  unfold twistedSheafDiff
  rw [sheafHomOfAffineOpens_app_affine, sheafHomOfAffineOpens_app_affine]
  let _ : Algebra ℂ Γ(fermatScheme n, U.1) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op U.1)).hom.toAlgebra
  ext s
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [twistedDiffAffine_apply, twistedDiffAffine_apply,
    (exteriorDiffCSectionsEquiv n (p + 1) U).symm_apply_apply, algTwistedDiff_succ_apply,
    map_zero]

/-- The `ℕ`-indexed algebraic twisted de Rham sheaf complex `(Ω_X^•, δ)` of sheaves of `ℂ`-vector
spaces on `X = fermatScheme n`. -/
@[expose] noncomputable def twistedDeRhamSheafComplexNat (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    CochainComplex (CSheaf n) ℕ :=
  CochainComplex.of (extDiffCSheaf n) (twistedSheafDiff n r ℏ)
    (twistedSheafDiff_comp_succ n r ℏ)

lemma twistedDeRhamSheafComplexNat_d_succ (m k n : ℕ) (hm : m + 1 = k) (r : Fin n → ℕ) (ℏ : ℂ) :
    (twistedDeRhamSheafComplexNat n r ℏ).d m k =
      twistedSheafDiff n r ℏ m ≫ eqToHom (by rw [hm]; rfl) := by
  subst hm
  dsimp [twistedDeRhamSheafComplexNat]
  rw [CochainComplex.of_d]
  simp

/-- The `ℤ`-indexed algebraic twisted de Rham sheaf complex `(Ω_X^•, δ)` extended by zero in
negative degrees. -/
@[expose] noncomputable def twistedDeRhamSheafComplex (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    CochainComplex (CSheaf n) ℤ :=
  (twistedDeRhamSheafComplexNat n r ℏ).extend ComplexShape.embeddingUpNat

instance instIsStrictlyGETwistedDeRhamSheafComplex (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    (twistedDeRhamSheafComplex n r ℏ).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact HomologicalComplex.isZero_extend_X _ _ _ (fun k hk => by simp at hk; omega)

/-! ### 4. Global Sections Comparison with Alternating Polynomial Forms -/

private noncomputable def topRingAlgEquiv (n : ℕ) :
    let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
    Γ(fermatScheme n, ⊤) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
  let eΓ := Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))
  { toFun := eΓ.hom.hom
    invFun := eΓ.inv.hom
    left_inv := fun x => congrArg (fun f => f.hom x) eΓ.hom_inv_id |>.trans rfl
    right_inv := fun x => congrArg (fun f => f.hom x) eΓ.inv_hom_id |>.trans rfl
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := fun c => by
      have hb : ((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤) =
          (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (fermatScheme n ↘ Spec (.of ℂ)).appTop :=
        Scheme.baseRingToStructurePresheaf_app_eq_appLE ℂ (fermatScheme n) ⊤
      change eΓ.hom.hom
          ((((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c) =
        MvPolynomial.C c
      rw [hb, fermatScheme_over_hom]
      change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (Spec.map (CommRingCat.ofHom MvPolynomial.C)).appTop ≫ eΓ.hom).hom c =
        MvPolynomial.C c
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      rfl }

private lemma topRingAlgEquiv_fermatPotentialTop (n : ℕ) (r : Fin n → ℕ) :
    let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
    topRingAlgEquiv n (fermatPotentialTop n r) = fermatPotential n r := by
  dsimp [topRingAlgEquiv, fermatPotentialTop]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv_hom_id (fermatPotential n r)

private noncomputable def kaehlerToAltEquiv (n p : ℕ) :
    ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ]) ≃ₗ[MvPolynomial (Fin n) ℂ]
      ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
  let bV := Pi.basisFun ℂ (Fin n)
  (bK.exteriorPower p).equivFun.trans
    ((bV.alternatingMapCoordEquiv (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) p).symm)

private lemma kaehlerToAltEquiv_apply_basis (n p : ℕ) (s : Set.powersetCard (Fin n) p) :
    kaehlerToAltEquiv n p ((KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)).exteriorPower p s) =
      ((Pi.basisFun ℂ (Fin n)).alternatingElem p s).smulRight (1 : MvPolynomial (Fin n) ℂ) := by
  let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
  let bV := Pi.basisFun ℂ (Fin n)
  apply bV.ext_alternatingTuple_of_eq
  intro t
  dsimp [kaehlerToAltEquiv]
  simp only [_root_.sum_apply, AlternatingMap.smulRight_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
  · intro u _ hus
    simp only [hus.symm, ↓reduceIte, smul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private lemma deRhamDiff_exteriorPower_basis (n p : ℕ) (s : Set.powersetCard (Fin n) p) :
    deRhamDiff ℂ (MvPolynomial (Fin n) ℂ)
        (((KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)).exteriorPower p s :
          ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ])) :
          ExteriorAlgebra (MvPolynomial (Fin n) ℂ) Ω[MvPolynomial (Fin n) ℂ⁄ℂ]) = 0 := by
  let S₀ := MvPolynomial (Fin n) ℂ
  let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe]
  suffices h : ∀ (k : ℕ) (g : Fin k → Fin n),
      deRhamDiff ℂ S₀ (ExteriorAlgebra.ιMulti S₀ k (fun j => D ℂ S₀ (.X (g j)))) = 0 by
    simpa only [Function.comp_def, bK, KaehlerDifferential.mvPolynomialBasis_apply] using
      h p (Set.powersetCard.ofFinEmbEquiv.symm s)
  intro k g
  induction k with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti S₀ 0 (fun j => D ℂ S₀ (.X (g j))) = 1 := by
      simp [ExteriorAlgebra.ιMulti]
    rw [h1, deRhamDiff_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamDiff_mul, deRhamDiff_ι_D, zero_mul, zero_add]
    have htail : (Matrix.vecTail fun j => D ℂ S₀ (.X (g j))) =
        fun j => D ℂ S₀ (.X (Matrix.vecTail g j)) := rfl
    rw [htail, ih (Matrix.vecTail g), mul_zero]

private lemma kaehlerToAltEquiv_ι_mul_basis (n p : ℕ) (i : Fin n)
    (s : Set.powersetCard (Fin n) p) :
    let S₀ := MvPolynomial (Fin n) ℂ
    let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
    let x : ExteriorAlgebra S₀ Ω[S₀⁄ℂ] :=
      ExteriorAlgebra.ι S₀ (D ℂ S₀ (.X i)) * (bK.exteriorPower p s).1
    have hx : x ∈ ⋀[S₀]^(p + 1) Ω[S₀⁄ℂ] :=
      TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (bK.exteriorPower p s).2
    ∀ t : Set.powersetCard (Fin n) (p + 1),
      kaehlerToAltEquiv n (p + 1) ⟨x, hx⟩ ((Pi.basisFun ℂ (Fin n)).alternatingTuple t) =
        ∑ j : Fin (p + 1), (-1 : S₀) ^ (j : ℕ) *
          (if (Set.powersetCard.ofFinEmbEquiv.symm t j) = i then 1 else 0) *
          MvPolynomial.C ((Pi.basisFun ℂ (Fin n)).alternatingElem p s
            (j.removeNth ((Pi.basisFun ℂ (Fin n)).alternatingTuple t))) := by
  intro S₀ bK x hx t
  let bV := Pi.basisFun ℂ (Fin n)
  let embT := Set.powersetCard.ofFinEmbEquiv.symm t
  let embS := Set.powersetCard.ofFinEmbEquiv.symm s
  have hcoord : kaehlerToAltEquiv n (p + 1) ⟨x, hx⟩ (bV.alternatingTuple t) =
      (bK.exteriorPower (p + 1)).repr ⟨x, hx⟩ t := by
    dsimp [kaehlerToAltEquiv]
    simp only [_root_.sum_apply, AlternatingMap.smulRight_apply]
    rw [Finset.sum_eq_single t]
    · rw [bV.alternatingElem_self, one_smul]
    · intro u _ hut
      rw [bV.alternatingElem_ne (p + 1) hut, zero_smul]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  rw [hcoord, exteriorPower.basis_repr_apply]
  let v : Fin (p + 1) → Ω[S₀⁄ℂ] := Fin.cons (D ℂ S₀ (.X i)) (fun a => D ℂ S₀ (.X (embS a)))
  have hx_eq : (⟨x, hx⟩ : ↥(⋀[S₀]^(p + 1) Ω[S₀⁄ℂ])) = exteriorPower.ιMulti S₀ (p + 1) v := by
    apply Subtype.ext
    dsimp [x]
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have hv0 : v 0 = D ℂ S₀ (.X i) := rfl
    have hvtail : Matrix.vecTail v = fun a => D ℂ S₀ (.X (embS a)) := rfl
    rw [hv0, hvtail, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_apply_coe]
    simp only [Function.comp_def, bK, KaehlerDifferential.mvPolynomialBasis_apply, embS]
    rfl
  rw [hx_eq, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hM0j :
      (Matrix.of fun a b : Fin (p + 1) => bK.coord (embT b) (v a)) 0 j =
        if embT j = i then (1 : S₀) else 0 := by
    have hv0 : v 0 = D ℂ S₀ (.X i) := rfl
    simp only [Matrix.of_apply, hv0, Module.Basis.coord_apply, bK]
    rw [KaehlerDifferential.mvPolynomialBasis_repr_D_X, Finsupp.single_apply]
    simp only [@eq_comm (Fin n) i]
  have hMono : StrictMono (fun k => embT (j.succAbove k)) :=
    (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono.comp (Fin.strictMono_succAbove j)
  let embTj : Fin p ↪o Fin n := OrderEmbedding.ofStrictMono (fun k => embT (j.succAbove k)) hMono
  let t' : Set.powersetCard (Fin n) p := Set.powersetCard.ofFinEmbEquiv embTj
  have ht'_eq : Set.powersetCard.ofFinEmbEquiv.symm t' = embTj :=
    Set.powersetCard.ofFinEmbEquiv.symm_apply_apply embTj
  have hdet :
      ((Matrix.of fun a b : Fin (p + 1) =>
          bK.coord (embT b) (v a)).submatrix Fin.succ j.succAbove).det =
        MvPolynomial.C (bV.alternatingElem p s (j.removeNth (bV.alternatingTuple t))) := by
    have hLHS :
        ((Matrix.of fun a b : Fin (p + 1) =>
            bK.coord (embT b) (v a)).submatrix Fin.succ j.succAbove).det =
          exteriorPower.ιMultiDual S₀ p bK t'
            (exteriorPower.ιMulti S₀ p (fun a => D ℂ S₀ (.X (embS a)))) := by
      rw [exteriorPower.ιMultiDual_apply_ιMulti]
      congr 1
      ext a b
      simp [Matrix.submatrix_apply, ht'_eq, embTj, v]
    have hRHS : MvPolynomial.C (bV.alternatingElem p s (j.removeNth (bV.alternatingTuple t))) =
        if s = t' then (1 : S₀) else 0 := by
      have htup : j.removeNth (bV.alternatingTuple t) = bV.alternatingTuple t' := by
        ext a c
        dsimp [embT]
        simp [bV, Module.Basis.alternatingTuple_apply, Fin.removeNth, ht'_eq, embTj]
        rfl
      rw [htup]
      by_cases hst : s = t'
      · simp only [hst, ↓reduceIte, bV.alternatingElem_self, map_one]
      · simp only [hst, ↓reduceIte, bV.alternatingElem_ne p hst, map_zero]
    have hLHS_ite :
        exteriorPower.ιMultiDual S₀ p bK t'
            (exteriorPower.ιMulti S₀ p (fun a => D ℂ S₀ (.X (embS a)))) =
          if s = t' then (1 : S₀) else 0 := by
      have heq : exteriorPower.ιMulti S₀ p (fun a => D ℂ S₀ (.X (embS a))) =
          bK.exteriorPower p s := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        dsimp [S₀]
        simp [Function.comp_def, bK, embS]
      rw [heq, ← exteriorPower.basis_repr_apply, (bK.exteriorPower p).repr_self]
      simp [Finsupp.single_apply]
    rw [hLHS, hLHS_ite, hRHS]
  rw [hM0j, hdet, mul_assoc]

private lemma kaehlerToAltEquiv_deRham (n p : ℕ)
    (ω : ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ])) :
    kaehlerToAltEquiv n (p + 1) (deRhamGradedDiff ℂ (MvPolynomial (Fin n) ℂ) p ω) =
      extDeriv n p (kaehlerToAltEquiv n p ω) := by
  let S₀ := MvPolynomial (Fin n) ℂ
  let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
  let bE := bK.exteriorPower p
  let bV := Pi.basisFun ℂ (Fin n)
  rw [← bE.sum_repr ω]
  simp only [map_sum, LinearEquiv.map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  set f := bE.repr ω s
  apply bV.ext_alternatingTuple_of_eq
  intro t
  rw [kaehlerToAltEquiv_apply_basis, extDeriv_apply]
  have hD : KaehlerDifferential.D ℂ S₀ f =
      ∑ i : Fin n, MvPolynomial.pderiv i f • D ℂ S₀ (.X i) := by
    have hs := (bK.sum_repr (D ℂ S₀ f)).symm
    dsimp only [bK, S₀] at hs
    simp only [KaehlerDifferential.mvPolynomialBasis_repr_apply,
      KaehlerDifferential.mvPolynomialBasis_apply] at hs
    exact hs
  have hdeR : (deRhamGradedDiff ℂ S₀ p (f • bE s) :
        ↥(⋀[S₀]^(p + 1) Ω[S₀⁄ℂ])) =
      ∑ i : Fin n, MvPolynomial.pderiv i f •
        ⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (.X i)) * (bE s).1,
          TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (bE s).2⟩ := by
    apply Subtype.ext
    rw [coe_deRhamGradedDiff_apply, Submodule.coe_smul_of_tower, deRhamDiff_smul,
      deRhamDiff_exteriorPower_basis, smul_zero, add_zero, hD]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  rw [hdeR, map_sum]
  simp only [LinearEquiv.map_smul, _root_.sum_apply, smul_apply]
  dsimp only [bE, bK, bV, S₀]
  simp_rw [kaehlerToAltEquiv_ι_mul_basis, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [AlternatingMap.smulRight_apply, Module.Basis.alternatingTuple_apply,
    Pi.basisFun_apply]
  rw [Finset.sum_eq_single (Set.powersetCard.ofFinEmbEquiv.symm t j)]
  · simp [Pi.single_apply, smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  · intro i _ hi
    simp [hi.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private lemma kaehlerToAltEquiv_dWwedge (n : ℕ) (r : Fin n → ℕ) (p : ℕ)
    (ω : ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ])) :
    let S₀ := MvPolynomial (Fin n) ℂ
    kaehlerToAltEquiv n (p + 1)
        ⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (fermatPotential n r)) * ω.1,
          TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ ω.2⟩ =
      dWwedge n r p (kaehlerToAltEquiv n p ω) := by
  intro S₀
  let bK := KaehlerDifferential.mvPolynomialBasis ℂ (Fin n)
  let bE := bK.exteriorPower p
  let bV := Pi.basisFun ℂ (Fin n)
  rw [← bE.sum_repr ω]
  have hsum : (⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (fermatPotential n r)) *
        (∑ s : Set.powersetCard (Fin n) p, bE.repr ω s • bE s).1,
        TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _
          (∑ s : Set.powersetCard (Fin n) p, bE.repr ω s • bE s).2⟩ :
        ↥(⋀[S₀]^(p + 1) Ω[S₀⁄ℂ])) =
      ∑ s : Set.powersetCard (Fin n) p,
        (bE.repr ω s) • ⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (fermatPotential n r)) * (bE s).1,
          TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (bE s).2⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.mul_sum,
      ← mul_smul_comm]
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul]
  apply bV.ext_alternatingTuple_of_eq
  intro t
  rw [smul_apply, smul_eq_mul, dWwedge_apply]
  dsimp only [bE, bK, bV, S₀]
  simp only [smul_apply, smul_eq_mul, kaehlerToAltEquiv_apply_basis,
    AlternatingMap.smulRight_apply]
  have hDW : KaehlerDifferential.D ℂ S₀ (fermatPotential n r) =
      ∑ i : Fin n, MvPolynomial.pderiv i (fermatPotential n r) • D ℂ S₀ (.X i) := by
    have hs := (bK.sum_repr (D ℂ S₀ (fermatPotential n r))).symm
    dsimp only [bK, S₀] at hs
    simp only [KaehlerDifferential.mvPolynomialBasis_repr_apply,
      KaehlerDifferential.mvPolynomialBasis_apply] at hs
    exact hs
  have hlhs :
      (⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (fermatPotential n r)) * (bE s).1,
          TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (bE s).2⟩ :
          ↥(⋀[S₀]^(p + 1) Ω[S₀⁄ℂ])) =
        ∑ i : Fin n, MvPolynomial.pderiv i (fermatPotential n r) •
          ⟨ExteriorAlgebra.ι S₀ (D ℂ S₀ (.X i)) * (bE s).1,
            TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (bE s).2⟩ := by
    apply Subtype.ext
    rw [hDW]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  rw [hlhs, map_sum]
  simp only [LinearEquiv.map_smul, _root_.sum_apply, smul_apply]
  dsimp only [bE, bK, bV, S₀]
  simp_rw [kaehlerToAltEquiv_ι_mul_basis, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Module.Basis.alternatingTuple_apply, Pi.basisFun_apply]
  rw [Finset.sum_eq_single (Set.powersetCard.ofFinEmbEquiv.symm t j)]
  · simp [Pi.single_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  · intro i _ hi
    simp [hi.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private noncomputable def topExteriorPowerAlgEquiv (n p : ℕ) :
    let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
      (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
    ↥(⋀[Γ(fermatScheme n, ⊤)]^p Ω[Γ(fermatScheme n, ⊤)⁄ℂ]) ≃ₗ[ℂ]
      ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ]) :=
  let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
  let e3_dom := KaehlerDifferential.mapExteriorGraded (topRingAlgEquiv n).toAlgHom p
  { toFun := e3_dom
    invFun := KaehlerDifferential.mapExteriorGraded (topRingAlgEquiv n).symm.toAlgHom p
    left_inv := fun x => by
      apply Subtype.ext
      rw [coe_mapExteriorGraded_apply, coe_mapExteriorGraded_apply, ← mapExterior_comp_apply]
      have hcomp : (topRingAlgEquiv n).symm.toAlgHom.comp (topRingAlgEquiv n).toAlgHom =
          AlgHom.id ℂ _ :=
        AlgHom.ext fun a => (topRingAlgEquiv n).symm_apply_apply a
      rw [hcomp, mapExterior_id_apply]
    right_inv := fun x => by
      apply Subtype.ext
      rw [coe_mapExteriorGraded_apply, coe_mapExteriorGraded_apply, ← mapExterior_comp_apply]
      have hcomp : (topRingAlgEquiv n).toAlgHom.comp (topRingAlgEquiv n).symm.toAlgHom =
          AlgHom.id ℂ _ :=
        AlgHom.ext fun a => (topRingAlgEquiv n).apply_symm_apply a
      rw [hcomp, mapExterior_id_apply]
    map_add' := e3_dom.map_add'
    map_smul' := e3_dom.map_smul' }

private noncomputable def kaehlerToAltEquivC (n p : ℕ) :
    ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ]) ≃ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun := kaehlerToAltEquiv n p
  invFun := (kaehlerToAltEquiv n p).symm
  left_inv := (kaehlerToAltEquiv n p).left_inv
  right_inv := (kaehlerToAltEquiv n p).right_inv
  map_add' := (kaehlerToAltEquiv n p).map_add'
  map_smul' c x := by
    ext v
    rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) ℂ) c x, MvPolynomial.algebraMap_eq,
      (kaehlerToAltEquiv n p).map_smul]
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private noncomputable def topSectionsToPolyEquiv (n p : ℕ) :
    (extDiffCSheaf n p).obj.obj (op ⊤) ≃ₗ[ℂ]
      ↥(⋀[MvPolynomial (Fin n) ℂ]^p Ω[MvPolynomial (Fin n) ℂ⁄ℂ]) :=
  (exteriorDiffCSectionsEquiv n p ⟨⊤, isAffineOpen_top (fermatScheme n)⟩).symm.trans
    (topExteriorPowerAlgEquiv n p)

private lemma topSectionsToPolyEquiv_twisted (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (s : (extDiffCSheaf n p).obj.obj (op ⊤)) :
    topSectionsToPolyEquiv n (p + 1)
        (twistedDiffAffine n r ℏ p ⟨⊤, isAffineOpen_top (fermatScheme n)⟩ s) =
      deRhamGradedDiff ℂ (MvPolynomial (Fin n) ℂ) p (topSectionsToPolyEquiv n p s) +
        (MvPolynomial.C ℏ⁻¹ : MvPolynomial (Fin n) ℂ) •
          ⟨ExteriorAlgebra.ι _ (D ℂ _ (fermatPotential n r)) * (topSectionsToPolyEquiv n p s).1,
            TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _
              (topSectionsToPolyEquiv n p s).2⟩ := by
  let _ : Algebra ℂ Γ(fermatScheme n, ⊤) :=
    (((fermatScheme n).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
  let Utop : (fermatScheme n).affineOpens := ⟨⊤, isAffineOpen_top (fermatScheme n)⟩
  let ω₀ := (exteriorDiffCSectionsEquiv n p Utop).symm s
  have h1 : (exteriorDiffCSectionsEquiv n (p + 1) Utop).symm
      (twistedDiffAffine n r ℏ p Utop s) = algTwistedDiff n r ℏ p ⊤ ω₀ := by
    dsimp [twistedDiffAffine]
    exact (exteriorDiffCSectionsEquiv n (p + 1) Utop).symm_apply_apply _
  have hL : topSectionsToPolyEquiv n (p + 1) (twistedDiffAffine n r ℏ p Utop s) =
      mapExteriorGraded (topRingAlgEquiv n).toAlgHom (p + 1) (algTwistedDiff n r ℏ p ⊤ ω₀) := by
    dsimp [topSectionsToPolyEquiv, topExteriorPowerAlgEquiv]
    rw [h1]
  have hR : topSectionsToPolyEquiv n p s =
      mapExteriorGraded (topRingAlgEquiv n).toAlgHom p ω₀ := rfl
  rw [hL]
  apply Subtype.ext
  rw [coe_mapExteriorGraded_apply, coe_algTwistedDiff_apply]
  have hpot : (topRingAlgEquiv n).toAlgHom (fermatPotentialOn n r ⊤) = fermatPotential n r := by
    rw [fermatPotentialOn_top]
    exact topRingAlgEquiv_fermatPotentialTop n r
  have haux := mapExterior_twisted_aux (topRingAlgEquiv n).toAlgHom
    (fermatPotentialOn n r ⊤) (fermatPotential n r) hpot ω₀ (ℏ := ℏ)
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, coe_deRhamGradedDiff_apply,
    IsScalarTower.algebraMap_smul, MvPolynomial.algebraMap_eq] at haux ⊢
  rw [hR]
  exact haux

/-- Canonical `ℂ`-linear isomorphism between global sections `Γ(X, Ω_X^p)` and alternating
polynomial `p`-forms on `ℂ^n`. -/
noncomputable def sectionsTopToAltEquiv (n p : ℕ) :
    ((ΓX n).obj (extDiffCSheaf n p)) ≃ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  let isoΓ := Sheaf.ΓNatIsoSheafSections
    (Opens.grothendieckTopology (fermatScheme n).toTopCat) (ModuleCat.{0} ℂ) isTerminalTop
  (isoΓ.app (extDiffCSheaf n p)).toLinearEquiv.trans
    ((topSectionsToPolyEquiv n p).trans (kaehlerToAltEquivC n p))

lemma sectionsTopToAltEquiv_natural (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (s : (ΓX n).obj (extDiffCSheaf n p)) :
    sectionsTopToAltEquiv n (p + 1) ((ΓX n).map (twistedSheafDiff n r ℏ p) s) =
      twistedDiff n r ℏ p (sectionsTopToAltEquiv n p s) := by
  let isoΓ := Sheaf.ΓNatIsoSheafSections
    (Opens.grothendieckTopology (fermatScheme n).toTopCat) (ModuleCat.{0} ℂ) isTerminalTop
  let Utop : (fermatScheme n).affineOpens := ⟨⊤, isAffineOpen_top (fermatScheme n)⟩
  have hnatΓ : isoΓ.hom.app (extDiffCSheaf n (p + 1)) ((ΓX n).map (twistedSheafDiff n r ℏ p) s) =
      twistedDiffAffine n r ℏ p Utop (isoΓ.hom.app (extDiffCSheaf n p) s) := by
    have h1 := ConcreteCategory.congr_hom (isoΓ.hom.naturality (twistedSheafDiff n r ℏ p)) s
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1]
    have h2 : (twistedSheafDiff n r ℏ p).hom.app (op Utop.1) = twistedDiffAffine n r ℏ p Utop := by
      unfold twistedSheafDiff
      exact sheafHomOfAffineOpens_app_affine _ _ Utop
    exact congrArg (fun f => f (isoΓ.hom.app (extDiffCSheaf n p) s)) h2
  change kaehlerToAltEquiv n (p + 1) (topSectionsToPolyEquiv n (p + 1)
      (isoΓ.hom.app (extDiffCSheaf n (p + 1)) ((ΓX n).map (twistedSheafDiff n r ℏ p) s))) =
    twistedDiff n r ℏ p
      (kaehlerToAltEquiv n p (topSectionsToPolyEquiv n p (isoΓ.hom.app (extDiffCSheaf n p) s)))
  rw [hnatΓ, topSectionsToPolyEquiv_twisted, map_add, map_smul, kaehlerToAltEquiv_deRham,
    kaehlerToAltEquiv_dWwedge]
  apply AlternatingMap.ext
  intro v
  rw [add_apply, smul_apply, twistedDiff_apply,
    extDeriv_apply, dWwedge_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

private lemma sectionsTopToAltEquiv_domDomCongr (n k : ℕ) (hk : k = n)
    (e : Fin k ≃ Fin n) (he : ∀ i : Fin k, (e i : ℕ) = (i : ℕ))
    (s : (ΓX n).obj (extDiffCSheaf n k)) :
    sectionsTopToAltEquiv n n ((ΓX n).map (eqToHom (by rw [hk])) s) =
      AlternatingMap.domDomCongr e (sectionsTopToAltEquiv n k s) := by
  subst hk
  have he_refl : e = Equiv.refl _ := Equiv.ext fun i => Fin.ext (he i)
  subst he_refl
  rw [eqToHom_refl, (ΓX k).map_id]
  ext v
  rfl

lemma sectionsTopToAltEquiv_domCongrTopLM (n : ℕ) (hn : 1 ≤ n)
    (s : (ΓX n).obj (extDiffCSheaf n (n - 1 + 1))) :
    sectionsTopToAltEquiv n n ((ΓX n).map (eqToHom (by rw [Nat.sub_add_cancel hn])) s) =
      domCongrTopLM n hn (sectionsTopToAltEquiv n (n - 1 + 1) s) :=
  sectionsTopToAltEquiv_domDomCongr n (n - 1 + 1) (Nat.sub_add_cancel hn)
    (finCongr (Nat.sub_add_cancel hn)) (fun _ => rfl) s

end Papers.arxiv_2203_02423
