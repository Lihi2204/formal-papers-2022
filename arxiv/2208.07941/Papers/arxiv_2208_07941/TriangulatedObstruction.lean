module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Bruner, Daniel C. Isaksen, "Jeff
   Smith's Theory of Ideals", arXiv:2208.07941 (v1), https://arxiv.org/abs/2208.07941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import PaperLib.CategoryTheory.Enriched.TensorCotensor
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Papers.arxiv_2208_07941.EnrichedIdeal

import Mathlib.Data.Fintype.Prod

/-!
# Triangulated Obstructions and Fiber Collisions for Smith Ideals

This module formalizes the Section 1 standing ambient hypotheses on the periodic `ℚ`-vector space
category `PeriodicVectorCat ℚ` together with the Section 3 and Section 4 (Item 6) triangulated
obstruction in Bruner and Isaksen's *Jeff Smith's Theory of Ideals* (`arXiv:2208.07941v1`) in
standard Lean axioms.

Section 3 records a talk claim of Jeff Smith stating that the category of Ideals of `R` is
equivalent to the category of rings under `R` via cofiber and fiber, together with the implicit
assertions that the cofiber `R ⟶ R/I` of an Ideal is a ring and the fiber of `R ⟶ Q` is an Ideal.
In Section 4, Item 6, Bruner and Isaksen note that this categorical equivalence fails at the
triangulated homotopy level: in `PeriodicVectorCat ℚ`, `SmithIdeal` and `Under` for the monoidal
unit `ℚ` are not equivalent as categories, and non-isomorphic algebras under `ℚ` share the same
triangulated fiber Ideal.

## Main declarations

* `Papers.arxiv_2208_07941.instMonoidalClosedPeriodicVectorCat`,
  `Papers.arxiv_2208_07941.periodicRatTensor`,
  `Papers.arxiv_2208_07941.periodicRatCotensor`, and
  `Papers.arxiv_2208_07941.periodicVectorCatRat_standingHypotheses`: verification that
  `PeriodicVectorCat ℚ` satisfies all Section 1 ambient-category hypotheses.
* `Papers.arxiv_2208_07941.unitMonPeriodicRat`,
  `Papers.arxiv_2208_07941.prodUnderPeriodicRat`, and
  `Papers.arxiv_2208_07941.dualNumUnderPeriodicRat`: the monoidal unit algebra and the product
  and dual-number algebras under it in `PeriodicVectorCat ℚ`.
* `Papers.arxiv_2208_07941.aut_smithIdeal_unitMonPeriodicRat_dichotomy`,
  `Papers.arxiv_2208_07941.isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat`, and
  `Papers.arxiv_2208_07941.isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat`: disproof of
  the unrepaired categorical equivalence in `PeriodicVectorCat ℚ`.
* `Papers.arxiv_2208_07941.isEmpty_dualNum_iso_prod_periodicRat`,
  `Papers.arxiv_2208_07941.zeroUnitSmithIdealPeriodicRat`, and
  `Papers.arxiv_2208_07941.dualNum_prod_same_fiber_smithIdeal`: explicit triangulated fiber
  collision between `ℚ[ε]/(ε²)` and `ℚ × ℚ` over the monoidal unit in `PeriodicVectorCat ℚ`.

## Source correspondence

* Section 1, ambient category hypotheses: `instMonoidalClosedPeriodicVectorCat`,
  `periodicRatTensor`, `periodicRatCotensor`, `isNaturalEnrichedTensor_periodicRatTensor`,
  `isNaturalEnrichedCotensor_periodicRatCotensor`, `periodicVectorCatRat_standingHypotheses`.
* Section 3, unproved talk theorem and Section 4, Item 6 triangulated obstruction:
  `aut_smithIdeal_unitMonPeriodicRat_dichotomy`,
  `isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat`,
  `isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat`,
  `isEmpty_dualNum_iso_prod_periodicRat`, `dualNum_prod_same_fiber_smithIdeal`.

## Formalization Notes

* Section 3 (`arXiv:2208.07941v1`) states an unproved claim from Jeff Smith's 2006 talk asserting
  that the category of Ideals of `R` is equivalent to the category of rings under `R` via cofiber
  and fiber. As Bruner and Isaksen themselves note in Section 4, Item 6, this equivalence does not
  hold at the triangulated homotopy level even when all standing ambient-category hypotheses hold:
  in the symmetric monoidal closed tensor-triangulated category `PeriodicVectorCat ℚ`, `SmithIdeal`
  and `Under` for the unit ring `ℚ` are not equivalent as categories
  (`isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat`), and non-isomorphic algebras under `ℚ` share
  the same triangulated fiber Ideal (`dualNum_prod_same_fiber_smithIdeal`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07941

open CategoryTheory MonoidalCategory Limits Pretriangulated
open scoped MonObj MonoidalClosed RightActions TensorProduct

universe v u

/-- Monoidal closed structure on `PeriodicVectorCat K` inherited from `FGModuleCat.{0} K`. -/
noncomputable scoped instance instMonoidalClosedPeriodicVectorCat (K : Type) [Field K] :
    MonoidalClosed (PeriodicVectorCat K) := inferInstanceAs (MonoidalClosed (FGModuleCat.{0} K))

/-- Self-enriched tensor (copower) structure on `PeriodicVectorCat ℚ`. -/
noncomputable def periodicRatTensor (W A : PeriodicVectorCat ℚ) :
    Enriched.EnrichedTensor (PeriodicVectorCat ℚ) W A :=
  Enriched.selfEnrichedTensor (PeriodicVectorCat ℚ) W A
/-- Self-enriched cotensor (power) structure on `PeriodicVectorCat ℚ`. -/
noncomputable def periodicRatCotensor (W A : PeriodicVectorCat ℚ) :
    Enriched.EnrichedCotensor (PeriodicVectorCat ℚ) W A :=
  Enriched.selfEnrichedCotensor (PeriodicVectorCat ℚ) W A
/-- Naturality of the self-enriched tensor on `PeriodicVectorCat ℚ`. -/
theorem isNaturalEnrichedTensor_periodicRatTensor (W A : PeriodicVectorCat ℚ) :
    Enriched.IsNaturalEnrichedTensor (PeriodicVectorCat ℚ) (periodicRatTensor W A) :=
  Enriched.isNaturalEnrichedTensor_selfEnrichedTensor (PeriodicVectorCat ℚ) W A
/-- Naturality of the self-enriched cotensor on `PeriodicVectorCat ℚ`. -/
theorem isNaturalEnrichedCotensor_periodicRatCotensor (W A : PeriodicVectorCat ℚ) :
    Enriched.IsNaturalEnrichedCotensor (PeriodicVectorCat ℚ) (periodicRatCotensor W A) :=
  Enriched.isNaturalEnrichedCotensor_selfEnrichedCotensor (PeriodicVectorCat ℚ) W A

/-- Verification that `PeriodicVectorCat ℚ` simultaneously satisfies all ambient-category
hypotheses: symmetry, monoidal closedness with natural self-enriched tensors and cotensors,
triangulation, and tensor-triangulation. -/
theorem periodicVectorCatRat_standingHypotheses :
    Nonempty (SymmetricCategory (PeriodicVectorCat ℚ)) ∧
      Nonempty (MonoidalClosed (PeriodicVectorCat ℚ)) ∧
      (∀ W A : PeriodicVectorCat ℚ,
        Enriched.IsNaturalEnrichedTensor (PeriodicVectorCat ℚ) (periodicRatTensor W A)) ∧
      (∀ W A : PeriodicVectorCat ℚ,
        Enriched.IsNaturalEnrichedCotensor (PeriodicVectorCat ℚ) (periodicRatCotensor W A)) ∧
      Nonempty (Pretriangulated (PeriodicVectorCat ℚ)) ∧
      IsTriangulated (PeriodicVectorCat ℚ) ∧ IsTensorTriangulated (PeriodicVectorCat ℚ) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, isNaturalEnrichedTensor_periodicRatTensor,
    isNaturalEnrichedCotensor_periodicRatCotensor, ⟨inferInstance⟩, inferInstance, inferInstance⟩

/-- The monoidal unit `ℚ` viewed as a monoid object in `PeriodicVectorCat ℚ`. -/
@[implicit_reducible]
noncomputable def unitMonPeriodicRat : Mon (PeriodicVectorCat ℚ) :=
  Mon.mk (𝟙_ (PeriodicVectorCat ℚ))
@[simp, grind =] theorem unitMonPeriodicRat_X :
    unitMonPeriodicRat.X = 𝟙_ (PeriodicVectorCat ℚ) := rfl

private theorem per_hom_ext {X Y : PeriodicVectorCat ℚ} {f g : X ⟶ Y}
    (h : (f : PeriodicVectorCat.asFG ℚ X ⟶ PeriodicVectorCat.asFG ℚ Y).hom.hom =
      (g : PeriodicVectorCat.asFG ℚ X ⟶ PeriodicVectorCat.asFG ℚ Y).hom.hom) : f = g :=
  FGModuleCat.hom_ext h
private theorem unitBimod_actLeft_eq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (M : Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V))) : M.actLeft = (λ_ M.X).hom := by
  have h := M.one_actLeft; change (η[𝟙_ V] ▷ M.X) ≫ M.actLeft = (λ_ M.X).hom at h; simpa using h
private theorem unitBimod_actRight_eq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (M : Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V))) : M.actRight = (ρ_ M.X).hom := by
  have h := M.actRight_one; change (M.X ◁ η[𝟙_ V]) ≫ M.actRight = (ρ_ M.X).hom at h; simpa using h
private theorem unitBimod_left_compat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {M N : Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V))} (f : M.X ⟶ N.X) :
    M.actLeft ≫ f = ((Mon.mk (𝟙_ V)).X ◁ f) ≫ N.actLeft := by
  rw [unitBimod_actLeft_eq, unitBimod_actLeft_eq]; exact (leftUnitor_naturality f).symm
private theorem unitBimod_right_compat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {M N : Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V))} (f : M.X ⟶ N.X) :
    M.actRight ≫ f = (f ▷ (Mon.mk (𝟙_ V)).X) ≫ N.actRight := by
  rw [unitBimod_actRight_eq, unitBimod_actRight_eq]; exact (rightUnitor_naturality f).symm
private noncomputable def smithUnitLinRat (J : SmithIdeal unitMonPeriodicRat) :
    PeriodicVectorCat.asFG ℚ J.bimod.X →ₗ[ℚ] ℚ :=
  (J.j.hom : PeriodicVectorCat.asFG ℚ J.bimod.X ⟶ FGModuleCat.of ℚ ℚ).hom.hom

private theorem central_smul_eq_unitMonPeriodicRat (J : SmithIdeal unitMonPeriodicRat)
    (x v : PeriodicVectorCat.asFG ℚ J.bimod.X) :
    smithUnitLinRat J v • x = smithUnitLinRat J x • v := by
  let XFG : FGModuleCat.{0} ℚ := PeriodicVectorCat.asFG ℚ J.bimod.X
  let j0 : J.bimod.X ⟶ unitMonPeriodicRat.X := J.j.hom
  have hc : (J.bimod.X ◁ j0) ≫ J.bimod.actRight = (j0 ▷ J.bimod.X) ≫ J.bimod.actLeft :=
    J.central_eq
  rw [unitBimod_actLeft_eq, unitBimod_actRight_eq] at hc
  let jFG : XFG ⟶ 𝟙_ (FGModuleCat.{0} ℚ) := j0
  have hcFG : (XFG ◁ jFG) ≫ (ρ_ XFG).hom = (jFG ▷ XFG) ≫ (λ_ XFG).hom := hc
  exact (TensorProduct.rid_tmul x (smithUnitLinRat J v)).symm.trans
    ((DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (congr_arg InducedCategory.Hom.hom hcFG))
      (x ⊗ₜ[ℚ] v)).trans (TensorProduct.lid_tmul v (smithUnitLinRat J x)))

private theorem injective_j_of_ne_zero_unitMonPeriodicRat (J : SmithIdeal unitMonPeriodicRat)
    (hj : J.j.hom ≠ 0) : Function.Injective (smithUnitLinRat J) := by
  have hφ : smithUnitLinRat J ≠ 0 := fun h0 ↦ hj (per_hom_ext h0)
  obtain ⟨w, hw⟩ : ∃ w, smithUnitLinRat J w ≠ 0 := by
    by_contra! hall; exact hφ (LinearMap.ext hall)
  let v : PeriodicVectorCat.asFG ℚ J.bimod.X := (smithUnitLinRat J w)⁻¹ • w
  have hv : smithUnitLinRat J v = 1 := by
    change smithUnitLinRat J ((smithUnitLinRat J w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  intro x y hxy
  have hx : x = smithUnitLinRat J x • v := by
    have h1 := central_smul_eq_unitMonPeriodicRat J x v; rwa [hv, one_smul] at h1
  have hy : y = smithUnitLinRat J y • v := by
    have h2 := central_smul_eq_unitMonPeriodicRat J y v; rwa [hv, one_smul] at h2
  rw [hx, hy, hxy]

private noncomputable def scaleAutSmithIdealPeriodicRat (J : SmithIdeal unitMonPeriodicRat)
    (hj : J.j.hom = 0) (n : ℕ) : Aut J := by
  let c : ℚ := (n : ℚ) + 1
  have hc : c ≠ 0 := Nat.cast_add_one_ne_zero n
  let eFG :=
    ({ toFun := fun x ↦ c • x, map_add' := fun x y ↦ smul_add c x y
       map_smul' := fun r x ↦ smul_comm c r x, invFun := fun x ↦ c⁻¹ • x
       left_inv := fun x ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
       right_inv := fun x ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ hc, one_smul] } :
      PeriodicVectorCat.asFG ℚ J.bimod.X ≃ₗ[ℚ] PeriodicVectorCat.asFG ℚ J.bimod.X).toFGModuleCatIso
  let ePer : J.bimod.X ≅ J.bimod.X :=
    { hom := eFG.hom, inv := eFG.inv, hom_inv_id := eFG.hom_inv_id, inv_hom_id := eFG.inv_hom_id }
  refine Aut.of (SmithIdeal.isoMk
    (Bimod.isoOfIso ePer (unitBimod_left_compat ePer.hom) (unitBimod_right_compat ePer.hom)) ?_)
  ext : 1; change ePer.hom ≫ J.j.hom = J.j.hom; rw [hj, Limits.comp_zero]

/-- Automorphism dichotomy for `SmithIdeal unitMonPeriodicRat`: every Smith Ideal of the monoidal
unit in `PeriodicVectorCat ℚ` has either a trivial or an infinite automorphism group. -/
theorem aut_smithIdeal_unitMonPeriodicRat_dichotomy (J : SmithIdeal unitMonPeriodicRat) :
    Subsingleton (Aut J) ∨ Infinite (Aut J) := by
  by_cases hj : J.j.hom = 0
  · by_cases h0 : Limits.IsZero J.bimod.X
    · left; refine ⟨fun f g ↦ ?_⟩; ext : 4; exact h0.eq_of_src _ _
    · right
      have hex : ∃ x : PeriodicVectorCat.asFG ℚ J.bimod.X, x ≠ 0 := by
        by_contra! hall; apply h0; rw [Limits.IsZero.iff_id_eq_zero]
        exact per_hom_ext (LinearMap.ext fun x ↦ by simp [hall x])
      obtain ⟨x₀, hx₀⟩ := hex
      refine Infinite.of_injective (scaleAutSmithIdealPeriodicRat J hj) fun m n hmn ↦ ?_
      have heval := LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
        (congr_arg (fun e : Aut J ↦ (e.asIso.hom.hom.hom :
          PeriodicVectorCat.asFG ℚ J.bimod.X ⟶ PeriodicVectorCat.asFG ℚ J.bimod.X)) hmn)) x₀
      change ((m : ℚ) + 1) • x₀ = ((n : ℚ) + 1) • x₀ at heval
      have hsub : (((m : ℚ) + 1) - ((n : ℚ) + 1)) • x₀ = 0 := by rw [sub_smul, heval, sub_self]
      rcases smul_eq_zero.mp hsub with hq | hx
      · exact Nat.cast_injective (by linarith : (m : ℚ) = (n : ℚ))
      · exact absurd hx hx₀
  · left; have hinj := injective_j_of_ne_zero_unitMonPeriodicRat J hj
    refine ⟨fun f g ↦ ?_⟩; ext : 4; refine per_hom_ext (LinearMap.ext fun x ↦ hinj ?_)
    exact (LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
      (SmithIdeal.w_hom f.asIso.hom)) x).trans (LinearMap.congr_fun
      (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
        (SmithIdeal.w_hom g.asIso.hom)) x).symm

/-- Monoid object structure on `FGModuleCat.of ℚ A` transported from `AlgCat.of ℚ A`. -/
@[implicit_reducible]
noncomputable def periodicRatMonObjOfAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    MonObj (FGModuleCat.of ℚ A) where
  one := ObjectProperty.homMk
    (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)).one
  mul := ObjectProperty.homMk
    (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)).mul
  one_mul := by
    exact ObjectProperty.hom_ext _
      (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)).one_mul
  mul_one := by
    exact ObjectProperty.hom_ext _
      (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)).mul_one
  mul_assoc := by
    exact ObjectProperty.hom_ext _
      (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)).mul_assoc

/-- Package a finite-dimensional `ℚ`-algebra as a monoid object in `PeriodicVectorCat ℚ`. -/
@[implicit_reducible]
noncomputable def periodicRatMonOfAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    Mon (PeriodicVectorCat ℚ) :=
  @Mon.mk (PeriodicVectorCat ℚ) _ _ (PeriodicVectorCat.ofFG ℚ (FGModuleCat.of ℚ A))
    (periodicRatMonObjOfAlg A)

/-- Canonical unit morphism `unitMonPeriodicRat ⟶ periodicRatMonOfAlg A` in `Mon`. -/
noncomputable def periodicRatUnitHomOfAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    unitMonPeriodicRat ⟶ periodicRatMonOfAlg A :=
  Mon.Hom.mk' (M := unitMonPeriodicRat) (N := periodicRatMonOfAlg A)
    η[(periodicRatMonOfAlg A).X] (by exact Category.id_comp _)
    (by
      change (λ_ (𝟙_ (PeriodicVectorCat ℚ))).hom ≫ η[(periodicRatMonOfAlg A).X] =
        (η[(periodicRatMonOfAlg A).X] ⊗ₘ η[(periodicRatMonOfAlg A).X]) ≫
          μ[(periodicRatMonOfAlg A).X]
      rw [tensorHom_def'_assoc, MonObj.one_mul, leftUnitor_naturality])

/-- Package a finite-dimensional `ℚ`-algebra as an object of `Under unitMonPeriodicRat`. -/
@[implicit_reducible]
noncomputable def periodicRatUnderOfAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    Under unitMonPeriodicRat := Under.mk (periodicRatUnitHomOfAlg A)

/-- Monoid morphism in `PeriodicVectorCat ℚ` induced by a `ℚ`-algebra homomorphism. -/
noncomputable def periodicRatMonMapOfAlgHom {A B : Type} [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (φ : A →ₐ[ℚ] B) :
    periodicRatMonOfAlg A ⟶ periodicRatMonOfAlg B :=
  Mon.Hom.mk' (M := periodicRatMonOfAlg A) (N := periodicRatMonOfAlg B)
    (FGModuleCat.ofHom φ.toLinearMap : FGModuleCat.of ℚ A ⟶ FGModuleCat.of ℚ B)
    (by exact per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ φ.commutes q))
    (by exact per_hom_ext (TensorProduct.ext' fun (x : A) (y : A) ↦ map_mul φ x y))

/-- Functorial action of a `ℚ`-algebra homomorphism on `periodicRatUnderOfAlg`. -/
noncomputable def periodicRatUnderMap {A B : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (φ : A →ₐ[ℚ] B) :
    periodicRatUnderOfAlg A ⟶ periodicRatUnderOfAlg B :=
  Under.homMk (periodicRatMonMapOfAlgHom φ) (by
    ext : 1; exact per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ φ.commutes q))

/-- Extract the underlying `ℚ`-algebra homomorphism from a morphism in `Under unitMonPeriodicRat`
between finite-dimensional `ℚ`-algebras. -/
noncomputable def algHomOfPeriodicRatUnderHom {A B : Type} [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (f : periodicRatUnderOfAlg A ⟶ periodicRatUnderOfAlg B) : A →ₐ[ℚ] B :=
  AlgHom.ofLinearMap ((f.right.hom : FGModuleCat.of ℚ A ⟶ FGModuleCat.of ℚ B).hom.hom)
    (by
      have h1 := LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
        (IsMonHom.one_hom f.right.hom)) (1 : ℚ)
      change (f.right.hom : FGModuleCat.of ℚ A ⟶ FGModuleCat.of ℚ B).hom.hom
        (algebraMap ℚ A 1) = algebraMap ℚ B 1 at h1; simpa using h1)
    (by intro x y; exact LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘
      InducedCategory.Hom.hom) (IsMonHom.mul_hom f.right.hom)) (x ⊗ₜ[ℚ] y))

/-- Bijection between morphisms `periodicRatUnderOfAlg A ⟶ periodicRatUnderOfAlg B` in
`Under unitMonPeriodicRat` and `ℚ`-algebra homomorphisms `A →ₐ[ℚ] B`. -/
noncomputable def periodicRatUnderHomEquivAlgHom (A B : Type) [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] :
    (periodicRatUnderOfAlg A ⟶ periodicRatUnderOfAlg B) ≃ (A →ₐ[ℚ] B) where
  toFun := algHomOfPeriodicRatUnderHom
  invFun := periodicRatUnderMap
  left_inv _ := by ext : 2; exact per_hom_ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := by ext _; rfl

/-- Bijection between isomorphisms `periodicRatUnderOfAlg A ≅ periodicRatUnderOfAlg B` in
`Under unitMonPeriodicRat` and `ℚ`-algebra equivalences `A ≃ₐ[ℚ] B`. -/
noncomputable def periodicRatUnderIsoEquivAlgEquiv (A B : Type) [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] :
    (periodicRatUnderOfAlg A ≅ periodicRatUnderOfAlg B) ≃ (A ≃ₐ[ℚ] B) where
  toFun e := AlgEquiv.ofAlgHom (algHomOfPeriodicRatUnderHom e.hom)
    (algHomOfPeriodicRatUnderHom e.inv)
    (by ext x; exact LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
      (congr_arg (fun k : periodicRatUnderOfAlg B ⟶ periodicRatUnderOfAlg B ↦
        (k.right.hom : FGModuleCat.of ℚ B ⟶ FGModuleCat.of ℚ B)) e.inv_hom_id)) x)
    (by ext x; exact LinearMap.congr_fun (congr_arg (ModuleCat.Hom.hom ∘ InducedCategory.Hom.hom)
      (congr_arg (fun k : periodicRatUnderOfAlg A ⟶ periodicRatUnderOfAlg A ↦
        (k.right.hom : FGModuleCat.of ℚ A ⟶ FGModuleCat.of ℚ A)) e.hom_inv_id)) x)
  invFun e :=
    { hom := periodicRatUnderMap e.toAlgHom, inv := periodicRatUnderMap e.symm.toAlgHom
      hom_inv_id := by ext : 2; exact per_hom_ext (LinearMap.ext fun x ↦ e.symm_apply_apply x)
      inv_hom_id := by ext : 2; exact per_hom_ext (LinearMap.ext fun x ↦ e.apply_symm_apply x) }
  left_inv _ := by ext : 3; exact per_hom_ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := by ext _; rfl

/-- The product algebra `ℚ × ℚ` as an object of `Under unitMonPeriodicRat`. -/
@[implicit_reducible]
noncomputable def prodUnderPeriodicRat : Under unitMonPeriodicRat :=
  periodicRatUnderOfAlg (ℚ × ℚ)

private def swapRatProdAlgEquiv : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- `Aut prodUnderPeriodicRat` is nontrivial: coordinate swap is a non-identity automorphism. -/
scoped instance instNontrivialAutProdUnderPeriodicRat :
    Nontrivial (Aut prodUnderPeriodicRat) := by
  refine ⟨Aut.of (Iso.refl prodUnderPeriodicRat),
    Aut.of ((periodicRatUnderIsoEquivAlgEquiv (ℚ × ℚ) (ℚ × ℚ)).symm swapRatProdAlgEquiv), ?_⟩
  intro h; have h1 := congr_arg (periodicRatUnderIsoEquivAlgEquiv (ℚ × ℚ) (ℚ × ℚ) ∘ Aut.asIso) h
  exact one_ne_zero (congr_arg (fun e : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) ↦ (e ((1 : ℚ), (0 : ℚ))).1) h1 :
    (1 : ℚ) = 0)

/-- `Aut prodUnderPeriodicRat` is finite: every `ℚ`-algebra endomorphism of `ℚ × ℚ` is uniquely
determined by the idempotent image of `(1, 0)` in `{0, 1} × {0, 1}`. -/
scoped instance instFiniteAutProdUnderPeriodicRat : Finite (Aut prodUnderPeriodicRat) := by
  have h01_of_sq : ∀ q : ℚ, q * q = q → q = 0 ∨ q = 1 := fun q hq ↦ by
    have hmul : q * (q - 1) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  have hfinAlg : Finite ((ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ)) := by
    refine Finite.of_injective (fun φ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) ↦
      (decide ((φ (1, 0)).1 = 1), decide ((φ (1, 0)).2 = 1))) fun φ ψ hφψ ↦ ?_
    have idem_coord : ∀ θ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ),
        ((θ (1, 0)).1 = 0 ∨ (θ (1, 0)).1 = 1) ∧ ((θ (1, 0)).2 = 0 ∨ (θ (1, 0)).2 = 1) := fun θ ↦ by
      have hsq : θ (1, 0) * θ (1, 0) = θ (1, 0) := by rw [← map_mul]; congr 1; ext <;> simp
      exact ⟨h01_of_sq _ (congr_arg Prod.fst hsq), h01_of_sq _ (congr_arg Prod.snd hsq)⟩
    have he10 : φ (1, 0) = ψ (1, 0) := by
      have hb1 := congr_arg Prod.fst hφψ; have hb2 := congr_arg Prod.snd hφψ
      rcases idem_coord φ with ⟨hφ1 | hφ1, hφ2 | hφ2⟩ <;>
        rcases idem_coord ψ with ⟨hψ1 | hψ1, hψ2 | hψ2⟩ <;> ext <;> simp_all
    have he01 : φ (0, 1) = ψ (0, 1) := by
      have hsum : ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) = 1 := by ext <;> simp
      rw [show φ (0, 1) = 1 - φ (1, 0) by rw [eq_sub_iff_add_eq', ← map_add, hsum, map_one],
        show ψ (0, 1) = 1 - ψ (1, 0) by rw [eq_sub_iff_add_eq', ← map_add, hsum, map_one], he10]
    apply AlgHom.ext; rintro ⟨a, b⟩
    have hab : (a, b) = a • ((1 : ℚ), (0 : ℚ)) + b • ((0 : ℚ), (1 : ℚ)) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, map_add, map_smul, map_smul, he10, he01]
  exact Finite.of_injective
    (fun e : Aut prodUnderPeriodicRat ↦
      (periodicRatUnderIsoEquivAlgEquiv (ℚ × ℚ) (ℚ × ℚ) e.asIso).toAlgHom)
    (fun _ _ h ↦ Aut.ext ((periodicRatUnderIsoEquivAlgEquiv (ℚ × ℚ) (ℚ × ℚ)).injective
      (AlgEquiv.ext (AlgHom.congr_fun h))))

/-- **Standing-assumption-compliant disproof of the unrepaired Section 3 theorem**: in the
symmetric monoidal closed tensor-triangulated category `PeriodicVectorCat ℚ`, `SmithIdeal` and
`Under` for `unitMonPeriodicRat` are not equivalent as categories. -/
theorem isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat :
    IsEmpty (SmithIdeal unitMonPeriodicRat ≌ Under unitMonPeriodicRat) := by
  refine ⟨fun E ↦ ?_⟩
  let eAut : Aut (E.inverse.obj prodUnderPeriodicRat) ≃ Aut prodUnderPeriodicRat :=
    (E.fullyFaithfulFunctor.autMulEquivOfFullyFaithful
      (E.inverse.obj prodUnderPeriodicRat)).toEquiv.trans
      (Aut.autMulEquivOfIso (E.counitIso.app prodUnderPeriodicRat)).toEquiv
  rcases aut_smithIdeal_unitMonPeriodicRat_dichotomy (E.inverse.obj prodUnderPeriodicRat) with
    hsub | hinf
  · have : Subsingleton (Aut prodUnderPeriodicRat) := eAut.symm.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton (Aut prodUnderPeriodicRat)
  · exact (eAut.infinite_iff.mp hinf).false

/-- **Enriched-category form of the triangulated counterexample**: `EnrichedIdeal` and `Under` for
`unitMonPeriodicRat` in `PeriodicVectorCat ℚ` are not equivalent as categories. -/
theorem isEmpty_enrichedIdeal_equiv_under_unitMonPeriodicRat :
    IsEmpty (EnrichedIdeal unitMonPeriodicRat ≌ Under unitMonPeriodicRat) :=
  ⟨fun E ↦ isEmpty_smithIdeal_equiv_under_unitMonPeriodicRat.false
    ((enrichedIdealCatEquivalence unitMonPeriodicRat).symm.trans E)⟩

/-- Finite-dimensionality of `TrivSqZeroExt ℚ ℚ` over `ℚ`. -/
scoped instance instModuleFiniteDualNumRat : Module.Finite ℚ (TrivSqZeroExt ℚ ℚ) :=
  inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
/-- The dual-number algebra `ℚ[ε]/(ε²)` (`TrivSqZeroExt ℚ ℚ`) as an object of
`Under unitMonPeriodicRat`. -/
@[implicit_reducible]
noncomputable def dualNumUnderPeriodicRat : Under unitMonPeriodicRat :=
  periodicRatUnderOfAlg (TrivSqZeroExt ℚ ℚ)

/-- Non-isomorphism of `dualNumUnderPeriodicRat` and `prodUnderPeriodicRat` in
`Under unitMonPeriodicRat`: `ℚ[ε]/(ε²)` has a nonzero square-zero element whereas `ℚ × ℚ` is
reduced. -/
theorem isEmpty_dualNum_iso_prod_periodicRat :
    IsEmpty (dualNumUnderPeriodicRat ≅ prodUnderPeriodicRat) := by
  refine ⟨fun e ↦ ?_⟩
  let φ := periodicRatUnderIsoEquivAlgEquiv (TrivSqZeroExt ℚ ℚ) (ℚ × ℚ) e
  let ε : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inr (1 : ℚ)
  have hε0 : ε ≠ 0 := fun h ↦ one_ne_zero (congr_arg TrivSqZeroExt.snd h)
  have hsq : φ ε * φ ε = 0 := by rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hφε : φ ε = 0 := Prod.ext (mul_self_eq_zero.mp (congr_arg Prod.fst hsq))
    (mul_self_eq_zero.mp (congr_arg Prod.snd hsq))
  exact hε0 (φ.injective (hφε.trans (map_zero φ).symm))

/-- The fiber Smith Ideal `(𝟙_ (PeriodicVectorCat ℚ), 0)` of `unitMonPeriodicRat`. -/
@[implicit_reducible]
noncomputable def zeroUnitSmithIdealPeriodicRat : SmithIdeal unitMonPeriodicRat where
  bimod := Bimod.regular unitMonPeriodicRat
  j :=
    { hom := (0 : unitMonPeriodicRat.X ⟶ (Bimod.regular unitMonPeriodicRat).X)
      left_act_hom := by
        change μ[unitMonPeriodicRat.X] ≫ (0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X) =
          (unitMonPeriodicRat.X ◁ (0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X)) ≫
            μ[unitMonPeriodicRat.X]; simp
      right_act_hom := by
        change μ[unitMonPeriodicRat.X] ≫ (0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X) =
          ((0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X) ▷ unitMonPeriodicRat.X) ≫
            μ[unitMonPeriodicRat.X]; simp }
  central := by
    rw [isSmithCentral_iff]
    change (unitMonPeriodicRat.X ◁ (0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X)) ≫
      μ[unitMonPeriodicRat.X] = ((0 : unitMonPeriodicRat.X ⟶ unitMonPeriodicRat.X) ▷
        unitMonPeriodicRat.X) ≫ μ[unitMonPeriodicRat.X]; simp

@[simp, grind =] theorem zeroUnitSmithIdealPeriodicRat_X :
    zeroUnitSmithIdealPeriodicRat.X = 𝟙_ (PeriodicVectorCat ℚ) := rfl
@[simp, grind =] theorem zeroUnitSmithIdealPeriodicRat_j_hom :
    zeroUnitSmithIdealPeriodicRat.j.hom = 0 := rfl

private theorem splitUnitExtensionDistTriangPeriodicRat
    {Q : PeriodicVectorCat ℚ} (f s : 𝟙_ (PeriodicVectorCat ℚ) ⟶ Q)
    (r₁ r₂ : Q ⟶ 𝟙_ (PeriodicVectorCat ℚ))
    (hf1 : f ≫ r₁ = 𝟙 (𝟙_ (PeriodicVectorCat ℚ))) (hf2 : f ≫ r₂ = 0)
    (hs1 : s ≫ r₁ = 0) (hs2 : s ≫ r₂ = 𝟙 (𝟙_ (PeriodicVectorCat ℚ)))
    (htot : r₁ ≫ f + r₂ ≫ s = 𝟙 Q) :
    ∃ δ : Q ⟶ zeroUnitSmithIdealPeriodicRat.X⟦(1 : ℤ)⟧,
      Triangle.mk zeroUnitSmithIdealPeriodicRat.j.hom f δ ∈ distTriang (PeriodicVectorCat ℚ) := by
  have hrot := inv_rot_of_distTriang _
    (binaryBiproductTriangle_distinguished (𝟙_ (PeriodicVectorCat ℚ)) (𝟙_ (PeriodicVectorCat ℚ)))
  let e₃ : Q ≅ 𝟙_ (PeriodicVectorCat ℚ) ⊞ 𝟙_ (PeriodicVectorCat ℚ) :=
    { hom := biprod.lift r₁ r₂, inv := biprod.desc f s
      hom_inv_id := by rw [biprod.lift_desc, htot]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Category.assoc, hf1, hf2, hs1, hs2] }
  let δ₀ : Q ⟶ (𝟙_ (PeriodicVectorCat ℚ))⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ :=
    r₂ ≫ (shiftEquiv (PeriodicVectorCat ℚ) (1 : ℤ)).counitIso.inv.app (𝟙_ (PeriodicVectorCat ℚ))
  let T₀ := Triangle.mk (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) f δ₀
  refine ⟨δ₀, isomorphic_distinguished _ hrot T₀
    (Triangle.isoMk T₀ _ (.refl _) (.refl _) e₃ ?_ ?_ ?_)⟩
  · dsimp [T₀, Triangle.invRotate, binaryBiproductTriangle]
    simp only [Category.comp_id, shiftEquiv'_unitIso, Int.reduceNeg, Iso.symm_inv, zero_comp,
      Category.id_comp]
    exact neg_zero.symm
  · dsimp [T₀, Triangle.invRotate, binaryBiproductTriangle, e₃]
    apply biprod.hom_ext <;> simp [hf1, hf2]
  · dsimp only [T₀, δ₀, e₃, Triangle.mk_mor₃, Triangle.invRotate_mor₃,
      binaryBiproductTriangle_mor₂, Iso.refl_hom]
    exact (Category.assoc _ _ _).trans <|
      (congr_arg (r₂ ≫ ·) ((congr_arg (_ ≫ ·)
        ((shiftFunctor (PeriodicVectorCat ℚ) (1 : ℤ)).map_id _)).trans
        (Category.comp_id _))).trans (biprod.lift_snd_assoc r₁ r₂ _).symm

/-- **Explicit triangulated fiber collision**: `dualNumUnderPeriodicRat` (`ℚ[ε]/(ε²)`) and
`prodUnderPeriodicRat` (`ℚ × ℚ`) are non-isomorphic algebras under `unitMonPeriodicRat`, yet both
unit morphisms fit into distinguished triangles in `PeriodicVectorCat ℚ` with the exact same fiber
Smith Ideal `(𝟙_ (PeriodicVectorCat ℚ), 0)`. -/
theorem dualNum_prod_same_fiber_smithIdeal :
    IsEmpty (dualNumUnderPeriodicRat ≅ prodUnderPeriodicRat) ∧
      (∃ δ₁ : dualNumUnderPeriodicRat.right.X ⟶ zeroUnitSmithIdealPeriodicRat.X⟦(1 : ℤ)⟧,
        Triangle.mk zeroUnitSmithIdealPeriodicRat.j.hom dualNumUnderPeriodicRat.hom.hom δ₁ ∈
          distTriang (PeriodicVectorCat ℚ)) ∧
      (∃ δ₂ : prodUnderPeriodicRat.right.X ⟶ zeroUnitSmithIdealPeriodicRat.X⟦(1 : ℤ)⟧,
        Triangle.mk zeroUnitSmithIdealPeriodicRat.j.hom prodUnderPeriodicRat.hom.hom δ₂ ∈
          distTriang (PeriodicVectorCat ℚ)) := by
  refine ⟨isEmpty_dualNum_iso_prod_periodicRat, ?_, ?_⟩
  · exact splitUnitExtensionDistTriangPeriodicRat dualNumUnderPeriodicRat.hom.hom
      (FGModuleCat.ofHom (TrivSqZeroExt.inrHom ℚ ℚ) :
        FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (TrivSqZeroExt ℚ ℚ))
      (FGModuleCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap :
        FGModuleCat.of ℚ (TrivSqZeroExt ℚ ℚ) ⟶ FGModuleCat.of ℚ ℚ)
      (FGModuleCat.ofHom (TrivSqZeroExt.sndHom ℚ ℚ) :
        FGModuleCat.of ℚ (TrivSqZeroExt ℚ ℚ) ⟶ FGModuleCat.of ℚ ℚ)
      (per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ by
        change (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) q).fst = q
        rw [TrivSqZeroExt.algebraMap_eq_inl]; rfl))
      (per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ by
        change (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) q).snd = 0
        rw [TrivSqZeroExt.algebraMap_eq_inl]; rfl))
      (per_hom_ext (LinearMap.ext fun (_ : ℚ) ↦ rfl))
      (per_hom_ext (LinearMap.ext fun (_ : ℚ) ↦ rfl))
      (per_hom_ext (LinearMap.ext fun (x : TrivSqZeroExt ℚ ℚ) ↦ by
        change algebraMap ℚ (TrivSqZeroExt ℚ ℚ) x.fst + TrivSqZeroExt.inr x.snd = x
        rw [TrivSqZeroExt.algebraMap_eq_inl]; exact x.inl_fst_add_inr_snd_eq))
  · exact splitUnitExtensionDistTriangPeriodicRat prodUnderPeriodicRat.hom.hom
      (FGModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ) : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ (ℚ × ℚ))
      (FGModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) : FGModuleCat.of ℚ (ℚ × ℚ) ⟶ FGModuleCat.of ℚ ℚ)
      (FGModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ - LinearMap.fst ℚ ℚ ℚ) :
        FGModuleCat.of ℚ (ℚ × ℚ) ⟶ FGModuleCat.of ℚ ℚ)
      (per_hom_ext (LinearMap.ext fun (_ : ℚ) ↦ rfl))
      (per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ sub_self q))
      (per_hom_ext (LinearMap.ext fun (_ : ℚ) ↦ rfl))
      (per_hom_ext (LinearMap.ext fun (q : ℚ) ↦ sub_zero q))
      (per_hom_ext (LinearMap.ext fun (x : ℚ × ℚ) ↦ Prod.ext
        (add_zero x.1) (add_sub_cancel x.1 x.2)))

end Papers.arxiv_2208_07941
