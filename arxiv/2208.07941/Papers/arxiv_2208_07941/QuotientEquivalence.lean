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

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2208_07941.EnrichedIdeal

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Discrete Quotient–Kernel Adjunction and Sharp Equivalence for Ideals

This module formalizes Section 3 (implicit quotient and kernel assertions for Ideals and rings
under `R`) together with the closely related uniqueness and sub-bimodule remarks in Section 4 of
Bruner and Isaksen's *Jeff Smith's Theory of Ideals* (`arXiv:2208.07941v1`) in Lean with standard
axioms, working in the monoidal category `ModuleCat.{u} k` over a commutative ring `k`.

For any monoid object `R : Mon (ModuleCat.{u} k)`:
* Every `SmithIdeal` `J` of `R` has an image `k`-submodule `smithImageSubmodule J` closed under left
  and right multiplication by `R`, inducing a quotient monoid `quotientMon J` and quotient monoid
  morphism `quotientMk J : R ⟶ quotientMon J` satisfying the universal property
  `quotientMk_universal`.
* Every ring under `R` (`f : Under R`) has a kernel `k`-submodule `underKerSubmodule f` carrying a
  canonical sub-`R`-`R`-bimodule structure whose inclusion into `Bimod.regular R` is Smith-central,
  yielding `kernelSmithIdeal f : SmithIdeal R`.
* Cokernel and kernel assemble into an adjunction
  `cokernelUnderFunctor R ⊣ kernelSmithIdealFunctor R` (`cokernelKernelAdjunction`), which restricts
  to equivalences of categories between monomorphic Ideals and surjective ring morphisms under `R`
  (`monoSmithIdealEquivSurjUnder` and `monoEnrichedIdealEquivSurjUnder`).

## Main declarations

* `Papers.arxiv_2208_07941.quotientMon`, `Papers.arxiv_2208_07941.quotientMk`,
  `Papers.arxiv_2208_07941.quotientMk_universal`,
  `Papers.arxiv_2208_07941.quotientMonObj_unique`,
  `Papers.arxiv_2208_07941.existsUnique_quotientMonObj`, and
  `Papers.arxiv_2208_07941.isZero_quotientMon_unit`: the discrete quotient monoid `R/J`, canonical
  quotient morphism `R ⟶ R/J`, its universal property, uniqueness of the quotient ring structure,
  and triviality of the quotient by the unit Ideal.
* `Papers.arxiv_2208_07941.cokernelUnderFunctor`,
  `Papers.arxiv_2208_07941.kernelSmithIdealFunctor`, and
  `Papers.arxiv_2208_07941.cokernelKernelAdjunction`: the adjunction between `SmithIdeal R` and
  `Under R` over `ModuleCat.{u} k`.
* `Papers.arxiv_2208_07941.MonoSmithIdeal`, `Papers.arxiv_2208_07941.SurjUnder`,
  `Papers.arxiv_2208_07941.MonoEnrichedIdeal`,
  `Papers.arxiv_2208_07941.monoSmithIdealEquivSurjUnder`, and
  `Papers.arxiv_2208_07941.monoEnrichedIdealEquivSurjUnder`: sharp categorical equivalences
  between monomorphic Ideals (`SmithIdeal` and `EnrichedIdeal`) and surjective quotient rings
  under `R`.

## Source correspondence

* Section 3, implicit quotient and kernel assertions, and Section 4 uniqueness and sub-bimodule
  remarks: `quotientMon`, `quotientMk`, `quotientMk_universal`, `quotientMonObj_unique`,
  `existsUnique_quotientMonObj`, `isZero_quotientMon_unit`, `cokernelUnderFunctor`,
  `kernelSmithIdealFunctor`, `cokernelKernelAdjunction`, `monoSmithIdealEquivSurjUnder`, and
  `monoEnrichedIdealEquivSurjUnder`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07941

open CategoryTheory MonoidalCategory Limits
open scoped MonObj TensorProduct

universe v u

section DiscreteQuotientAdjunction

variable {k : Type u} [CommRing k]

private theorem mod_congr {M N : ModuleCat.{u} k} {f g : M ⟶ N} (h : f = g) (x : M) :
    f x = g x := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

private theorem monObj_one_mul_apply (R : Mon (ModuleCat.{u} k)) (r : k) (x : R.X) :
    μ[R.X] (η[R.X] r ⊗ₜ[k] x) = r • x :=
  (mod_congr (MonObj.one_mul R.X) (r ⊗ₜ[k] x)).trans (TensorProduct.lid_tmul x r)

private theorem monObj_mul_one_apply (R : Mon (ModuleCat.{u} k)) (x : R.X) (r : k) :
    μ[R.X] (x ⊗ₜ[k] η[R.X] r) = r • x :=
  (mod_congr (MonObj.mul_one R.X) (x ⊗ₜ[k] r)).trans (TensorProduct.rid_tmul x r)

private theorem monObj_mul_assoc_apply (R : Mon (ModuleCat.{u} k)) (x y z : R.X) :
    μ[R.X] (μ[R.X] (x ⊗ₜ[k] y) ⊗ₜ[k] z) = μ[R.X] (x ⊗ₜ[k] μ[R.X] (y ⊗ₜ[k] z)) :=
  mod_congr (MonObj.mul_assoc R.X) ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

private theorem epi_whiskerLeft_of_surj (X : ModuleCat.{u} k) {Y Z : ModuleCat.{u} k}
    (f : Y ⟶ Z) (hf : Function.Surjective f) : Epi (X ◁ f) :=
  (ModuleCat.epi_iff_surjective _).mpr (LinearMap.lTensor_surjective X hf)

private theorem epi_whiskerRight_of_surj {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Surjective f) (Z : ModuleCat.{u} k) : Epi (f ▷ Z) :=
  (ModuleCat.epi_iff_surjective _).mpr (LinearMap.rTensor_surjective Z hf)

private theorem epi_tensorHom_of_surj {W X Y Z : ModuleCat.{u} k} (f : W ⟶ X) (g : Y ⟶ Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) : Epi (f ⊗ₘ g) := by
  rw [tensorHom_def]
  have := epi_whiskerRight_of_surj f hf Y
  have := epi_whiskerLeft_of_surj X g hg
  exact epi_comp _ _

private theorem isSmithCentral_of_mono_hom {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {R : Mon V} {I : Bimod R R} (j : I ⟶ Bimod.regular R) [Mono j.hom] : IsSmithCentral j := by
  let j0 : I.X ⟶ R.X := j.hom
  have hL : I.actLeft ≫ j0 = (R.X ◁ j0) ≫ μ[R.X] := j.left_act_hom
  have hR : I.actRight ≫ j0 = (j0 ▷ R.X) ≫ μ[R.X] := j.right_act_hom
  have : Mono j0 := ‹Mono j.hom›
  rw [isSmithCentral_iff]
  change (I.X ◁ j0) ≫ I.actRight = (j0 ▷ I.X) ≫ I.actLeft
  rw [← cancel_mono j0, Category.assoc, Category.assoc, hR, hL, whisker_exchange_assoc]

/-- Image `k`-submodule `range J.j.hom` of a `SmithIdeal` in `ModuleCat.{u} k`. -/
def smithImageSubmodule {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) : Submodule k R.X :=
  LinearMap.range (J.j.hom : J.bimod.X ⟶ R.X).hom

theorem mem_smithImageSubmodule_iff {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (x : R.X) :
    x ∈ smithImageSubmodule J ↔ ∃ m : J.bimod.X, (J.j.hom : J.bimod.X ⟶ R.X) m = x :=
  Iff.rfl

/-- Left `R`-ideal absorption of `smithImageSubmodule J`. -/
theorem mul_left_mem_smithImageSubmodule {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (a : R.X) {x : R.X} (hx : x ∈ smithImageSubmodule J) :
    μ[R.X] (a ⊗ₜ[k] x) ∈ smithImageSubmodule J := by
  rcases hx with ⟨m, rfl⟩
  exact ⟨J.bimod.actLeft (a ⊗ₜ[k] m), mod_congr J.actLeft_comp_j (a ⊗ₜ[k] m)⟩

/-- Right `R`-ideal absorption of `smithImageSubmodule J`. -/
theorem mul_right_mem_smithImageSubmodule {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    {x : R.X} (hx : x ∈ smithImageSubmodule J) (b : R.X) :
    μ[R.X] (x ⊗ₜ[k] b) ∈ smithImageSubmodule J := by
  rcases hx with ⟨m, rfl⟩
  exact ⟨J.bimod.actRight (m ⊗ₜ[k] b), mod_congr J.actRight_comp_j (m ⊗ₜ[k] b)⟩

/-- First-step descended multiplication map `R.X →ₗ[k] (R.X ⧸ I) →ₗ[k] (R.X ⧸ I)`. -/
def quotientMulStepR {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    R.X →ₗ[k] (R.X ⧸ smithImageSubmodule J) →ₗ[k] (R.X ⧸ smithImageSubmodule J) where
  toFun a := (smithImageSubmodule J).liftQ
    ((smithImageSubmodule J).mkQ ∘ₗ μ[R.X].hom ∘ₗ TensorProduct.mk k R.X R.X a) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mul_left_mem_smithImageSubmodule J a hx)
  map_add' := by
    intro a₁ a₂
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on
      (smithImageSubmodule J) q fun b ↦ ?_
    change (smithImageSubmodule J).mkQ (μ[R.X] ((a₁ + a₂) ⊗ₜ[k] b)) = _
    rw [TensorProduct.add_tmul, map_add, map_add]
    rfl
  map_smul' := by
    intro r a
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on
      (smithImageSubmodule J) q fun b ↦ ?_
    change (smithImageSubmodule J).mkQ (μ[R.X] ((r • a) ⊗ₜ[k] b)) = _
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul]
    rfl

/-- Induced `k`-bilinear multiplication on `R.X ⧸ smithImageSubmodule J`. -/
def quotientMulBilinear {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    (R.X ⧸ smithImageSubmodule J) →ₗ[k]
      (R.X ⧸ smithImageSubmodule J) →ₗ[k] (R.X ⧸ smithImageSubmodule J) :=
  (smithImageSubmodule J).liftQ (quotientMulStepR J) (by
    intro a ha
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on (smithImageSubmodule J) q fun b ↦ ?_
    rw [LinearMap.zero_apply]
    change (smithImageSubmodule J).mkQ (μ[R.X] (a ⊗ₜ[k] b)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mul_right_mem_smithImageSubmodule J ha b)

/-- Canonical quotient module morphism `R.X ⟶ ModuleCat.of k (R.X ⧸ smithImageSubmodule J)`. -/
@[reducible]
def quotientMkModHom {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    R.X ⟶ ModuleCat.of k (R.X ⧸ smithImageSubmodule J) :=
  ModuleCat.ofHom (smithImageSubmodule J).mkQ

private theorem quotientMkQ_tensor_mul {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    (quotientMkModHom J ⊗ₘ quotientMkModHom J) ≫
        ModuleCat.ofHom (TensorProduct.lift (quotientMulBilinear J)) =
      μ[R.X] ≫ quotientMkModHom J :=
  ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

/-- `MonObj` instance on `ModuleCat.of k (R.X ⧸ smithImageSubmodule J)`. -/
@[implicit_reducible]
def quotientMonObj {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    MonObj (ModuleCat.of k (R.X ⧸ smithImageSubmodule J)) where
  one := η[R.X] ≫ quotientMkModHom J
  mul := ModuleCat.ofHom (TensorProduct.lift (quotientMulBilinear J))
  one_mul := by
    have : Epi (𝟙_ (ModuleCat.{u} k) ◁ quotientMkModHom J) :=
      epi_whiskerLeft_of_surj _ (quotientMkModHom J) (Submodule.mkQ_surjective _)
    rw [← cancel_epi (𝟙_ (ModuleCat.{u} k) ◁ quotientMkModHom J), comp_whiskerRight_assoc,
      whisker_exchange_assoc, ← tensorHom_def'_assoc, quotientMkQ_tensor_mul J,
      MonObj.one_mul_assoc, leftUnitor_naturality]
  mul_one := by
    have : Epi (quotientMkModHom J ▷ 𝟙_ (ModuleCat.{u} k)) :=
      epi_whiskerRight_of_surj (quotientMkModHom J) (Submodule.mkQ_surjective _) _
    rw [← cancel_epi (quotientMkModHom J ▷ 𝟙_ (ModuleCat.{u} k)), whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc, ← tensorHom_def_assoc, quotientMkQ_tensor_mul J,
      MonObj.mul_one_assoc, rightUnitor_naturality]
  mul_assoc := by
    let Q : ModuleCat.{u} k := ModuleCat.of k (R.X ⧸ smithImageSubmodule J)
    let π : R.X ⟶ Q := quotientMkModHom J
    let mulQ : (Q ⊗ Q : ModuleCat.{u} k) ⟶ Q :=
      ModuleCat.ofHom (TensorProduct.lift (quotientMulBilinear J))
    have hsurj : Function.Surjective (π ⊗ₘ π) := (ModuleCat.epi_iff_surjective _).mp
      (epi_tensorHom_of_surj π π (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _))
    have : Epi ((π ⊗ₘ π) ⊗ₘ π) :=
      epi_tensorHom_of_surj (π ⊗ₘ π) π hsurj (Submodule.mkQ_surjective _)
    have hL : ((π ⊗ₘ π) ⊗ₘ π) ≫ (mulQ ▷ Q) ≫ mulQ = (μ[R.X] ▷ R.X) ≫ μ[R.X] ≫ π := by
      rw [← tensorHom_id (f := mulQ), tensorHom_comp_tensorHom_assoc, Category.comp_id,
        quotientMkQ_tensor_mul J, tensorHom_def_assoc, comp_whiskerRight_assoc,
        ← tensorHom_def_assoc, quotientMkQ_tensor_mul J]
    have hR : ((π ⊗ₘ π) ⊗ₘ π) ≫ (α_ Q Q Q).hom ≫ (Q ◁ mulQ) ≫ mulQ =
        (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] ≫ π := by
      rw [associator_naturality_assoc, ← id_tensorHom (f := mulQ),
        tensorHom_comp_tensorHom_assoc, Category.comp_id, quotientMkQ_tensor_mul J,
        tensorHom_def'_assoc, whiskerLeft_comp_assoc,
        whisker_exchange_assoc (quotientMkModHom J) (quotientMkModHom J),
        ← tensorHom_def_assoc, quotientMkQ_tensor_mul J]
    change (mulQ ▷ Q) ≫ mulQ = (α_ Q Q Q).hom ≫ (Q ◁ mulQ) ≫ mulQ
    rw [← cancel_epi ((π ⊗ₘ π) ⊗ₘ π), hL, hR, MonObj.mul_assoc_assoc]

/-- Canonical monoid structure on the cokernel module `R.X ⧸ smithImageSubmodule J`. -/
@[implicit_reducible]
noncomputable def quotientMon {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    Mon (ModuleCat.{u} k) :=
  @Mon.mk (ModuleCat.{u} k) _ _ (ModuleCat.of k (R.X ⧸ smithImageSubmodule J)) (quotientMonObj J)

@[simp, grind =] theorem quotientMon_X {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    (quotientMon J).X = ModuleCat.of k (R.X ⧸ smithImageSubmodule J) := rfl

/-- Canonical quotient monoid morphism `R ⟶ quotientMon J`. -/
@[implicit_reducible]
noncomputable def quotientMk {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) : R ⟶ quotientMon J :=
  Mon.Hom.mk' (M := R) (N := quotientMon J) (quotientMkModHom J)
    (by rfl) (by exact (quotientMkQ_tensor_mul J).symm)

@[simp, grind =] theorem quotientMk_hom {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    (quotientMk J).hom = quotientMkModHom J := rfl

@[reassoc]
theorem j_comp_quotientMk_hom {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    (J.j.hom : J.bimod.X ⟶ R.X) ≫ (quotientMk J).hom = 0 := by
  ext m
  exact (Submodule.Quotient.mk_eq_zero (smithImageSubmodule J)).mpr ⟨m, rfl⟩

/-- Surjectivity of `(quotientMk J).hom`. -/
theorem surjective_quotientMk {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    Function.Surjective (quotientMk J).hom := Submodule.mkQ_surjective (smithImageSubmodule J)

/-- Epimorphism cancellation along `quotientMk J` in `Mon (ModuleCat.{u} k)`. -/
theorem quotientMk_epi_cancel {R S : Mon (ModuleCat.{u} k)} {J : SmithIdeal R}
    {h₁ h₂ : quotientMon J ⟶ S} (hw : quotientMk J ≫ h₁ = quotientMk J ≫ h₂) : h₁ = h₂ := by
  ext q
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (smithImageSubmodule J) q
  exact mod_congr (congr_arg Mon.Hom.hom hw) r

/-- Descended `k`-linear map `(R.X ⧸ smithImageSubmodule J) →ₗ[k] S.X`. -/
def quotientDescLinear {R S : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (g : R ⟶ S)
    (hg : (J.j.hom : J.bimod.X ⟶ R.X) ≫ g.hom = 0) : (R.X ⧸ smithImageSubmodule J) →ₗ[k] S.X :=
  (smithImageSubmodule J).liftQ g.hom.hom (by rintro _ ⟨m, rfl⟩; exact mod_congr hg m)

/-- Descent of a monoid morphism `g : R ⟶ S` annihilating `J.j.hom` to `quotientMon J ⟶ S`. -/
noncomputable def quotientDesc {R S : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (g : R ⟶ S)
    (hg : (J.j.hom : J.bimod.X ⟶ R.X) ≫ g.hom = 0) : quotientMon J ⟶ S :=
  Mon.Hom.mk' (M := quotientMon J) (N := S) (ModuleCat.ofHom (quotientDescLinear J g hg))
    (by
      change (η[R.X] ≫ quotientMkModHom J) ≫ ModuleCat.ofHom (quotientDescLinear J g hg) = η[S.X]
      have hcomp : quotientMkModHom J ≫ ModuleCat.ofHom (quotientDescLinear J g hg) = g.hom :=
        ModuleCat.hom_ext (Submodule.liftQ_mkQ (smithImageSubmodule J) g.hom.hom _)
      rw [Category.assoc, hcomp, g.isMonHom_hom.one_hom])
    (by
      refine ModuleCat.hom_ext <| TensorProduct.ext' fun q₁ q₂ ↦ ?_
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (smithImageSubmodule J) q₁
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (smithImageSubmodule J) q₂
      exact mod_congr g.isMonHom_hom.mul_hom (a ⊗ₜ[k] b))

@[reassoc (attr := simp)]
theorem quotientMk_comp_quotientDesc {R S : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (g : R ⟶ S) (hg : (J.j.hom : J.bimod.X ⟶ R.X) ≫ g.hom = 0) :
    quotientMk J ≫ quotientDesc J g hg = g := by
  ext : 1
  exact ModuleCat.hom_ext (Submodule.liftQ_mkQ (smithImageSubmodule J) g.hom.hom _)

/-- **Universal property of the discrete quotient ring**: a monoid morphism `g : R ⟶ S` factors
uniquely through `quotientMk J : R ⟶ quotientMon J` if and only if `J.j.hom ≫ g.hom = 0`. -/
theorem quotientMk_universal {R S : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (g : R ⟶ S) :
    (∃! h : quotientMon J ⟶ S, quotientMk J ≫ h = g) ↔
      (J.j.hom : J.bimod.X ⟶ R.X) ≫ g.hom = 0 := by
  refine ⟨fun ⟨h, hh, _⟩ ↦ ?_, fun hg ↦ ⟨quotientDesc J g hg, quotientMk_comp_quotientDesc J g hg,
    fun h hh ↦ quotientMk_epi_cancel (hh.trans (quotientMk_comp_quotientDesc J g hg).symm)⟩⟩
  have hh' : (quotientMk J).hom ≫ h.hom = g.hom := congr_arg Mon.Hom.hom hh
  ext m
  have h1 := mod_congr (j_comp_quotientMk_hom J) m
  change (quotientMk J).hom ((J.j.hom : J.bimod.X ⟶ R.X) m) = 0 at h1
  have h2 := mod_congr hh' ((J.j.hom : J.bimod.X ⟶ R.X) m)
  change h.hom ((quotientMk J).hom ((J.j.hom : J.bimod.X ⟶ R.X) m)) =
    g.hom ((J.j.hom : J.bimod.X ⟶ R.X) m) at h2
  rw [h1, map_zero] at h2
  exact h2.symm

/-- Uniqueness of the monoid structure on `R.X ⧸ smithImageSubmodule J` making the canonical
quotient map `quotientMkModHom J` a monoid homomorphism. -/
theorem quotientMonObj_unique {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (M : MonObj (ModuleCat.of k (R.X ⧸ smithImageSubmodule J)))
    (h : @IsMonHom _ _ _ _ _ _ M (quotientMkModHom J)) : M = quotientMonObj J := by
  have hone : M.one = (quotientMonObj J).one := h.one_hom.symm
  have hmul : M.mul = (quotientMonObj J).mul := by
    have hsurj : Function.Surjective (quotientMkModHom J) := Submodule.mkQ_surjective _
    have hepi : Epi (quotientMkModHom J ⊗ₘ quotientMkModHom J) :=
      epi_tensorHom_of_surj _ _ hsurj hsurj
    rw [← cancel_epi (quotientMkModHom J ⊗ₘ quotientMkModHom J), ← h.mul_hom]
    exact (quotientMkQ_tensor_mul J).symm
  cases M
  cases hone
  cases hmul
  rfl

/-- Existence and uniqueness of the monoid structure on `R.X ⧸ smithImageSubmodule J` making
`quotientMkModHom J` a monoid homomorphism. -/
theorem existsUnique_quotientMonObj {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    ∃! M : MonObj (ModuleCat.of k (R.X ⧸ smithImageSubmodule J)),
      @IsMonHom _ _ _ _ _ _ M (quotientMkModHom J) :=
  ⟨quotientMonObj J, (quotientMk J).isMonHom_hom, fun _ h ↦ quotientMonObj_unique J _ h⟩

/-- The discrete quotient of `R` by the unit Smith Ideal `SmithIdeal.unit R` is a zero object. -/
theorem isZero_quotientMon_unit (R : Mon (ModuleCat.{u} k)) :
    Limits.IsZero (quotientMon (SmithIdeal.unit R)).X := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on (smithImageSubmodule (SmithIdeal.unit R)) q fun r ↦ ?_
  change (smithImageSubmodule (SmithIdeal.unit R)).mkQ r = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨r, rfl⟩

/-- The cokernel quotient functor `SmithIdeal R ⥤ Under R` sending `J` to
`quotientMk J : R ⟶ quotientMon J`. -/
@[implicit_reducible]
noncomputable def cokernelUnderFunctor (R : Mon (ModuleCat.{u} k)) : SmithIdeal R ⥤ Under R where
  obj J := Under.mk (quotientMk J)
  map {J₁ J₂} φ :=
    Under.homMk (quotientDesc J₁ (quotientMk J₂) (by
      ext m
      have hw := mod_congr (SmithIdeal.w_hom φ) m
      have h0 := mod_congr (j_comp_quotientMk_hom J₂) (φ.hom.hom m)
      change (quotientMk J₂).hom ((J₂.j.hom : J₂.bimod.X ⟶ R.X) (φ.hom.hom m)) = 0 at h0
      change (quotientMk J₂).hom ((J₁.j.hom : J₁.bimod.X ⟶ R.X) m) = 0
      rwa [← hw]))
      (by exact quotientMk_comp_quotientDesc _ _ _)
  map_id _ := by ext : 1; exact quotientMk_epi_cancel (by simp)
  map_comp _ _ := by ext : 1; exact quotientMk_epi_cancel (by simp)

/-- Kernel `k`-submodule `ker f.hom.hom` of an object `f : Under R`. -/
def underKerSubmodule {R : Mon (ModuleCat.{u} k)} (f : Under R) : Submodule k R.X :=
  LinearMap.ker f.hom.hom.hom

theorem mem_underKerSubmodule_iff {R : Mon (ModuleCat.{u} k)} (f : Under R) (r : R.X) :
    r ∈ underKerSubmodule f ↔ f.hom.hom r = 0 := Iff.rfl

/-- Left `R`-ideal absorption of `underKerSubmodule f`. -/
theorem mul_left_mem_underKerSubmodule {R : Mon (ModuleCat.{u} k)} (f : Under R)
    (a : R.X) {x : R.X} (hx : x ∈ underKerSubmodule f) :
    μ[R.X] (a ⊗ₜ[k] x) ∈ underKerSubmodule f := by
  rw [mem_underKerSubmodule_iff] at hx ⊢
  have hm := mod_congr (IsMonHom.mul_hom f.hom.hom) (a ⊗ₜ[k] x)
  change f.hom.hom (μ[R.X] (a ⊗ₜ[k] x)) = μ[f.right.X] (f.hom.hom a ⊗ₜ[k] f.hom.hom x) at hm
  rw [hm, hx, TensorProduct.tmul_zero, map_zero]

/-- Right `R`-ideal absorption of `underKerSubmodule f`. -/
theorem mul_right_mem_underKerSubmodule {R : Mon (ModuleCat.{u} k)} (f : Under R)
    {x : R.X} (hx : x ∈ underKerSubmodule f) (b : R.X) :
    μ[R.X] (x ⊗ₜ[k] b) ∈ underKerSubmodule f := by
  rw [mem_underKerSubmodule_iff] at hx ⊢
  have hm := mod_congr (IsMonHom.mul_hom f.hom.hom) (x ⊗ₜ[k] b)
  change f.hom.hom (μ[R.X] (x ⊗ₜ[k] b)) = μ[f.right.X] (f.hom.hom x ⊗ₜ[k] f.hom.hom b) at hm
  rw [hm, hx, TensorProduct.zero_tmul, map_zero]

/-- Canonical submodule inclusion `ModuleCat.of k (underKerSubmodule f) ⟶ R.X`. -/
@[reducible]
def kerSubtypeHom {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    ModuleCat.of k (underKerSubmodule f) ⟶ R.X :=
  ModuleCat.ofHom (underKerSubmodule f).subtype

private instance instMonoKerSubtypeHom {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    Mono (kerSubtypeHom f) :=
  ModuleCat.mono_as_hom'_subtype (underKerSubmodule f)

/-- Left `R`-action morphism on `ModuleCat.of k (underKerSubmodule f)`. -/
def kernelActLeft {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    (R.X ⊗ ModuleCat.of k (underKerSubmodule f) : ModuleCat.{u} k) ⟶
      ModuleCat.of k (underKerSubmodule f) :=
  ModuleCat.ofHom <| LinearMap.codRestrict (underKerSubmodule f)
    ((R.X ◁ kerSubtypeHom f) ≫ μ[R.X]).hom (by
      intro t
      refine TensorProduct.inductionOn t (fun a x ↦ mul_left_mem_underKerSubmodule f a x.2)
        fun u v hu hv ↦ by rw [map_add]; exact (underKerSubmodule f).add_mem hu hv)

/-- Right `R`-action morphism on `ModuleCat.of k (underKerSubmodule f)`. -/
def kernelActRight {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    (ModuleCat.of k (underKerSubmodule f) ⊗ R.X : ModuleCat.{u} k) ⟶
      ModuleCat.of k (underKerSubmodule f) :=
  ModuleCat.ofHom <| LinearMap.codRestrict (underKerSubmodule f)
    ((kerSubtypeHom f ▷ R.X) ≫ μ[R.X]).hom (by
      intro t
      refine TensorProduct.inductionOn t (fun x b ↦ mul_right_mem_underKerSubmodule f x.2 b)
        fun u v hu hv ↦ by rw [map_add]; exact (underKerSubmodule f).add_mem hu hv)

private theorem kernelActLeft_comp_subtype {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    kernelActLeft f ≫ kerSubtypeHom f = (R.X ◁ kerSubtypeHom f) ≫ μ[R.X] :=
  ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)

private theorem kernelActRight_comp_subtype {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    kernelActRight f ≫ kerSubtypeHom f = (kerSubtypeHom f ▷ R.X) ≫ μ[R.X] :=
  ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)

/-- Sub-`R`-`R`-bimodule structure on `underKerSubmodule f`. -/
@[reducible]
def kernelBimod {R : Mon (ModuleCat.{u} k)} (f : Under R) : Bimod R R where
  X := ModuleCat.of k (underKerSubmodule f)
  actLeft := kernelActLeft f
  one_actLeft := by
    rw [← cancel_mono (kerSubtypeHom f), Category.assoc, kernelActLeft_comp_subtype,
      ← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
  left_assoc := by
    rw [← cancel_mono (kerSubtypeHom f), Category.assoc, kernelActLeft_comp_subtype,
      ← whisker_exchange_assoc, MonObj.mul_assoc, Category.assoc, Category.assoc,
      kernelActLeft_comp_subtype, ← whiskerLeft_comp_assoc, kernelActLeft_comp_subtype,
      whiskerLeft_comp_assoc, associator_naturality_right_assoc]
  actRight := kernelActRight f
  actRight_one := by
    rw [← cancel_mono (kerSubtypeHom f), Category.assoc, kernelActRight_comp_subtype,
      whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
  right_assoc := by
    rw [← cancel_mono (kerSubtypeHom f)]
    simp only [Category.assoc, kernelActRight_comp_subtype]
    rw [← comp_whiskerRight_assoc, kernelActRight_comp_subtype,
      comp_whiskerRight_assoc, MonObj.mul_assoc, ← associator_inv_naturality_left_assoc,
      Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  middle_assoc := by
    rw [← cancel_mono (kerSubtypeHom f), Category.assoc, kernelActRight_comp_subtype,
      ← comp_whiskerRight_assoc, kernelActLeft_comp_subtype, comp_whiskerRight_assoc,
      MonObj.mul_assoc, Category.assoc, Category.assoc,
      kernelActLeft_comp_subtype, ← whiskerLeft_comp_assoc, kernelActRight_comp_subtype,
      whiskerLeft_comp_assoc, associator_naturality_middle_assoc]

/-- Canonical bimodule inclusion `kernelBimod f ⟶ Bimod.regular R`. -/
@[reducible]
def kernelInclusionHom {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    kernelBimod f ⟶ Bimod.regular R where
  hom := (kerSubtypeHom f : (kernelBimod f).X ⟶ (Bimod.regular R).X)
  left_act_hom := by exact kernelActLeft_comp_subtype f
  right_act_hom := by exact kernelActRight_comp_subtype f

/-- Canonical Smith Ideal on the kernel `underKerSubmodule f` of `f : Under R`. -/
@[reducible]
noncomputable def kernelSmithIdeal {R : Mon (ModuleCat.{u} k)} (f : Under R) : SmithIdeal R where
  bimod := kernelBimod f
  j := kernelInclusionHom f
  central := by
    have : Mono (kernelInclusionHom f).hom := instMonoKerSubtypeHom f
    exact isSmithCentral_of_mono_hom (kernelInclusionHom f)

@[simp] theorem kernelSmithIdeal_X {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    (kernelSmithIdeal f).X = ModuleCat.of k (underKerSubmodule f) := rfl

@[simp, grind =] theorem kernelSmithIdeal_j_hom {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    ((kernelSmithIdeal f).j.hom : ModuleCat.of k (underKerSubmodule f) ⟶ R.X) =
      kerSubtypeHom f := rfl

/-- Injectivity of `(kernelSmithIdeal f).j.hom`. -/
theorem injective_kernelSmithIdeal_j {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    Function.Injective (kernelSmithIdeal f).j.hom := (underKerSubmodule f).injective_subtype

@[reassoc (attr := simp)]
theorem kernelSmithIdeal_j_comp_hom {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    ((kernelSmithIdeal f).j.hom : (kernelSmithIdeal f).bimod.X ⟶ R.X) ≫ f.hom.hom = 0 := by
  ext x; exact x.2

/-- Corestricted module morphism `J.bimod.X ⟶ ModuleCat.of k (underKerSubmodule f)`. -/
def liftToKernelModHom {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (f : Under R)
    (hJf : (J.j.hom : J.bimod.X ⟶ R.X) ≫ f.hom.hom = 0) :
    J.bimod.X ⟶ ModuleCat.of k (underKerSubmodule f) :=
  ModuleCat.ofHom <| LinearMap.codRestrict (underKerSubmodule f)
    (J.j.hom : J.bimod.X ⟶ R.X).hom (by intro m; exact mod_congr hJf m)

private theorem liftToKernelModHom_comp_subtype {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (f : Under R) (hJf : (J.j.hom : J.bimod.X ⟶ R.X) ≫ f.hom.hom = 0) :
    liftToKernelModHom J f hJf ≫ kerSubtypeHom f = (J.j.hom : J.bimod.X ⟶ R.X) :=
  ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)

/-- Lift a `SmithIdeal` whose inclusion is annihilated by `f.hom` into `kernelSmithIdeal f`. -/
def liftToKernelSmithIdeal {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) (f : Under R)
    (hJf : (J.j.hom : J.bimod.X ⟶ R.X) ≫ f.hom.hom = 0) : J ⟶ kernelSmithIdeal f where
  hom :=
    { hom := liftToKernelModHom J f hJf
      left_act_hom := by
        let j0 : J.bimod.X ⟶ R.X := J.j.hom
        have hJj : J.bimod.actLeft ≫ j0 = (R.X ◁ j0) ≫ μ[R.X] := J.actLeft_comp_j
        rw [← cancel_mono (kerSubtypeHom f)]
        dsimp only [kernelSmithIdeal, kernelBimod]
        rw [Category.assoc, liftToKernelModHom_comp_subtype, hJj,
          Category.assoc, kernelActLeft_comp_subtype, ← whiskerLeft_comp_assoc,
          liftToKernelModHom_comp_subtype]
      right_act_hom := by
        let j0 : J.bimod.X ⟶ R.X := J.j.hom
        have hJj : J.bimod.actRight ≫ j0 = (j0 ▷ R.X) ≫ μ[R.X] := J.actRight_comp_j
        rw [← cancel_mono (kerSubtypeHom f)]
        dsimp only [kernelSmithIdeal, kernelBimod]
        rw [Category.assoc, liftToKernelModHom_comp_subtype, hJj,
          Category.assoc, kernelActRight_comp_subtype, ← comp_whiskerRight_assoc,
          liftToKernelModHom_comp_subtype] }
  w := by ext : 1; exact liftToKernelModHom_comp_subtype J f hJf

private theorem subsingleton_hom_kernelSmithIdeal {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (f : Under R) : Subsingleton (J ⟶ kernelSmithIdeal f) := by
  have : Mono (kernelSmithIdeal f).j.hom := instMonoKerSubtypeHom f
  refine ⟨fun _ _ ↦ ?_⟩
  ext : 2
  rw [← cancel_mono (kernelSmithIdeal f).j.hom, SmithIdeal.w_hom, SmithIdeal.w_hom]

private theorem subsingleton_cokernelUnder_hom {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R)
    (f : Under R) : Subsingleton ((cokernelUnderFunctor R).obj J ⟶ f) := by
  refine ⟨fun α₁ α₂ ↦ ?_⟩
  ext : 1
  have h1 : quotientMk J ≫ α₁.right = f.hom := Under.w α₁
  have h2 : quotientMk J ≫ α₂.right = f.hom := Under.w α₂
  exact quotientMk_epi_cancel (h1.trans h2.symm)

/-- The kernel functor `Under R ⥤ SmithIdeal R` sending `f : R ⟶ Q` to `kernelSmithIdeal f`. -/
@[implicit_reducible]
noncomputable def kernelSmithIdealFunctor (R : Mon (ModuleCat.{u} k)) : Under R ⥤ SmithIdeal R where
  obj f := kernelSmithIdeal f
  map {f₁ f₂} α :=
    liftToKernelSmithIdeal (kernelSmithIdeal f₁) f₂ (by
      let k1 : (kernelSmithIdeal f₁).bimod.X ⟶ R.X := (kernelSmithIdeal f₁).j.hom
      have hk1 : k1 ≫ f₁.hom.hom = 0 := kernelSmithIdeal_j_comp_hom f₁
      have hw : f₁.hom.hom ≫ α.right.hom = f₂.hom.hom := congr_arg Mon.Hom.hom (Under.w α)
      change k1 ≫ f₂.hom.hom = 0
      rw [← hw, ← Category.assoc, hk1, Limits.zero_comp])
  map_id _ := by exact (subsingleton_hom_kernelSmithIdeal _ _).elim _ _
  map_comp _ _ := by exact (subsingleton_hom_kernelSmithIdeal _ _).elim _ _

/-- **Discrete quotient–Ideal adjunction**: `cokernelUnderFunctor R ⊣ kernelSmithIdealFunctor R`
for any monoid object `R : Mon (ModuleCat.{u} k)`. -/
@[implicit_reducible]
noncomputable def cokernelKernelAdjunction (R : Mon (ModuleCat.{u} k)) :
    cokernelUnderFunctor R ⊣ kernelSmithIdealFunctor R where
  unit :=
    { app := fun J ↦
        have h0 : (J.j.hom : J.bimod.X ⟶ R.X) ≫ ((cokernelUnderFunctor R).obj J).hom.hom = 0 :=
          j_comp_quotientMk_hom J
        liftToKernelSmithIdeal J ((cokernelUnderFunctor R).obj J) h0
      naturality := by intros; exact (subsingleton_hom_kernelSmithIdeal _ _).elim _ _ }
  counit :=
    { app := fun f ↦
        let d : ((kernelSmithIdealFunctor R ⋙ cokernelUnderFunctor R).obj f).right ⟶
            ((𝟭 (Under R)).obj f).right :=
          quotientDesc (kernelSmithIdeal f) f.hom (kernelSmithIdeal_j_comp_hom f)
        Under.homMk d (by exact quotientMk_comp_quotientDesc _ _ _)
      naturality := by intros; exact (subsingleton_cokernelUnder_hom _ _).elim _ _ }
  left_triangle_components _ := by exact (subsingleton_cokernelUnder_hom _ _).elim _ _
  right_triangle_components _ := by exact (subsingleton_hom_kernelSmithIdeal _ _).elim _ _

/-- Object property on `SmithIdeal R` selecting monomorphic (injective) Smith Ideals. -/
def isMonoSmithIdealProp (R : Mon (ModuleCat.{u} k)) : ObjectProperty (SmithIdeal R) :=
  fun J ↦ Function.Injective J.j.hom

@[simp, grind =] theorem isMonoSmithIdealProp_iff {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    isMonoSmithIdealProp R J ↔ Function.Injective J.j.hom := Iff.rfl

theorem isMonoSmithIdealProp_iff_mono {R : Mon (ModuleCat.{u} k)} (J : SmithIdeal R) :
    isMonoSmithIdealProp R J ↔ Mono J.j.hom := (ModuleCat.mono_iff_injective J.j.hom).symm

/-- Full subcategory of monomorphic Smith Ideals of `R : Mon (ModuleCat.{u} k)`. -/
abbrev MonoSmithIdeal (R : Mon (ModuleCat.{u} k)) := (isMonoSmithIdealProp R).FullSubcategory

/-- Object property on `Under R` selecting surjective quotient morphisms out of `R`. -/
def isSurjUnderProp (R : Mon (ModuleCat.{u} k)) : ObjectProperty (Under R) :=
  fun f ↦ Function.Surjective f.hom.hom

@[simp, grind =] theorem isSurjUnderProp_iff {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    isSurjUnderProp R f ↔ Function.Surjective f.hom.hom := Iff.rfl

theorem isSurjUnderProp_iff_epi {R : Mon (ModuleCat.{u} k)} (f : Under R) :
    isSurjUnderProp R f ↔ Epi f.hom.hom := (ModuleCat.epi_iff_surjective f.hom.hom).symm

/-- Full subcategory of surjective ring maps under `R : Mon (ModuleCat.{u} k)`. -/
abbrev SurjUnder (R : Mon (ModuleCat.{u} k)) := (isSurjUnderProp R).FullSubcategory

/-- Object property on `EnrichedIdeal R` selecting monomorphic enriched Ideals. -/
def isMonoEnrichedIdealProp (R : Mon (ModuleCat.{u} k)) : ObjectProperty (EnrichedIdeal R) :=
  fun E ↦ Function.Injective E.j

@[simp, grind =] theorem isMonoEnrichedIdealProp_iff {R : Mon (ModuleCat.{u} k)}
    (E : EnrichedIdeal R) : isMonoEnrichedIdealProp R E ↔ Function.Injective E.j := Iff.rfl

/-- Full subcategory of monomorphic enriched Ideals of `R : Mon (ModuleCat.{u} k)`. -/
abbrev MonoEnrichedIdeal (R : Mon (ModuleCat.{u} k)) := (isMonoEnrichedIdealProp R).FullSubcategory

/-- On a monomorphic `SmithIdeal`, the adjunction unit `J ⟶ ker(coker(J))` is an isomorphism. -/
theorem isIso_cokernelKernelAdjunction_unit_of_mono {R : Mon (ModuleCat.{u} k)}
    (J : SmithIdeal R) (hJ : isMonoSmithIdealProp R J) :
    IsIso ((cokernelKernelAdjunction R).unit.app J) := by
  have h0 : (J.j.hom : J.bimod.X ⟶ R.X) ≫ ((cokernelUnderFunctor R).obj J).hom.hom = 0 :=
    j_comp_quotientMk_hom J
  let uLin : J.bimod.X →ₗ[k] underKerSubmodule ((cokernelUnderFunctor R).obj J) :=
    (liftToKernelModHom J ((cokernelUnderFunctor R).obj J) h0).hom
  have hker : underKerSubmodule ((cokernelUnderFunctor R).obj J) = smithImageSubmodule J :=
    Submodule.ker_mkQ (smithImageSubmodule J)
  have hbij : Function.Bijective uLin := by
    refine ⟨fun x y hxy ↦ hJ (congr_arg Subtype.val hxy), fun y ↦ ?_⟩
    rcases (hker ▸ y.2 : y.1 ∈ smithImageSubmodule J) with ⟨m, hm⟩
    exact ⟨m, Subtype.ext hm⟩
  let eMod : J.bimod.X ≅ ModuleCat.of k (underKerSubmodule ((cokernelUnderFunctor R).obj J)) :=
    (LinearEquiv.ofBijective uLin hbij).toModuleIso
  let ηJ : J ⟶ kernelSmithIdeal ((cokernelUnderFunctor R).obj J) :=
    (cokernelKernelAdjunction R).unit.app J
  have heMod_eq : eMod.hom = ηJ.hom.hom := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    have hηm : ηJ.hom.hom m = liftToKernelModHom J ((cokernelUnderFunctor R).obj J) h0 m := rfl
    rw [hηm]
    exact Subtype.ext rfl
  let eBimod : J.bimod ≅ (kernelSmithIdeal ((cokernelUnderFunctor R).obj J)).bimod :=
    Bimod.isoOfIso eMod (by rw [heMod_eq]; exact ηJ.hom.left_act_hom)
      (by rw [heMod_eq]; exact ηJ.hom.right_act_hom)
  let eSmith : J ≅ kernelSmithIdeal ((cokernelUnderFunctor R).obj J) :=
    SmithIdeal.isoMk eBimod (by
      ext : 1
      change eMod.hom ≫ _ = _
      rw [heMod_eq]
      exact SmithIdeal.w_hom ηJ)
  have heq : eSmith.hom = ηJ := by ext : 2; exact heMod_eq
  change IsIso ηJ
  rw [← heq]
  infer_instance

/-- On a surjective `Under R` object, the adjunction counit `coker(ker(f)) ⟶ f` is an
isomorphism. -/
theorem isIso_cokernelKernelAdjunction_counit_of_surj {R : Mon (ModuleCat.{u} k)}
    (f : Under R) (hf : isSurjUnderProp R f) :
    IsIso ((cokernelKernelAdjunction R).counit.app f) := by
  let ε : (cokernelUnderFunctor R).obj (kernelSmithIdeal f) ⟶ f :=
    (cokernelKernelAdjunction R).counit.app f
  let εLin : (R.X ⧸ smithImageSubmodule (kernelSmithIdeal f)) →ₗ[k] f.right.X := ε.right.hom.hom
  have hker_le : smithImageSubmodule (kernelSmithIdeal f) ≤ LinearMap.ker f.hom.hom.hom := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  have hε_mkQ : ∀ r : R.X, εLin ((smithImageSubmodule (kernelSmithIdeal f)).mkQ r) = f.hom.hom r :=
    LinearMap.congr_fun
      (Submodule.liftQ_mkQ (smithImageSubmodule (kernelSmithIdeal f)) f.hom.hom.hom hker_le)
  have hbij : Function.Bijective εLin := by
    refine ⟨?_, fun q ↦ ?_⟩
    · intro q₁ q₂ hq
      obtain ⟨r₁, rfl⟩ := Submodule.mkQ_surjective (smithImageSubmodule (kernelSmithIdeal f)) q₁
      obtain ⟨r₂, rfl⟩ := Submodule.mkQ_surjective (smithImageSubmodule (kernelSmithIdeal f)) q₂
      have hr : f.hom.hom (r₁ - r₂) = 0 := by
        rw [map_sub, sub_eq_zero, ← hε_mkQ, ← hε_mkQ]
        exact hq
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨(⟨r₁ - r₂, hr⟩ : underKerSubmodule f), rfl⟩
    · obtain ⟨r, rfl⟩ := hf q
      exact ⟨(smithImageSubmodule (kernelSmithIdeal f)).mkQ r, hε_mkQ r⟩
  let eMod : ModuleCat.of k (R.X ⧸ smithImageSubmodule (kernelSmithIdeal f)) ≅ f.right.X :=
    (LinearEquiv.ofBijective εLin hbij).toModuleIso
  have heMod_eq : eMod.hom = ε.right.hom :=
    ModuleCat.hom_ext (LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on (smithImageSubmodule (kernelSmithIdeal f)) q fun _ ↦ rfl)
  have hIsoHom : IsIso ((Mon.forget (ModuleCat.{u} k)).map ε.right) := by
    change IsIso ε.right.hom
    rw [← heMod_eq]
    infer_instance
  have : IsIso ((Under.forget R).map ε) :=
    isIso_of_reflects_iso ε.right (Mon.forget (ModuleCat.{u} k))
  exact isIso_of_reflects_iso ε (Under.forget R)

/-- Restricted cokernel functor `MonoSmithIdeal R ⥤ SurjUnder R`. -/
@[implicit_reducible]
noncomputable def monoCokernelFunctor (R : Mon (ModuleCat.{u} k)) :
    MonoSmithIdeal R ⥤ SurjUnder R :=
  (isSurjUnderProp R).lift ((isMonoSmithIdealProp R).ι ⋙ cokernelUnderFunctor R)
    (by
      intro J
      change Function.Surjective (quotientMk J.obj).hom
      exact surjective_quotientMk J.obj)

/-- Restricted kernel functor `SurjUnder R ⥤ MonoSmithIdeal R`. -/
@[implicit_reducible]
noncomputable def surjKernelFunctor (R : Mon (ModuleCat.{u} k)) :
    SurjUnder R ⥤ MonoSmithIdeal R :=
  (isMonoSmithIdealProp R).lift ((isSurjUnderProp R).ι ⋙ kernelSmithIdealFunctor R)
    (by intro f; exact injective_kernelSmithIdeal_j f.obj)

/-- **Sharp discrete equivalence**: for any `R : Mon (ModuleCat.{u} k)`, monomorphic Smith Ideals
of `R` are categorically equivalent to surjective ring morphisms under `R`. -/
noncomputable def monoSmithIdealEquivSurjUnder (R : Mon (ModuleCat.{u} k)) :
    MonoSmithIdeal R ≌ SurjUnder R where
  functor := monoCokernelFunctor R
  inverse := surjKernelFunctor R
  unitIso := NatIso.ofComponents
    (fun J ↦ (isMonoSmithIdealProp R).isoMk (@asIso _ _ _ _
      ((cokernelKernelAdjunction R).unit.app J.obj)
      (isIso_cokernelKernelAdjunction_unit_of_mono J.obj J.property)))
    (by
      intro X Y _
      exact ObjectProperty.hom_ext _
        ((subsingleton_hom_kernelSmithIdeal X.obj ((cokernelUnderFunctor R).obj Y.obj)).elim _ _))
  counitIso := NatIso.ofComponents
    (fun f ↦ (isSurjUnderProp R).isoMk (@asIso _ _ _ _
      ((cokernelKernelAdjunction R).counit.app f.obj)
      (isIso_cokernelKernelAdjunction_counit_of_surj f.obj f.property)))
    (by
      intro X Y _
      exact ObjectProperty.hom_ext _
        ((subsingleton_cokernelUnder_hom (kernelSmithIdeal X.obj) Y.obj).elim _ _))
  functor_unitIso_comp J := by
    exact ObjectProperty.hom_ext _
      ((subsingleton_cokernelUnder_hom J.obj ((cokernelUnderFunctor R).obj J.obj)).elim _ _)

/-- Equivalence between monomorphic enriched Ideals and monomorphic Smith Ideals. -/
def monoEnrichedIdealEquivMonoSmithIdeal (R : Mon (ModuleCat.{u} k)) :
    MonoEnrichedIdeal R ≌ MonoSmithIdeal R where
  functor := (isMonoSmithIdealProp R).lift
    ((isMonoEnrichedIdealProp R).ι ⋙ (enrichedIdealCatEquivalence R).functor)
    (by intro E; exact E.property)
  inverse := (isMonoEnrichedIdealProp R).lift
    ((isMonoSmithIdealProp R).ι ⋙ (enrichedIdealCatEquivalence R).inverse)
    (by
      intro J
      change Function.Injective J.obj.toEnrichedIdeal.j
      rw [SmithIdeal.toEnrichedIdeal_j]
      exact J.property)
  unitIso := NatIso.ofComponents
    (fun E ↦ (isMonoEnrichedIdealProp R).isoMk ((enrichedIdealCatEquivalence R).unitIso.app E.obj))
    (by
      intro _ _ f
      exact ObjectProperty.hom_ext _ ((enrichedIdealCatEquivalence R).unitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents
    (fun J ↦ (isMonoSmithIdealProp R).isoMk ((enrichedIdealCatEquivalence R).counitIso.app J.obj))
    (by
      intro _ _ g
      exact ObjectProperty.hom_ext _
        ((enrichedIdealCatEquivalence R).counitIso.hom.naturality g.hom))
  functor_unitIso_comp E := by
    exact ObjectProperty.hom_ext _ ((enrichedIdealCatEquivalence R).functor_unitIso_comp E.obj)

/-- **Composite sharp equivalence for enriched Ideals**: monomorphic enriched Ideals of
`R : Mon (ModuleCat.{u} k)` are categorically equivalent to surjective ring morphisms under `R`. -/
noncomputable def monoEnrichedIdealEquivSurjUnder (R : Mon (ModuleCat.{u} k)) :
    MonoEnrichedIdeal R ≌ SurjUnder R :=
  (monoEnrichedIdealEquivMonoSmithIdeal R).trans (monoSmithIdealEquivSurjUnder R)

end DiscreteQuotientAdjunction

end Papers.arxiv_2208_07941
