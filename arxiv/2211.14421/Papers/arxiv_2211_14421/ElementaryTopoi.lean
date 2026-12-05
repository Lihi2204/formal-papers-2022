module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas,
   "Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
   curiosa", arXiv:2211.14421, https://arxiv.org/abs/2211.14421. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.Subobject.Presheaf
public import Mathlib.CategoryTheory.Subobject.Types

/-!
# Subobject Functors and Elementary Topoi (arXiv:2211.14421, Section 3)

This module formalizes Subsection 3.1 and the general theory of Subsection 3.2 (`lines 866–974`)
of J. E. Sánchez-Guevara and R. A. Zúñiga-Rojas, *"Introducci\'on a la teor\'ia de categor\'ias,
l\'ogica y topos elementales para una mente curiosa"* (`arXiv:2211.14421`), in Lean with standard
axioms. The concrete five-valued graph-topos example (`lines 975–1009`) and subsequent informal
remarks (`lines 1010–1033`) lie outside the scope of this module.

## Main declarations

- **Subobject presheaf and representability (`lines 921–959`)**: exposes
  `CategoryTheory.Subobject.presheaf` and
  `CategoryTheory.hasSubobjectClassifier_iff_isRepresentable`, together with
  `subobjectPresheaf_obj`, `subobjectPresheaf_map`, `subobject_mk_eq_iff_iso`,
  `hasSubobjectClassifier_iff_isRepresentable_finiteLimits`, and
  `classifier_of_representable_Ω`.
- **Two-element `{false, true}` classifier in `Set` (`lines 935–947`)**:
  `typesSubobjectEquivPred`, `typesSubobjectEquivPred_pullback`, `boolClassifier`,
  `typesSubobjectEquivPred_boolClassifier_representableBy`, and
  `boolClassifier_iso_typesClassifier`.
- **Power objects and elementary topoi (`lines 961–974`)**: `powerSubobjectPresheaf`,
  `nonempty_powerObject_iff_isRepresentable`, `subobjectPresheafIsoPowerTerminal`,
  `isElementaryTopos_hasPullbacks_and_terminal`, `hasSubobjectClassifier_of_hasPowerObjects`,
  `isElementaryTopos_of_hasPowerObjects`, `isElementaryTopos_iff_hasPowerObjects`,
  `isElementaryTopos_iff_cartesianClosed`, `types_isElementaryTopos`,
  `presheaf_isElementaryTopos`, `sheaf_isElementaryTopos`, and the `Fin 2` counterexample
  `fin2_not_isElementaryTopos_of_initialProd_representable`.

## Source correspondence

- Source TeX (`arXiv:2211.14421`):
  `Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex`
  (`Section 3`, `lines 866–974`):
  - `lines 921–935` (Subsection 3.1, subobject functor): `CategoryTheory.Subobject.presheaf`,
    `subobjectPresheaf_obj`, `subobjectPresheaf_map`, `subobject_mk_eq_iff_iso`.
  - `lines 935–947` (`Set` powerset and `{false, true}` classifier):
    `typesSubobjectEquivPred`, `typesSubobjectEquivPred_pullback`, `boolClassifier`,
    `typesSubobjectEquivPred_boolClassifier_representableBy`,
    `boolClassifier_iso_typesClassifier`.
  - `lines 948–959` (representability and subobject classifiers):
    `CategoryTheory.hasSubobjectClassifier_iff_isRepresentable`,
    `hasSubobjectClassifier_iff_isRepresentable_finiteLimits`, `classifier_of_representable_Ω`.
  - `lines 961–965` (Prouté's power-object definition of elementary topoi):
    `powerSubobjectPresheaf`, `nonempty_powerObject_iff_isRepresentable`,
    `isElementaryTopos_of_hasPowerObjects`, `isElementaryTopos_iff_hasPowerObjects`,
    `fin2_not_isElementaryTopos_of_initialProd_representable`, `not_hasPowerObjects_fin2`.
  - `lines 967–974` (Subsection 3.2, pullbacks, terminal object, `X ⨯ 1 ≅ X`, and classifier):
    `prodTerminalIso`, `subobjectPresheafIsoPowerTerminal`,
    `isElementaryTopos_hasPullbacks_and_terminal`,
    `subobjectPresheaf_isRepresentable_of_isElementaryTopos`,
    `hasSubobjectClassifier_of_hasPowerObjects`, `isElementaryTopos_iff_cartesianClosed`,
    `types_isElementaryTopos`, `presheaf_isElementaryTopos`, `sheaf_isElementaryTopos`.

## Formalization notes

At `lines 963–965` of Subsection 3.1, the source text summarizes Prouté's definition of
elementary topoi as requiring finite limits together with representability, for any object, of the
functor assigning to an arbitrary object the subobjects of its Cartesian product with the initial
object (`objeto inicial`), rather than with the quantified parameter object `B` (`PowerObject B`).
As shown in `fin2_not_isElementaryTopos_of_initialProd_representable`, the two-element chain
`Fin 2` has all finite limits and initial object `⊥_ (Fin 2)`, and `X ↦ Subobject (X ⨯ ⊥_ (Fin 2))`
is representable by `⊤_ (Fin 2)`, yet `Fin 2` has no subobject classifier and is not an elementary
topos. Requiring representability of `X ↦ Subobject (B ⨯ X)` for every object `B : C`
(`HasPowerObjects C`) recovers the full characterization `isElementaryTopos_iff_hasPowerObjects`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14421

open CategoryTheory CategoryTheory.Limits

universe w v u

/-! ### 1. Subobject Functor, Representability, and `Set` Classifiers -/

section SubobjectFunctor

/-- On objects `X : Cᵒᵖ`, `Subobject.presheaf C` returns the type `Subobject X.unop` of
monomorphism equivalence classes into `X.unop`. -/
@[grind =]
theorem subobjectPresheaf_obj {C : Type u} [Category.{v} C] [HasPullbacks C] (X : Cᵒᵖ) :
    (Subobject.presheaf C).obj X = Subobject X.unop := rfl

/-- On morphisms `f : X ⟶ Y` in `Cᵒᵖ`, `Subobject.presheaf C` maps a subobject of `X.unop` to its
pullback along `f.unop : Y.unop ⟶ X.unop`. -/
@[simp, grind =]
theorem subobjectPresheaf_map {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (Subobject.presheaf C).map f = ↾(Subobject.pullback f.unop).obj := rfl

/-- Two monomorphisms `m₁ : U₁ ⟶ X` and `m₂ : U₂ ⟶ X` represent the same element of `Subobject X`
if and only if their domains are isomorphic via `e : U₁ ≅ U₂` commuting with `m₁` and `m₂`. -/
theorem subobject_mk_eq_iff_iso {C : Type u} [Category.{v} C] {U₁ U₂ X : C}
    (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X) [Mono m₁] [Mono m₂] :
    Subobject.mk m₁ = Subobject.mk m₂ ↔ ∃ e : U₁ ≅ U₂, e.hom ≫ m₂ = m₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ Subobject.mk_eq_mk_of_comm m₁ m₂ e he⟩
  refine ⟨Subobject.isoOfMkEqMk m₁ m₂ h, ?_⟩
  rw [Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]

/-- A category `C` with finite limits admits a subobject classifier if and only if its subobject
presheaf `Subobject.presheaf C` is representable. -/
theorem hasSubobjectClassifier_iff_isRepresentable_finiteLimits
    (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasSubobjectClassifier C ↔ (Subobject.presheaf C).IsRepresentable :=
  CategoryTheory.hasSubobjectClassifier_iff_isRepresentable

/-- Any representation `h : (Subobject.presheaf C).RepresentableBy Ω` exhibits `Ω` as the
truth-value object of the induced subobject classifier `SubobjectRepresentableBy.classifier h`. -/
theorem classifier_of_representable_Ω {C : Type u} [Category.{v} C]
    [HasPullbacks C] [HasTerminal C] {Ω : C}
    (h : (Subobject.presheaf C).RepresentableBy Ω) :
    (SubobjectRepresentableBy.classifier h).Ω = Ω := rfl

end SubobjectFunctor

section SetClassifier

/-- Equivalence between `Subobject X` in `Type u` and indicator predicates `X → Bool`, built from
`Types.subobjectEquivSet X` and membership into `{false, true}`. -/
noncomputable def typesSubobjectEquivPred (X : Type u) : Subobject X ≃ (X → Bool) :=
  (Types.subobjectEquivSet X).toEquiv.trans
    { toFun := fun s x ↦ @decide (x ∈ s) (Classical.propDecidable _)
      invFun := fun p ↦ {x : X | p x = true}
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun p ↦ funext fun x ↦ by cases h : p x <;> simp [h] }

/-- Definitional unfolding of `typesSubobjectEquivPred X` in terms of `Types.subobjectEquivSet X`
and indicator maps into `Bool`. -/
theorem typesSubobjectEquivPred_def (X : Type u) :
    typesSubobjectEquivPred X =
      (Types.subobjectEquivSet X).toEquiv.trans
        { toFun := fun s x ↦ @decide (x ∈ s) (Classical.propDecidable _)
          invFun := fun p ↦ {x : X | p x = true}
          left_inv := fun s ↦ by ext x; simp
          right_inv := fun p ↦ funext fun x ↦ by cases h : p x <;> simp [h] } := rfl

/-- Evaluating `typesSubobjectEquivPred X S` at `x : X` returns `true` iff `x` belongs to
`Types.subobjectEquivSet X S`. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_apply {X : Type u} (S : Subobject X) (x : X) :
    typesSubobjectEquivPred X S x = @decide (x ∈ Types.subobjectEquivSet X S)
      (Classical.propDecidable _) := rfl

/-- Evaluating `(typesSubobjectEquivPred X).symm p` recovers the subobject corresponding to the
preimage `{x : X | p x = true}` of `true`. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_symm_apply {X : Type u} (p : X → Bool) :
    (typesSubobjectEquivPred X).symm p = (Types.subobjectEquivSet X).symm {x : X | p x = true} :=
  rfl

/-- Under `typesSubobjectEquivPred X`, the top subobject `⊤` corresponds to the constant `true`
function. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_top (X : Type u) :
    typesSubobjectEquivPred X ⊤ = fun _ ↦ true := by
  funext x
  rw [typesSubobjectEquivPred_apply, (Types.subobjectEquivSet X).map_top]
  simp

/-- Under `typesSubobjectEquivPred X`, the bottom subobject `⊥` corresponds to the constant `false`
function. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_bot (X : Type u) :
    typesSubobjectEquivPred X ⊥ = fun _ ↦ false := by
  funext x
  rw [typesSubobjectEquivPred_apply, (Types.subobjectEquivSet X).map_bot]
  simp

private lemma singleton_mono {X : Type u} (x : X) :
    Mono (↾(Subtype.val : ({x} : Set X) → X)) :=
  (mono_iff_injective _).mpr Subtype.val_injective

private lemma typesSubobjectEquivSet_symm_eq {X : Type u} (s : Set X)
    [Mono (↾(Subtype.val : s → X))] :
    (Types.subobjectEquivSet X).symm s = Subobject.mk (↾(Subtype.val : s → X)) :=
  rfl

private lemma mem_typesSubobjectEquivSet_iff {X : Type u} (S : Subobject X) (x : X) :
    x ∈ Types.subobjectEquivSet X S ↔ ∃ u : (S : Type u), S.arrow u = x := by
  have _ : Mono (↾(Subtype.val : ({x} : Set X) → X)) := singleton_mono x
  have h1 : x ∈ Types.subobjectEquivSet X S ↔ ({x} : Set X) ≤ Types.subobjectEquivSet X S :=
    ⟨fun hx y hy ↦ by rcases hy with rfl; exact hx, fun h ↦ h rfl⟩
  rw [h1, ← (Types.subobjectEquivSet X).symm_apply_le, typesSubobjectEquivSet_symm_eq]
  constructor
  · intro hle
    have hfac : S.Factors (↾(Subtype.val : ({x} : Set X) → X)) :=
      Subobject.factors_of_le _ hle (Subobject.mk_factors_self _)
    obtain ⟨k, hk⟩ := (Subobject.factors_iff _ _).mp hfac
    exact ⟨k ⟨x, rfl⟩, ConcreteCategory.congr_hom hk ⟨x, rfl⟩⟩
  · rintro ⟨u, hu⟩
    rw [← Subobject.mk_arrow S]
    refine Subobject.mk_le_mk_of_comm (↾fun _ : ({x} : Set X) ↦ u) ?_
    exact ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun y ↦ by
      rcases y with ⟨y, rfl⟩
      exact hu

private lemma typesSubobjectEquivSet_pullback {X Y : Type u} (f : X ⟶ Y) (S : Subobject Y) :
    Types.subobjectEquivSet X ((Subobject.pullback f).obj S) =
      f ⁻¹' Types.subobjectEquivSet Y S := by
  ext x
  rw [mem_typesSubobjectEquivSet_iff, Set.mem_preimage, mem_typesSubobjectEquivSet_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hfac : ((Subobject.pullback f).obj S).Factors (↾fun _ : PUnit.{u + 1} ↦ x) := by
      rw [Subobject.factors_iff]
      refine ⟨↾fun _ ↦ u, ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ hu⟩
    rw [pullback_factors_iff, Subobject.factors_iff] at hfac
    obtain ⟨v, hv⟩ := hfac
    exact ⟨v PUnit.unit, ConcreteCategory.congr_hom hv PUnit.unit⟩
  · rintro ⟨v, hv⟩
    have hfac : S.Factors ((↾fun _ : PUnit.{u + 1} ↦ x) ≫ f) := by
      rw [Subobject.factors_iff]
      refine ⟨↾fun _ ↦ v, ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ hv⟩
    rw [← pullback_factors_iff, Subobject.factors_iff] at hfac
    obtain ⟨u, hu⟩ := hfac
    exact ⟨u PUnit.unit, ConcreteCategory.congr_hom hu PUnit.unit⟩

/-- Naturality of `typesSubobjectEquivPred` under subobject pullback along `f : X ⟶ Y`. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_pullback {X Y : Type u} (f : X ⟶ Y) (S : Subobject Y) :
    typesSubobjectEquivPred X ((Subobject.pullback f).obj S) =
      fun x ↦ typesSubobjectEquivPred Y S (f x) := by
  funext x
  simp [typesSubobjectEquivSet_pullback]

/-- Explicit subobject classifier on `Type 0` with `Ω₀ = PUnit`, `Ω = Bool` (`{false, true}`),
and truth arrow `truth _ = true`. -/
@[simps! Ω₀ Ω truth χ₀ χ]
noncomputable def boolClassifier : Subobject.Classifier (Type 0) :=
  Subobject.Classifier.mkOfTerminalΩ₀ PUnit.{1}
    (IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit)
      (fun _ _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl))
    Bool (↾fun _ ↦ true)
    (fun {U X} m _ ↦ ↾fun x ↦ @decide (∃ u : U, m u = x) (Classical.propDecidable _))
    (fun {U X} m hm ↦ by
      have hinj : Function.Injective m := (mono_iff_injective m).mp hm
      have hex (s : PullbackCone
          (↾fun x : X ↦ @decide (∃ u : U, m u = x) (Classical.propDecidable _))
          (↾fun _ : PUnit.{1} ↦ true)) (w : s.pt) : ∃ u : U, m u = s.fst w := by
        have hw : @decide (∃ u : U, m u = s.fst w) (Classical.propDecidable _) = true :=
          ConcreteCategory.congr_hom s.condition w
        exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hw
      refine ⟨⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun u ↦
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨u, rfl⟩⟩,
        ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ↾fun w ↦ Classical.choose (hex s w))
          (fun s ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun w ↦
            Classical.choose_spec (hex s w))
          (fun _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl)
          (fun s k hk _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun w ↦ hinj <|
            (ConcreteCategory.congr_hom hk w).trans (Classical.choose_spec (hex s w)).symm)⟩⟩)
    (fun {U X} m _ χ' hχ' ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      by_cases hx : χ' x = true
      · let fx : PUnit.{1} ⟶ X := ↾fun _ ↦ x
        let fy : PUnit.{1} ⟶ PUnit.{1} := ↾fun _ ↦ PUnit.unit
        have hcond : fx ≫ χ' = fy ≫ (↾fun _ : PUnit.{1} ↦ true) :=
          ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ hx
        have hex : ∃ u : U, m u = x :=
          ⟨hχ'.lift fx fy hcond PUnit.unit,
            ConcreteCategory.congr_hom (hχ'.lift_fst fx fy hcond) PUnit.unit⟩
        have hdec : @decide (∃ u : U, m u = x) (Classical.propDecidable _) = true :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hex
        exact hx.trans hdec.symm
      · have hfx : χ' x = false := Bool.eq_false_iff.mpr hx
        have hnex : ¬ ∃ u : U, m u = x := fun ⟨u, hu⟩ ↦ by
          have hw : χ' (m u) = true := ConcreteCategory.congr_hom hχ'.w u
          rw [hu, hfx] at hw
          exact Bool.false_ne_true hw
        have hdec : @decide (∃ u : U, m u = x) (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hnex
        exact hfx.trans hdec.symm)

/-- On a monomorphism `m : U ⟶ X` in `Type 0`, `boolClassifier.χ m x = true` if and only if `x`
lies in the image of `m`. -/
@[grind =]
theorem boolClassifier_χ_eq_true_iff {U X : Type 0} (m : U ⟶ X) [Mono m] (x : X) :
    boolClassifier.χ m x = true ↔ ∃ u : U, m u = x := by
  change (@decide (∃ u : U, m u = x) (Classical.propDecidable _) = true) ↔ _
  simp

/-- Under `typesSubobjectEquivPred X`, the subobject classified by `φ : X ⟶ Bool` via
`boolClassifier.representableBy` has indicator map `⇑φ`. -/
@[simp, grind =]
theorem typesSubobjectEquivPred_boolClassifier_representableBy {X : Type 0} (φ : X ⟶ Bool) :
    typesSubobjectEquivPred X (boolClassifier.representableBy.homEquiv (X := X) φ) = ⇑φ := by
  have hmem : ∀ y : X,
      y ∈ Types.subobjectEquivSet X ((typesSubobjectEquivPred X).symm ⇑φ) ↔ φ y = true := by
    intro y
    rw [typesSubobjectEquivPred_symm_apply, OrderIso.apply_symm_apply]
    rfl
  have hrange : ∀ y : X,
      (∃ u : (((typesSubobjectEquivPred X).symm ⇑φ : Subobject X) : Type 0),
        ((typesSubobjectEquivPred X).symm ⇑φ).arrow u = y) ↔ φ y = true := by
    intro y
    rw [← mem_typesSubobjectEquivSet_iff, hmem y]
  have heq : boolClassifier.representableBy.homEquiv (X := X) φ =
      (typesSubobjectEquivPred X).symm ⇑φ := by
    let φ' : X ⟶ boolClassifier.Ω := φ
    change boolClassifier.representableBy.homEquiv φ' = _
    apply boolClassifier.representableBy.homEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply ConcreteCategory.ext
    apply TypeCat.Fun.ext
    funext x
    change φ' x = boolClassifier.χ ((typesSubobjectEquivPred X).symm ⇑φ).arrow x
    by_cases hφ : φ x = true
    · have h1 : φ' x = true := hφ
      have h2 : boolClassifier.χ ((typesSubobjectEquivPred X).symm ⇑φ).arrow x = true := by
        rw [boolClassifier_χ_eq_true_iff, hrange x]
        exact hφ
      exact h1.trans h2.symm
    · have h1 : φ' x = false := Bool.eq_false_iff.mpr hφ
      have h2 : boolClassifier.χ ((typesSubobjectEquivPred X).symm ⇑φ).arrow x = false :=
        Bool.eq_false_iff.mpr fun hc ↦ hφ ((boolClassifier_χ_eq_true_iff _ x).mp hc |>.elim
          fun u hu ↦ (hrange x).mp ⟨u, hu⟩)
      exact h1.trans h2.symm
  rw [heq, Equiv.apply_symm_apply]

/-- For every subobject `S : Subobject X` in `Type 0`, `boolClassifier.χ S.arrow` agrees pointwise
with `typesSubobjectEquivPred X S`. -/
theorem boolClassifier_χ_arrow_eq_typesSubobjectEquivPred {X : Type 0} (S : Subobject X) :
    ⇑(boolClassifier.χ S.arrow) = typesSubobjectEquivPred X S := by
  let ψ : X ⟶ Bool := boolClassifier.χ S.arrow
  have heq := typesSubobjectEquivPred_boolClassifier_representableBy ψ
  have hrep : boolClassifier.representableBy.homEquiv (X := X) ψ = S := by
    change boolClassifier.representableBy.homEquiv
      (boolClassifier.representableBy.homEquiv.symm S) = S
    exact Equiv.apply_symm_apply _ S
  rw [hrep] at heq
  exact heq.symm

/-- Canonical isomorphism `boolClassifier.Ω ≅ Types.classifier.{0}.Ω` between the `{false, true}`
classifier `Bool` and `ULift Prop`. -/
noncomputable def boolClassifier_iso_typesClassifier :
    boolClassifier.Ω ≅ CategoryTheory.Types.classifier.{0}.Ω :=
  boolClassifier.uniqueUpToIso CategoryTheory.Types.classifier.{0}

end SetClassifier

/-! ### 2. Power Objects, Prouté's Definition, and Elementary Topoi -/

section PowerObjectRepresentability

/-- The contravariant presheaf `X ↦ Subobject (B ⨯ X)` classifying binary relations on `B` and
`X` in a category `C` with finite limits. -/
@[simps]
noncomputable def powerSubobjectPresheaf (C : Type u) [Category.{v} C] [HasFiniteLimits C]
    (B : C) : Cᵒᵖ ⥤ Type max u v where
  obj X := Subobject (Limits.prod B X.unop)
  map f := ↾(Subobject.pullback (Limits.prod.map (𝟙 B) f.unop)).obj
  map_id X := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
    change (Subobject.pullback (Limits.prod.map (𝟙 B) (𝟙 X.unop))).obj S = S
    have hid : Limits.prod.map (𝟙 B) (𝟙 X.unop) = 𝟙 (Limits.prod B X.unop) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hid, Subobject.pullback_id]
  map_comp {X Y Z} f g := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
    change (Subobject.pullback (Limits.prod.map (𝟙 B) (g.unop ≫ f.unop))).obj S =
      (Subobject.pullback (Limits.prod.map (𝟙 B) g.unop)).obj
        ((Subobject.pullback (Limits.prod.map (𝟙 B) f.unop)).obj S)
    have hcomp : Limits.prod.map (𝟙 B) (g.unop ≫ f.unop) =
        Limits.prod.map (𝟙 B) g.unop ≫ Limits.prod.map (𝟙 B) f.unop := by
      apply Limits.prod.hom_ext <;> simp
    rw [hcomp, Subobject.pullback_comp]

/-- Every `PowerObject B` represents the relational presheaf `powerSubobjectPresheaf C B`. -/
noncomputable def powerObject_representableBy {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {B : C} (P : PowerObject B) : (powerSubobjectPresheaf C B).RepresentableBy P.obj where
  homEquiv {X} := P.relEquiv X
  homEquiv_comp f g := P.relEquiv_comp f g

private lemma powerSubobjectPresheaf_homEquiv_eq {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {B Pobj : C} (h : (powerSubobjectPresheaf C B).RepresentableBy Pobj)
    {X : C} (f : X ⟶ Pobj) :
    (h.homEquiv f : Subobject (Limits.prod B X)) =
      (Subobject.pullback (Limits.prod.map (𝟙 B) f)).obj (h.homEquiv (𝟙 Pobj)) := by
  have hc := h.homEquiv_comp f (𝟙 Pobj)
  rw [Category.comp_id] at hc
  exact hc

/-- Reconstructing a `PowerObject B` from a representation of `powerSubobjectPresheaf C B`. -/
noncomputable def powerObject_of_representableBy {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {B Pobj : C} (h : (powerSubobjectPresheaf C B).RepresentableBy Pobj) : PowerObject B :=
  let memSub : Subobject (Limits.prod B Pobj) := h.homEquiv (𝟙 Pobj)
  let transposeFun : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r], A ⟶ Pobj :=
    fun {A R} r _ ↦ (h.homEquiv (X := A)).symm (Subobject.mk r)
  let pbEq : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r],
      (Subobject.pullback (Limits.prod.map (𝟙 B) (transposeFun r))).obj memSub =
        Subobject.mk r := fun {A R} r _ ↦ by
    dsimp [transposeFun, memSub]
    rw [← powerSubobjectPresheaf_homEquiv_eq]
    exact Equiv.apply_symm_apply _ (Subobject.mk r)
  let isoFun : ∀ {A R : C} (r : R ⟶ Limits.prod B A) [Mono r],
      MonoOver.mk r ≅
        Subobject.representative.obj
          ((Subobject.pullback (Limits.prod.map (𝟙 B) (transposeFun r))).obj memSub) :=
    fun {A R} r _ ↦
      (Subobject.representativeIso (.mk r)).symm ≪≫
        Subobject.representative.mapIso (eqToIso (pbEq r).symm)
  { obj := Pobj
    memDom := (memSub : C)
    mem := memSub.arrow
    transpose := fun r _ ↦ transposeFun r
    transposeLift := fun r _ ↦
      (isoFun r).hom.hom.left ≫ Subobject.pullbackπ (Limits.prod.map (𝟙 B) (transposeFun r)) memSub
    isPullback := fun {A R} r _ ↦ by
      refine (Subobject.isPullback (Limits.prod.map (𝟙 B) (transposeFun r)) memSub).flip.of_iso
        (((MonoOver.forget _ ⋙ Over.forget _).mapIso (isoFun r)).symm)
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, Category.comp_id]
        exact (MonoOver.w (isoFun r).inv).symm
      · simp only [Iso.refl_hom, Category.comp_id]
        have hcomp : ((MonoOver.forget (B ⨯ A) ⋙ Over.forget (B ⨯ A)).mapIso (isoFun r)).symm.hom ≫
            (isoFun r).hom.hom.left = 𝟙 (Subobject.underlying.obj
              ((Subobject.pullback (Limits.prod.map (𝟙 B) (transposeFun r))).obj memSub)) := by
          change ((isoFun r).inv ≫ (isoFun r).hom).hom.left = 𝟙 _
          rw [Iso.inv_hom_id]
          rfl
        have hcancel : (((MonoOver.forget (B ⨯ A) ⋙ Over.forget (B ⨯ A)).mapIso
            (isoFun r)).symm.hom ≫ (isoFun r).hom.hom.left) ≫
            Subobject.pullbackπ (Limits.prod.map (𝟙 B) (transposeFun r)) memSub =
            Subobject.pullbackπ (Limits.prod.map (𝟙 B) (transposeFun r)) memSub := by
          rw [hcomp]
          exact Category.id_comp _
        exact hcancel.symm.trans (Category.assoc _ _ _)
      · simp
      · simp
    uniq := fun {A R} r _ l' t' ht' ↦ by
      apply (h.homEquiv (X := A)).injective
      have heq1 : (h.homEquiv (X := A) t' : Subobject (Limits.prod B A)) =
          (Subobject.pullback (Limits.prod.map (𝟙 B) t')).obj memSub :=
        powerSubobjectPresheaf_homEquiv_eq h t'
      have heq2 : (h.homEquiv (X := A) (transposeFun r) : Subobject (Limits.prod B A)) =
          Subobject.mk r := by
        rw [← pbEq r]
        exact powerSubobjectPresheaf_homEquiv_eq h (transposeFun r)
      rw [heq1, heq2, ← Subobject.mk_arrow memSub]
      exact Subobject.pullback_obj_mk ht'.flip }

/-- An object `B : C` admits a `PowerObject B` if and only if `powerSubobjectPresheaf C B` is
representable. -/
theorem nonempty_powerObject_iff_isRepresentable {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (B : C) :
    Nonempty (PowerObject B) ↔ (powerSubobjectPresheaf C B).IsRepresentable :=
  ⟨fun ⟨P⟩ ↦ ⟨P.obj, ⟨powerObject_representableBy P⟩⟩,
    fun ⟨_, ⟨h⟩⟩ ↦ ⟨powerObject_of_representableBy h⟩⟩

/-- Canonical isomorphism `Limits.prod (⊤_ C) X ≅ X` showing that taking the product with a
terminal object does not change `X` up to isomorphism. -/
@[simps]
noncomputable def prodTerminalIso {C : Type u} [Category.{v} C] [HasFiniteLimits C] (X : C) :
    Limits.prod (⊤_ C) X ≅ X where
  hom := Limits.prod.snd
  inv := Limits.prod.lift (terminal.from X) (𝟙 X)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp
  inv_hom_id := by simp

/-- Natural isomorphism `Subobject.presheaf C ≅ powerSubobjectPresheaf C (⊤_ C)` identifying the
subobject presheaf with the power-object presheaf at the terminal object `⊤_ C`. -/
noncomputable def subobjectPresheafIsoPowerTerminal (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] :
    Subobject.presheaf C ≅ powerSubobjectPresheaf C (⊤_ C) where
  hom :=
    { app := fun X ↦ ↾(Subobject.pullback (prodTerminalIso X.unop).hom).obj
      naturality := fun {X Y} f ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
        let S₀ : Subobject X.unop := S
        change (Subobject.pullback (prodTerminalIso Y.unop).hom).obj
            ((Subobject.pullback f.unop).obj S₀) =
          (Subobject.pullback (Limits.prod.map (𝟙 (⊤_ C)) f.unop)).obj
            ((Subobject.pullback (prodTerminalIso X.unop).hom).obj S₀)
        rw [← Subobject.pullback_comp, ← Subobject.pullback_comp]
        congr 2
        simp }
  inv :=
    { app := fun X ↦ ↾(Subobject.pullback (prodTerminalIso X.unop).inv).obj
      naturality := fun {X Y} f ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
        let S₀ : Subobject (Limits.prod (⊤_ C) X.unop) := S
        change (Subobject.pullback (prodTerminalIso Y.unop).inv).obj
            ((Subobject.pullback (Limits.prod.map (𝟙 (⊤_ C)) f.unop)).obj S₀) =
          (Subobject.pullback f.unop).obj
            ((Subobject.pullback (prodTerminalIso X.unop).inv).obj S₀)
        rw [← Subobject.pullback_comp, ← Subobject.pullback_comp]
        congr 2
        apply Limits.prod.hom_ext
        · exact Subsingleton.elim _ _
        · simp }
  hom_inv_id := by
    ext X : 2
    refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ ?_
    let S₀ : Subobject X.unop := S
    change (Subobject.pullback (prodTerminalIso X.unop).inv).obj
        ((Subobject.pullback (prodTerminalIso X.unop).hom).obj S₀) = S₀
    rw [← Subobject.pullback_comp, (prodTerminalIso X.unop).inv_hom_id, Subobject.pullback_id]
  inv_hom_id := by
    ext X : 2
    refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ ?_
    let S₀ : Subobject (Limits.prod (⊤_ C) X.unop) := S
    change (Subobject.pullback (prodTerminalIso X.unop).hom).obj
        ((Subobject.pullback (prodTerminalIso X.unop).inv).obj S₀) = S₀
    rw [← Subobject.pullback_comp, (prodTerminalIso X.unop).hom_inv_id, Subobject.pullback_id]

end PowerObjectRepresentability

section ElementaryTopoi

/-- Every elementary topos has pullbacks, a terminal object `⊤_ C`, `HasPowerObjects C`, and a
subobject classifier `𝒞 : Subobject.Classifier C` representing `Subobject.presheaf C`. -/
theorem isElementaryTopos_hasPullbacks_and_terminal (C : Type u) [Category.{v} C]
    [IsElementaryTopos C] :
    HasPullbacks C ∧ HasTerminal C ∧ HasPowerObjects C ∧
      Nonempty (Σ 𝒞 : Subobject.Classifier C, (Subobject.presheaf C).RepresentableBy 𝒞.Ω) :=
  ⟨inferInstance, inferInstance, instHasPowerObjectsOfIsElementaryTopos,
    ⟨⟨HasSubobjectClassifier.exists_classifier.some,
      HasSubobjectClassifier.exists_classifier.some.representableBy⟩⟩⟩

/-- In every elementary topos `C`, the subobject presheaf `Subobject.presheaf C` is
representable. -/
theorem subobjectPresheaf_isRepresentable_of_isElementaryTopos (C : Type u) [Category.{v} C]
    [IsElementaryTopos C] :
    (Subobject.presheaf C).IsRepresentable :=
  (hasSubobjectClassifier_iff_isRepresentable_finiteLimits C).mp inferInstance

/-- Every category with finite limits and power objects admits a subobject classifier. -/
theorem hasSubobjectClassifier_of_hasPowerObjects (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] [HasPowerObjects C] :
    HasSubobjectClassifier C :=
  HasPowerObjects.hasSubobjectClassifier

section ExponentialFromPowerObjects

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

private noncomputable def prodAssocSymm (A B X : C) :
    Limits.prod (Limits.prod A B) X ≅ Limits.prod B (Limits.prod A X) where
  hom := Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd)
  inv := Limits.prod.lift
    (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst) Limits.prod.fst)
    (Limits.prod.snd ≫ Limits.prod.snd)
  hom_inv_id := by apply Limits.prod.hom_ext <;> [apply Limits.prod.hom_ext; skip] <;> simp
  inv_hom_id := by apply Limits.prod.hom_ext <;> [skip; apply Limits.prod.hom_ext] <;> simp

private lemma prodAssocSymm_inv_naturality {A B X Y : C} (g : X ⟶ Y) :
    Limits.prod.map (𝟙 B) (Limits.prod.map (𝟙 A) g) ≫ (prodAssocSymm A B Y).inv =
      (prodAssocSymm A B X).inv ≫ Limits.prod.map (𝟙 (Limits.prod A B)) g := by
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;> simp [prodAssocSymm]
  · simp [prodAssocSymm]

private lemma pullback_hom_mk_comp_hom {U Y Z : C} (e : Y ≅ Z) (m : U ⟶ Y) [Mono m] :
    (Subobject.pullback e.hom).obj (Subobject.mk (m ≫ e.hom)) = Subobject.mk m :=
  Subobject.pullback_obj_mk (IsPullback.of_horiz_isIso ⟨by simp⟩ :
    IsPullback (𝟙 U) m (m ≫ e.hom) e.hom)

private lemma pullback_inv_mk_comp_inv {U Y Z : C} (e : Z ≅ Y) (m : U ⟶ Y) [Mono m] :
    (Subobject.pullback e.inv).obj (Subobject.mk (m ≫ e.inv)) = Subobject.mk m :=
  pullback_hom_mk_comp_hom e.symm m

private lemma isPullback_graph_diag {B W : C} (f : W ⟶ B) :
    IsPullback (Limits.prod.lift f (𝟙 W)) f (Limits.prod.map (𝟙 B) f) (Limits.diag B) := by
  refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ Limits.prod.snd)
    (fun c ↦ by
      have hc1 : c.fst ≫ Limits.prod.fst = c.snd := by
        simpa using c.condition =≫ Limits.prod.fst
      have hc2 : (c.fst ≫ Limits.prod.snd) ≫ f = c.snd := by
        simpa using c.condition =≫ Limits.prod.snd
      apply Limits.prod.hom_ext
      · simp [hc1, hc2]
      · simp)
    (fun c ↦ by simpa using c.condition =≫ Limits.prod.snd)
    (fun c m hm1 _ ↦ by simpa using hm1 =≫ Limits.prod.snd)

private lemma isLeftAdjoint_prod_of_hasPowerObjects [HasPowerObjects C] (A : C) :
    (Limits.prod.functor.obj A).IsLeftAdjoint := by
  let 𝒞 : Subobject.Classifier C :=
    @Classical.choice _ (HasPowerObjects.hasSubobjectClassifier (C := C)).exists_classifier
  let PA : PowerObject A := PowerObject.of A
  let φ : ∀ B : C, Limits.prod A (PowerObject.of (Limits.prod A B)).obj ⟶
      (PowerObject.of B).obj := fun B ↦
    (PowerObject.of B).transpose
      ((PowerObject.of (Limits.prod A B)).mem ≫ (prodAssocSymm A B _).hom)
  let χSing : ∀ B : C, (PowerObject.of B).obj ⟶ 𝒞.Ω := fun B ↦
    𝒞.χ (PowerObject.of B).singleton
  let S : ∀ B : C, Subobject (Limits.prod A (PowerObject.of (Limits.prod A B)).obj) := fun B ↦
    𝒞.predEquiv _ (φ B ≫ χSing B)
  let tS : ∀ B : C, (PowerObject.of (Limits.prod A B)).obj ⟶ PA.obj := fun B ↦
    PA.transpose (S B).arrow
  let tTop : ∀ B : C, (PowerObject.of (Limits.prod A B)).obj ⟶ PA.obj := fun B ↦
    PA.transpose (𝟙 _)
  let Gobj : C → C := fun B ↦ equalizer (tS B) (tTop B)
  have hrel_reidx : ∀ {B X : C} (g : X ⟶ (PowerObject.of (Limits.prod A B)).obj),
      (Subobject.pullback (prodAssocSymm A B X).inv).obj
        ((PowerObject.of (Limits.prod A B)).relEquiv X g) =
      (PowerObject.of B).relEquiv (Limits.prod A X) (Limits.prod.map (𝟙 A) g ≫ φ B) := by
    intro B X g
    rw [PowerObject.relEquiv_apply, PowerObject.relEquiv_comp, PowerObject.relEquiv_transpose,
      ← Subobject.pullback_comp, ← prodAssocSymm_inv_naturality, Subobject.pullback_comp]
    congr 1
    rw [PowerObject.memSubobject_def]
    exact Subobject.pullback_obj_mk (IsPullback.of_horiz_isIso ⟨by simp⟩ :
      IsPullback (𝟙 _) ((PowerObject.of (Limits.prod A B)).mem ≫ (prodAssocSymm A B _).hom)
        (PowerObject.of (Limits.prod A B)).mem (prodAssocSymm A B _).inv)
  have hcond_iff : ∀ {B X : C} (g : X ⟶ (PowerObject.of (Limits.prod A B)).obj),
      g ≫ tS B = g ≫ tTop B ↔
        (Limits.prod.map (𝟙 A) g ≫ φ B) ≫ χSing B = 𝒞.trueConst (Limits.prod A X) := by
    intro B X g
    rw [← (PA.relEquiv X).apply_eq_iff_eq, PA.relEquiv_comp, PA.relEquiv_comp]
    dsimp [tS, tTop]
    rw [PA.relEquiv_transpose, PA.relEquiv_transpose, Subobject.mk_arrow, ← Subobject.top_eq_id,
      Subobject.pullback_top]
    dsimp [S]
    rw [← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_trueConst,
      (𝒞.predEquiv (Limits.prod A X)).apply_eq_iff_eq, Category.assoc]
  have hgraph_sing : ∀ {X B : C} (f : Limits.prod A X ⟶ B),
      let gr : Limits.prod A X ⟶ Limits.prod B (Limits.prod A X) :=
        Limits.prod.lift f (𝟙 (Limits.prod A X))
      have _ : Mono (gr ≫ (prodAssocSymm A B X).inv) := by
        have _ : IsSplitMono gr := IsSplitMono.mk' ⟨Limits.prod.snd, by simp [gr]⟩
        exact mono_comp _ _
      Limits.prod.map (𝟙 A)
          ((PowerObject.of (Limits.prod A B)).transpose (gr ≫ (prodAssocSymm A B X).inv)) ≫
        φ B = f ≫ (PowerObject.of B).singleton := by
    intro X B f gr hmono
    let PB := PowerObject.of B
    let PAB := PowerObject.of (Limits.prod A B)
    apply (PB.relEquiv (Limits.prod A X)).injective
    rw [← hrel_reidx, PAB.relEquiv_transpose, pullback_inv_mk_comp_inv, PB.relEquiv_comp,
      PB.relEquiv_singleton]
    exact (Subobject.pullback_obj_mk (isPullback_graph_diag f).flip).symm
  let homEquivFun : ∀ X B : C,
      ((Limits.prod.functor.obj A).obj X ⟶ B) ≃ (X ⟶ Gobj B) := fun X B ↦
    { toFun := fun f ↦
        let PB := PowerObject.of B
        let PAB := PowerObject.of (Limits.prod A B)
        let gr : Limits.prod A X ⟶ Limits.prod B (Limits.prod A X) :=
          Limits.prod.lift f (𝟙 (Limits.prod A X))
        have _ : Mono (gr ≫ (prodAssocSymm A B X).inv) := by
          have _ : IsSplitMono gr := IsSplitMono.mk' ⟨Limits.prod.snd, by simp [gr]⟩
          exact mono_comp _ _
        let g : X ⟶ PAB.obj := PAB.transpose (gr ≫ (prodAssocSymm A B X).inv)
        have heq : g ≫ tS B = g ≫ tTop B := (hcond_iff g).mpr <| by
          rw [hgraph_sing f, Category.assoc]
          dsimp [χSing]
          rw [(𝒞.isPullback PB.singleton).w, ← Category.assoc,
            Subsingleton.elim (f ≫ 𝒞.χ₀ B) (𝒞.χ₀ (Limits.prod A X)), 𝒞.trueConst_def]
        equalizer.lift g heq
      invFun := fun h ↦
        let PB := PowerObject.of B
        let g := h ≫ equalizer.ι (tS B) (tTop B)
        have hg : g ≫ tS B = g ≫ tTop B := by
          rw [Category.assoc, equalizer.condition, ← Category.assoc]
        have hcomp : (Limits.prod.map (𝟙 A) g ≫ φ B) ≫ 𝒞.χ PB.singleton =
            𝒞.χ₀ (Limits.prod A X) ≫ 𝒞.truth := ((hcond_iff g).mp hg).trans (𝒞.trueConst_def _)
        (𝒞.isPullback PB.singleton).lift (Limits.prod.map (𝟙 A) g ≫ φ B)
          (𝒞.χ₀ (Limits.prod A X)) hcomp
      left_inv := fun f ↦ by
        let PB := PowerObject.of B
        dsimp
        rw [← cancel_mono PB.singleton, IsPullback.lift_fst, equalizer.lift_ι]
        exact hgraph_sing f
      right_inv := fun h ↦ by
        let PB := PowerObject.of B
        let PAB := PowerObject.of (Limits.prod A B)
        dsimp
        rw [← cancel_mono (equalizer.ι (tS B) (tTop B)), equalizer.lift_ι]
        let g := h ≫ equalizer.ι (tS B) (tTop B)
        have hg : g ≫ tS B = g ≫ tTop B := by
          rw [Category.assoc, equalizer.condition, ← Category.assoc]
        have hcomp : (Limits.prod.map (𝟙 A) g ≫ φ B) ≫ 𝒞.χ PB.singleton =
            𝒞.χ₀ (Limits.prod A X) ≫ 𝒞.truth := ((hcond_iff g).mp hg).trans (𝒞.trueConst_def _)
        let f := (𝒞.isPullback PB.singleton).lift (Limits.prod.map (𝟙 A) g ≫ φ B)
          (𝒞.χ₀ (Limits.prod A X)) hcomp
        have hf_sing : f ≫ PB.singleton = Limits.prod.map (𝟙 A) g ≫ φ B :=
          (𝒞.isPullback PB.singleton).lift_fst _ _ _
        apply (PAB.relEquiv X).injective
        rw [PAB.relEquiv_transpose]
        have hinj : Function.Injective (Subobject.pullback (prodAssocSymm A B X).inv).obj := by
          intro U₁ U₂ hU
          have h' := congrArg (Subobject.pullback (prodAssocSymm A B X).hom).obj hU
          rwa [← Subobject.pullback_comp, ← Subobject.pullback_comp,
            Iso.hom_inv_id, Subobject.pullback_id, Subobject.pullback_id] at h'
        apply hinj
        have hgr : Subobject.mk (Limits.prod.lift f (𝟙 (Limits.prod A X))) =
            PB.relEquiv (Limits.prod A X) (f ≫ PB.singleton) := by
          rw [PB.relEquiv_comp, PB.relEquiv_singleton]
          exact (Subobject.pullback_obj_mk (isPullback_graph_diag f).flip).symm
        rw [hrel_reidx, pullback_inv_mk_comp_inv (prodAssocSymm A B X), hgr, hf_sing] }
  have hnat : ∀ X' X B u f,
      homEquivFun X' B ((Limits.prod.functor.obj A).map u ≫ f) = u ≫ homEquivFun X B f := by
    intro X' X B u f
    rw [← Equiv.eq_symm_apply]
    let PB := PowerObject.of B
    rw [← cancel_mono PB.singleton]
    have hs : ∀ (Z : C) (k : Z ⟶ Gobj B),
        (homEquivFun Z B).symm k ≫ PB.singleton =
          Limits.prod.map (𝟙 A) (k ≫ equalizer.ι (tS B) (tTop B)) ≫ φ B := fun Z k ↦ by
      change (𝒞.isPullback PB.singleton).lift _ _ _ ≫ PB.singleton = _
      exact (𝒞.isPullback PB.singleton).lift_fst _ _ _
    rw [hs X' (u ≫ homEquivFun X B f)]
    have hmap : Limits.prod.map (𝟙 A) ((u ≫ homEquivFun X B f) ≫ equalizer.ι (tS B) (tTop B)) =
        Limits.prod.map (𝟙 A) u ≫
          Limits.prod.map (𝟙 A) (homEquivFun X B f ≫ equalizer.ι (tS B) (tTop B)) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hmap, Category.assoc, Category.assoc, ← hs X (homEquivFun X B f), Equiv.symm_apply_apply]
    rfl
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight homEquivFun hnat⟩⟩

end ExponentialFromPowerObjects

/-- **Power-Object Elementary Topos Theorem**: every category `C` with finite limits and power
objects (`PowerObject B` for all `B : C`) is an elementary topos. -/
theorem isElementaryTopos_of_hasPowerObjects (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] [HasPowerObjects C] :
    IsElementaryTopos C :=
  { toHasFiniteLimits := inferInstance
    toHasSubobjectClassifier := HasPowerObjects.hasSubobjectClassifier
    isLeftAdjoint_prod := isLeftAdjoint_prod_of_hasPowerObjects }

/-- **Prouté's Equivalence**: a category `C` is an elementary topos if and only if `C` has finite
limits and admits power objects for every `B : C` (`powerSubobjectPresheaf C B` is representable
for all `B : C`). -/
theorem isElementaryTopos_iff_hasPowerObjects (C : Type u) [Category.{v} C] :
    IsElementaryTopos C ↔ ∃ (_ : HasFiniteLimits C), HasPowerObjects C :=
  ⟨fun _ ↦ ⟨inferInstance, instHasPowerObjectsOfIsElementaryTopos⟩,
    fun ⟨_, _⟩ ↦ isElementaryTopos_of_hasPowerObjects C⟩

/-- **Lawvere–Tierney Characterization**: `C` is an elementary topos if and only if `C` has finite
limits, a subobject classifier, and right adjoints to all product functors `X ⨯ -`. -/
theorem isElementaryTopos_iff_cartesianClosed (C : Type u) [Category.{v} C] :
    IsElementaryTopos C ↔
      ∃ (_ : HasFiniteLimits C),
        HasSubobjectClassifier C ∧ ∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint :=
  isElementaryTopos_iff C

/-- The category `Type u` of sets is an elementary topos. -/
theorem types_isElementaryTopos : IsElementaryTopos (Type u) :=
  instIsElementaryToposType

/-- Every presheaf category `Dᵒᵖ ⥤ Type w` on an essentially small category `D` is an elementary
topos. -/
theorem presheaf_isElementaryTopos {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D] :
    IsElementaryTopos (Dᵒᵖ ⥤ Type w) :=
  instIsElementaryToposPresheaf

/-- Every Grothendieck sheaf category `Sheaf J (Type w)` on an essentially small site `(D, J)` is
an elementary topos. -/
theorem sheaf_isElementaryTopos {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D]
    (J : GrothendieckTopology D) :
    IsElementaryTopos (Sheaf J (Type w)) :=
  instIsElementaryToposSheaf J

end ElementaryTopoi

section InitialObjectSlipWitness

/-- The contravariant presheaf `X ↦ Subobject (X ⨯ ⊥_ C)` obtained by taking products with the
initial object `⊥_ C`. -/
@[simps]
noncomputable def initialProdSubobjectPresheaf (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] [HasInitial C] : Cᵒᵖ ⥤ Type max u v where
  obj X := Subobject (Limits.prod X.unop (⊥_ C))
  map f := ↾(Subobject.pullback (Limits.prod.map f.unop (𝟙 (⊥_ C)))).obj
  map_id X := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
    change (Subobject.pullback (Limits.prod.map (𝟙 X.unop) (𝟙 (⊥_ C)))).obj S = S
    have hid : Limits.prod.map (𝟙 X.unop) (𝟙 (⊥_ C)) = 𝟙 (Limits.prod X.unop (⊥_ C)) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hid, Subobject.pullback_id]
  map_comp f g := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
    change (Subobject.pullback (Limits.prod.map (g.unop ≫ f.unop) (𝟙 (⊥_ C)))).obj S =
      (Subobject.pullback (Limits.prod.map g.unop (𝟙 (⊥_ C)))).obj
        ((Subobject.pullback (Limits.prod.map f.unop (𝟙 (⊥_ C)))).obj S)
    have hcomp : Limits.prod.map (g.unop ≫ f.unop) (𝟙 (⊥_ C)) =
        Limits.prod.map g.unop (𝟙 (⊥_ C)) ≫ Limits.prod.map f.unop (𝟙 (⊥_ C)) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hcomp, Subobject.pullback_comp]

/-- In `Fin 2`, `X ↦ Subobject (X ⨯ ⊥_ (Fin 2))` is representable by `⊤_ (Fin 2)`. -/
theorem fin2_initialProdSubobject_isRepresentable :
    (initialProdSubobjectPresheaf (Fin 2)).IsRepresentable := by
  have hsub : ∀ X : Fin 2, Subsingleton (Subobject (Limits.prod X (⊥_ (Fin 2)))) := fun X ↦ by
    let e := PartialOrder.subobjectOrderIsoIic (Limits.prod X (⊥_ (Fin 2)))
    have hIic : Subsingleton (Set.Iic (Limits.prod X (⊥_ (Fin 2)))) := by
      have hzero : (Limits.prod X (⊥_ (Fin 2)) : Fin 2) = 0 := by
        have hle : Limits.prod X (⊥_ (Fin 2)) ≤ ⊥_ (Fin 2) := leOfHom Limits.prod.snd
        have hbot : (⊥_ (Fin 2) : Fin 2) = 0 :=
          le_antisymm (leOfHom (initial.to (0 : Fin 2))) (Fin.zero_le _)
        exact le_antisymm (hle.trans hbot.le) (Fin.zero_le _)
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : a.1 ≤ 0 := hzero ▸ a.2
      have hb : b.1 ≤ 0 := hzero ▸ b.2
      exact (le_antisymm ha (Fin.zero_le _)).trans (le_antisymm hb (Fin.zero_le _)).symm
    exact e.injective.subsingleton
  let eX : ∀ X : Fin 2, (X ⟶ ⊤_ (Fin 2)) ≃ Subobject (Limits.prod X (⊥_ (Fin 2))) := fun X ↦
    { toFun := fun _ ↦ (⊤ : Subobject (Limits.prod X (⊥_ (Fin 2))))
      invFun := fun _ ↦ terminal.from X
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ @Subsingleton.elim _ (hsub X) _ _ }
  refine ⟨⊤_ (Fin 2), ⟨{
    homEquiv := fun {X} ↦ eX X
    homEquiv_comp := fun {X _} _ _ ↦ @Subsingleton.elim _ (hsub X) _ _ }⟩⟩

/-- **Clarification of the initial-object slip**: `Fin 2` has all finite limits and makes
`initialProdSubobjectPresheaf (Fin 2)` representable, yet `Fin 2` has no subobject classifier and
is not an elementary topos. -/
theorem fin2_not_isElementaryTopos_of_initialProd_representable :
    HasFiniteLimits (Fin 2) ∧ (initialProdSubobjectPresheaf (Fin 2)).IsRepresentable ∧
      ¬ HasSubobjectClassifier (Fin 2) ∧ ¬ IsElementaryTopos (Fin 2) :=
  ⟨inferInstance, fin2_initialProdSubobject_isRepresentable,
    not_hasSubobjectClassifier_fin2, not_isElementaryTopos_fin2⟩

/-- The nontrivial two-element chain `Fin 2` does not have power objects. -/
theorem not_hasPowerObjects_fin2 : ¬ HasPowerObjects (Fin 2) := fun _h ↦
  not_isElementaryTopos_fin2 (isElementaryTopos_of_hasPowerObjects (Fin 2))

end InitialObjectSlipWitness

end Papers.arxiv_2211_14421
