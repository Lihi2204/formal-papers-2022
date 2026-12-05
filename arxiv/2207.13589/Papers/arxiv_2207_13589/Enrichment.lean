module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.CategoricalLogic.Dialectica.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic
public import Papers.arxiv_2207_13589.BergNategories
public import Papers.arxiv_2207_13589.Canonical
public import Papers.arxiv_2207_13589.DesignProblems

/-!
# Describing Nategories Using Enrichment in `(GSet, ⊔)`

This module formalizes the characterization of action-compatible nategories via enrichment in the
disjunctive monoidal Dialectica category `PN = (GSet, ⊔)`, represented genuinely as
`CategoryTheory.Dialectica.DisjGSet.{v}`.

## Main declarations

- `Papers.arxiv_2207_13589.Nategory.PN`: abbreviation for
  `CategoryTheory.Dialectica.DisjGSet.{v}`, representing `(GSet, ⊔)`.
- `Papers.arxiv_2207_13589.Nategory.categoryOfEnrichedDisjGSet`: the underlying ordinary category
  of a `DisjGSet`-enriched category, together with
  `forgetEnrichmentEquivCategoryOfEnrichedDisjGSet` identifying it with
  `ForgetEnrichment DisjGSet C`.
- `Papers.arxiv_2207_13589.Nategory.nategoryOfEnrichedDisjGSet`: the induced nategory over
  `categoryOfEnrichedDisjGSet C`.
- `Papers.arxiv_2207_13589.Nategory.isActionCompatible_nategoryOfEnrichedDisjGSet`: proof that
  every `DisjGSet`-enriched category induces an action-compatible nategory.
- `Papers.arxiv_2207_13589.Nategory.isExact_nategoryOfEnrichedDisjGSet_iff`: characterization of
  exactness in terms of identity of the Boolean witnessing components.
- `Papers.arxiv_2207_13589.Nategory.enrichedDisjGSetOfNategory`: converse construction lifting
  any action-compatible nategory `N : Nategory C` to an `EnrichedCategory DisjGSet C`.
- `Papers.arxiv_2207_13589.Nategory.enrichedDisjGSetEquivActionCompatibleNategory`: bijection
  between `EnrichedCategory DisjGSet.{v} C` and pairs `(Category.{v} C, { N : Nategory C //
  N.IsActionCompatible })`.
- `Papers.arxiv_2207_13589.Nategory.exists_nategory_not_from_enrichedDisjGSet`,
  `Papers.arxiv_2207_13589.Nategory.weak_ne_nategoryOfEnrichedDisjGSet`,
  `Papers.arxiv_2207_13589.Nategory.bergIntNategory_flat_ne_nategoryOfEnrichedDisjGSet`: proofs
  that `weak C` (for nonempty `C`, failing `neut-1` and `neut-2`) and `bergIntNategory` on the
  flat plane (failing `compat-comp2`) cannot arise from any `DisjGSet`-enriched category, together
  with concrete `DisjGSet`-enriched lifts of `powerset C`, `singleton C`, `bergNonnegNategory`,
  `bergRealNategory`, and `dpNategory`.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `90-enrichment-gc.tex`:
  - `PN = (GSet, ⊔)`: `Papers.arxiv_2207_13589.Nategory.PN`.
  -  (, ,
    , , `comm`, –
    ): `categoryOfEnrichedDisjGSet`, `nategoryOfEnrichedDisjGSet`,
    `isActionCompatible_nategoryOfEnrichedDisjGSet`.
  - Exactness remark: `isExact_nategoryOfEnrichedDisjGSet_iff`.
  - Converse & characterization: `enrichedDisjGSetOfNategory`,
    `enrichedDisjGSetEquivActionCompatibleNategory`.
  - Counterexamples ( and ):
    `bergIntNategory_flat_ne_nategoryOfEnrichedDisjGSet`,
    `weak_ne_nategoryOfEnrichedDisjGSet`,
    `exists_nategory_not_from_enrichedDisjGSet`.
  - Positive lifts: `enrichedDisjGSetOfPowerset`, `enrichedDisjGSetOfSingleton`,
    `enrichedDisjGSetOfBergNonneg`, `enrichedDisjGSetOfBergReal`, `enrichedDisjGSetOfDP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589.Nategory

open CategoryTheory PaperLib.CategoryTheory.Dialectica
  PaperLib.CategoryTheory.Dialectica.DisjGSet MonoidalCategory

universe u v

/-- The monoidal category `PN = (GSet, ⊔)` of de Paiva's Dialectica games under disjunctive
tensor product, represented by `CategoryTheory.Dialectica.DisjGSet`. -/
abbrev PN : Type (v + 1) := DisjGSet.{v}

section Forward

variable (C : Type u) [𝒞 : EnrichedCategory (DisjGSet.{v}) C]

/-- The underlying ordinary category of a `DisjGSet`-enriched category, whose morphisms `a ⟶ b`
are the answers `(a ⟶[DisjGSet.{v}] b).toGSet.Answer`. -/
@[instance_reducible]
def categoryOfEnrichedDisjGSet : Category.{v, u} C where
  Hom a b := (a ⟶[DisjGSet.{v}] b).toGSet.Answer
  id a := (eId DisjGSet.{v} a).forward PUnit.unit
  comp f g := (eComp DisjGSet.{v} _ _ _).forward (f, g)
  id_comp {a b} f :=
    congrArg (fun m : (a ⟶[DisjGSet.{v}] b) ⟶ (a ⟶[DisjGSet.{v}] b) ↦ m.forward f)
      (e_id_comp DisjGSet.{v} a b)
  comp_id {a b} f :=
    congrArg (fun m : (a ⟶[DisjGSet.{v}] b) ⟶ (a ⟶[DisjGSet.{v}] b) ↦ m.forward f)
      (e_comp_id DisjGSet.{v} a b)
  assoc {a b c d} f g h := by
    have hAssoc := congrArg
      (fun m : ((a ⟶[DisjGSet.{v}] b) ⊗ ((b ⟶[DisjGSet.{v}] c) ⊗ (c ⟶[DisjGSet.{v}] d))) ⟶
          (a ⟶[DisjGSet.{v}] d) ↦ m.forward (f, (g, h)))
      (e_assoc DisjGSet.{v} a b c d)
    have h1 :
        (((α_ (a ⟶[DisjGSet.{v}] b) (b ⟶[DisjGSet.{v}] c) (c ⟶[DisjGSet.{v}] d)).inv ≫
            eComp DisjGSet.{v} a b c ▷ (c ⟶[DisjGSet.{v}] d) ≫
            eComp DisjGSet.{v} a c d).forward (f, (g, h))) =
          (eComp DisjGSet.{v} a c d).forward ((eComp DisjGSet.{v} a b c).forward (f, g), h) :=
      rfl
    have h2 :
        (((a ⟶[DisjGSet.{v}] b) ◁ eComp DisjGSet.{v} b c d ≫
            eComp DisjGSet.{v} a b d).forward (f, (g, h))) =
          (eComp DisjGSet.{v} a b d).forward (f, (eComp DisjGSet.{v} b c d).forward (g, h)) :=
      rfl
    exact h1.symm.trans (hAssoc.trans h2)

section

attribute [local instance] categoryOfEnrichedDisjGSet

@[simp]
lemma categoryOfEnrichedDisjGSet_hom (a b : C) :
    (a ⟶ b) = (a ⟶[DisjGSet.{v}] b).toGSet.Answer :=
  rfl

@[simp]
lemma categoryOfEnrichedDisjGSet_id (a : C) :
    (𝟙 a : a ⟶ a) = (eId DisjGSet.{v} a).forward PUnit.unit :=
  rfl

@[simp]
lemma categoryOfEnrichedDisjGSet_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = (eComp DisjGSet.{v} a b c).forward (f, g) :=
  rfl

/-- Canonical equivalence of categories between `ForgetEnrichment DisjGSet.{v} C` and `C`
equipped with `categoryOfEnrichedDisjGSet C`, induced on hom-sets by `unitHomEquivAnswer`. -/
def forgetEnrichmentEquivCategoryOfEnrichedDisjGSet :
    ForgetEnrichment DisjGSet.{v} C ≌ C where
  functor :=
    { obj := ForgetEnrichment.to DisjGSet.{v}
      map := fun {a b} f ↦
        unitHomEquivAnswer
          (@EnrichedCategory.Hom (DisjGSet.{v}) _ _ C 𝒞
            (ForgetEnrichment.to DisjGSet.{v} a) (ForgetEnrichment.to DisjGSet.{v} b))
          (ForgetEnrichment.homTo DisjGSet.{v} f)
      map_id := fun a ↦ by
        change (ForgetEnrichment.homTo DisjGSet.{v} (𝟙 a)).forward PUnit.unit =
          (eId DisjGSet.{v} (ForgetEnrichment.to DisjGSet.{v} a)).forward PUnit.unit
        rw [ForgetEnrichment.homTo_id]
      map_comp := fun {a b c} f g ↦ by
        change (ForgetEnrichment.homTo DisjGSet.{v} (f ≫ g)).forward PUnit.unit =
          (eComp DisjGSet.{v} _ _ _).forward
            ((ForgetEnrichment.homTo DisjGSet.{v} f).forward PUnit.unit,
              (ForgetEnrichment.homTo DisjGSet.{v} g).forward PUnit.unit)
        rw [ForgetEnrichment.homTo_comp]
        rfl }
  inverse :=
    { obj := ForgetEnrichment.of DisjGSet.{v}
      map := fun {a b} f ↦
        ForgetEnrichment.homOf DisjGSet.{v} ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] b)).symm f)
      map_id := fun a ↦ by
        have h : (unitHomEquivAnswer (a ⟶[DisjGSet.{v}] a)).symm
            ((eId DisjGSet.{v} a).forward PUnit.unit) = eId DisjGSet.{v} a := by
          apply DisjGSet.hom_ext
          · intro q
            cases (eId DisjGSet.{v} a).backward q
            rfl
          · intro u
            cases u
            rfl
        change ForgetEnrichment.homOf DisjGSet.{v}
            ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] a)).symm
              ((eId DisjGSet.{v} a).forward PUnit.unit)) =
          𝟙 (ForgetEnrichment.of DisjGSet.{v} a)
        rw [h, ForgetEnrichment.homOf_eId]
      map_comp := fun {a b c} f g ↦ by
        change ForgetEnrichment.homOf DisjGSet.{v}
            ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] c)).symm
              ((eComp DisjGSet.{v} a b c).forward (f, g))) =
          ForgetEnrichment.homOf DisjGSet.{v} ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] b)).symm f) ≫
            ForgetEnrichment.homOf DisjGSet.{v} ((unitHomEquivAnswer (b ⟶[DisjGSet.{v}] c)).symm g)
        rw [← ForgetEnrichment.homOf_comp]
        apply congrArg (ForgetEnrichment.homOf DisjGSet.{v})
        apply DisjGSet.hom_ext
        · intro q
          cases (((λ_ (𝟙_ DisjGSet.{v})).inv ≫
              ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] b)).symm f ⊗ₘ
                (unitHomEquivAnswer (b ⟶[DisjGSet.{v}] c)).symm g) ≫
              eComp DisjGSet.{v} a b c).backward q)
          rfl
        · intro u
          cases u
          rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦ by
    change f ≫ 𝟙 b = 𝟙 a ≫ ForgetEnrichment.homOf (C := C) DisjGSet.{v}
      ((unitHomEquivAnswer (@EnrichedCategory.Hom (DisjGSet.{v}) _ _ C 𝒞
        (ForgetEnrichment.to DisjGSet.{v} a) (ForgetEnrichment.to DisjGSet.{v} b))).symm
        ((unitHomEquivAnswer (@EnrichedCategory.Hom (DisjGSet.{v}) _ _ C 𝒞
          (ForgetEnrichment.to DisjGSet.{v} a) (ForgetEnrichment.to DisjGSet.{v} b)))
          (ForgetEnrichment.homTo DisjGSet.{v} f)))
    rw [Category.comp_id, Category.id_comp, Equiv.symm_apply_apply, ForgetEnrichment.homOf_homTo]
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦ by
    change ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] b))
        ((unitHomEquivAnswer (a ⟶[DisjGSet.{v}] b)).symm f)) ≫ 𝟙 b = 𝟙 a ≫ f
    rw [Equiv.apply_symm_apply, Category.comp_id, Category.id_comp]
  functor_unitIso_comp X := by
    change (ForgetEnrichment.homTo DisjGSet.{v} (𝟙 X)).forward PUnit.unit ≫
        (𝟙 (ForgetEnrichment.to DisjGSet.{v} X)) =
      𝟙 (ForgetEnrichment.to DisjGSet.{v} X)
    rw [ForgetEnrichment.homTo_id]
    exact Category.comp_id _

/-- The induced nategory on `categoryOfEnrichedDisjGSet C` extracted from a `DisjGSet`-enriched
category. -/
def nategoryOfEnrichedDisjGSet :
    Nategory C where
  Nom a b := (a ⟶[DisjGSet.{v}] b).toGSet.Question
  incompat {a b} n f := (a ⟶[DisjGSet.{v}] b).toGSet.rel n f
  ncompLeft f n := ((eComp DisjGSet.{v} _ _ _).backward n).2 f
  ncompRight n g := ((eComp DisjGSet.{v} _ _ _).backward n).1 g
  incompat_ncompLeft {a b c} f g n h := by
    have hle := (eComp DisjGSet.{v} a b c).rel_le n (f, g)
    have h' : (b ⟶[DisjGSet.{v}] c).toGSet.rel
        (((eComp DisjGSet.{v} a b c).backward n).2 f) g = true := h
    have hdisj :
        ((a ⟶[DisjGSet.{v}] b).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).1 g) f ||
          (b ⟶[DisjGSet.{v}] c).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).2 f) g) =
          true := by
      rw [h', Bool.or_true]
    have hle' :
        ((a ⟶[DisjGSet.{v}] b).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).1 g) f ||
          (b ⟶[DisjGSet.{v}] c).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).2 f) g) ≤
          (a ⟶[DisjGSet.{v}] c).toGSet.rel n ((eComp DisjGSet.{v} a b c).forward (f, g)) :=
      hle
    rw [hdisj] at hle'
    exact Bool.eq_true_of_true_le hle'
  incompat_ncompRight {a b c} f g n h := by
    have hle := (eComp DisjGSet.{v} a b c).rel_le n (f, g)
    have h' : (a ⟶[DisjGSet.{v}] b).toGSet.rel
        (((eComp DisjGSet.{v} a b c).backward n).1 g) f = true := h
    have hdisj :
        ((a ⟶[DisjGSet.{v}] b).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).1 g) f ||
          (b ⟶[DisjGSet.{v}] c).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).2 f) g) =
          true := by
      rw [h', Bool.true_or]
    have hle' :
        ((a ⟶[DisjGSet.{v}] b).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).1 g) f ||
          (b ⟶[DisjGSet.{v}] c).toGSet.rel (((eComp DisjGSet.{v} a b c).backward n).2 f) g) ≤
          (a ⟶[DisjGSet.{v}] c).toGSet.rel n ((eComp DisjGSet.{v} a b c).forward (f, g)) :=
      hle
    rw [hdisj] at hle'
    exact Bool.eq_true_of_true_le hle'

@[simp]
lemma nategoryOfEnrichedDisjGSet_Nom (a b : C) :
    (nategoryOfEnrichedDisjGSet C).Nom a b = (a ⟶[DisjGSet.{v}] b).toGSet.Question :=
  rfl

@[simp]
lemma nategoryOfEnrichedDisjGSet_incompat {a b : C}
    (n : (a ⟶[DisjGSet.{v}] b).toGSet.Question) (f : a ⟶ b) :
    (nategoryOfEnrichedDisjGSet C).incompat n f = (a ⟶[DisjGSet.{v}] b).toGSet.rel n f :=
  rfl

@[simp]
lemma nategoryOfEnrichedDisjGSet_ncompLeft {a b c : C} (f : a ⟶ b)
    (n : (a ⟶[DisjGSet.{v}] c).toGSet.Question) :
    (nategoryOfEnrichedDisjGSet C).ncompLeft f n =
      ((eComp DisjGSet.{v} a b c).backward n).2 f :=
  rfl

@[simp]
lemma nategoryOfEnrichedDisjGSet_ncompRight {a b c : C}
    (n : (a ⟶[DisjGSet.{v}] c).toGSet.Question) (g : b ⟶ c) :
    (nategoryOfEnrichedDisjGSet C).ncompRight n g =
      ((eComp DisjGSet.{v} a b c).backward n).1 g :=
  rfl

/-- Every `DisjGSet`-enriched category induces an action-compatible nategory, proving the five
neutrality, covariance/contravariance, and commutativity properties from the enriched unitality
and associativity axioms. -/
theorem isActionCompatible_nategoryOfEnrichedDisjGSet :
    (nategoryOfEnrichedDisjGSet C).IsActionCompatible where
  ncompLeft_id {a b} n :=
    congrArg
      (fun m : (a ⟶[DisjGSet.{v}] b) ⟶ (a ⟶[DisjGSet.{v}] b) ↦ m.backward n)
      (e_id_comp DisjGSet.{v} a b)
  ncompRight_id {a b} n :=
    congrArg
      (fun m : (a ⟶[DisjGSet.{v}] b) ⟶ (a ⟶[DisjGSet.{v}] b) ↦ m.backward n)
      (e_comp_id DisjGSet.{v} a b)
  ncompLeft_comp {a b c d} f g n := by
    have h := congrArg
      (fun m : ((a ⟶[DisjGSet.{v}] b) ⊗ ((b ⟶[DisjGSet.{v}] c) ⊗ (c ⟶[DisjGSet.{v}] d))) ⟶
          (a ⟶[DisjGSet.{v}] d) ↦ m.backward n)
      (e_assoc DisjGSet.{v} a b c d)
    have h1 :
        ((((α_ (a ⟶[DisjGSet.{v}] b) (b ⟶[DisjGSet.{v}] c) (c ⟶[DisjGSet.{v}] d)).inv ≫
            eComp DisjGSet.{v} a b c ▷ (c ⟶[DisjGSet.{v}] d) ≫
            eComp DisjGSet.{v} a c d).backward n).2 f).2 g =
          (nategoryOfEnrichedDisjGSet C).ncompLeft (f ≫ g) n :=
      rfl
    have h2 :
        ((((a ⟶[DisjGSet.{v}] b) ◁ eComp DisjGSet.{v} b c d ≫
            eComp DisjGSet.{v} a b d).backward n).2 f).2 g =
          (nategoryOfEnrichedDisjGSet C).ncompLeft g
            ((nategoryOfEnrichedDisjGSet C).ncompLeft f n) :=
      rfl
    exact h1.symm.trans ((congrFun (congrArg (fun q ↦ (q.2 f).2) h) g).trans h2)
  ncompRight_comp {a b c d} g h n := by
    have hAssoc := congrArg
      (fun m : ((a ⟶[DisjGSet.{v}] b) ⊗ ((b ⟶[DisjGSet.{v}] c) ⊗ (c ⟶[DisjGSet.{v}] d))) ⟶
          (a ⟶[DisjGSet.{v}] d) ↦ m.backward n)
      (e_assoc DisjGSet.{v} a b c d)
    have h1 :
        (((α_ (a ⟶[DisjGSet.{v}] b) (b ⟶[DisjGSet.{v}] c) (c ⟶[DisjGSet.{v}] d)).inv ≫
            eComp DisjGSet.{v} a b c ▷ (c ⟶[DisjGSet.{v}] d) ≫
            eComp DisjGSet.{v} a c d).backward n).1 (g, h) =
          (nategoryOfEnrichedDisjGSet C).ncompRight
            ((nategoryOfEnrichedDisjGSet C).ncompRight n h) g :=
      rfl
    have h2 :
        (((a ⟶[DisjGSet.{v}] b) ◁ eComp DisjGSet.{v} b c d ≫
            eComp DisjGSet.{v} a b d).backward n).1 (g, h) =
          (nategoryOfEnrichedDisjGSet C).ncompRight n (g ≫ h) :=
      rfl
    exact h2.symm.trans ((congrFun (congrArg (fun q ↦ q.1) hAssoc) (g, h)).symm.trans h1)
  ncompLeft_ncompRight_comm {a b c d} f h n := by
    have hAssoc := congrArg
      (fun m : ((a ⟶[DisjGSet.{v}] b) ⊗ ((b ⟶[DisjGSet.{v}] c) ⊗ (c ⟶[DisjGSet.{v}] d))) ⟶
          (a ⟶[DisjGSet.{v}] d) ↦ m.backward n)
      (e_assoc DisjGSet.{v} a b c d)
    have h1 :
        ((((α_ (a ⟶[DisjGSet.{v}] b) (b ⟶[DisjGSet.{v}] c) (c ⟶[DisjGSet.{v}] d)).inv ≫
            eComp DisjGSet.{v} a b c ▷ (c ⟶[DisjGSet.{v}] d) ≫
            eComp DisjGSet.{v} a c d).backward n).2 f).1 h =
          (nategoryOfEnrichedDisjGSet C).ncompLeft f
            ((nategoryOfEnrichedDisjGSet C).ncompRight n h) :=
      rfl
    have h2 :
        ((((a ⟶[DisjGSet.{v}] b) ◁ eComp DisjGSet.{v} b c d ≫
            eComp DisjGSet.{v} a b d).backward n).2 f).1 h =
          (nategoryOfEnrichedDisjGSet C).ncompRight
            ((nategoryOfEnrichedDisjGSet C).ncompLeft f n) h :=
      rfl
    exact h1.symm.trans ((congrFun (congrArg (fun q ↦ (q.2 f).1) hAssoc) h).trans h2)

/-- Exactness of the nategory induced by a `DisjGSet`-enriched category holds if and only if both
Boolean witnessing components of `(eComp DisjGSet.{v} a b c).rel_le` are equalities (i.e.,
identities in the thin category `Bool`). -/
theorem isExact_nategoryOfEnrichedDisjGSet_iff :
    (nategoryOfEnrichedDisjGSet C).IsExact ↔
      (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : (a ⟶[DisjGSet.{v}] c).toGSet.Question),
        (b ⟶[DisjGSet.{v}] c).toGSet.rel ((nategoryOfEnrichedDisjGSet C).ncompLeft f n) g =
          (a ⟶[DisjGSet.{v}] c).toGSet.rel n (f ≫ g)) ∧
      (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : (a ⟶[DisjGSet.{v}] c).toGSet.Question),
        (a ⟶[DisjGSet.{v}] b).toGSet.rel ((nategoryOfEnrichedDisjGSet C).ncompRight n g) f =
          (a ⟶[DisjGSet.{v}] c).toGSet.rel n (f ≫ g)) := by
  constructor
  · intro hex
    exact ⟨fun {a b c} f g n ↦ hex.incompat_ncompLeft_eq f g n,
      fun {a b c} f g n ↦ hex.incompat_ncompRight_eq f g n⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun {a b c} f g n ↦ ?_, fun {a b c} f g n ↦ ?_⟩
    · change (b ⟶[DisjGSet.{v}] c).toGSet.rel
          ((nategoryOfEnrichedDisjGSet C).ncompLeft f n) g = true ↔
        (a ⟶[DisjGSet.{v}] c).toGSet.rel n (f ≫ g) = true
      rw [hL f g n]
    · change (a ⟶[DisjGSet.{v}] b).toGSet.rel
          ((nategoryOfEnrichedDisjGSet C).ncompRight n g) f = true ↔
        (a ⟶[DisjGSet.{v}] c).toGSet.rel n (f ≫ g) = true
      rw [hR f g n]

end

end Forward

section Converse

variable {C : Type u} [𝒞 : Category.{v} C]

/-- Lift an action-compatible nategory `N : Nategory C` to a `DisjGSet`-enriched category on `C`,
with hom-object `(N.Nom a b, a ⟶ b, N.incompat)` and composition backward map `(ncompRight,
ncompLeft)`. -/
@[instance_reducible]
def enrichedDisjGSetOfNategory (N : Nategory C) (hN : N.IsActionCompatible) :
    EnrichedCategory (DisjGSet.{v}) C where
  Hom a b := DisjGSet.of ⟨N.Nom a b, a ⟶ b, fun n f ↦ N.incompat n f⟩
  id a :=
    { backward := fun _ ↦ PUnit.unit
      forward := fun _ ↦ 𝟙 a
      rel_le := fun _ _ ↦ Bool.false_le _ }
  comp a b c :=
    { backward := fun n ↦ (fun g ↦ N.ncompRight n g, fun f ↦ N.ncompLeft f n)
      forward := fun p ↦ p.1 ≫ p.2
      rel_le := fun n p ↦ by
        simp only [DisjGSet.toGSet_of]
        exact max_le (N.incompat_ncompRight_le p.1 p.2 n) (N.incompat_ncompLeft_le p.1 p.2 n) }
  id_comp a b := by
    apply DisjGSet.hom_ext
    · intro n
      exact hN.ncompLeft_id n
    · intro f
      exact Category.id_comp f
  comp_id a b := by
    apply DisjGSet.hom_ext
    · intro n
      exact hN.ncompRight_id n
    · intro f
      exact Category.comp_id f
  assoc a b c d := by
    apply DisjGSet.hom_ext
    · intro n
      change (fun x : (b ⟶ c) × (c ⟶ d) ↦ N.ncompRight (N.ncompRight n x.2) x.1,
          fun f : a ⟶ b ↦ (fun h : c ⟶ d ↦ N.ncompLeft f (N.ncompRight n h),
            fun g : b ⟶ c ↦ N.ncompLeft (f ≫ g) n)) =
        (fun x : (b ⟶ c) × (c ⟶ d) ↦ N.ncompRight n (x.1 ≫ x.2),
          fun f : a ⟶ b ↦ (fun h : c ⟶ d ↦ N.ncompRight (N.ncompLeft f n) h,
            fun g : b ⟶ c ↦ N.ncompLeft g (N.ncompLeft f n)))
      have hR : (fun x : (b ⟶ c) × (c ⟶ d) ↦ N.ncompRight (N.ncompRight n x.2) x.1) =
          (fun x : (b ⟶ c) × (c ⟶ d) ↦ N.ncompRight n (x.1 ≫ x.2)) := by
        funext x
        exact (hN.ncompRight_comp x.1 x.2 n).symm
      have hL :
          (fun f : a ⟶ b ↦ (fun h : c ⟶ d ↦ N.ncompLeft f (N.ncompRight n h),
            fun g : b ⟶ c ↦ N.ncompLeft (f ≫ g) n)) =
          (fun f : a ⟶ b ↦ (fun h : c ⟶ d ↦ N.ncompRight (N.ncompLeft f n) h,
            fun g : b ⟶ c ↦ N.ncompLeft g (N.ncompLeft f n))) := by
        funext f
        have h1 : (fun h : c ⟶ d ↦ N.ncompLeft f (N.ncompRight n h)) =
            (fun h : c ⟶ d ↦ N.ncompRight (N.ncompLeft f n) h) := by
          funext h
          exact hN.ncompLeft_ncompRight_comm f h n
        have h2 : (fun g : b ⟶ c ↦ N.ncompLeft (f ≫ g) n) =
            (fun g : b ⟶ c ↦ N.ncompLeft g (N.ncompLeft f n)) := by
          funext g
          exact hN.ncompLeft_comp f g n
        exact congrArg₂ Prod.mk h1 h2
      exact congrArg₂ Prod.mk hR hL
    · intro x
      change (x.1 ≫ x.2.1) ≫ x.2.2 = x.1 ≫ (x.2.1 ≫ x.2.2)
      exact Category.assoc x.1 x.2.1 x.2.2

@[simp]
lemma enrichedDisjGSetOfNategory_hom (N : Nategory C) (hN : N.IsActionCompatible) (a b : C) :
    @EnrichedCategory.Hom (DisjGSet.{v}) _ _ C (enrichedDisjGSetOfNategory N hN) a b =
      DisjGSet.of ⟨N.Nom a b, a ⟶ b, fun n f ↦ N.incompat n f⟩ :=
  rfl

end Converse

section Equivalence

private lemma category_ext {C : Type u} {𝒞₁ 𝒞₂ : Category.{v} C}
    (hHom : 𝒞₁.Hom = 𝒞₂.Hom)
    (hid : ∀ a : C, HEq (𝒞₁.id a) (𝒞₂.id a))
    (hcomp : ∀ {a b c : C} (f : 𝒞₁.Hom a b) (g : 𝒞₁.Hom b c)
      (f' : 𝒞₂.Hom a b) (g' : 𝒞₂.Hom b c),
      HEq f f' → HEq g g' → HEq (𝒞₁.comp f g) (𝒞₂.comp f' g')) :
    𝒞₁ = 𝒞₂ := by
  cases 𝒞₁ with
  | @mk str₁ _ _ _ =>
    cases 𝒞₂ with
    | @mk str₂ _ _ _ =>
      cases str₁ with
      | @mk quiv₁ id₁ comp₁ =>
        cases str₂ with
        | @mk quiv₂ id₂ comp₂ =>
          cases quiv₁ with
          | mk Hom₁ =>
            cases quiv₂ with
            | mk Hom₂ =>
              subst hHom
              have hidEq : id₁ = id₂ := by
                funext a
                exact eq_of_heq (hid a)
              have hcompEq : @comp₁ = @comp₂ := by
                funext a b c f g
                exact eq_of_heq (hcomp f g f g HEq.rfl HEq.rfl)
              subst hidEq
              subst hcompEq
              rfl

private lemma nategory_ext {C : Type u} [Category.{v} C] {N₁ N₂ : Nategory C}
    (hNom : N₁.Nom = N₂.Nom)
    (hincompat : ∀ {a b : C} (n₁ : N₁.Nom a b) (n₂ : N₂.Nom a b) (f : a ⟶ b),
      HEq n₁ n₂ → N₁.incompat n₁ f = N₂.incompat n₂ f)
    (hncompLeft : ∀ {a b c : C} (f : a ⟶ b) (n₁ : N₁.Nom a c) (n₂ : N₂.Nom a c),
      HEq n₁ n₂ → HEq (N₁.ncompLeft f n₁) (N₂.ncompLeft f n₂))
    (hncompRight : ∀ {a b c : C} (n₁ : N₁.Nom a c) (n₂ : N₂.Nom a c) (g : b ⟶ c),
      HEq n₁ n₂ → HEq (N₁.ncompRight n₁ g) (N₂.ncompRight n₂ g)) :
    N₁ = N₂ := by
  cases N₁ with | mk Nom₁ inc₁ l₁ r₁ _ _ =>
  cases N₂ with | mk Nom₂ inc₂ l₂ r₂ _ _ =>
  dsimp at hNom hincompat hncompLeft hncompRight
  subst hNom
  have hincEq : @inc₁ = @inc₂ := by
    funext a b n f
    exact hincompat n n f HEq.rfl
  have hlEq : @l₁ = @l₂ := by
    funext a b c f n
    exact eq_of_heq (hncompLeft f n n HEq.rfl)
  have hrEq : @r₁ = @r₂ := by
    funext a b c n g
    exact eq_of_heq (hncompRight n n g HEq.rfl)
  subst hincEq
  subst hlEq
  subst hrEq
  rfl

private lemma enrichedCategory_disjGSet_ext {C : Type u}
    {ℰ₁ ℰ₂ : EnrichedCategory (DisjGSet.{v}) C}
    (hHom : ℰ₁.Hom = ℰ₂.Hom)
    (hid_f : ∀ (a : C) (u : PUnit.{v + 1}),
      HEq ((ℰ₁.id a).forward u) ((ℰ₂.id a).forward u))
    (hcomp_b : ∀ {a b c : C} (n₁ : (ℰ₁.Hom a c).toGSet.Question)
      (n₂ : (ℰ₂.Hom a c).toGSet.Question), HEq n₁ n₂ →
      (∀ (g₁ : (ℰ₁.Hom b c).toGSet.Answer) (g₂ : (ℰ₂.Hom b c).toGSet.Answer), HEq g₁ g₂ →
        HEq (((ℰ₁.comp a b c).backward n₁).1 g₁) (((ℰ₂.comp a b c).backward n₂).1 g₂)) ∧
      (∀ (f₁ : (ℰ₁.Hom a b).toGSet.Answer) (f₂ : (ℰ₂.Hom a b).toGSet.Answer), HEq f₁ f₂ →
        HEq (((ℰ₁.comp a b c).backward n₁).2 f₁) (((ℰ₂.comp a b c).backward n₂).2 f₂)))
    (hcomp_f : ∀ {a b c : C} (f₁ : (ℰ₁.Hom a b).toGSet.Answer) (f₂ : (ℰ₂.Hom a b).toGSet.Answer)
      (g₁ : (ℰ₁.Hom b c).toGSet.Answer) (g₂ : (ℰ₂.Hom b c).toGSet.Answer),
      HEq f₁ f₂ → HEq g₁ g₂ →
      HEq ((ℰ₁.comp a b c).forward (f₁, g₁)) ((ℰ₂.comp a b c).forward (f₂, g₂))) :
    ℰ₁ = ℰ₂ := by
  cases ℰ₁ with | mk Hom₁ id₁ comp₁ _ _ _ =>
  cases ℰ₂ with | mk Hom₂ id₂ comp₂ _ _ _ =>
  dsimp at hHom hid_f hcomp_b hcomp_f
  subst hHom
  have hidEq : id₁ = id₂ := by
    funext a
    apply DisjGSet.hom_ext
    · intro q
      cases (id₁ a).backward q
      cases (id₂ a).backward q
      rfl
    · intro u
      exact eq_of_heq (hid_f a u)
  have hcompEq : comp₁ = comp₂ := by
    funext a b c
    apply DisjGSet.hom_ext
    · intro n
      have hb := @hcomp_b a b c n n HEq.rfl
      have h1 : (((comp₁ a b c).backward n).1) = (((comp₂ a b c).backward n).1) := by
        funext g
        exact eq_of_heq (hb.1 g g HEq.rfl)
      have h2 : (((comp₁ a b c).backward n).2) = (((comp₂ a b c).backward n).2) := by
        funext f
        exact eq_of_heq (hb.2 f f HEq.rfl)
      exact congrArg₂ Prod.mk h1 h2
    · intro p
      exact eq_of_heq (hcomp_f p.1 p.1 p.2 p.2 HEq.rfl HEq.rfl)
  subst hidEq
  subst hcompEq
  rfl

private lemma nategory_sigma_heq {C : Type u} {inst' inst : Category.{v} C}
    (hinst : inst' = inst)
    {N' : @Nategory C inst'} {hN' : @Nategory.IsActionCompatible C inst' N'}
    {N : @Nategory C inst} {hN : @Nategory.IsActionCompatible C inst N}
    (hNom : ∀ a b, @Nategory.Nom C inst' N' a b = @Nategory.Nom C inst N a b)
    (hinc : ∀ {a b} (n' : @Nategory.Nom C inst' N' a b) (n : @Nategory.Nom C inst N a b)
      (f' : @Quiver.Hom C inst'.toQuiver a b) (f : @Quiver.Hom C inst.toQuiver a b),
      HEq n' n → HEq f' f →
      @Nategory.incompat C inst' N' a b n' f' = @Nategory.incompat C inst N a b n f)
    (hl : ∀ {a b c} (f' : @Quiver.Hom C inst'.toQuiver a b) (f : @Quiver.Hom C inst.toQuiver a b)
      (n' : @Nategory.Nom C inst' N' a c) (n : @Nategory.Nom C inst N a c),
      HEq f' f → HEq n' n →
      HEq (@Nategory.ncompLeft C inst' N' a b c f' n') (@Nategory.ncompLeft C inst N a b c f n))
    (hr : ∀ {a b c} (n' : @Nategory.Nom C inst' N' a c) (n : @Nategory.Nom C inst N a c)
      (g' : @Quiver.Hom C inst'.toQuiver b c) (g : @Quiver.Hom C inst.toQuiver b c),
      HEq n' n → HEq g' g →
      HEq (@Nategory.ncompRight C inst' N' a b c n' g') (@Nategory.ncompRight C inst N a b c n g)) :
    HEq (⟨N', hN'⟩ : { M : @Nategory C inst' // @Nategory.IsActionCompatible C inst' M })
      (⟨N, hN⟩ : { M : @Nategory C inst // @Nategory.IsActionCompatible C inst M }) := by
  subst hinst
  apply heq_of_eq
  apply Subtype.ext
  apply @nategory_ext C inst'
  · funext a b
    exact hNom a b
  · intro a b n₁ n₂ f hn
    exact hinc n₁ n₂ f f hn HEq.rfl
  · intro a b c f n₁ n₂ hn
    exact hl f f n₁ n₂ HEq.rfl hn
  · intro a b c n₁ n₂ g hn
    exact hr n₁ n₂ g g hn HEq.rfl

/-- Sharp bijection characterizing `DisjGSet`-enriched categories on `C`: an enriched category in
`PN = DisjGSet.{v}` is equivalent to a `Category.{v}` structure on `C` together with an
action-compatible `Nategory` over it. -/
def enrichedDisjGSetEquivActionCompatibleNategory (C : Type u) :
    EnrichedCategory (DisjGSet.{v}) C ≃
      Σ (inst : Category.{v} C), { N : @Nategory C inst // N.IsActionCompatible } where
  toFun ℰ :=
    ⟨@categoryOfEnrichedDisjGSet C ℰ,
      ⟨@nategoryOfEnrichedDisjGSet C ℰ, @isActionCompatible_nategoryOfEnrichedDisjGSet C ℰ⟩⟩
  invFun p := @enrichedDisjGSetOfNategory C p.1 p.2.1 p.2.2
  left_inv ℰ := by
    have hHom :
        (@enrichedDisjGSetOfNategory C (@categoryOfEnrichedDisjGSet C ℰ)
          (@nategoryOfEnrichedDisjGSet C ℰ)
          (@isActionCompatible_nategoryOfEnrichedDisjGSet C ℰ)).Hom = ℰ.Hom := by
      funext a b
      rfl
    apply enrichedCategory_disjGSet_ext hHom
    · intro a u
      cases u
      exact HEq.rfl
    · intro a b c n₁ n₂ hn
      constructor
      · intro g₁ g₂ hg
        cases hn
        cases hg
        exact HEq.rfl
      · intro f₁ f₂ hf
        cases hn
        cases hf
        exact HEq.rfl
    · intro a b c f₁ f₂ g₁ g₂ hf hg
      cases hf
      cases hg
      exact HEq.rfl
  right_inv p := by
    rcases p with ⟨inst, ⟨N, hN⟩⟩
    have hCat : @categoryOfEnrichedDisjGSet C (@enrichedDisjGSetOfNategory C inst N hN) = inst := by
      apply category_ext
      · rfl
      · intro a
        exact HEq.rfl
      · intro a b c f g f' g' hf hg
        cases hf
        cases hg
        exact HEq.rfl
    refine Sigma.ext hCat ?_
    exact nategory_sigma_heq hCat (fun _ _ ↦ rfl)
      (fun _ _ _ _ hn hf ↦ by cases hn; cases hf; rfl)
      (fun _ _ _ _ hf hn ↦ by cases hf; cases hn; exact HEq.rfl)
      (fun _ _ _ _ hn hg ↦ by cases hn; cases hg; exact HEq.rfl)

@[simp]
lemma enrichedDisjGSetEquivActionCompatibleNategory_apply_fst (C : Type u)
    (ℰ : EnrichedCategory (DisjGSet.{v}) C) :
    (enrichedDisjGSetEquivActionCompatibleNategory C ℰ).1 = @categoryOfEnrichedDisjGSet C ℰ :=
  rfl

@[simp]
lemma enrichedDisjGSetEquivActionCompatibleNategory_apply_snd_coe (C : Type u)
    (ℰ : EnrichedCategory (DisjGSet.{v}) C) :
    ((enrichedDisjGSetEquivActionCompatibleNategory C ℰ).2).1 =
      @nategoryOfEnrichedDisjGSet C ℰ :=
  rfl

@[simp]
lemma enrichedDisjGSetEquivActionCompatibleNategory_symm_apply (C : Type u)
    (p : Σ (inst : Category.{v} C), { N : @Nategory C inst // N.IsActionCompatible }) :
    (enrichedDisjGSetEquivActionCompatibleNategory C).symm p =
      @enrichedDisjGSetOfNategory C p.1 p.2.1 p.2.2 :=
  rfl

end Equivalence

section Witnesses

private lemma isActionCompatible_of_heq {C : Type u} {𝒞₁ 𝒞₂ : Category.{v} C}
    (hcat : 𝒞₁ = 𝒞₂) {N₁ : @Nategory C 𝒞₁} {N₂ : @Nategory C 𝒞₂}
    (hEq : HEq N₁ N₂) (hAct : @Nategory.IsActionCompatible C 𝒞₁ N₁) :
    @Nategory.IsActionCompatible C 𝒞₂ N₂ := by
  subst hcat
  cases eq_of_heq hEq
  exact hAct

variable (C : Type u) [𝒞 : Category.{v} C]

/-- Whenever `C` is nonempty, the weak powerset nategory `Nategory.weak C` cannot be obtained as
the nategory induced by any `DisjGSet`-enriched category over `C` (with the same underlying
category structure). -/
theorem weak_ne_nategoryOfEnrichedDisjGSet [Nonempty C]
    (ℰ : EnrichedCategory (DisjGSet.{v}) C)
    (hcat : @categoryOfEnrichedDisjGSet C ℰ = 𝒞) :
    ¬ HEq (@nategoryOfEnrichedDisjGSet C ℰ) (weak C) := by
  intro hEq
  exact not_isActionCompatible_weak C
    (isActionCompatible_of_heq hcat hEq (@isActionCompatible_nategoryOfEnrichedDisjGSet C ℰ))

/-- Not every nategory over a nonempty category `C` can be realized from a `DisjGSet`-enriched
category with the same underlying category `C`. -/
theorem exists_nategory_not_from_enrichedDisjGSet [Nonempty C] :
    ∃ (N : Nategory C),
      ∀ (ℰ : EnrichedCategory (DisjGSet.{v}) C),
        @categoryOfEnrichedDisjGSet C ℰ = 𝒞 →
        ¬ HEq (@nategoryOfEnrichedDisjGSet C ℰ) N :=
  ⟨weak C, fun ℰ hcat ↦ weak_ne_nategoryOfEnrichedDisjGSet C ℰ hcat⟩

/-- Concrete positive lift: the powerset nategory `Nategory.powerset C` lifts to a genuine
`DisjGSet`-enriched category over `C`. -/
@[instance_reducible]
noncomputable def enrichedDisjGSetOfPowerset : EnrichedCategory (DisjGSet.{v}) C :=
  enrichedDisjGSetOfNategory (powerset C) (isActionCompatible_powerset C)

/-- Concrete positive lift: the singleton nategory `Nategory.singleton C` lifts to a genuine
`DisjGSet`-enriched category over `C`. -/
@[instance_reducible]
def enrichedDisjGSetOfSingleton : EnrichedCategory (DisjGSet.{v}) C :=
  enrichedDisjGSetOfNategory (singleton C) (isActionCompatible_singleton C)

/-- On the flat mountain `h = 0` with `σ = [-1, 1]`, the extended integer lower-bound nategory
`Berg.bergIntNategory` cannot be obtained from any
`DisjGSet`-enriched category with the same underlying category `Berg`, because floored subtraction
violates `compat-comp2`. -/
theorem bergIntNategory_flat_ne_nategoryOfEnrichedDisjGSet
    (ℰ : EnrichedCategory (DisjGSet.{0}) (Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1))
    (hcat : @categoryOfEnrichedDisjGSet.{0, 0} _ ℰ = Berg.instCategory _ _ _) :
    ¬ HEq (@nategoryOfEnrichedDisjGSet.{0, 0} _ ℰ)
      (Berg.bergIntNategory (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) := by
  intro hEq
  exact Berg.not_isActionCompatible_bergIntNategory_flat
    (isActionCompatible_of_heq hcat hEq (@isActionCompatible_nategoryOfEnrichedDisjGSet.{0, 0} _ ℰ))

/-- Concrete positive lift: the non-negative extended real lower-bound nategory
`Berg.bergNonnegNategory` lifts to a `DisjGSet`-enriched category on `Berg`. -/
@[instance_reducible]
noncomputable def enrichedDisjGSetOfBergNonneg (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    EnrichedCategory (DisjGSet.{0}) (Berg h σL σU) :=
  enrichedDisjGSetOfNategory (Berg.bergNonnegNategory h σL σU)
    (Berg.isActionCompatible_bergNonnegNategory h σL σU)

/-- Concrete positive lift: the extended real lower-bound nategory `Berg.bergRealNategory` lifts
to a `DisjGSet`-enriched category on `Berg`. -/
@[instance_reducible]
noncomputable def enrichedDisjGSetOfBergReal (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    EnrichedCategory (DisjGSet.{0}) (Berg h σL σU) :=
  enrichedDisjGSetOfNategory (Berg.bergRealNategory h σL σU)
    (Berg.isActionCompatible_bergRealNategory h σL σU)

/-- Concrete positive lift: the design-problems nategory `DesignProblems.dpNategory` lifts to a
`DisjGSet`-enriched category on `DesignProblems.DP`. -/
@[instance_reducible]
noncomputable def enrichedDisjGSetOfDP :
    EnrichedCategory (DisjGSet.{u}) (DesignProblems.DP.{u}) :=
  enrichedDisjGSetOfNategory DesignProblems.dpNategory
    DesignProblems.isActionCompatible_dpNategory

end Witnesses

end Papers.arxiv_2207_13589.Nategory
