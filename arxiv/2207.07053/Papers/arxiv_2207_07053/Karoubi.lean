module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Papers.arxiv_2207_07053.KleeneFixedPoint

/-!
# The Karoubi Envelope and Canonical-Embedding Equivalence

This module formalizes Remark 4.2 (`main.tex:854-869`) together with the Karoubi-envelope and
canonical-embedding constructions (Appendices A and B of the preprint) for Arthur Azevedo de
Amorim, *"On Pitts' Relational Properties of Domains"* (`arXiv:2207.07053`), building directly on
Mathlib's `CategoryTheory.Idempotents.Karoubi`:

- `IdempotentSplitting` and uniqueness of splittings up to unique isomorphism
  (`splitting_unique_iso`).
- `HasChosenSplittings`, the canonical splitting structure on `Karoubi C`, the strict universal
  property `karoubiLift` / `karoubi_free_splitting`, and recall of Mathlib's categorical
  equivalence `CategoryTheory.Idempotents.karoubiUniversal`.
- `CpoCategory (Karoubi C)`, `CpoFunctor` preservation by `karoubiLift`, `PointedObj` inheritance,
  and `PointedCpoCategory (Karoubi C)`.
- `karoubiRelationalStructure ℛ : RelationalStructure (Karoubi C)` with fiber
  `KaroubiRel ℛ P = { R ∈ ℛ_{P.X} | P.p* R = R }`, admissibility preservation, and the categorical
  equivalence `karoubiRelEquivalence : RelCat (karoubiRelationalStructure ℛ) ≌ Karoubi (RelCat ℛ)`
  commuting with projections to `Karoubi C`.
- Equivalence of preorders between `CanonicalEmb D` and `CEmbOver D`, and between
  `CanonicalRelEmb ℛ D` and `RelEmbOver ℛ D`, whenever idempotents split (in particular in
  `Karoubi C`).
-/

public section

universe u v u' v' w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### Splittings of Idempotents and Universal Property of `Karoubi` -/

section IdempotentSplittings

/-- A splitting of an idempotent `p : X ⟶ X` is a factorization `p = r ≫ s` through an object
`im` with `s ≫ r = 𝟙 im` (in mathematical composition order, `s ∘ r = p` and `r ∘ s = 1`). -/
structure IdempotentSplitting {C : Type u} [Category.{v} C] {X : C} (p : X ⟶ X) where
  /-- The image object `im(p)`. -/
  im : C
  /-- The retraction `r : X ⟶ im(p)`. -/
  r : X ⟶ im
  /-- The section `s : im(p) ⟶ X`. -/
  s : im ⟶ X
  /-- Section-retraction identity `s ≫ r = 𝟙 im`. -/
  s_comp_r : s ≫ r = 𝟙 im
  /-- Splitting factorization `r ≫ s = p`. -/
  r_comp_s : r ≫ s = p

/-- Every two splittings of an idempotent `p : X ⟶ X` are canonically isomorphic via a unique
isomorphism commuting with the sections (and automatically with the retractions). -/
theorem splitting_unique_iso {C : Type u} [Category.{v} C] {X : C} {p : X ⟶ X}
    (sp₁ sp₂ : IdempotentSplitting p) :
    ∃! e : sp₁.im ≅ sp₂.im, sp₁.r ≫ e.hom = sp₂.r ∧ e.hom ≫ sp₂.s = sp₁.s := by
  let e : sp₁.im ≅ sp₂.im :=
    { hom := sp₁.s ≫ sp₂.r
      inv := sp₂.s ≫ sp₁.r
      hom_inv_id := by
        calc
          (sp₁.s ≫ sp₂.r) ≫ (sp₂.s ≫ sp₁.r)
              = sp₁.s ≫ (sp₂.r ≫ sp₂.s) ≫ sp₁.r := by simp only [Category.assoc]
          _ = sp₁.s ≫ p ≫ sp₁.r := by rw [sp₂.r_comp_s]
          _ = sp₁.s ≫ (sp₁.r ≫ sp₁.s) ≫ sp₁.r :=
                (congrArg (fun g ↦ sp₁.s ≫ g ≫ sp₁.r) sp₁.r_comp_s).symm
          _ = (sp₁.s ≫ sp₁.r) ≫ (sp₁.s ≫ sp₁.r) := by simp only [Category.assoc]
          _ = 𝟙 sp₁.im := by rw [sp₁.s_comp_r, Category.id_comp]
      inv_hom_id := by
        calc
          (sp₂.s ≫ sp₁.r) ≫ (sp₁.s ≫ sp₂.r)
              = sp₂.s ≫ (sp₁.r ≫ sp₁.s) ≫ sp₂.r := by simp only [Category.assoc]
          _ = sp₂.s ≫ p ≫ sp₂.r := by rw [sp₁.r_comp_s]
          _ = sp₂.s ≫ (sp₂.r ≫ sp₂.s) ≫ sp₂.r :=
                (congrArg (fun g ↦ sp₂.s ≫ g ≫ sp₂.r) sp₂.r_comp_s).symm
          _ = (sp₂.s ≫ sp₂.r) ≫ (sp₂.s ≫ sp₂.r) := by simp only [Category.assoc]
          _ = 𝟙 sp₂.im := by rw [sp₂.s_comp_r, Category.id_comp] }
  refine ⟨e, ⟨?_, ?_⟩, fun e' ⟨_, he's⟩ ↦ ?_⟩
  · calc
      sp₁.r ≫ (sp₁.s ≫ sp₂.r) = (sp₁.r ≫ sp₁.s) ≫ sp₂.r := by rw [Category.assoc]
      _ = p ≫ sp₂.r := by rw [sp₁.r_comp_s]
      _ = (sp₂.r ≫ sp₂.s) ≫ sp₂.r := (congrArg (fun g ↦ g ≫ sp₂.r) sp₂.r_comp_s).symm
      _ = sp₂.r ≫ (sp₂.s ≫ sp₂.r) := by rw [Category.assoc]
      _ = sp₂.r := by rw [sp₂.s_comp_r, Category.comp_id]
  · calc
      (sp₁.s ≫ sp₂.r) ≫ sp₂.s = sp₁.s ≫ (sp₂.r ≫ sp₂.s) := by rw [Category.assoc]
      _ = sp₁.s ≫ p := by rw [sp₂.r_comp_s]
      _ = sp₁.s ≫ (sp₁.r ≫ sp₁.s) := (congrArg (fun g ↦ sp₁.s ≫ g) sp₁.r_comp_s).symm
      _ = (sp₁.s ≫ sp₁.r) ≫ sp₁.s := by rw [Category.assoc]
      _ = sp₁.s := by rw [sp₁.s_comp_r, Category.id_comp]
  · apply Iso.ext
    calc
      e'.hom = e'.hom ≫ 𝟙 sp₂.im := (Category.comp_id _).symm
      _ = e'.hom ≫ (sp₂.s ≫ sp₂.r) := by rw [sp₂.s_comp_r]
      _ = (e'.hom ≫ sp₂.s) ≫ sp₂.r := by rw [Category.assoc]
      _ = sp₁.s ≫ sp₂.r := by rw [he's]

/-- A category equipped with chosen splittings of all idempotents, normalized on identities. -/
class HasChosenSplittings (C : Type u) [Category.{v} C] where
  /-- Chosen splitting of every idempotent `p : X ⟶ X`. -/
  split : ∀ {X : C} (p : X ⟶ X), p ≫ p = p → IdempotentSplitting p
  /-- Identity idempotents split as the identity object. -/
  split_id_im : ∀ X : C, (split (𝟙 X) (Category.id_comp _)).im = X
  /-- Identity retraction is `eqToHom`. -/
  split_id_r : ∀ X : C,
    (split (𝟙 X) (Category.id_comp _)).r = eqToHom (split_id_im X).symm
  /-- Identity section is `eqToHom`. -/
  split_id_s : ∀ X : C,
    (split (𝟙 X) (Category.id_comp _)).s = eqToHom (split_id_im X)

/-- Every category with chosen splittings is idempotent complete in Mathlib's sense. -/
theorem isIdempotentComplete_of_hasChosenSplittings (C : Type u) [Category.{v} C]
    [HasChosenSplittings C] : IsIdempotentComplete C := by
  refine ⟨fun X p hp ↦ ?_⟩
  let sp := HasChosenSplittings.split p hp
  exact ⟨sp.im, sp.s, sp.r, sp.s_comp_r, sp.r_comp_s⟩

/-- The Karoubi envelope `Karoubi C` carries canonical chosen splittings. -/
instance instHasChosenSplittingsKaroubi (C : Type u) [Category.{v} C] :
    HasChosenSplittings (Karoubi C) where
  split {P} f hf :=
    have hf_idem : f.f ≫ f.f = f.f := congrArg Karoubi.Hom.f hf
    let Q : Karoubi C := ⟨P.X, f.f, hf_idem⟩
    { im := Q
      r :=
        { f := f.f
          comm := by
            change P.p ≫ f.f ≫ f.f = f.f
            rw [hf_idem, Karoubi.p_comp] }
      s :=
        { f := f.f
          comm := by
            change f.f ≫ f.f ≫ P.p = f.f
            rw [Karoubi.comp_p, hf_idem] }
      s_comp_r := Karoubi.hom_ext _ _ hf_idem
      r_comp_s := Karoubi.hom_ext _ _ hf_idem }
  split_id_im _ := rfl
  split_id_r _ := rfl
  split_id_s _ := rfl

/-- Given a functor `F : C ⥤ D` into a category `D` with chosen splittings, the canonical lift
`karoubiLift F : Karoubi C ⥤ D` sends `(X, p)` to `im(F(p))` and `f : (X, p) ⟶ (Y, q)` to
`s_{Fp} ≫ F.map f.f ≫ r_{Fq}`. -/
@[expose]
def karoubiLift {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasChosenSplittings D] (F : C ⥤ D) : Karoubi C ⥤ D where
  obj P := (HasChosenSplittings.split (F.map P.p) (by rw [← F.map_comp, P.idem])).im
  map {P Q} f :=
    (HasChosenSplittings.split (F.map P.p) (by rw [← F.map_comp, P.idem])).s ≫
      F.map f.f ≫
      (HasChosenSplittings.split (F.map Q.p) (by rw [← F.map_comp, Q.idem])).r
  map_id P := by
    let sp := HasChosenSplittings.split (F.map P.p) (by rw [← F.map_comp, P.idem])
    change sp.s ≫ F.map P.p ≫ sp.r = 𝟙 sp.im
    have h1 : sp.s ≫ F.map P.p ≫ sp.r = sp.s ≫ (sp.r ≫ sp.s) ≫ sp.r :=
      (congrArg (fun g ↦ sp.s ≫ g ≫ sp.r) sp.r_comp_s).symm
    rw [h1, ← Category.assoc sp.s, ← Category.assoc sp.s, sp.s_comp_r, Category.id_comp,
      sp.s_comp_r]
  map_comp {P Q R} f g := by
    let spP := HasChosenSplittings.split (F.map P.p) (by rw [← F.map_comp, P.idem])
    let spQ := HasChosenSplittings.split (F.map Q.p) (by rw [← F.map_comp, Q.idem])
    let spR := HasChosenSplittings.split (F.map R.p) (by rw [← F.map_comp, R.idem])
    change spP.s ≫ F.map (f.f ≫ g.f) ≫ spR.r =
      (spP.s ≫ F.map f.f ≫ spQ.r) ≫ (spQ.s ≫ F.map g.f ≫ spR.r)
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc spQ.r, spQ.r_comp_s, ← Category.assoc, ← F.map_comp, Karoubi.comp_p,
      ← Category.assoc, ← F.map_comp]

/-- `karoubiLift F` extends `F` strictly along `toKaroubi C`. -/
theorem toKaroubi_comp_karoubiLift {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasChosenSplittings D] (F : C ⥤ D) :
    toKaroubi C ⋙ karoubiLift F = F := by
  have him_id : ∀ {A : D} (p : A ⟶ A) (hp : p ≫ p = p), p = 𝟙 A →
      (HasChosenSplittings.split p hp).im = A := by
    rintro A _ _ rfl
    exact HasChosenSplittings.split_id_im A
  have hmap_id : ∀ {A B : D} (p : A ⟶ A) (hp : p ≫ p = p) (hp_id : p = 𝟙 A)
      (q : B ⟶ B) (hq : q ≫ q = q) (hq_id : q = 𝟙 B) (g : A ⟶ B),
      (HasChosenSplittings.split p hp).s ≫ g ≫ (HasChosenSplittings.split q hq).r =
        eqToHom (him_id p hp hp_id) ≫ g ≫ eqToHom (him_id q hq hq_id).symm := by
    rintro A B _ _ rfl _ _ rfl g
    rw [HasChosenSplittings.split_id_s, HasChosenSplittings.split_id_r]
  refine CategoryTheory.Functor.ext (fun X ↦ him_id _ _ (F.map_id X)) fun {X Y} f ↦ ?_
  exact hmap_id _ _ (F.map_id X) _ _ (F.map_id Y) (F.map f)

/-- A functor `G : C ⥤ D` between categories with chosen splittings strictly preserves chosen
splittings when it sends each chosen splitting of `p` to the chosen splitting of `G.map p`. -/
structure PreservesChosenSplittings {C : Type u} [Category.{v} C] [HasChosenSplittings C]
    {D : Type u'} [Category.{v'} D] [HasChosenSplittings D] (G : C ⥤ D) : Prop where
  /-- Image preservation on objects. -/
  map_im : ∀ {X : C} (p : X ⟶ X) (hp : p ≫ p = p),
    G.obj (HasChosenSplittings.split p hp).im =
      (HasChosenSplittings.split (G.map p) (by rw [← G.map_comp, hp])).im
  /-- Retraction preservation. -/
  map_r : ∀ {X : C} (p : X ⟶ X) (hp : p ≫ p = p),
    G.map (HasChosenSplittings.split p hp).r ≫ eqToHom (map_im p hp) =
      (HasChosenSplittings.split (G.map p) (by rw [← G.map_comp, hp])).r
  /-- Section preservation. -/
  map_s : ∀ {X : C} (p : X ⟶ X) (hp : p ≫ p = p),
    eqToHom (map_im p hp).symm ≫ G.map (HasChosenSplittings.split p hp).s =
      (HasChosenSplittings.split (G.map p) (by rw [← G.map_comp, hp])).s

/-- `karoubiLift F` extends `F` along `toKaroubi C` and is the unique functor `Karoubi C ⥤ D`
extending `F` that preserves chosen splittings. -/
theorem karoubi_free_splitting {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasChosenSplittings D] (F : C ⥤ D) :
    (toKaroubi C ⋙ karoubiLift F = F) ∧
      ∀ G : Karoubi C ⥤ D, PreservesChosenSplittings G → toKaroubi C ⋙ G = F →
        G = karoubiLift F := by
  refine ⟨toKaroubi_comp_karoubiLift F, fun G hG hGF ↦ ?_⟩
  cases hGF
  have hobj_eq : ∀ P : Karoubi C, G.obj P = (karoubiLift (toKaroubi C ⋙ G)).obj P := by
    intro P
    have hp : ((toKaroubi C).map P.p) ≫ ((toKaroubi C).map P.p) = (toKaroubi C).map P.p := by
      rw [← (toKaroubi C).map_comp, P.idem]
    exact hG.map_im ((toKaroubi C).map P.p) hp
  refine CategoryTheory.Functor.ext hobj_eq fun {P Q} f ↦ ?_
  have hpP : ((toKaroubi C).map P.p) ≫ ((toKaroubi C).map P.p) = (toKaroubi C).map P.p := by
    rw [← (toKaroubi C).map_comp, P.idem]
  have hpQ : ((toKaroubi C).map Q.p) ≫ ((toKaroubi C).map Q.p) = (toKaroubi C).map Q.p := by
    rw [← (toKaroubi C).map_comp, Q.idem]
  have hf_factor : f =
      (HasChosenSplittings.split ((toKaroubi C).map P.p) hpP).s ≫
        (toKaroubi C).map f.f ≫
        (HasChosenSplittings.split ((toKaroubi C).map Q.p) hpQ).r := by
    apply Karoubi.hom_ext
    change f.f = P.p ≫ f.f ≫ Q.p
    exact f.comm.symm
  have hs : eqToHom (hobj_eq P).symm ≫
      G.map (HasChosenSplittings.split ((toKaroubi C).map P.p) hpP).s =
      (HasChosenSplittings.split ((toKaroubi C ⋙ G).map P.p)
        (by rw [← Functor.map_comp, P.idem])).s :=
    hG.map_s ((toKaroubi C).map P.p) hpP
  have hr : G.map (HasChosenSplittings.split ((toKaroubi C).map Q.p) hpQ).r ≫
      eqToHom (hobj_eq Q) =
      (HasChosenSplittings.split ((toKaroubi C ⋙ G).map Q.p)
        (by rw [← Functor.map_comp, Q.idem])).r :=
    hG.map_r ((toKaroubi C).map Q.p) hpQ
  calc
    G.map f
        = G.map (HasChosenSplittings.split ((toKaroubi C).map P.p) hpP).s ≫
            G.map ((toKaroubi C).map f.f) ≫
            G.map (HasChosenSplittings.split ((toKaroubi C).map Q.p) hpQ).r := by
          conv_lhs => rw [hf_factor, G.map_comp, G.map_comp]
    _ = eqToHom (hobj_eq P) ≫
          (eqToHom (hobj_eq P).symm ≫
            G.map (HasChosenSplittings.split ((toKaroubi C).map P.p) hpP).s) ≫
          ((toKaroubi C ⋙ G).map f.f) ≫
          (G.map (HasChosenSplittings.split ((toKaroubi C).map Q.p) hpQ).r ≫
            eqToHom (hobj_eq Q)) ≫
          eqToHom (hobj_eq Q).symm := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
            eqToHom_trans_assoc, Category.id_comp]
          rfl
    _ = eqToHom (hobj_eq P) ≫ (karoubiLift (toKaroubi C ⋙ G)).map f ≫
          eqToHom (hobj_eq Q).symm := by
          rw [hs, hr]
          dsimp only [karoubiLift]
          simp only [Category.assoc]

/-- Recall of Mathlib's categorical universal property of the Karoubi envelope:
for any idempotent-complete category `D`, restriction along `toKaroubi C` is an equivalence
`(C ⥤ D) ≌ (Karoubi C ⥤ D)`. -/
noncomputable abbrev karoubiUniversalEquiv (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [IsIdempotentComplete D] :
    (C ⥤ D) ≌ (Karoubi C ⥤ D) :=
  karoubiUniversal C D

end IdempotentSplittings

/-! ### CPO-Category and Pointed CPO-Category Structure on `Karoubi C` -/

section KaroubiCpo

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- Auxiliary `ω`-CPO structure on morphisms `P ⟶ Q` in `Karoubi C`, inherited from `P.X ⟶ Q.X`. -/
@[expose, instance_reducible]
def karoubiHomCpo (P Q : Karoubi C) : OmegaCompletePartialOrder (P ⟶ Q) :=
  let _ : PartialOrder (P ⟶ Q) :=
    PartialOrder.lift Karoubi.Hom.f (fun _ _ h ↦ Karoubi.hom_ext _ _ h)
  OmegaCompletePartialOrder.lift
    ⟨Karoubi.Hom.f, fun _ _ h ↦ h⟩
    (fun c ↦
      { f := ωSup (c.map ⟨Karoubi.Hom.f, fun _ _ h ↦ h⟩)
        comm := by
          rw [ωSup_comp, comp_ωSup]
          congr 1
          ext n
          exact (c n).comm })
    (fun _ _ h ↦ h)
    (fun _ ↦ rfl)

/-- The Karoubi envelope `Karoubi C` of a `CPO`-category is a `CPO`-category, with morphism order
and chain suprema inherited from `C` (`main.tex:866-868`, `1059-1067`). -/
instance instCpoCategoryKaroubi :
    CpoCategory (Karoubi C) where
  homCpo P Q := karoubiHomCpo P Q
  comp_continuous := fun {P Q R} ↦ by
    let _ := karoubiHomCpo P Q
    let _ := karoubiHomCpo Q R
    let _ := karoubiHomCpo P R
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro p q hpq
      exact comp_le_comp hpq.1 hpq.2
    · intro c
      apply Karoubi.hom_ext
      change ωSup (c.map ⟨fun x ↦ x.1.f, fun _ _ h ↦ h.1⟩) ≫
          ωSup (c.map ⟨fun x ↦ x.2.f, fun _ _ h ↦ h.2⟩) =
        ωSup (c.map ⟨fun x ↦ x.1.f ≫ x.2.f, fun _ _ h ↦ comp_le_comp h.1 h.2⟩)
      rw [ωSup_comp_ωSup]
      rfl

/-- Characterization of `f ≤ g` in `Karoubi C`. -/
theorem karoubi_le_iff {P Q : Karoubi C} {f g : P ⟶ Q} :
    f ≤ g ↔ f.f ≤ g.f :=
  Iff.rfl

/-- Evaluation of `(ωSup c).f` in `Karoubi C`. -/
@[simp]
theorem karoubi_ωSup_f {P Q : Karoubi C} (c : Chain (P ⟶ Q)) :
    (ωSup c).f = ωSup (c.map ⟨Karoubi.Hom.f, fun _ _ h ↦ h⟩) :=
  rfl

/-- `toKaroubi C` is a `CPO`-functor. -/
instance instCpoFunctorToKaroubi :
    CpoFunctor (toKaroubi C) where
  map_continuous := fun {_ _} ↦
    ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h ↦ h, fun _ ↦ Karoubi.hom_ext _ _ rfl⟩

/-- If `F : C ⥤ D` is a `CPO`-functor into a `CPO`-category with chosen splittings, then
`karoubiLift F : Karoubi C ⥤ D` is also a `CPO`-functor (`main.tex:1062-1066`). -/
instance instCpoFunctorKaroubiLift {D : Type u'} [Category.{v'} D] [CpoCategory D]
    [HasChosenSplittings D] (F : C ⥤ D) [CpoFunctor F] :
    CpoFunctor (karoubiLift F) where
  map_continuous := fun {P Q} ↦ by
    let spP := HasChosenSplittings.split (F.map P.p) (by rw [← F.map_comp, P.idem])
    let spQ := HasChosenSplittings.split (F.map Q.p) (by rw [← F.map_comp, Q.idem])
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro f g hfg
      exact comp_le_comp le_rfl (comp_le_comp (CpoFunctor.map_le_map F hfg) le_rfl)
    · intro c
      change spP.s ≫ F.map (ωSup (c.map ⟨Karoubi.Hom.f, fun _ _ h ↦ h⟩)) ≫ spQ.r =
        ωSup (c.map _)
      rw [(CpoFunctor.map_ωScottContinuous F).map_ωSup, ωSup_comp, comp_ωSup]
      rfl

/-- If `P.X` is pointed in `C`, then `P` is pointed in `Karoubi C` (`main.tex:1069-1090`), with
least morphism `⊥ ≫ P.p` (in mathematical notation, `p ∘ ⊥`). -/
instance instPointedObjKaroubi (P : Karoubi C) [PointedObj P.X] : PointedObj P where
  homBot Q :=
    { bot :=
        { f := (⊥ : Q.X ⟶ P.X) ≫ P.p
          comm := by
            rw [Category.assoc, P.idem, ← Category.assoc, comp_bot_eq] }
      bot_le := fun g ↦ by
        change (⊥ : Q.X ⟶ P.X) ≫ P.p ≤ g.f
        calc
          (⊥ : Q.X ⟶ P.X) ≫ P.p ≤ g.f ≫ P.p := comp_le_comp bot_le le_rfl
          _ = g.f := Karoubi.comp_p g }
  comp_bot {W Q} g := by
    apply Karoubi.hom_ext
    change g.f ≫ ((⊥ : Q.X ⟶ P.X) ≫ P.p) = (⊥ : W.X ⟶ P.X) ≫ P.p
    rw [← Category.assoc, comp_bot_eq]

/-- The underlying morphism of `⊥ : Q ⟶ P` in `Karoubi C` is `⊥ ≫ P.p`. -/
@[simp]
theorem karoubi_bot_f {Q P : Karoubi C} [PointedObj P.X] :
    (⊥ : Q ⟶ P).f = (⊥ : Q.X ⟶ P.X) ≫ P.p :=
  rfl

end KaroubiCpo

section KaroubiPointed

/-- The image `(toKaroubi C).obj (⊤_ C)` of the terminal object is terminal in `Karoubi C`. -/
noncomputable def isTerminalKaroubiTerminal (C : Type u) [Category.{v} C] [HasTerminal C] :
    IsTerminal ((toKaroubi C).obj (⊤_ C)) :=
  IsTerminal.ofUniqueHom
    (fun P ↦
      { f := terminal.from P.X
        comm := terminal.hom_ext _ _ })
    (fun _ _ ↦ Karoubi.hom_ext _ _ (terminal.hom_ext _ _))

/-- `Karoubi C` has a terminal object whenever `C` does (non-instance helper to avoid orphan
instances on Mathlib types). -/
theorem hasTerminalKaroubi (C : Type u) [Category.{v} C] [HasTerminal C] :
    HasTerminal (Karoubi C) :=
  (isTerminalKaroubiTerminal C).hasTerminal

/-- The Karoubi envelope of a pointed `CPO`-category is a pointed `CPO`-category
(`main.tex:866-868`). -/
noncomputable instance instPointedCpoCategoryKaroubi (C : Type u) [Category.{v} C]
    [PointedCpoCategory C] : PointedCpoCategory (Karoubi C) where
  toCpoCategory := instCpoCategoryKaroubi
  has_limit F := (hasTerminalKaroubi C).has_limit F
  pointedObj P := instPointedObjKaroubi P

end KaroubiPointed

/-! ### Relational Structures on the Karoubi Envelope (`main.tex:866-868`, `1092-1115`) -/

section KaroubiRelationalStructure

variable {C : Type u} [Category.{v} C] (ℛ : RelationalStructure.{u, v, w} C)

/-- The fiber of the lifted relational structure `karoubiRelationalStructure ℛ` over an object
`P = (X, p) : Karoubi C`: relations `R ∈ ℛ_X` fixed by `p*` (`p* R = R`). -/
@[ext]
structure KaroubiRel (P : Karoubi C) where
  /-- The underlying relation in `ℛ_{P.X}`. -/
  val : ℛ.obj (Opposite.op P.X)
  /-- Fixed-point condition `P.p* val = val`. -/
  fixed : pullbackHom ℛ P.p val = val

namespace KaroubiRel

instance instPartialOrder (P : Karoubi C) : PartialOrder (KaroubiRel ℛ P) :=
  PartialOrder.lift KaroubiRel.val (fun _ _ h ↦ KaroubiRel.ext h)

instance instInfSet (P : Karoubi C) : InfSet (KaroubiRel ℛ P) where
  sInf S :=
    { val := sInf (KaroubiRel.val '' S)
      fixed := by
        rw [pullbackHom_sInf]
        congr 1
        ext r
        constructor
        · rintro ⟨x, ⟨R, hRS, rfl⟩, rfl⟩
          exact ⟨R, hRS, R.fixed.symm⟩
        · rintro ⟨R, hRS, rfl⟩
          exact ⟨R.val, ⟨R, hRS, rfl⟩, R.fixed⟩ }

/-- `sInf` in `KaroubiRel ℛ P` has underlying relation `sInf (KaroubiRel.val '' S)`. -/
@[simp]
theorem val_sInf {P : Karoubi C} (S : Set (KaroubiRel ℛ P)) :
    (sInf S).val = sInf (KaroubiRel.val '' S) :=
  rfl

/-- `CompleteLattice` structure on `KaroubiRel ℛ P`, with infima computed in `ℛ_{P.X}`. -/
noncomputable instance instCompleteLattice (P : Karoubi C) :
    CompleteLattice (KaroubiRel ℛ P) :=
  completeLatticeOfInf (KaroubiRel ℛ P) fun S ↦
    ⟨fun R hRS ↦ sInf_le ⟨R, hRS, rfl⟩, fun B hB ↦ by
      change B.val ≤ sInf (KaroubiRel.val '' S)
      refine le_sInf ?_
      rintro _ ⟨R, hRS, rfl⟩
      exact hB hRS⟩

end KaroubiRel

/-- The canonical relational structure `hatR : (Karoubi C)ᵒᵖ ⥤ CLatInf` extending `ℛ` to the
Karoubi envelope (`main.tex:866-868`, `1092-1115`). -/
@[expose]
noncomputable def karoubiRelationalStructure : RelationalStructure.{max u v, v, w} (Karoubi C) where
  obj P := CLatInf.of (KaroubiRel ℛ P.unop)
  map {Q P} f :=
    { toFun := fun S ↦
        { val := pullbackHom ℛ f.unop.f S.val
          fixed := by
            rw [← pullbackHom_comp, Karoubi.p_comp] }
      map_sInf' := fun T ↦ by
        apply KaroubiRel.ext
        change pullbackHom ℛ f.unop.f (sInf (KaroubiRel.val '' T)) =
          sInf (KaroubiRel.val '' ((fun S : KaroubiRel ℛ Q.unop ↦
            ({ val := pullbackHom ℛ f.unop.f S.val, fixed := _ } : KaroubiRel ℛ P.unop)) '' T))
        rw [pullbackHom_sInf]
        congr 1
        ext r
        constructor
        · rintro ⟨x, ⟨S, hST, rfl⟩, rfl⟩
          exact ⟨⟨pullbackHom ℛ f.unop.f S.val, by rw [← pullbackHom_comp, Karoubi.p_comp]⟩,
            ⟨S, hST, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨S, hST, rfl⟩, rfl⟩
          exact ⟨S.val, ⟨S, hST, rfl⟩, rfl⟩ }
  map_id P := by
    ext S
    exact S.fixed
  map_comp {R Q P} g f := by
    ext S
    exact pullbackHom_comp ℛ f.unop.f g.unop.f S.val

/-- Evaluation of `pullbackHom` for `karoubiRelationalStructure ℛ`. -/
theorem karoubiRelationalStructure_pullback_val {P Q : Karoubi C} (f : P ⟶ Q)
    (S : (karoubiRelationalStructure ℛ).obj (Opposite.op Q)) :
    (pullbackHom (karoubiRelationalStructure ℛ) f S).val = pullbackHom ℛ f.f S.val := by
  rw [pullbackHom_apply]
  rfl

/-- Characterization of `IsRelHom` for `karoubiRelationalStructure ℛ`. -/
theorem isRelHom_karoubi_iff {P Q : Karoubi C} (f : P ⟶ Q)
    (R : (karoubiRelationalStructure ℛ).obj (Opposite.op P))
    (S : (karoubiRelationalStructure ℛ).obj (Opposite.op Q)) :
    IsRelHom (karoubiRelationalStructure ℛ) f R S ↔ IsRelHom ℛ f.f R.val S.val := by
  rw [isRelHom_iff, isRelHom_iff]
  change R.val ≤ (pullbackHom (karoubiRelationalStructure ℛ) f S).val ↔
    R.val ≤ pullbackHom ℛ f.f S.val
  rw [karoubiRelationalStructure_pullback_val]

/-- If `ℛ` is an admissible relational structure on a pointed `CPO`-category `C`, then
`karoubiRelationalStructure ℛ` is an admissible relational structure on `Karoubi C`
(`main.tex:866-868`). -/
instance instIsAdmissibleKaroubiRelationalStructure [PointedCpoCategory C] [IsAdmissible ℛ] :
    IsAdmissible (karoubiRelationalStructure ℛ) where
  admissible {Q} S := by
    rw [isAdmissibleRel_iff]
    refine ⟨fun {P} R ↦ ?_, fun {P} R c hc ↦ ?_⟩
    · rw [isRelHom_karoubi_iff, karoubi_bot_f, isRelHom_iff, pullbackHom_comp, S.fixed,
        pullbackHom_bot]
      exact le_top
    · rw [isRelHom_karoubi_iff, karoubi_ωSup_f]
      exact isRelHom_ωSup ℛ (c.map ⟨Karoubi.Hom.f, fun _ _ h ↦ h⟩)
        fun n ↦ (isRelHom_karoubi_iff ℛ (c n) R S).1 (hc n)

/-- Functor `RelCat (karoubiRelationalStructure ℛ) ⥤ Karoubi (RelCat ℛ)`. -/
@[expose]
noncomputable def relKaroubiToKaroubiRel :
    RelCat (karoubiRelationalStructure ℛ) ⥤ Karoubi (RelCat ℛ) where
  obj X :=
    { X := ⟨X.obj.X, X.rel.val⟩
      p := ⟨X.obj.p, (isRelHom_iff ℛ).2 (le_of_eq X.rel.fixed.symm)⟩
      idem := RelHom.ext X.obj.idem }
  map f :=
    { f := ⟨f.hom.f, (isRelHom_karoubi_iff ℛ f.hom _ _).1 f.isRel⟩
      comm := RelHom.ext f.hom.comm }
  map_id _ := Karoubi.hom_ext _ _ (RelHom.ext rfl)
  map_comp _ _ := Karoubi.hom_ext _ _ (RelHom.ext rfl)

/-- Inverse functor `Karoubi (RelCat ℛ) ⥤ RelCat (karoubiRelationalStructure ℛ)` sending an
idempotent `p : (X, R) ⟶ (X, R)` in `RelCat ℛ` to the fixed relation `p* R` over `(X, p)`. -/
@[expose]
noncomputable def karoubiRelToRelKaroubi :
    Karoubi (RelCat ℛ) ⥤ RelCat (karoubiRelationalStructure ℛ) where
  obj P :=
    { obj := ⟨P.X.obj, P.p.hom, congrArg RelHom.hom P.idem⟩
      rel :=
        { val := pullbackHom ℛ P.p.hom P.X.rel
          fixed := by
            rw [← pullbackHom_comp]
            exact congrArg (fun g ↦ pullbackHom ℛ g P.X.rel) (congrArg RelHom.hom P.idem) } }
  map {P Q} f :=
    { hom := ⟨f.f.hom, congrArg RelHom.hom f.comm⟩
      isRel := by
        rw [isRelHom_karoubi_iff, isRelHom_iff]
        change pullbackHom ℛ P.p.hom P.X.rel ≤
          pullbackHom ℛ f.f.hom (pullbackHom ℛ Q.p.hom Q.X.rel)
        have hf_p : P.p.hom ≫ f.f.hom = f.f.hom := congrArg RelHom.hom (Karoubi.p_comp f)
        have hf_q : f.f.hom ≫ Q.p.hom = f.f.hom := congrArg RelHom.hom (Karoubi.comp_p f)
        rw [← pullbackHom_comp, hf_q, ← hf_p, pullbackHom_comp]
        exact pullbackHom_mono ℛ P.p.hom ((isRelHom_iff ℛ).1 f.f.isRel) }
  map_id _ := RelHom.ext (Karoubi.hom_ext _ _ rfl)
  map_comp _ _ := RelHom.ext (Karoubi.hom_ext _ _ rfl)

/-- Equivalence of categories `RelCat (karoubiRelationalStructure ℛ) ≌ Karoubi (RelCat ℛ)`
(`main.tex:1092-1115`): every idempotent `p : (X, R) ⟶ (X, R)` in `RelCat ℛ` is canonically
isomorphic in `Karoubi (RelCat ℛ)` to `((X, p* R), p)`. -/
noncomputable def karoubiRelEquivalence :
    RelCat (karoubiRelationalStructure ℛ) ≌ Karoubi (RelCat ℛ) where
  functor := relKaroubiToKaroubiRel ℛ
  inverse := karoubiRelToRelKaroubi ℛ
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        { hom :=
            { hom := 𝟙 X.obj
              isRel := by
                let Yrel : (karoubiRelationalStructure ℛ).obj (Opposite.op X.obj) :=
                  ⟨pullbackHom ℛ X.obj.p X.rel.val, by
                    rw [← pullbackHom_comp, X.obj.idem]⟩
                change IsRelHom (karoubiRelationalStructure ℛ) (𝟙 X.obj) X.rel Yrel
                rw [isRelHom_karoubi_iff]
                change IsRelHom ℛ X.obj.p X.rel.val (pullbackHom ℛ X.obj.p X.rel.val)
                rw [isRelHom_iff, ← pullbackHom_comp, X.obj.idem, X.rel.fixed] }
          inv :=
            { hom := 𝟙 X.obj
              isRel := by
                let Yrel : (karoubiRelationalStructure ℛ).obj (Opposite.op X.obj) :=
                  ⟨pullbackHom ℛ X.obj.p X.rel.val, by
                    rw [← pullbackHom_comp, X.obj.idem]⟩
                change IsRelHom (karoubiRelationalStructure ℛ) (𝟙 X.obj) Yrel X.rel
                rw [isRelHom_karoubi_iff]
                change IsRelHom ℛ X.obj.p (pullbackHom ℛ X.obj.p X.rel.val) X.rel.val
                rw [isRelHom_iff] }
          hom_inv_id := RelHom.ext (Category.id_comp _)
          inv_hom_id := RelHom.ext (Category.id_comp _) })
      (fun {X Y} f ↦ RelHom.ext (Karoubi.hom_ext _ _ (by
        change f.hom.f ≫ Y.obj.p = X.obj.p ≫ f.hom.f
        rw [Karoubi.comp_p, Karoubi.p_comp])))
  counitIso :=
    NatIso.ofComponents
      (fun P ↦
        { hom :=
            { f := ⟨P.p.hom, isRelHom_pullback ℛ P.p.hom P.X.rel⟩
              comm := RelHom.ext (by
                have hidem : P.p.hom ≫ P.p.hom = P.p.hom := congrArg RelHom.hom P.idem
                change P.p.hom ≫ P.p.hom ≫ P.p.hom = P.p.hom
                rw [hidem, hidem]) }
          inv :=
            { f :=
                ⟨P.p.hom, by
                  have hidem : P.p.hom ≫ P.p.hom = P.p.hom := congrArg RelHom.hom P.idem
                  change IsRelHom ℛ P.p.hom P.X.rel (pullbackHom ℛ P.p.hom P.X.rel)
                  rw [isRelHom_iff, ← pullbackHom_comp, hidem]
                  exact (isRelHom_iff ℛ).1 P.p.isRel⟩
              comm := RelHom.ext (by
                have hidem : P.p.hom ≫ P.p.hom = P.p.hom := congrArg RelHom.hom P.idem
                change P.p.hom ≫ P.p.hom ≫ P.p.hom = P.p.hom
                rw [hidem, hidem]) }
          hom_inv_id := Karoubi.hom_ext _ _ (RelHom.ext (by
            change P.p.hom ≫ P.p.hom = P.p.hom
            exact congrArg RelHom.hom P.idem))
          inv_hom_id := Karoubi.hom_ext _ _ (RelHom.ext (by
            change P.p.hom ≫ P.p.hom = P.p.hom
            exact congrArg RelHom.hom P.idem)) })
      (fun {P Q} f ↦ Karoubi.hom_ext _ _ (RelHom.ext (by
        have hp : P.p.hom ≫ f.f.hom = f.f.hom := congrArg RelHom.hom (Karoubi.p_comp f)
        have hq : f.f.hom ≫ Q.p.hom = f.f.hom := congrArg RelHom.hom (Karoubi.comp_p f)
        change f.f.hom ≫ Q.p.hom = P.p.hom ≫ f.f.hom
        rw [hp, hq])))
  functor_unitIso_comp X := Karoubi.hom_ext _ _ (RelHom.ext X.obj.idem)

/-- The equivalence `karoubiRelEquivalence` commutes strictly with projections to `Karoubi C`. -/
theorem karoubiRelEquivalence_proj :
    relKaroubiToKaroubiRel ℛ ⋙ (functorExtension₂ (RelCat ℛ) C).obj (relProj ℛ) =
      relProj (karoubiRelationalStructure ℛ) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    apply Karoubi.hom_ext
    change f.hom.f = X.obj.p ≫ f.hom.f ≫ Y.obj.p
    exact f.hom.comm.symm

end KaroubiRelationalStructure

/-! ### Preorder Equivalences for `CanonicalEmb D` and `CanonicalRelEmb ℛ D` -/

section CanonicalEmbEquivalence

variable {C : Type u} [Category.{v} C] [CpoCategory C] [HasChosenSplittings C]

/-- Forward map `i : CanonicalEmb D → CEmbOver D` (`main.tex:1191-1192`), sending a canonical
idempotent `p ∈ \mathcal{E}_D` to the embedding `(s_p, r_p) : im(p) ⟶ D`. -/
@[expose]
def canonicalEmbToOver {D : C} (p : CanonicalEmb D) : CEmbOver D :=
  let sp := HasChosenSplittings.split p.val p.idem
  Over.mk (X := CEmb.mk D) (Y := CEmb.mk sp.im)
    { e := sp.s
      p := sp.r
      e_comp_p := sp.s_comp_r
      p_comp_e := by
        rw [sp.r_comp_s]
        exact p.le_id }

/-- Backward map `j : CEmbOver D → CanonicalEmb D` (`main.tex:1193-1194`), sending an embedding
`f : X ⟶ D` to the canonical idempotent `f.p ≫ f.e` (in math notation, `f^e ∘ f^p`). -/
@[expose]
def overToCanonicalEmb {D : C} (X : CEmbOver D) : CanonicalEmb D where
  val := X.hom.p ≫ X.hom.e
  idem := by
    calc
      (X.hom.p ≫ X.hom.e) ≫ (X.hom.p ≫ X.hom.e)
          = X.hom.p ≫ (X.hom.e ≫ X.hom.p) ≫ X.hom.e := by simp only [Category.assoc]
      _ = X.hom.p ≫ X.hom.e := by rw [X.hom.e_comp_p, Category.id_comp]
  le_id := X.hom.p_comp_e

/-- `canonicalEmbToOver` is monotone (`main.tex:1205-1226`): `p ≤ q` implies a morphism
`canonicalEmbToOver p ⟶ canonicalEmbToOver q` in `CEmbOver D`. -/
def canonicalEmbToOver_map {D : C} {p q : CanonicalEmb D} (hpq : p ≤ q) :
    canonicalEmbToOver p ⟶ canonicalEmbToOver q := by
  let sp := HasChosenSplittings.split p.val p.idem
  let sq := HasChosenSplittings.split q.val q.idem
  have hcomm := (CanonicalEmb.le_iff_comm.1 hpq).2
  have he_comm : (sp.s ≫ sq.r) ≫ sq.s = sp.s := by
    calc
      (sp.s ≫ sq.r) ≫ sq.s = sp.s ≫ (sq.r ≫ sq.s) := by rw [Category.assoc]
      _ = sp.s ≫ q.val := by rw [sq.r_comp_s]
      _ = (sp.s ≫ sp.r) ≫ sp.s ≫ q.val := by rw [sp.s_comp_r, Category.id_comp]
      _ = sp.s ≫ (sp.r ≫ sp.s) ≫ q.val := by simp only [Category.assoc]
      _ = sp.s ≫ (p.val ≫ q.val) := by rw [sp.r_comp_s]
      _ = sp.s ≫ p.val := by rw [← hcomm]
      _ = sp.s ≫ (sp.r ≫ sp.s) := (congrArg (fun g ↦ sp.s ≫ g) sp.r_comp_s).symm
      _ = (sp.s ≫ sp.r) ≫ sp.s := by rw [Category.assoc]
      _ = sp.s := by rw [sp.s_comp_r, Category.id_comp]
  refine Over.homMk
    { e := sp.s ≫ sq.r
      p := sq.s ≫ sp.r
      e_comp_p := by
        calc
          (sp.s ≫ sq.r) ≫ (sq.s ≫ sp.r)
              = ((sp.s ≫ sq.r) ≫ sq.s) ≫ sp.r := by simp only [Category.assoc]
          _ = sp.s ≫ sp.r := by rw [he_comm]
          _ = 𝟙 sp.im := sp.s_comp_r
      p_comp_e := by
        calc
          (sq.s ≫ sp.r) ≫ (sp.s ≫ sq.r)
              = sq.s ≫ (sp.r ≫ sp.s) ≫ sq.r := by simp only [Category.assoc]
          _ = sq.s ≫ p.val ≫ sq.r := by rw [sp.r_comp_s]
          _ ≤ sq.s ≫ 𝟙 D ≫ sq.r := comp_le_comp le_rfl (comp_le_comp p.le_id le_rfl)
          _ = sq.s ≫ sq.r := by rw [Category.id_comp]
          _ = 𝟙 sq.im := sq.s_comp_r }
    (EPPair.ext_e he_comm)

omit [HasChosenSplittings C] in
/-- `overToCanonicalEmb` is monotone (`main.tex:1228-1244`): any morphism `X ⟶ Y` in `CEmbOver D`
implies `overToCanonicalEmb X ≤ overToCanonicalEmb Y`. -/
theorem overToCanonicalEmb_mono {D : C} {X Y : CEmbOver D} (f : X ⟶ Y) :
    overToCanonicalEmb X ≤ overToCanonicalEmb Y := by
  have hfe : f.left.e ≫ Y.hom.e = X.hom.e := congrArg EPPair.e f.w
  have hfp : Y.hom.p ≫ f.left.p = X.hom.p := EPPair.comp_p_eq hfe
  change X.hom.p ≫ X.hom.e =
    (Y.hom.p ≫ Y.hom.e) ≫ (X.hom.p ≫ X.hom.e) ≫ (Y.hom.p ≫ Y.hom.e)
  calc
    X.hom.p ≫ X.hom.e
        = (Y.hom.p ≫ f.left.p) ≫ (f.left.e ≫ Y.hom.e) := by rw [hfp, hfe]
    _ = Y.hom.p ≫ ((𝟙 Y.left.obj ≫ f.left.p) ≫ (f.left.e ≫ 𝟙 Y.left.obj)) ≫ Y.hom.e := by
          simp only [Category.id_comp, Category.comp_id, Category.assoc]
    _ = Y.hom.p ≫ (((Y.hom.e ≫ Y.hom.p) ≫ f.left.p) ≫ (f.left.e ≫ (Y.hom.e ≫ Y.hom.p))) ≫
          Y.hom.e := by rw [Y.hom.e_comp_p]
    _ = (Y.hom.p ≫ Y.hom.e) ≫ ((Y.hom.p ≫ f.left.p) ≫ (f.left.e ≫ Y.hom.e)) ≫
          (Y.hom.p ≫ Y.hom.e) := by simp only [Category.assoc]
    _ = (Y.hom.p ≫ Y.hom.e) ≫ (X.hom.p ≫ X.hom.e) ≫ (Y.hom.p ≫ Y.hom.e) := by rw [hfp, hfe]

/-- Round-trip identity `j(i(p)) = p` (`main.tex:1247`). -/
theorem overToCanonicalEmb_canonicalEmbToOver {D : C} (p : CanonicalEmb D) :
    overToCanonicalEmb (canonicalEmbToOver p) = p := by
  apply CanonicalEmb.ext
  exact (HasChosenSplittings.split p.val p.idem).r_comp_s

/-- Round-trip isomorphism `i(j(X)) ≅ X` in `CEmbOver D` (`main.tex:1248`). -/
def canonicalEmbToOver_overToCanonicalEmb_iso {D : C} (X : CEmbOver D) :
    canonicalEmbToOver (overToCanonicalEmb X) ≅ X := by
  let p := overToCanonicalEmb X
  let sp := HasChosenSplittings.split p.val p.idem
  have h1 : (sp.s ≫ X.hom.p) ≫ X.hom.e = sp.s := by
    calc
      (sp.s ≫ X.hom.p) ≫ X.hom.e = sp.s ≫ p.val := Category.assoc _ _ _
      _ = sp.s ≫ (sp.r ≫ sp.s) := (congrArg (fun g ↦ sp.s ≫ g) sp.r_comp_s).symm
      _ = (sp.s ≫ sp.r) ≫ sp.s := by rw [Category.assoc]
      _ = sp.s := by rw [sp.s_comp_r, Category.id_comp]
  have h2 : (X.hom.e ≫ sp.r) ≫ sp.s = X.hom.e := by
    calc
      (X.hom.e ≫ sp.r) ≫ sp.s = X.hom.e ≫ (sp.r ≫ sp.s) := Category.assoc _ _ _
      _ = X.hom.e ≫ (X.hom.p ≫ X.hom.e) := by rw [sp.r_comp_s]; rfl
      _ = (X.hom.e ≫ X.hom.p) ≫ X.hom.e := by rw [Category.assoc]
      _ = X.hom.e := by rw [X.hom.e_comp_p, Category.id_comp]
  let homEP : EPPair sp.im X.left.obj :=
    { e := sp.s ≫ X.hom.p
      p := X.hom.e ≫ sp.r
      e_comp_p := by
        calc
          (sp.s ≫ X.hom.p) ≫ (X.hom.e ≫ sp.r)
              = ((sp.s ≫ X.hom.p) ≫ X.hom.e) ≫ sp.r := by simp only [Category.assoc]
          _ = sp.s ≫ sp.r := by rw [h1]
          _ = 𝟙 sp.im := sp.s_comp_r
      p_comp_e := by
        have heq : (X.hom.e ≫ sp.r) ≫ (sp.s ≫ X.hom.p) = 𝟙 X.left.obj := by
          calc
            (X.hom.e ≫ sp.r) ≫ (sp.s ≫ X.hom.p)
                = ((X.hom.e ≫ sp.r) ≫ sp.s) ≫ X.hom.p := by simp only [Category.assoc]
            _ = X.hom.e ≫ X.hom.p := by rw [h2]
            _ = 𝟙 X.left.obj := X.hom.e_comp_p
        exact le_of_eq heq }
  let invEP : EPPair X.left.obj sp.im :=
    { e := X.hom.e ≫ sp.r
      p := sp.s ≫ X.hom.p
      e_comp_p := by
        calc
          (X.hom.e ≫ sp.r) ≫ (sp.s ≫ X.hom.p)
              = ((X.hom.e ≫ sp.r) ≫ sp.s) ≫ X.hom.p := by simp only [Category.assoc]
          _ = X.hom.e ≫ X.hom.p := by rw [h2]
          _ = 𝟙 X.left.obj := X.hom.e_comp_p
      p_comp_e := by
        have heq : (sp.s ≫ X.hom.p) ≫ (X.hom.e ≫ sp.r) = 𝟙 sp.im := by
          calc
            (sp.s ≫ X.hom.p) ≫ (X.hom.e ≫ sp.r)
                = ((sp.s ≫ X.hom.p) ≫ X.hom.e) ≫ sp.r := by simp only [Category.assoc]
            _ = sp.s ≫ sp.r := by rw [h1]
            _ = 𝟙 sp.im := sp.s_comp_r
        exact le_of_eq heq }
  exact
    { hom := Over.homMk homEP (EPPair.ext_e h1)
      inv := Over.homMk invEP (EPPair.ext_e h2)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }

/-- Equivalence of preorders between `CanonicalEmb D` and `CEmbOver D` (`main.tex:1188-1250`):
`p ≤ q` in `CanonicalEmb D` iff `Nonempty (canonicalEmbToOver p ⟶ canonicalEmbToOver q)`,
`Nonempty (X ⟶ Y)` in `CEmbOver D` iff `overToCanonicalEmb X ≤ overToCanonicalEmb Y`,
`overToCanonicalEmb (canonicalEmbToOver p) = p`, and
`canonicalEmbToOver (overToCanonicalEmb X) ≅ X`. -/
theorem canonicalEmb_preorder_equiv {D : C} :
    (∀ p q : CanonicalEmb D,
      p ≤ q ↔ Nonempty (canonicalEmbToOver p ⟶ canonicalEmbToOver q)) ∧
    (∀ X Y : CEmbOver D,
      Nonempty (X ⟶ Y) ↔ overToCanonicalEmb X ≤ overToCanonicalEmb Y) := by
  constructor
  · intro p q
    constructor
    · exact fun hpq ↦ ⟨canonicalEmbToOver_map hpq⟩
    · rintro ⟨f⟩
      have h := overToCanonicalEmb_mono f
      rwa [overToCanonicalEmb_canonicalEmbToOver, overToCanonicalEmb_canonicalEmbToOver] at h
  · intro X Y
    constructor
    · rintro ⟨f⟩
      exact overToCanonicalEmb_mono f
    · intro hle
      let eX := canonicalEmbToOver_overToCanonicalEmb_iso X
      let eY := canonicalEmbToOver_overToCanonicalEmb_iso Y
      exact ⟨eX.inv ≫ canonicalEmbToOver_map hle ≫ eY.hom⟩

end CanonicalEmbEquivalence

section CanonicalRelEmbEquivalence

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C] [HasChosenSplittings C]
variable (ℛ : RelationalStructure.{u, v, w} C) [IsAdmissible ℛ]

/-- Forward map `CanonicalRelEmb ℛ D → RelEmbOver ℛ D`: sends `(p, S)` to
`(im(p), (s_p, r_p), s_p* S)`. -/
@[expose]
def canonicalRelEmbToOver {D : C} (x : CanonicalRelEmb ℛ D) : RelEmbOver ℛ D :=
  let sp := HasChosenSplittings.split x.emb.val x.emb.idem
  { obj := sp.im
    emb :=
      { e := sp.s
        p := sp.r
        e_comp_p := sp.s_comp_r
        p_comp_e := by
          rw [sp.r_comp_s]
          exact x.emb.le_id }
    rel := pullbackHom ℛ sp.s x.rel }

/-- Backward map `RelEmbOver ℛ D → CanonicalRelEmb ℛ D`: sends `(X, f, R)` to
`(f.p ≫ f.e, f.p* R)`. -/
@[expose]
def overToCanonicalRelEmb {D : C} (X : RelEmbOver ℛ D) : CanonicalRelEmb ℛ D where
  emb := overToCanonicalEmb (Over.mk (X := CEmb.mk D) (Y := CEmb.mk X.obj) X.emb)
  rel := pullbackHom ℛ X.emb.p X.rel
  pullback_eq := by
    change pullbackHom ℛ (X.emb.p ≫ X.emb.e) (pullbackHom ℛ X.emb.p X.rel) =
      pullbackHom ℛ X.emb.p X.rel
    rw [← pullbackHom_comp, Category.assoc, X.emb.e_comp_p, Category.comp_id]

omit [IsAdmissible ℛ] in
/-- Round-trip identity `overToCanonicalRelEmb (canonicalRelEmbToOver x) = x`. -/
theorem overToCanonicalRelEmb_canonicalRelEmbToOver {D : C} (x : CanonicalRelEmb ℛ D) :
    overToCanonicalRelEmb ℛ (canonicalRelEmbToOver ℛ x) = x := by
  let sp := HasChosenSplittings.split x.emb.val x.emb.idem
  apply CanonicalRelEmb.ext
  · apply CanonicalEmb.ext
    exact sp.r_comp_s
  · change pullbackHom ℛ sp.r (pullbackHom ℛ sp.s x.rel) = x.rel
    rw [← pullbackHom_comp, sp.r_comp_s]
    exact x.pullback_eq

omit [IsAdmissible ℛ] in
/-- Equivalence of preorders between `CanonicalRelEmb ℛ D` and `RelEmbOver ℛ D`
(`main.tex:854-869`). -/
theorem canonicalRelEmb_preorder_equiv {D : C} :
    (∀ x y : CanonicalRelEmb ℛ D,
      x ≤ y ↔ Nonempty (canonicalRelEmbToOver ℛ x ⟶ canonicalRelEmbToOver ℛ y)) ∧
    (∀ X Y : RelEmbOver ℛ D,
      Nonempty (X ⟶ Y) ↔ overToCanonicalRelEmb ℛ X ≤ overToCanonicalRelEmb ℛ Y) := by
  have hmono_back : ∀ {X Y : RelEmbOver ℛ D}, (X ⟶ Y) →
      overToCanonicalRelEmb ℛ X ≤ overToCanonicalRelEmb ℛ Y := by
    intro X Y f
    have hfe : f.ep.e ≫ Y.emb.e = X.emb.e := f.w
    have hfp : Y.emb.p ≫ f.ep.p = X.emb.p := EPPair.comp_p_eq hfe
    have hemb : (overToCanonicalRelEmb ℛ X).emb ≤ (overToCanonicalRelEmb ℛ Y).emb :=
      overToCanonicalEmb_mono
        (X := Over.mk (X := CEmb.mk D) (Y := CEmb.mk X.obj) X.emb)
        (Y := Over.mk (X := CEmb.mk D) (Y := CEmb.mk Y.obj) Y.emb)
        (Over.homMk f.ep (EPPair.ext_e f.w))
    have hrel_le : pullbackHom ℛ Y.emb.p Y.rel ≤ pullbackHom ℛ X.emb.p X.rel := by
      rw [← hfp, pullbackHom_comp]
      exact pullbackHom_mono ℛ Y.emb.p ((isRelHom_iff ℛ).1 f.p_isRel)
    have hpull : pullbackHom ℛ (X.emb.p ≫ X.emb.e) (pullbackHom ℛ Y.emb.p Y.rel) =
        pullbackHom ℛ X.emb.p X.rel := by
      apply le_antisymm
      · calc
          pullbackHom ℛ (X.emb.p ≫ X.emb.e) (pullbackHom ℛ Y.emb.p Y.rel)
              ≤ pullbackHom ℛ (X.emb.p ≫ X.emb.e) (pullbackHom ℛ X.emb.p X.rel) :=
                pullbackHom_mono ℛ _ hrel_le
          _ = pullbackHom ℛ X.emb.p X.rel := (overToCanonicalRelEmb ℛ X).pullback_eq
      · have hcomp_eq : (X.emb.p ≫ X.emb.e) ≫ Y.emb.p = X.emb.p ≫ f.ep.e := by
          rw [← hfe, Category.assoc, Category.assoc, Y.emb.e_comp_p, Category.comp_id]
        rw [← pullbackHom_comp, hcomp_eq, pullbackHom_comp]
        exact pullbackHom_mono ℛ X.emb.p ((isRelHom_iff ℛ).1 f.e_isRel)
    exact ⟨hemb, hrel_le, hpull⟩
  have hmono_fwd : ∀ {x y : CanonicalRelEmb ℛ D}, x ≤ y →
      (canonicalRelEmbToOver ℛ x ⟶ canonicalRelEmbToOver ℛ y) := by
    intro x y hxy
    let sp := HasChosenSplittings.split x.emb.val x.emb.idem
    let sq := HasChosenSplittings.split y.emb.val y.emb.idem
    let g := canonicalEmbToOver_map hxy.1
    refine
      { ep := g.left
        w := congrArg EPPair.e g.w
        e_isRel := ?_
        p_isRel := ?_ }
    · rw [isRelHom_iff]
      change pullbackHom ℛ sp.s x.rel ≤
        pullbackHom ℛ (sp.s ≫ sq.r) (pullbackHom ℛ sq.s y.rel)
      rw [← pullbackHom_comp, Category.assoc, sq.r_comp_s]
      have hcomm := (CanonicalEmb.le_iff_comm.1 hxy.1).2
      have hs_eq : sp.s ≫ y.emb.val = sp.s ≫ x.emb.val := by
        calc
          sp.s ≫ y.emb.val = (sp.s ≫ sp.r) ≫ sp.s ≫ y.emb.val := by
            rw [sp.s_comp_r, Category.id_comp]
          _ = sp.s ≫ (sp.r ≫ sp.s) ≫ y.emb.val := by simp only [Category.assoc]
          _ = sp.s ≫ (x.emb.val ≫ y.emb.val) := by rw [sp.r_comp_s]
          _ = sp.s ≫ x.emb.val := by rw [← hcomm]
      rw [hs_eq, pullbackHom_comp, hxy.2.2]
    · rw [isRelHom_iff]
      change pullbackHom ℛ sq.s y.rel ≤
        pullbackHom ℛ (sq.s ≫ sp.r) (pullbackHom ℛ sp.s x.rel)
      rw [← pullbackHom_comp, Category.assoc, sp.r_comp_s, pullbackHom_comp, x.pullback_eq]
      exact pullbackHom_mono ℛ sq.s hxy.2.1
  constructor
  · intro x y
    constructor
    · exact fun hxy ↦ ⟨hmono_fwd hxy⟩
    · rintro ⟨f⟩
      have h := hmono_back f
      rwa [overToCanonicalRelEmb_canonicalRelEmbToOver,
        overToCanonicalRelEmb_canonicalRelEmbToOver] at h
  · intro X Y
    constructor
    · rintro ⟨f⟩
      exact hmono_back f
    · intro hle
      have hiso : ∀ Z : RelEmbOver ℛ D,
          canonicalRelEmbToOver ℛ (overToCanonicalRelEmb ℛ Z) ≅ Z := fun Z ↦ by
        let p := overToCanonicalEmb (Over.mk (X := CEmb.mk D) (Y := CEmb.mk Z.obj) Z.emb)
        let sp := HasChosenSplittings.split p.val p.idem
        let e := canonicalEmbToOver_overToCanonicalEmb_iso
          (Over.mk (X := CEmb.mk D) (Y := CEmb.mk Z.obj) Z.emb)
        have h1 : (sp.s ≫ Z.emb.p) ≫ Z.emb.e = sp.s := congrArg EPPair.e e.hom.w
        have h2 : (Z.emb.e ≫ sp.r) ≫ sp.s = Z.emb.e := congrArg EPPair.e e.inv.w
        exact
          { hom :=
              { ep := e.hom.left
                w := h1
                e_isRel := by
                  rw [isRelHom_iff]
                  change pullbackHom ℛ sp.s (pullbackHom ℛ Z.emb.p Z.rel) ≤
                    pullbackHom ℛ (sp.s ≫ Z.emb.p) Z.rel
                  rw [← pullbackHom_comp]
                p_isRel := by
                  rw [isRelHom_iff]
                  change Z.rel ≤
                    pullbackHom ℛ (Z.emb.e ≫ sp.r)
                      (pullbackHom ℛ sp.s (pullbackHom ℛ Z.emb.p Z.rel))
                  rw [← pullbackHom_comp, ← pullbackHom_comp, h2, Z.emb.e_comp_p, pullbackHom_id] }
            inv :=
              { ep := e.inv.left
                w := h2
                e_isRel := by
                  rw [isRelHom_iff]
                  change Z.rel ≤
                    pullbackHom ℛ (Z.emb.e ≫ sp.r)
                      (pullbackHom ℛ sp.s (pullbackHom ℛ Z.emb.p Z.rel))
                  rw [← pullbackHom_comp, ← pullbackHom_comp, h2, Z.emb.e_comp_p, pullbackHom_id]
                p_isRel := by
                  rw [isRelHom_iff]
                  change pullbackHom ℛ sp.s (pullbackHom ℛ Z.emb.p Z.rel) ≤
                    pullbackHom ℛ (sp.s ≫ Z.emb.p) Z.rel
                  rw [← pullbackHom_comp] }
            hom_inv_id := Subsingleton.elim _ _
            inv_hom_id := Subsingleton.elim _ _ }
      exact ⟨(hiso X).inv ≫ hmono_fwd hle ≫ (hiso Y).hom⟩

end CanonicalRelEmbEquivalence

end Papers.arxiv_2207_07053
