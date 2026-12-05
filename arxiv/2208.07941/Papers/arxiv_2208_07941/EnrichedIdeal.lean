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

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# Jeff Smith's Enriched Ideals and Central Bimodule Homomorphisms

This module formalizes Section 2 of Bruner and Isaksen's *Jeff Smith's Theory of Ideals*
(`arXiv:2208.07941v1`) under standard Lean axioms, working over an arbitrary monoidal category
`V` and monoid object `R : Mon V`.

## Main declarations

* `Papers.arxiv_2208_07941.SmithObj` and `Papers.arxiv_2208_07941.smithHomObj`: the two-object
  index type `{a, b}` and hom-object assignment sending `(a, a)`, `(a, b)`, `(b, b)` to `R.X` and
  `(b, a)` to `I`.
* `Papers.arxiv_2208_07941.EnrichedIdeal`: Jeff Smith's definition of an Ideal of `R` as a
  `V`-enriched category on `{a, b}` with prescribed hom-objects and `R`-multiplication on the four
  purely `R`-valued compositions, together with extracted structure morphisms `μL`, `μR`, `νL`,
  `νR`, inclusion maps `jL`, `jR`, `j`, unitality identities, and all 16 associativity squares.
* `Papers.arxiv_2208_07941.outerTensorBimod`: the outer `R`-`R`-bimodule structure on `M.X ⊗ N.X`
  for `R`-`R`-bimodules `M` and `N`, constructed directly without coequalizers.
* `Papers.arxiv_2208_07941.IsSmithCentral` and `Papers.arxiv_2208_07941.SmithIdeal`: central
  `R`-`R`-bimodule morphisms `j : I ⟶ Bimod.regular R` satisfying
  `(I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft`.
* `Papers.arxiv_2208_07941.enrichedIdealEquivSmithIdeal` and
  `Papers.arxiv_2208_07941.enrichedIdealCatEquivalence`: the mutual-inverse bijection and
  categorical equivalence between `EnrichedIdeal R` and `SmithIdeal R`.

## Source correspondence

* Section 2, Definition of Ideal: `SmithObj`, `smithHomObj`, `EnrichedIdeal`, unitality diagrams,
  and the 16 associativity squares (`assoc_aaaa` through `assoc_bbbb`). Note that Mathlib's
  `EnrichedCategory.comp` uses diagrammatic composition order `(X ⟶[V] Y) ⊗ (Y ⟶[V] Z) ⟶ (X ⟶[V] Z)`
  whereas the source writes functional order, which swaps the roles of `a` and `b` in composition
  triples while preserving all four structure maps and all 16 commuting squares identically.
* Section 2, Reduction Lemma (items (1)–(6) and converse): `EnrichedIdeal.toBimod`,
  `EnrichedIdeal.νLBimodHom`, `EnrichedIdeal.νRBimodHom`, `EnrichedIdeal.jL_eq_jR`,
  `EnrichedIdeal.jBimodHom`, `EnrichedIdeal.central_j`, `EnrichedIdeal.νL_eq_μL_comp_j`,
  `EnrichedIdeal.νR_eq_μR_comp_j`, `SmithIdeal.toEnrichedIdeal`, `enrichedIdealEquivSmithIdeal`,
  and `enrichedIdealCatEquivalence`.

## Formalization Notes

* In item (6) of the Section 2 lemma (`main.tex`, line 378 of `arXiv:2208.07941v1`), the outer
  whiskered formulas are written `ν_L = j μ_L = μ (j ∧ 1)` and `ν_R = j μ_R = μ (1 ∧ j)`,
  transposing `j ∧ 1` and `1 ∧ j` (`ν_L` has domain `R ∧ I` while `μ (j ∧ 1)` has domain `I ∧ R`).
  The paper's own proof diagram on lines 479–492 derives the well-typed equations
  `ν_R = μ (j ∧ 1)` (`EnrichedIdeal.νR_eq_whiskerRight_j_comp_mul`) and symmetrically
  `ν_L = μ (1 ∧ j)` (`EnrichedIdeal.νL_eq_whiskerLeft_j_comp_mul`). Similarly, on line 462 the prose
  refers to square `baab` where the displayed diagram for `ν_R = j μ_R` uses `abba` (while `baab`
  gives `ν_L = j μ_L`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07941

open CategoryTheory MonoidalCategory MonObj

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-! ### Two-object index type and hom-object family -/

/-- The two objects `a` and `b` indexing Jeff Smith's enriched-category presentation of an Ideal. -/
inductive SmithObj : Type
  | a
  | b
  deriving DecidableEq

instance instFintypeSmithObj : Fintype SmithObj :=
  ⟨{.a, .b}, fun x => by cases x <;> simp⟩

/-- The hom-object assignment on `SmithObj` sending `(a, a)`, `(a, b)`, `(b, b)` to `R.X` and
`(b, a)` to `I`. -/
@[implicit_reducible]
def smithHomObj (R : Mon V) (I : V) : SmithObj → SmithObj → V
  | .a, .a => R.X
  | .a, .b => R.X
  | .b, .b => R.X
  | .b, .a => I

theorem smithHomObj_def (R : Mon V) (I : V) (x y : SmithObj) :
    smithHomObj R I x y =
      match x, y with
      | .a, .a => R.X
      | .a, .b => R.X
      | .b, .b => R.X
      | .b, .a => I :=
  rfl

@[simp, grind =]
theorem smithHomObj_a_a (R : Mon V) (I : V) : smithHomObj R I .a .a = R.X := rfl

@[simp, grind =]
theorem smithHomObj_a_b (R : Mon V) (I : V) : smithHomObj R I .a .b = R.X := rfl

@[simp, grind =]
theorem smithHomObj_b_b (R : Mon V) (I : V) : smithHomObj R I .b .b = R.X := rfl

@[simp, grind =]
theorem smithHomObj_b_a (R : Mon V) (I : V) : smithHomObj R I .b .a = I := rfl

/-! ### Enriched Ideals and structure morphisms -/

/-- Jeff Smith's enriched-category definition of an Ideal of a monoid object `R : Mon V`: a
`V`-enriched category on `SmithObj` whose hom-objects are `smithHomObj R I` and whose four
`R.X ⊗ R.X ⟶ R.X` compositions agree with the multiplication `μ[R.X]`. -/
@[ext]
structure EnrichedIdeal (R : Mon V) where
  /-- The `(b, a)` morphism object representing the underlying object of the Ideal. -/
  I : V
  /-- The `V`-enriched category structure on `SmithObj`. -/
  toEnrichedCategory : EnrichedCategory V SmithObj
  /-- Identification of the enriched hom-objects with `smithHomObj R I`. -/
  hom_eq : toEnrichedCategory.Hom = smithHomObj R I
  /-- The `(a, a, a)` composition is `μ[R.X]`. -/
  comp_a_a_a :
    (eqToHom (congr_fun₂ hom_eq .a .a).symm ⊗ₘ eqToHom (congr_fun₂ hom_eq .a .a).symm) ≫
      toEnrichedCategory.comp .a .a .a ≫ eqToHom (congr_fun₂ hom_eq .a .a) = μ[R.X] := by
    cat_disch
  /-- The `(a, a, b)` composition is `μ[R.X]`. -/
  comp_a_a_b :
    (eqToHom (congr_fun₂ hom_eq .a .a).symm ⊗ₘ eqToHom (congr_fun₂ hom_eq .a .b).symm) ≫
      toEnrichedCategory.comp .a .a .b ≫ eqToHom (congr_fun₂ hom_eq .a .b) = μ[R.X] := by
    cat_disch
  /-- The `(a, b, b)` composition is `μ[R.X]`. -/
  comp_a_b_b :
    (eqToHom (congr_fun₂ hom_eq .a .b).symm ⊗ₘ eqToHom (congr_fun₂ hom_eq .b .b).symm) ≫
      toEnrichedCategory.comp .a .b .b ≫ eqToHom (congr_fun₂ hom_eq .a .b) = μ[R.X] := by
    cat_disch
  /-- The `(b, b, b)` composition is `μ[R.X]`. -/
  comp_b_b_b :
    (eqToHom (congr_fun₂ hom_eq .b .b).symm ⊗ₘ eqToHom (congr_fun₂ hom_eq .b .b).symm) ≫
      toEnrichedCategory.comp .b .b .b ≫ eqToHom (congr_fun₂ hom_eq .b .b) = μ[R.X] := by
    cat_disch

namespace EnrichedIdeal

variable {R : Mon V} (E : EnrichedIdeal R)

/-- Type wrapper for `SmithObj` carrying the `V`-enriched category instance of `E`. -/
@[nolint unusedArguments, implicit_reducible]
def Obj (_E : EnrichedIdeal R) : Type := SmithObj

/-- View a `SmithObj` as an object of `E.Obj`. -/
@[implicit_reducible]
def Obj.of {E : EnrichedIdeal R} (x : SmithObj) : E.Obj := x

instance instEnrichedCategoryObj (E : EnrichedIdeal R) : EnrichedCategory V E.Obj :=
  E.toEnrichedCategory

theorem hom_obj_eq (x y : SmithObj) :
    (Obj.of (E := E) x ⟶[V] Obj.of (E := E) y) = smithHomObj R E.I x y :=
  congr_fun₂ E.hom_eq x y

private theorem eq_one_of_whiskerRight_mul {C : Type*} [Category* C] [MonoidalCategory C]
    {M : C} [MonObj M] {e : 𝟙_ C ⟶ M} (h : (e ▷ M) ≫ μ[M] = (λ_ M).hom) : e = η[M] := by
  trans (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ η[M]) ≫ μ[M]
  · simp [tensorHom_def, ← unitors_equal]
  · rw [tensorHom_def', Category.assoc, h, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Transported enriched identity `𝟙_ V ⟶ smithHomObj R E.I x x`. -/
def idHom (x : SmithObj) : 𝟙_ V ⟶ smithHomObj R E.I x x :=
  eId V (Obj.of (E := E) x) ≫ eqToHom (E.hom_obj_eq x x)

/-- Transported enriched composition on `(x, y, z)`. -/
def compHom (x y z : SmithObj) :
    smithHomObj R E.I x y ⊗ smithHomObj R E.I y z ⟶ smithHomObj R E.I x z :=
  (eqToHom (E.hom_obj_eq x y).symm ⊗ₘ eqToHom (E.hom_obj_eq y z).symm) ≫
    eComp V (Obj.of (E := E) x) (Obj.of y) (Obj.of z) ≫ eqToHom (E.hom_obj_eq x z)

theorem idHom_comp (x y : SmithObj) :
    (E.idHom x ▷ smithHomObj R E.I x y) ≫ E.compHom x x y = (λ_ (smithHomObj R E.I x y)).hom := by
  rcases E with ⟨I, ⟨Hom, id, comp, id_comp, comp_id, assoc⟩, hHom, -, -, -, -⟩
  change Hom = smithHomObj R I at hHom
  subst hHom
  change (id x ≫ 𝟙 _) ▷ smithHomObj R I x y ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ comp x x y ≫ 𝟙 _ = _
  simpa [Iso.inv_comp_eq] using id_comp x y

theorem compHom_id (x y : SmithObj) :
    (smithHomObj R E.I x y ◁ E.idHom y) ≫ E.compHom x y y = (ρ_ (smithHomObj R E.I x y)).hom := by
  rcases E with ⟨I, ⟨Hom, id, comp, id_comp, comp_id, assoc⟩, hHom, -, -, -, -⟩
  change Hom = smithHomObj R I at hHom
  subst hHom
  change smithHomObj R I x y ◁ (id y ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ comp x y y ≫ 𝟙 _ = _
  simpa [Iso.inv_comp_eq] using comp_id x y

theorem compHom_assoc (w x y z : SmithObj) :
    (E.compHom w x y ▷ smithHomObj R E.I y z) ≫ E.compHom w y z =
      (α_ (smithHomObj R E.I w x) (smithHomObj R E.I x y) (smithHomObj R E.I y z)).hom ≫
        (smithHomObj R E.I w x ◁ E.compHom x y z) ≫ E.compHom w x z := by
  rcases E with ⟨I, ⟨Hom, id, comp, id_comp, comp_id, assoc⟩, hHom, -, -, -, -⟩
  change Hom = smithHomObj R I at hHom
  subst hHom
  change (((𝟙 _ ⊗ₘ 𝟙 _) ≫ comp w x y ≫ 𝟙 _) ▷ smithHomObj R I y z) ≫
      ((𝟙 _ ⊗ₘ 𝟙 _) ≫ comp w y z ≫ 𝟙 _) =
    (α_ _ _ _).hom ≫ (smithHomObj R I w x ◁ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ comp x y z ≫ 𝟙 _)) ≫
      ((𝟙 _ ⊗ₘ 𝟙 _) ≫ comp w x z ≫ 𝟙 _)
  have h := assoc w x y z
  rw [Iso.inv_comp_eq] at h
  simpa using h

/-- Left action structure morphism `μ_L : R.X ⊗ E.I ⟶ E.I` from composition on `(b, b, a)`. -/
def μL : R.X ⊗ E.I ⟶ E.I := E.compHom .b .b .a

/-- Right action structure morphism `μ_R : E.I ⊗ R.X ⟶ E.I` from composition on `(b, a, a)`. -/
def μR : E.I ⊗ R.X ⟶ E.I := E.compHom .b .a .a

/-- Left `R`-valued structure morphism `ν_L : R.X ⊗ E.I ⟶ R.X` from composition on `(a, b, a)`. -/
def νL : R.X ⊗ E.I ⟶ R.X := E.compHom .a .b .a

/-- Right `R`-valued structure morphism `ν_R : E.I ⊗ R.X ⟶ R.X` from composition on `(b, a, b)`. -/
def νR : E.I ⊗ R.X ⟶ R.X := E.compHom .b .a .b

@[simp] theorem compHom_a_a_a : E.compHom .a .a .a = μ[R.X] := E.comp_a_a_a
@[simp] theorem compHom_a_a_b : E.compHom .a .a .b = μ[R.X] := E.comp_a_a_b
@[simp] theorem compHom_a_b_b : E.compHom .a .b .b = μ[R.X] := E.comp_a_b_b
@[simp] theorem compHom_b_b_b : E.compHom .b .b .b = μ[R.X] := E.comp_b_b_b
@[simp] theorem compHom_b_b_a : E.compHom .b .b .a = E.μL := rfl
@[simp] theorem compHom_b_a_a : E.compHom .b .a .a = E.μR := rfl
@[simp] theorem compHom_a_b_a : E.compHom .a .b .a = E.νL := rfl
@[simp] theorem compHom_b_a_b : E.compHom .b .a .b = E.νR := rfl

/-- The enriched identity at `a` automatically equals the unit `η[R.X]` of `R`. -/
theorem eId_a_eq_one :
    eId V (Obj.of (E := E) .a) ≫ eqToHom (E.hom_obj_eq .a .a) = η[R.X] := by
  change E.idHom .a = η[R.X]
  exact eq_one_of_whiskerRight_mul (M := R.X) (by simpa using E.idHom_comp .a .a)

/-- The enriched identity at `b` automatically equals the unit `η[R.X]` of `R`. -/
theorem eId_b_eq_one :
    eId V (Obj.of (E := E) .b) ≫ eqToHom (E.hom_obj_eq .b .b) = η[R.X] := by
  change E.idHom .b = η[R.X]
  exact eq_one_of_whiskerRight_mul (M := R.X) (by simpa using E.idHom_comp .b .b)

@[simp] theorem idHom_a : E.idHom .a = η[R.X] := E.eId_a_eq_one
@[simp] theorem idHom_b : E.idHom .b = η[R.X] := E.eId_b_eq_one

/-- Left inclusion `j_L : E.I ⟶ R.X` defined by unitality along `ν_L`. -/
def jL : E.I ⟶ R.X :=
  (λ_ E.I).inv ≫ (η[R.X] ▷ E.I) ≫ E.νL

/-- Right inclusion `j_R : E.I ⟶ R.X` defined by unitality along `ν_R`. -/
def jR : E.I ⟶ R.X :=
  (ρ_ E.I).inv ≫ (E.I ◁ η[R.X]) ≫ E.νR

theorem jL_def : E.jL = (λ_ E.I).inv ≫ (η[R.X] ▷ E.I) ≫ E.νL := rfl

theorem jR_def : E.jR = (ρ_ E.I).inv ≫ (E.I ◁ η[R.X]) ≫ E.νR := rfl

@[reassoc (attr := simp)]
theorem one_μL : (η[R.X] ▷ E.I) ≫ E.μL = (λ_ E.I).hom := by
  simpa using E.idHom_comp .b .a

@[reassoc (attr := simp)]
theorem μR_one : (E.I ◁ η[R.X]) ≫ E.μR = (ρ_ E.I).hom := by
  simpa using E.compHom_id .b .a

@[reassoc]
theorem leftUnitor_inv_one_μL : (λ_ E.I).inv ≫ (η[R.X] ▷ E.I) ≫ E.μL = 𝟙 E.I := by
  simp

@[reassoc]
theorem rightUnitor_inv_μR_one : (ρ_ E.I).inv ≫ (E.I ◁ η[R.X]) ≫ E.μR = 𝟙 E.I := by
  simp

/-! ### The 16 associativity squares -/

omit E in
@[reassoc]
theorem assoc_aaaa :
    (μ[R.X] ▷ R.X) ≫ μ[R.X] = (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] :=
  MonObj.mul_assoc R.X

@[reassoc]
theorem assoc_aaab :
    (μ[R.X] ▷ E.I) ≫ E.μL = (α_ R.X R.X E.I).hom ≫ (R.X ◁ E.μL) ≫ E.μL := by
  simpa using E.compHom_assoc .b .b .b .a

@[reassoc]
theorem assoc_aaba :
    (E.μL ▷ R.X) ≫ E.νR = (α_ R.X E.I R.X).hom ≫ (R.X ◁ E.νR) ≫ μ[R.X] := by
  simpa using E.compHom_assoc .b .b .a .b

@[reassoc]
theorem assoc_aabb :
    (E.μL ▷ R.X) ≫ E.μR = (α_ R.X E.I R.X).hom ≫ (R.X ◁ E.μR) ≫ E.μL := by
  simpa using E.compHom_assoc .b .b .a .a

@[reassoc]
theorem assoc_abaa :
    (E.νR ▷ R.X) ≫ μ[R.X] = (α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X]) ≫ E.νR := by
  simpa using E.compHom_assoc .b .a .b .b

@[reassoc]
theorem assoc_abab :
    (E.νR ▷ E.I) ≫ E.μL = (α_ E.I R.X E.I).hom ≫ (E.I ◁ E.νL) ≫ E.μR := by
  simpa using E.compHom_assoc .b .a .b .a

@[reassoc]
theorem assoc_abba :
    (E.μR ▷ R.X) ≫ E.νR = (α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X]) ≫ E.νR := by
  simpa using E.compHom_assoc .b .a .a .b

@[reassoc]
theorem assoc_abbb :
    (E.μR ▷ R.X) ≫ E.μR = (α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X]) ≫ E.μR := by
  simpa using E.compHom_assoc .b .a .a .a

omit E in
@[reassoc]
theorem assoc_baaa :
    (μ[R.X] ▷ R.X) ≫ μ[R.X] = (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] :=
  MonObj.mul_assoc R.X

@[reassoc]
theorem assoc_baab :
    (μ[R.X] ▷ E.I) ≫ E.νL = (α_ R.X R.X E.I).hom ≫ (R.X ◁ E.μL) ≫ E.νL := by
  simpa using E.compHom_assoc .a .b .b .a

@[reassoc]
theorem assoc_baba :
    (E.νL ▷ R.X) ≫ μ[R.X] = (α_ R.X E.I R.X).hom ≫ (R.X ◁ E.νR) ≫ μ[R.X] := by
  simpa using E.compHom_assoc .a .b .a .b

@[reassoc]
theorem assoc_babb :
    (E.νL ▷ R.X) ≫ μ[R.X] = (α_ R.X E.I R.X).hom ≫ (R.X ◁ E.μR) ≫ E.νL := by
  simpa using E.compHom_assoc .a .b .a .a

omit E in
@[reassoc]
theorem assoc_bbaa :
    (μ[R.X] ▷ R.X) ≫ μ[R.X] = (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] :=
  MonObj.mul_assoc R.X

@[reassoc]
theorem assoc_bbab :
    (μ[R.X] ▷ E.I) ≫ E.νL = (α_ R.X R.X E.I).hom ≫ (R.X ◁ E.νL) ≫ μ[R.X] := by
  simpa using E.compHom_assoc .a .a .b .a

omit E in
@[reassoc]
theorem assoc_bbba :
    (μ[R.X] ▷ R.X) ≫ μ[R.X] = (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] :=
  MonObj.mul_assoc R.X

omit E in
@[reassoc]
theorem assoc_bbbb :
    (μ[R.X] ▷ R.X) ≫ μ[R.X] = (α_ R.X R.X R.X).hom ≫ (R.X ◁ μ[R.X]) ≫ μ[R.X] :=
  MonObj.mul_assoc R.X

end EnrichedIdeal

/-! ### Outer tensor bimodule -/

/-- The outer `R`-`R`-bimodule structure on `M.X ⊗ N.X` for two `R`-`R`-bimodules `M` and `N`,
where `R` acts on the left of `M` and on the right of `N` without requiring coequalizers. -/
@[implicit_reducible]
def outerTensorBimod {R : Mon V} (M N : Bimod R R) : Bimod R R where
  X := M.X ⊗ N.X
  actLeft := (α_ R.X M.X N.X).inv ≫ (M.actLeft ▷ N.X)
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.one_actLeft]
    simp
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.left_assoc]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    slice_rhs 3 4 => rw [associator_inv_naturality_middle]
    simp only [Category.assoc]
    have hcoh : (α_ (R.X ⊗ R.X) M.X N.X).inv ≫ ((α_ R.X R.X M.X).hom ▷ N.X) =
        (α_ R.X R.X (M.X ⊗ N.X)).hom ≫ (R.X ◁ (α_ R.X M.X N.X).inv) ≫
          (α_ R.X (R.X ⊗ M.X) N.X).inv := by monoidal_coherence
    rw [reassoc_of% hcoh]
  actRight := (α_ M.X N.X R.X).hom ≫ (M.X ◁ N.actRight)
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, N.actRight_one]
    simp
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, N.right_assoc]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    slice_rhs 3 4 => rw [associator_naturality_middle]
    simp only [Category.assoc]
    have hcoh : (α_ M.X N.X (R.X ⊗ R.X)).hom ≫ (M.X ◁ (α_ N.X R.X R.X).inv) =
        (α_ (M.X ⊗ N.X) R.X R.X).inv ≫ ((α_ M.X N.X R.X).hom ▷ R.X) ≫
          (α_ M.X (N.X ⊗ R.X) R.X).hom := by monoidal_coherence
    rw [reassoc_of% hcoh]
  middle_assoc := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 => rw [associator_naturality_left]
    slice_lhs 3 4 => rw [← whisker_exchange M.actLeft N.actRight]
    slice_rhs 3 4 => rw [associator_inv_naturality_right]
    simp only [Category.assoc]
    have hcoh : ((α_ R.X M.X N.X).inv ▷ R.X) ≫ (α_ (R.X ⊗ M.X) N.X R.X).hom =
        (α_ R.X (M.X ⊗ N.X) R.X).hom ≫ (R.X ◁ (α_ M.X N.X R.X).hom) ≫
          (α_ R.X M.X (N.X ⊗ R.X)).inv := by monoidal_coherence
    rw [reassoc_of% hcoh]

theorem outerTensorBimod_def {R : Mon V} (M N : Bimod R R) :
    outerTensorBimod M N =
      { X := M.X ⊗ N.X
        actLeft := (α_ R.X M.X N.X).inv ≫ (M.actLeft ▷ N.X)
        one_actLeft := (outerTensorBimod M N).one_actLeft
        left_assoc := (outerTensorBimod M N).left_assoc
        actRight := (α_ M.X N.X R.X).hom ≫ (M.X ◁ N.actRight)
        actRight_one := (outerTensorBimod M N).actRight_one
        right_assoc := (outerTensorBimod M N).right_assoc
        middle_assoc := (outerTensorBimod M N).middle_assoc } :=
  rfl

@[simp, grind =]
theorem outerTensorBimod_X {R : Mon V} (M N : Bimod R R) :
    (outerTensorBimod M N).X = M.X ⊗ N.X := rfl

@[simp, grind =]
theorem outerTensorBimod_actLeft {R : Mon V} (M N : Bimod R R) :
    (outerTensorBimod M N).actLeft = (α_ R.X M.X N.X).inv ≫ (M.actLeft ▷ N.X) := rfl

@[simp, grind =]
theorem outerTensorBimod_actRight {R : Mon V} (M N : Bimod R R) :
    (outerTensorBimod M N).actRight = (α_ M.X N.X R.X).hom ≫ (M.X ◁ N.actRight) := rfl

/-! ### Reduction Lemma: Forward Direction -/

namespace EnrichedIdeal

variable {R : Mon V} (E : EnrichedIdeal R)

/-- `E.I` equipped with `E.μL` and `E.μR` as a unital `R`-`R`-bimodule. -/
@[implicit_reducible]
def toBimod : Bimod R R where
  X := E.I
  actLeft := E.μL
  one_actLeft := E.one_μL
  left_assoc := E.assoc_aaab
  actRight := E.μR
  actRight_one := E.μR_one
  right_assoc := by rw [Iso.eq_inv_comp, ← E.assoc_abbb]
  middle_assoc := E.assoc_aabb

@[simp, grind =] theorem toBimod_X : E.toBimod.X = E.I := rfl
@[simp, grind =] theorem toBimod_actLeft : E.toBimod.actLeft = E.μL := rfl
@[simp, grind =] theorem toBimod_actRight : E.toBimod.actRight = E.μR := rfl

/-- `E.μL` as an `R`-`R`-bimodule homomorphism `outerTensorBimod (Bimod.regular R) E.toBimod ⟶
E.toBimod`. -/
def μLBimodHom : outerTensorBimod (Bimod.regular R) E.toBimod ⟶ E.toBimod where
  hom := E.μL
  left_act_hom := by
    change ((α_ R.X R.X E.I).inv ≫ (μ[R.X] ▷ E.I)) ≫ E.μL = (R.X ◁ E.μL) ≫ E.μL
    rw [Category.assoc, E.assoc_aaab, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change ((α_ R.X E.I R.X).hom ≫ (R.X ◁ E.μR)) ≫ E.μL = (E.μL ▷ R.X) ≫ E.μR
    rw [Category.assoc, ← E.assoc_aabb]

/-- `E.μR` as an `R`-`R`-bimodule homomorphism `outerTensorBimod E.toBimod (Bimod.regular R) ⟶
E.toBimod`. -/
def μRBimodHom : outerTensorBimod E.toBimod (Bimod.regular R) ⟶ E.toBimod where
  hom := E.μR
  left_act_hom := by
    change ((α_ R.X E.I R.X).inv ≫ (E.μL ▷ R.X)) ≫ E.μR = (R.X ◁ E.μR) ≫ E.μL
    rw [Category.assoc, E.assoc_aabb, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change ((α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X])) ≫ E.μR = (E.μR ▷ R.X) ≫ E.μR
    rw [Category.assoc, ← E.assoc_abbb]

/-- `E.νL` as an `R`-`R`-bimodule homomorphism `outerTensorBimod (Bimod.regular R) E.toBimod ⟶
Bimod.regular R`. -/
def νLBimodHom : outerTensorBimod (Bimod.regular R) E.toBimod ⟶ Bimod.regular R where
  hom := E.νL
  left_act_hom := by
    change ((α_ R.X R.X E.I).inv ≫ (μ[R.X] ▷ E.I)) ≫ E.νL = (R.X ◁ E.νL) ≫ μ[R.X]
    rw [Category.assoc, E.assoc_bbab, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change ((α_ R.X E.I R.X).hom ≫ (R.X ◁ E.μR)) ≫ E.νL = (E.νL ▷ R.X) ≫ μ[R.X]
    rw [Category.assoc, ← E.assoc_babb]

/-- `E.νR` as an `R`-`R`-bimodule homomorphism `outerTensorBimod E.toBimod (Bimod.regular R) ⟶
Bimod.regular R`. -/
def νRBimodHom : outerTensorBimod E.toBimod (Bimod.regular R) ⟶ Bimod.regular R where
  hom := E.νR
  left_act_hom := by
    change ((α_ R.X E.I R.X).inv ≫ (E.μL ▷ R.X)) ≫ E.νR = (R.X ◁ E.νR) ≫ μ[R.X]
    rw [Category.assoc, E.assoc_aaba, Iso.inv_hom_id_assoc]
  right_act_hom := by
    change ((α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X])) ≫ E.νR = (E.νR ▷ R.X) ≫ μ[R.X]
    rw [Category.assoc, ← E.assoc_abaa]

@[simp, grind =] theorem μLBimodHom_hom : E.μLBimodHom.hom = E.μL := rfl
@[simp, grind =] theorem μRBimodHom_hom : E.μRBimodHom.hom = E.μR := rfl
@[simp, grind =] theorem νLBimodHom_hom : E.νLBimodHom.hom = E.νL := rfl
@[simp, grind =] theorem νRBimodHom_hom : E.νRBimodHom.hom = E.νR := rfl

/-- The left and right inclusions `jL` and `jR` of an `EnrichedIdeal` coincide. -/
theorem jL_eq_jR : E.jL = E.jR := by
  calc
    E.jL = (ρ_ E.I).inv ≫ (E.jL ▷ 𝟙_ V) ≫ (R.X ◁ η[R.X]) ≫ μ[R.X] := by
      rw [MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (ρ_ E.I).inv ≫ ((λ_ E.I).inv ▷ 𝟙_ V) ≫ ((η[R.X] ▷ E.I) ▷ 𝟙_ V) ≫
          ((R.X ⊗ E.I) ◁ η[R.X]) ≫ (E.νL ▷ R.X) ≫ μ[R.X] := by
      rw [jL_def, comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
      slice_rhs 4 5 => rw [whisker_exchange E.νL η[R.X]]
      simp only [Category.assoc]
    _ = (ρ_ E.I).inv ≫ ((λ_ E.I).inv ▷ 𝟙_ V) ≫ ((η[R.X] ▷ E.I) ▷ 𝟙_ V) ≫
          ((R.X ⊗ E.I) ◁ η[R.X]) ≫ (α_ R.X E.I R.X).hom ≫ (R.X ◁ E.νR) ≫ μ[R.X] := by
      rw [E.assoc_baba]
    _ = (ρ_ E.I).inv ≫ ((λ_ E.I).inv ▷ 𝟙_ V) ≫ (α_ (𝟙_ V) E.I (𝟙_ V)).hom ≫
          (𝟙_ V ◁ (E.I ◁ η[R.X])) ≫ (η[R.X] ▷ (E.I ⊗ R.X)) ≫ (R.X ◁ E.νR) ≫ μ[R.X] := by
      slice_lhs 4 5 => rw [associator_naturality_right]
      slice_lhs 3 4 => rw [associator_naturality_left]
      slice_lhs 4 5 => rw [← whisker_exchange η[R.X] (E.I ◁ η[R.X])]
      simp only [Category.assoc]
    _ = (λ_ E.I).inv ≫ (𝟙_ V ◁ (ρ_ E.I).inv) ≫ (𝟙_ V ◁ (E.I ◁ η[R.X])) ≫
          (𝟙_ V ◁ E.νR) ≫ (η[R.X] ▷ R.X) ≫ μ[R.X] := by
      have hcoh : (ρ_ E.I).inv ≫ ((λ_ E.I).inv ▷ 𝟙_ V) ≫ (α_ (𝟙_ V) E.I (𝟙_ V)).hom =
          (λ_ E.I).inv ≫ (𝟙_ V ◁ (ρ_ E.I).inv) := by monoidal_coherence
      rw [reassoc_of% hcoh]
      slice_lhs 4 5 => rw [← whisker_exchange η[R.X] E.νR]
      simp only [Category.assoc]
    _ = E.jR := by
      rw [MonObj.one_mul, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
        ← jR_def, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The canonical inclusion morphism `j : E.I ⟶ R.X` of an `EnrichedIdeal`. -/
def j : E.I ⟶ R.X := E.jL

theorem j_def : E.j = (λ_ E.I).inv ≫ (η[R.X] ▷ E.I) ≫ E.νL := rfl

theorem j_eq_jL : E.j = E.jL := rfl

theorem j_eq_jR : E.j = E.jR := E.jL_eq_jR

/-- `ν_R` equals `(j ▷ R.X) ≫ μ[R.X]`. -/
theorem νR_eq_whiskerRight_j_comp_mul : E.νR = (E.j ▷ R.X) ≫ μ[R.X] := by
  rw [E.j_eq_jR, jR_def]
  simp only [comp_whiskerRight, Category.assoc, E.assoc_abaa]
  slice_rhs 2 3 => rw [associator_naturality_middle]
  slice_rhs 3 4 => rw [← whiskerLeft_comp, MonObj.one_mul]
  have htri : ((ρ_ E.I).inv ▷ R.X) ≫ (α_ E.I (𝟙_ V) R.X).hom ≫ (E.I ◁ (λ_ R.X).hom) =
      𝟙 (E.I ⊗ R.X) := by monoidal_coherence
  rw [reassoc_of% htri]

/-- `ν_L` equals `(R.X ◁ j) ≫ μ[R.X]`. -/
theorem νL_eq_whiskerLeft_j_comp_mul : E.νL = (R.X ◁ E.j) ≫ μ[R.X] := by
  rw [j_def]
  have hbbab : (R.X ◁ E.νL) ≫ μ[R.X] = (α_ R.X R.X E.I).inv ≫ (μ[R.X] ▷ E.I) ≫ E.νL := by
    rw [Iso.eq_inv_comp, ← E.assoc_bbab]
  simp only [whiskerLeft_comp, Category.assoc, hbbab]
  slice_rhs 2 3 => rw [associator_inv_naturality_middle]
  slice_rhs 3 4 => rw [← comp_whiskerRight, MonObj.mul_one]
  have htri : (R.X ◁ (λ_ E.I).inv) ≫ (α_ R.X (𝟙_ V) E.I).inv ≫ ((ρ_ R.X).hom ▷ E.I) =
      𝟙 (R.X ⊗ E.I) := by monoidal_coherence
  rw [reassoc_of% htri]

/-- `ν_R` factors as `μ_R ≫ j`. -/
theorem νR_eq_μR_comp_j : E.νR = E.μR ≫ E.j := by
  rw [E.j_eq_jR, jR_def]
  calc
    E.νR = (ρ_ (E.I ⊗ R.X)).inv ≫ ((E.I ⊗ R.X) ◁ η[R.X]) ≫
        (α_ E.I R.X R.X).hom ≫ (E.I ◁ μ[R.X]) ≫ E.νR := by
      slice_rhs 2 4 => rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
      simp only [Category.assoc]
      have hcoh : (ρ_ (E.I ⊗ R.X)).inv ≫ (α_ E.I R.X (𝟙_ V)).hom ≫ (E.I ◁ (ρ_ R.X).hom) =
          𝟙 (E.I ⊗ R.X) := by monoidal_coherence
      rw [reassoc_of% hcoh]
    _ = (ρ_ (E.I ⊗ R.X)).inv ≫ ((E.I ⊗ R.X) ◁ η[R.X]) ≫ (E.μR ▷ R.X) ≫ E.νR := by
      rw [E.assoc_abba]
    _ = E.μR ≫ (ρ_ E.I).inv ≫ (E.I ◁ η[R.X]) ≫ E.νR := by
      slice_lhs 2 3 => rw [whisker_exchange E.μR η[R.X]]
      slice_lhs 1 2 => rw [← rightUnitor_inv_naturality]
      simp only [Category.assoc]

/-- `ν_L` factors as `μ_L ≫ j`. -/
theorem νL_eq_μL_comp_j : E.νL = E.μL ≫ E.j := by
  rw [j_def]
  have hbaab : (R.X ◁ E.μL) ≫ E.νL = (α_ R.X R.X E.I).inv ≫ (μ[R.X] ▷ E.I) ≫ E.νL := by
    rw [Iso.eq_inv_comp, ← E.assoc_baab]
  calc
    E.νL = (λ_ (R.X ⊗ E.I)).inv ≫ (η[R.X] ▷ (R.X ⊗ E.I)) ≫
        (α_ R.X R.X E.I).inv ≫ (μ[R.X] ▷ E.I) ≫ E.νL := by
      slice_rhs 2 4 =>
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
      simp only [Category.assoc]
      have hcoh : (λ_ (R.X ⊗ E.I)).inv ≫ (α_ (𝟙_ V) R.X E.I).inv ≫ ((λ_ R.X).hom ▷ E.I) =
          𝟙 (R.X ⊗ E.I) := by monoidal_coherence
      rw [reassoc_of% hcoh]
    _ = (λ_ (R.X ⊗ E.I)).inv ≫ (η[R.X] ▷ (R.X ⊗ E.I)) ≫ (R.X ◁ E.μL) ≫ E.νL := by
      rw [hbaab]
    _ = E.μL ≫ (λ_ E.I).inv ≫ (η[R.X] ▷ E.I) ≫ E.νL := by
      slice_lhs 2 3 => rw [← whisker_exchange η[R.X] E.μL]
      slice_lhs 1 2 => rw [← leftUnitor_inv_naturality]
      simp only [Category.assoc]

@[reassoc]
theorem μL_comp_j : E.μL ≫ E.j = (R.X ◁ E.j) ≫ μ[R.X] :=
  E.νL_eq_μL_comp_j.symm.trans E.νL_eq_whiskerLeft_j_comp_mul

@[reassoc]
theorem μR_comp_j : E.μR ≫ E.j = (E.j ▷ R.X) ≫ μ[R.X] :=
  E.νR_eq_μR_comp_j.symm.trans E.νR_eq_whiskerRight_j_comp_mul

/-- `E.j` as an `R`-`R`-bimodule homomorphism `E.toBimod ⟶ Bimod.regular R`. -/
def jBimodHom : E.toBimod ⟶ Bimod.regular R where
  hom := E.j
  left_act_hom := E.μL_comp_j
  right_act_hom := E.μR_comp_j

@[simp, grind =] theorem jBimodHom_hom : E.jBimodHom.hom = E.j := rfl

/-- The central (or derivation-like) identity `(I ◁ j) ≫ μ_R = (j ▷ I) ≫ μ_L` of `E.j`. -/
@[reassoc]
theorem central_j : (E.I ◁ E.j) ≫ E.μR = (E.j ▷ E.I) ≫ E.μL := by
  have habab : (E.I ◁ E.νL) ≫ E.μR = (α_ E.I R.X E.I).inv ≫ (E.νR ▷ E.I) ≫ E.μL := by
    rw [Iso.eq_inv_comp, ← E.assoc_abab]
  calc
    (E.I ◁ E.j) ≫ E.μR
      = (E.I ◁ (λ_ E.I).inv) ≫ (E.I ◁ (η[R.X] ▷ E.I)) ≫
          (α_ E.I R.X E.I).inv ≫ (E.νR ▷ E.I) ≫ E.μL := by
        rw [j_def, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, habab]
    _ = ((ρ_ E.I).inv ▷ E.I) ≫ ((E.I ◁ η[R.X]) ▷ E.I) ≫ (E.νR ▷ E.I) ≫ E.μL := by
        slice_lhs 2 3 => rw [associator_inv_naturality_middle]
        simp only [Category.assoc]
        have hcoh : (E.I ◁ (λ_ E.I).inv) ≫ (α_ E.I (𝟙_ V) E.I).inv = (ρ_ E.I).inv ▷ E.I := by
          monoidal_coherence
        rw [reassoc_of% hcoh]
    _ = (E.j ▷ E.I) ≫ E.μL := by
        rw [E.j_eq_jR, jR_def, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]

end EnrichedIdeal

/-! ### Central bimodule homomorphisms and Smith Ideals -/

/-- A bimodule morphism `j : I ⟶ Bimod.regular R` is *Smith-central* if its left and right induced
actions on `I ⊗ I` agree: `(I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft`. -/
def IsSmithCentral {R : Mon V} {I : Bimod R R} (j : I ⟶ Bimod.regular R) : Prop :=
  (I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft

theorem isSmithCentral_def {R : Mon V} {I : Bimod R R} (j : I ⟶ Bimod.regular R) :
    IsSmithCentral j = ((I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft) :=
  rfl

@[simp, grind =]
theorem isSmithCentral_iff {R : Mon V} {I : Bimod R R} (j : I ⟶ Bimod.regular R) :
    IsSmithCentral j ↔ (I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft :=
  Iff.rfl

@[reassoc]
theorem IsSmithCentral.whiskerLeft_actRight {R : Mon V} {I : Bimod R R}
    {j : I ⟶ Bimod.regular R} (hj : IsSmithCentral j) :
    (I.X ◁ j.hom) ≫ I.actRight = (j.hom ▷ I.X) ≫ I.actLeft :=
  hj

/-- A *Smith Ideal* of `R : Mon V` consists of an `R`-`R`-bimodule `bimod` equipped with a
Smith-central `R`-`R`-bimodule morphism `j : bimod ⟶ Bimod.regular R`. -/
@[ext]
structure SmithIdeal (R : Mon V) where
  /-- The underlying `R`-`R`-bimodule of the Smith Ideal. -/
  bimod : Bimod R R
  /-- The `R`-`R`-bimodule morphism into the regular bimodule `R`. -/
  j : bimod ⟶ Bimod.regular R
  /-- The centrality identity `(bimod.X ◁ j.hom) ≫ bimod.actRight = (j.hom ▷ bimod.X) ≫
  bimod.actLeft`. -/
  central : IsSmithCentral j

namespace SmithIdeal

variable {R : Mon V} (J : SmithIdeal R)

/-- Underlying object in `V` of a `SmithIdeal`. -/
abbrev X (J : SmithIdeal R) : V := J.bimod.X

@[reassoc]
theorem central_eq :
    (J.bimod.X ◁ J.j.hom) ≫ J.bimod.actRight = (J.j.hom ▷ J.bimod.X) ≫ J.bimod.actLeft :=
  J.central

@[reassoc]
theorem actLeft_comp_j :
    J.bimod.actLeft ≫ J.j.hom = (R.X ◁ J.j.hom) ≫ μ[R.X] :=
  J.j.left_act_hom

@[reassoc]
theorem actRight_comp_j :
    J.bimod.actRight ≫ J.j.hom = (J.j.hom ▷ R.X) ≫ μ[R.X] :=
  J.j.right_act_hom

/-- The unit Smith Ideal `𝟙 : Bimod.regular R ⟶ Bimod.regular R` of `R`. -/
def unit (R : Mon V) : SmithIdeal R where
  bimod := Bimod.regular R
  j := 𝟙 (Bimod.regular R)
  central := by simp [IsSmithCentral]

instance instInhabited (R : Mon V) : Inhabited (SmithIdeal R) := ⟨unit R⟩

/-! ### Reduction Lemma: Converse and Bijection -/

/-- Enriched identities on `SmithObj` induced by a `SmithIdeal`. -/
def smithId : ∀ x : SmithObj, 𝟙_ V ⟶ smithHomObj R J.bimod.X x x
  | .a => η[R.X]
  | .b => η[R.X]

/-- Enriched compositions on `SmithObj` induced by a `SmithIdeal`. -/
def smithComp :
    ∀ x y z : SmithObj,
      smithHomObj R J.bimod.X x y ⊗ smithHomObj R J.bimod.X y z ⟶ smithHomObj R J.bimod.X x z
  | .a, .a, .a => μ[R.X]
  | .a, .a, .b => μ[R.X]
  | .a, .b, .b => μ[R.X]
  | .b, .b, .b => μ[R.X]
  | .b, .b, .a => J.bimod.actLeft
  | .b, .a, .a => J.bimod.actRight
  | .a, .b, .a => J.bimod.actLeft ≫ J.j.hom
  | .b, .a, .b => J.bimod.actRight ≫ J.j.hom

private theorem smithComp_assoc (w x y z : SmithObj) :
    (α_ _ _ _).inv ≫ smithComp J w x y ▷ _ ≫ smithComp J w y z =
      _ ◁ smithComp J x y z ≫ smithComp J w x z := by
  rw [Iso.inv_comp_eq]
  rcases J with ⟨M, ⟨j, hjL, hjR⟩, hcent⟩
  change M.X ⟶ R.X at j
  change M.actLeft ≫ j = (R.X ◁ j) ≫ μ[R.X] at hjL
  change M.actRight ≫ j = (j ▷ R.X) ≫ μ[R.X] at hjR
  change (M.X ◁ j) ≫ M.actRight = (j ▷ M.X) ≫ M.actLeft at hcent
  have hR : (M.actRight ▷ R.X) ≫ M.actRight =
      (α_ M.X R.X R.X).hom ≫ (M.X ◁ μ[R.X]) ≫ M.actRight := by
    rw [M.right_assoc, Iso.hom_inv_id_assoc]
  have hR_assoc : ∀ {Z : V} (f : M.X ⟶ Z),
      (M.actRight ▷ R.X) ≫ M.actRight ≫ f =
        (α_ M.X R.X R.X).hom ≫ (M.X ◁ μ[R.X]) ≫ M.actRight ≫ f := fun f => by
    rw [← Category.assoc, hR, Category.assoc, Category.assoc]
  cases w <;> cases x <;> cases y <;> cases z
  · exact MonObj.mul_assoc R.X
  · exact MonObj.mul_assoc R.X
  · -- `bbab` (`.a, .a, .b, .a`)
    dsimp [smithHomObj, smithComp]
    rw [M.left_assoc_assoc, hjL, ← whiskerLeft_comp_assoc, hjL]
  · exact MonObj.mul_assoc R.X
  · -- `babb` (`.a, .b, .a, .a`)
    dsimp [smithHomObj, smithComp]
    rw [comp_whiskerRight_assoc, ← hjR, ← M.middle_assoc_assoc]
  · -- `baba` (`.a, .b, .a, .b`)
    dsimp [smithHomObj, smithComp]
    rw [hjL, hjR, comp_whiskerRight_assoc, MonObj.mul_assoc,
      associator_naturality_middle_assoc, whiskerLeft_comp_assoc]
  · -- `baab` (`.a, .b, .b, .a`)
    dsimp [smithHomObj, smithComp]
    rw [M.left_assoc_assoc]
  · exact MonObj.mul_assoc R.X
  · -- `abbb` (`.b, .a, .a, .a`)
    exact hR
  · -- `abba` (`.b, .a, .a, .b`)
    exact hR_assoc j
  · -- `abab` (`.b, .a, .b, .a`) — uses Smith-centrality of `j`
    dsimp [smithHomObj, smithComp]
    rw [comp_whiskerRight_assoc, ← hcent, ← whisker_exchange_assoc,
      hR, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← hjL, whiskerLeft_comp_assoc]
  · -- `abaa` (`.b, .a, .b, .b`)
    dsimp [smithHomObj, smithComp]
    rw [← hR_assoc j, comp_whiskerRight_assoc, hjR]
  · -- `aabb` (`.b, .b, .a, .a`)
    exact M.middle_assoc
  · -- `aaba` (`.b, .b, .a, .b`)
    dsimp [smithHomObj, smithComp]
    rw [M.middle_assoc_assoc, hjL, whiskerLeft_comp_assoc]
  · -- `aaab` (`.b, .b, .b, .a`)
    exact M.left_assoc
  · exact MonObj.mul_assoc R.X

/-- Construct an `EnrichedIdeal R` from a `SmithIdeal R` by setting the `(a, b, a)` and `(b, a, b)`
compositions to `actLeft ≫ j` and `actRight ≫ j`. -/
@[implicit_reducible]
def toEnrichedIdeal : EnrichedIdeal R where
  I := J.bimod.X
  toEnrichedCategory :=
    { Hom := smithHomObj R J.bimod.X
      id := smithId J
      comp := smithComp J
      id_comp := by intro x y; cases x <;> cases y <;> simp [smithId, smithComp]
      comp_id := by intro x y; cases x <;> cases y <;> simp [smithId, smithComp]
      assoc := by intro w x y z; exact smithComp_assoc J w x y z }
  hom_eq := by rfl
  comp_a_a_a := by change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ μ[R.X] ≫ 𝟙 R.X = μ[R.X]; simp
  comp_a_a_b := by change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ μ[R.X] ≫ 𝟙 R.X = μ[R.X]; simp
  comp_a_b_b := by change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ μ[R.X] ≫ 𝟙 R.X = μ[R.X]; simp
  comp_b_b_b := by change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ μ[R.X] ≫ 𝟙 R.X = μ[R.X]; simp

@[simp, grind =]
theorem toEnrichedIdeal_I : J.toEnrichedIdeal.I = J.bimod.X := rfl

@[simp, grind =]
theorem toEnrichedIdeal_μL : J.toEnrichedIdeal.μL = J.bimod.actLeft := by
  change (𝟙 R.X ⊗ₘ 𝟙 J.bimod.X) ≫ smithComp J .b .b .a ≫ 𝟙 J.bimod.X = J.bimod.actLeft
  simp [smithComp]

@[simp, grind =]
theorem toEnrichedIdeal_μR : J.toEnrichedIdeal.μR = J.bimod.actRight := by
  change (𝟙 J.bimod.X ⊗ₘ 𝟙 R.X) ≫ smithComp J .b .a .a ≫ 𝟙 J.bimod.X = J.bimod.actRight
  simp [smithComp]

@[simp, grind =]
theorem toEnrichedIdeal_νL : J.toEnrichedIdeal.νL = J.bimod.actLeft ≫ J.j.hom := by
  change (𝟙 R.X ⊗ₘ 𝟙 J.bimod.X) ≫ smithComp J .a .b .a ≫ 𝟙 R.X = _
  dsimp [smithComp]
  rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
  rfl

@[simp, grind =]
theorem toEnrichedIdeal_νR : J.toEnrichedIdeal.νR = J.bimod.actRight ≫ J.j.hom := by
  change (𝟙 J.bimod.X ⊗ₘ 𝟙 R.X) ≫ smithComp J .b .a .b ≫ 𝟙 R.X = _
  dsimp [smithComp]
  rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
  rfl

@[simp, grind =]
theorem toEnrichedIdeal_j : J.toEnrichedIdeal.j = J.j.hom := by
  change (λ_ J.bimod.X).inv ≫ (η[R.X] ▷ J.bimod.X) ≫ J.toEnrichedIdeal.νL = J.j.hom
  rw [toEnrichedIdeal_νL]
  rcases J with ⟨M, ⟨j, _, _⟩, _⟩
  change (λ_ M.X).inv ≫ (η[R.X] ▷ M.X) ≫ M.actLeft ≫ (j : M.X ⟶ R.X) = j
  rw [M.one_actLeft_assoc, Iso.inv_hom_id_assoc]

end SmithIdeal

namespace EnrichedIdeal

variable {R : Mon V} (E : EnrichedIdeal R)

/-- Extract the associated `SmithIdeal R` from an `EnrichedIdeal R`. -/
@[implicit_reducible]
def toSmithIdeal : SmithIdeal R where
  bimod := E.toBimod
  j := E.jBimodHom
  central := E.central_j

@[simp, grind =] theorem toSmithIdeal_bimod : E.toSmithIdeal.bimod = E.toBimod := rfl
@[simp, grind =] theorem toSmithIdeal_j : E.toSmithIdeal.j = E.jBimodHom := rfl

instance instInhabited (R : Mon V) : Inhabited (EnrichedIdeal R) :=
  ⟨(SmithIdeal.unit R).toEnrichedIdeal⟩

end EnrichedIdeal

private theorem bimod_eq_of_components {R : Mon V} {M N : Bimod R R}
    (hX : M.X = N.X)
    (hL : (R.X ◁ eqToHom hX.symm) ≫ M.actLeft ≫ eqToHom hX = N.actLeft)
    (hR : (eqToHom hX.symm ▷ R.X) ≫ M.actRight ≫ eqToHom hX = N.actRight) : M = N := by
  rcases M with ⟨MX, ML, _, _, MR, _, _, _⟩
  rcases N with ⟨NX, NL, _, _, NR, _, _, _⟩
  dsimp at hX hL hR
  subst hX
  obtain rfl : ML = NL := by simpa using hL
  obtain rfl : MR = NR := by simpa using hR
  rfl

private theorem smithIdeal_eq_of_bimod {R : Mon V} {J₁ J₂ : SmithIdeal R}
    (hB : J₁.bimod = J₂.bimod)
    (hj : eqToHom (congr_arg Bimod.X hB) ≫ J₂.j.hom = J₁.j.hom) : J₁ = J₂ := by
  rcases J₁ with ⟨M₁, j₁, _⟩
  rcases J₂ with ⟨M₂, j₂, _⟩
  dsimp at hB hj
  subst hB
  congr
  ext
  simpa using hj.symm

@[simp, grind =]
theorem SmithIdeal.toSmithIdeal_toEnrichedIdeal {R : Mon V} (J : SmithIdeal R) :
    J.toEnrichedIdeal.toSmithIdeal = J := by
  refine smithIdeal_eq_of_bimod (bimod_eq_of_components rfl ?_ ?_) ?_
  · simp
  · simp
  · change 𝟙 J.bimod.X ≫ J.j.hom = J.toEnrichedIdeal.j
    rw [Category.id_comp, J.toEnrichedIdeal_j]

@[simp, grind =]
theorem EnrichedIdeal.toEnrichedIdeal_toSmithIdeal {R : Mon V} (E : EnrichedIdeal R) :
    E.toSmithIdeal.toEnrichedIdeal = E := by
  have hid_a := E.eId_a_eq_one
  have hid_b := E.eId_b_eq_one
  have hνL := E.νL_eq_μL_comp_j
  have hνR := E.νR_eq_μR_comp_j
  rcases E with ⟨I, ⟨Hom, id, comp, id_comp, comp_id, assoc⟩, hHom, h_aaa, h_aab, h_abb, h_bbb⟩
  change Hom = smithHomObj R I at hHom
  subst hHom
  have ha : id .a = η[R.X] := by
    change id .a ≫ 𝟙 (smithHomObj R I .a .a) = η[R.X] at hid_a
    rwa [Category.comp_id] at hid_a
  have hb : id .b = η[R.X] := by
    change id .b ≫ 𝟙 (smithHomObj R I .b .b) = η[R.X] at hid_b
    rwa [Category.comp_id] at hid_b
  refine EnrichedIdeal.ext rfl ?_
  dsimp [toSmithIdeal, SmithIdeal.toEnrichedIdeal]
  congr 1
  · funext x
    cases x
    · exact ha.symm
    · exact hb.symm
  · funext x y z
    cases x <;> cases y <;> cases z
    · symm
      change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ comp .a .a .a ≫ 𝟙 R.X = μ[R.X] at h_aaa
      simpa [SmithIdeal.smithComp] using h_aaa
    · symm
      change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ comp .a .a .b ≫ 𝟙 R.X = μ[R.X] at h_aab
      simpa [SmithIdeal.smithComp] using h_aab
    · dsimp [SmithIdeal.smithComp, toBimod, jBimodHom]
      change ((𝟙 R.X ⊗ₘ 𝟙 I) ≫ comp .a .b .a ≫ 𝟙 R.X) = _ at hνL
      simpa using hνL.symm
    · symm
      change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ comp .a .b .b ≫ 𝟙 R.X = μ[R.X] at h_abb
      simpa [SmithIdeal.smithComp] using h_abb
    · change ((𝟙 I ⊗ₘ 𝟙 R.X) ≫ comp .b .a .a ≫ 𝟙 I) = comp .b .a .a
      simp
    · dsimp [SmithIdeal.smithComp, toBimod, jBimodHom]
      change ((𝟙 I ⊗ₘ 𝟙 R.X) ≫ comp .b .a .b ≫ 𝟙 R.X) = _ at hνR
      simpa using hνR.symm
    · change ((𝟙 R.X ⊗ₘ 𝟙 I) ≫ comp .b .b .a ≫ 𝟙 I) = comp .b .b .a
      simp
    · symm
      change (𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ comp .b .b .b ≫ 𝟙 R.X = μ[R.X] at h_bbb
      simpa [SmithIdeal.smithComp] using h_bbb

/-- Mutual-inverse equivalence between Jeff Smith's enriched-category Ideals (`EnrichedIdeal R`)
and central `R`-`R`-bimodule morphisms (`SmithIdeal R`). -/
def enrichedIdealEquivSmithIdeal (R : Mon V) : EnrichedIdeal R ≃ SmithIdeal R where
  toFun := EnrichedIdeal.toSmithIdeal
  invFun := SmithIdeal.toEnrichedIdeal
  left_inv := EnrichedIdeal.toEnrichedIdeal_toSmithIdeal
  right_inv := SmithIdeal.toSmithIdeal_toEnrichedIdeal

@[simp, grind =]
theorem enrichedIdealEquivSmithIdeal_apply {R : Mon V} (E : EnrichedIdeal R) :
    enrichedIdealEquivSmithIdeal R E = E.toSmithIdeal := rfl

@[simp, grind =]
theorem enrichedIdealEquivSmithIdeal_symm_apply {R : Mon V} (J : SmithIdeal R) :
    (enrichedIdealEquivSmithIdeal R).symm J = J.toEnrichedIdeal := rfl

/-! ### Categorical structures and Equivalence of Categories -/

namespace SmithIdeal

variable {R : Mon V}

/-- A morphism of `SmithIdeal`s is an `R`-`R`-bimodule morphism commuting with the canonical
maps into `Bimod.regular R`. -/
@[ext]
structure Hom (J₁ J₂ : SmithIdeal R) where
  /-- The underlying `R`-`R`-bimodule morphism. -/
  hom : J₁.bimod ⟶ J₂.bimod
  /-- Compatibility with `j`. -/
  w : hom ≫ J₂.j = J₁.j := by cat_disch

attribute [reassoc (attr := simp)] Hom.w

instance instCategory (R : Mon V) : Category (SmithIdeal R) where
  Hom := Hom
  id J := { hom := 𝟙 J.bimod }
  comp f g := { hom := f.hom ≫ g.hom }

@[ext]
theorem hom_ext {J₁ J₂ : SmithIdeal R} {f g : J₁ ⟶ J₂} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp, grind =]
theorem id_hom (J : SmithIdeal R) : (𝟙 J : J ⟶ J).hom = 𝟙 J.bimod := rfl

@[simp, grind =]
theorem comp_hom {J₁ J₂ J₃ : SmithIdeal R} (f : J₁ ⟶ J₂) (g : J₂ ⟶ J₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[reassoc (attr := simp)]
theorem w_hom {J₁ J₂ : SmithIdeal R} (f : J₁ ⟶ J₂) :
    f.hom.hom ≫ J₂.j.hom = J₁.j.hom :=
  congr_arg Bimod.Hom.hom f.w

/-- Construct an isomorphism in `SmithIdeal R` from an underlying bimodule isomorphism commuting
with `j`. -/
@[simps]
def isoMk {J₁ J₂ : SmithIdeal R} (e : J₁.bimod ≅ J₂.bimod)
    (hw : e.hom ≫ J₂.j = J₁.j := by cat_disch) : J₁ ≅ J₂ where
  hom := { hom := e.hom, w := hw }
  inv := { hom := e.inv, w := by rw [Iso.inv_comp_eq, hw] }

end SmithIdeal

namespace EnrichedIdeal

variable {R : Mon V}

/-- View an object of `E.Obj` as a `SmithObj`. -/
@[implicit_reducible]
def Obj.to {E : EnrichedIdeal R} (x : E.Obj) : SmithObj := x

@[simp] theorem Obj.to_of {E : EnrichedIdeal R} (x : SmithObj) : Obj.to (Obj.of (E := E) x) = x :=
  rfl

@[simp] theorem Obj.of_to {E : EnrichedIdeal R} (x : E.Obj) : Obj.of (Obj.to x) = x :=
  rfl

/-- A morphism of `EnrichedIdeal`s is a `V`-enriched functor `E₁.Obj → E₂.Obj` fixing the objects
`a` and `b` and acting as `𝟙 R.X` on the `(a, a)`, `(a, b)`, and `(b, b)` morphism objects. -/
@[ext]
structure Hom (E₁ E₂ : EnrichedIdeal R) where
  /-- The underlying `V`-enriched functor. -/
  functor : EnrichedFunctor V E₁.Obj E₂.Obj
  /-- Object-wise preservation of `a` and `b`. -/
  obj_eq : ∀ x : SmithObj, functor.obj (Obj.of x) = Obj.of x
  /-- The morphism map on `(a, a)` equals `𝟙 R.X`. -/
  map_a_a :
    eqToHom (E₁.hom_obj_eq .a .a).symm ≫ functor.map (Obj.of .a) (Obj.of .a) ≫
      eqToHom ((congr_arg₂ _ (obj_eq .a) (obj_eq .a)).trans (E₂.hom_obj_eq .a .a)) =
        𝟙 R.X := by cat_disch
  /-- The morphism map on `(a, b)` equals `𝟙 R.X`. -/
  map_a_b :
    eqToHom (E₁.hom_obj_eq .a .b).symm ≫ functor.map (Obj.of .a) (Obj.of .b) ≫
      eqToHom ((congr_arg₂ _ (obj_eq .a) (obj_eq .b)).trans (E₂.hom_obj_eq .a .b)) =
        𝟙 R.X := by cat_disch
  /-- The morphism map on `(b, b)` equals `𝟙 R.X`. -/
  map_b_b :
    eqToHom (E₁.hom_obj_eq .b .b).symm ≫ functor.map (Obj.of .b) (Obj.of .b) ≫
      eqToHom ((congr_arg₂ _ (obj_eq .b) (obj_eq .b)).trans (E₂.hom_obj_eq .b .b)) =
        𝟙 R.X := by cat_disch

/-- Transported action of `f : Hom E₁ E₂` on `(x, y)` morphism objects. -/
def Hom.mapHom {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) (x y : SmithObj) :
    smithHomObj R E₁.I x y ⟶ smithHomObj R E₂.I x y :=
  eqToHom (E₁.hom_obj_eq x y).symm ≫ f.functor.map (Obj.of x) (Obj.of y) ≫
    eqToHom ((congr_arg₂ _ (f.obj_eq x) (f.obj_eq y)).trans (E₂.hom_obj_eq x y))

/-- Action of `f : Hom E₁ E₂` on the underlying Ideal objects `E₁.I ⟶ E₂.I`. -/
def Hom.mapI {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) : E₁.I ⟶ E₂.I :=
  f.mapHom .b .a

@[simp] theorem Hom.mapHom_a_a {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) :
    f.mapHom .a .a = 𝟙 R.X := f.map_a_a

@[simp] theorem Hom.mapHom_a_b {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) :
    f.mapHom .a .b = 𝟙 R.X := f.map_a_b

@[simp] theorem Hom.mapHom_b_b {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) :
    f.mapHom .b .b = 𝟙 R.X := f.map_b_b

@[simp] theorem Hom.mapHom_b_a {E₁ E₂ : EnrichedIdeal R} (f : Hom E₁ E₂) :
    f.mapHom .b .a = f.mapI := rfl

theorem Hom.ext_mapI {E₁ E₂ : EnrichedIdeal R} {f g : Hom E₁ E₂} (h : f.mapI = g.mapI) :
    f = g := by
  have hmap : ∀ x y : SmithObj, f.mapHom x y = g.mapHom x y := fun x y => by
    cases x <;> cases y <;> simp [h]
  ext : 1
  have h_obj : ∀ X : E₁.Obj, f.functor.obj X = g.functor.obj X := fun X =>
    (f.obj_eq (Obj.to X)).trans (g.obj_eq (Obj.to X)).symm
  refine EnrichedFunctor.ext V h_obj fun X Y => ?_
  rw [← cancel_epi (eqToHom (E₁.hom_obj_eq (Obj.to X) (Obj.to Y)).symm),
    ← cancel_mono (eqToHom ((congr_arg₂ _ (g.obj_eq (Obj.to X)) (g.obj_eq (Obj.to Y))).trans
      (E₂.hom_obj_eq (Obj.to X) (Obj.to Y))))]
  simpa [Hom.mapHom, Category.assoc] using hmap (Obj.to X) (Obj.to Y)

private theorem Hom.comp_mapHom_aux {E₁ E₂ E₃ : EnrichedIdeal R}
    (f : Hom E₁ E₂) (g : Hom E₂ E₃) (x y : SmithObj) :
    eqToHom (E₁.hom_obj_eq x y).symm ≫ (f.functor.comp V g.functor).map (Obj.of x) (Obj.of y) ≫
      eqToHom ((congr_arg₂ _ (by rw [EnrichedFunctor.comp_obj, f.obj_eq, g.obj_eq])
        (by rw [EnrichedFunctor.comp_obj, f.obj_eq, g.obj_eq])).trans (E₃.hom_obj_eq x y)) =
    f.mapHom x y ≫ g.mapHom x y := by
  rcases f with ⟨⟨fo, fm, _, _⟩, hfo, _, _, _⟩
  rcases g with ⟨⟨go, gm, _, _⟩, hgo, _, _, _⟩
  obtain rfl : fo = fun u => u := funext hfo
  obtain rfl : go = fun u => u := funext hgo
  change eqToHom (E₁.hom_obj_eq x y).symm ≫
      (fm (Obj.of x) (Obj.of y) ≫ gm (Obj.of x) (Obj.of y)) ≫
      eqToHom (E₃.hom_obj_eq x y) =
    (eqToHom (E₁.hom_obj_eq x y).symm ≫ fm (Obj.of x) (Obj.of y) ≫
        eqToHom (E₂.hom_obj_eq x y)) ≫
      (eqToHom (E₂.hom_obj_eq x y).symm ≫ gm (Obj.of x) (Obj.of y) ≫
        eqToHom (E₃.hom_obj_eq x y))
  simp

/-- Helper assignment on hom-objects for constructing a morphism of `EnrichedIdeal`s from a map
`φ : E₁.I ⟶ E₂.I`. -/
def mapHomAux {E₁ E₂ : EnrichedIdeal R} (φ : E₁.I ⟶ E₂.I) :
    ∀ x y : SmithObj, smithHomObj R E₁.I x y ⟶ smithHomObj R E₂.I x y
  | .a, .a => 𝟙 R.X
  | .a, .b => 𝟙 R.X
  | .b, .b => 𝟙 R.X
  | .b, .a => φ

/-- Construct a morphism `E₁ ⟶ E₂` of `EnrichedIdeal`s from `φ : E₁.I ⟶ E₂.I` compatible with
`μL`, `μR`, `νL`, and `νR`. -/
def Hom.mkOfMapI {E₁ E₂ : EnrichedIdeal R} (φ : E₁.I ⟶ E₂.I)
    (hμL : E₁.μL ≫ φ = (R.X ◁ φ) ≫ E₂.μL)
    (hμR : E₁.μR ≫ φ = (φ ▷ R.X) ≫ E₂.μR)
    (hνL : E₁.νL = (R.X ◁ φ) ≫ E₂.νL)
    (hνR : E₁.νR = (φ ▷ R.X) ≫ E₂.νR) : Hom E₁ E₂ where
  functor :=
    { obj := fun x => Obj.of (Obj.to x)
      map := fun x y =>
        eqToHom (E₁.hom_obj_eq (Obj.to x) (Obj.to y)) ≫
          mapHomAux φ (Obj.to x) (Obj.to y) ≫
          eqToHom (E₂.hom_obj_eq (Obj.to x) (Obj.to y)).symm
      map_id := by
        intro x
        have h1 := E₁.idHom_a
        have h2 := E₁.idHom_b
        have h3 := E₂.idHom_a
        have h4 := E₂.idHom_b
        dsimp [idHom] at h1 h2 h3 h4
        rw [← cancel_mono (eqToHom (E₂.hom_obj_eq (Obj.to x) (Obj.to x)))]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        change eId V (Obj.of (Obj.to x)) ≫ eqToHom (E₁.hom_obj_eq (Obj.to x) (Obj.to x)) ≫
            mapHomAux φ (Obj.to x) (Obj.to x) =
          eId V (Obj.of (Obj.to x)) ≫ eqToHom (E₂.hom_obj_eq (Obj.to x) (Obj.to x))
        cases Obj.to x
        · dsimp [mapHomAux]
          rw [Category.comp_id, h1, h3]
        · dsimp [mapHomAux]
          rw [Category.comp_id, h2, h4]
      map_comp := by
        intro x y z
        change eComp V (Obj.of (Obj.to x)) (Obj.of (Obj.to y)) (Obj.of (Obj.to z)) ≫ _ = _
        rw [← cancel_epi (eqToHom (E₁.hom_obj_eq (Obj.to x) (Obj.to y)).symm ⊗ₘ
              eqToHom (E₁.hom_obj_eq (Obj.to y) (Obj.to z)).symm),
            ← cancel_mono (eqToHom (E₂.hom_obj_eq (Obj.to x) (Obj.to z)))]
        have hcomp : E₁.compHom (Obj.to x) (Obj.to y) (Obj.to z) ≫
            mapHomAux φ (Obj.to x) (Obj.to z) =
            (mapHomAux φ (Obj.to x) (Obj.to y) ⊗ₘ mapHomAux φ (Obj.to y) (Obj.to z)) ≫
              E₂.compHom (Obj.to x) (Obj.to y) (Obj.to z) := by
          cases Obj.to x <;> cases Obj.to y <;> cases Obj.to z <;>
            simp [mapHomAux, id_tensorHom, tensorHom_id, hμL, hμR, hνL, hνR]
        simpa [compHom, Category.assoc, tensorHom_comp_tensorHom_assoc] using hcomp }
  obj_eq _ := rfl
  map_a_a := by
    change eqToHom (E₁.hom_obj_eq .a .a).symm ≫
        (eqToHom (E₁.hom_obj_eq .a .a) ≫ 𝟙 R.X ≫ eqToHom (E₂.hom_obj_eq .a .a).symm) ≫
        eqToHom (E₂.hom_obj_eq .a .a) = 𝟙 R.X
    simp
  map_a_b := by
    change eqToHom (E₁.hom_obj_eq .a .b).symm ≫
        (eqToHom (E₁.hom_obj_eq .a .b) ≫ 𝟙 R.X ≫ eqToHom (E₂.hom_obj_eq .a .b).symm) ≫
        eqToHom (E₂.hom_obj_eq .a .b) = 𝟙 R.X
    simp
  map_b_b := by
    change eqToHom (E₁.hom_obj_eq .b .b).symm ≫
        (eqToHom (E₁.hom_obj_eq .b .b) ≫ 𝟙 R.X ≫ eqToHom (E₂.hom_obj_eq .b .b).symm) ≫
        eqToHom (E₂.hom_obj_eq .b .b) = 𝟙 R.X
    simp

@[simp, grind =]
theorem Hom.mkOfMapI_mapI {E₁ E₂ : EnrichedIdeal R} (φ : E₁.I ⟶ E₂.I)
    (hμL hμR hνL hνR) : (Hom.mkOfMapI φ hμL hμR hνL hνR).mapI = φ := by
  change eqToHom (E₁.hom_obj_eq .b .a).symm ≫
      (eqToHom (E₁.hom_obj_eq .b .a) ≫ φ ≫ eqToHom (E₂.hom_obj_eq .b .a).symm) ≫
      eqToHom (E₂.hom_obj_eq .b .a) = φ
  simp

/-- Identity morphism of an `EnrichedIdeal`. -/
def Hom.id (E : EnrichedIdeal R) : Hom E E :=
  Hom.mkOfMapI (𝟙 E.I) (by simp) (by simp) (by simp) (by simp)

/-- Composition of morphisms of `EnrichedIdeal`s. -/
def Hom.comp {E₁ E₂ E₃ : EnrichedIdeal R} (f : Hom E₁ E₂) (g : Hom E₂ E₃) : Hom E₁ E₃ where
  functor := f.functor.comp V g.functor
  obj_eq x := by rw [EnrichedFunctor.comp_obj, f.obj_eq, g.obj_eq]
  map_a_a := by rw [Hom.comp_mapHom_aux, f.mapHom_a_a, g.mapHom_a_a]; exact Category.comp_id _
  map_a_b := by rw [Hom.comp_mapHom_aux, f.mapHom_a_b, g.mapHom_a_b]; exact Category.comp_id _
  map_b_b := by rw [Hom.comp_mapHom_aux, f.mapHom_b_b, g.mapHom_b_b]; exact Category.comp_id _

theorem Hom.id_mapI_aux (E : EnrichedIdeal R) : (Hom.id E).mapI = 𝟙 E.I :=
  Hom.mkOfMapI_mapI _ _ _ _ _

theorem Hom.comp_mapHom {E₁ E₂ E₃ : EnrichedIdeal R} (f : Hom E₁ E₂) (g : Hom E₂ E₃)
    (x y : SmithObj) : (Hom.comp f g).mapHom x y = f.mapHom x y ≫ g.mapHom x y :=
  Hom.comp_mapHom_aux f g x y

instance instCategory (R : Mon V) : Category (EnrichedIdeal R) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext_mapI (by
    change (Hom.comp (Hom.id _) f).mapHom .b .a = f.mapI
    rw [Hom.comp_mapHom]
    change (Hom.id _).mapI ≫ f.mapI = f.mapI
    rw [Hom.id_mapI_aux, Category.id_comp])
  comp_id f := Hom.ext_mapI (by
    change (Hom.comp f (Hom.id _)).mapHom .b .a = f.mapI
    rw [Hom.comp_mapHom]
    change f.mapI ≫ (Hom.id _).mapI = f.mapI
    rw [Hom.id_mapI_aux, Category.comp_id])
  assoc f g h := Hom.ext_mapI (by simp only [Hom.mapI, Hom.comp_mapHom, Category.assoc])

@[ext]
theorem hom_ext {E₁ E₂ : EnrichedIdeal R} {f g : E₁ ⟶ E₂} (h : f.mapI = g.mapI) : f = g :=
  Hom.ext_mapI h

@[simp, grind =]
theorem id_mapI (E : EnrichedIdeal R) : (𝟙 E : E ⟶ E).mapI = 𝟙 E.I :=
  Hom.id_mapI_aux E

@[simp, grind =]
theorem comp_mapI {E₁ E₂ E₃ : EnrichedIdeal R} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) :
    (f ≫ g).mapI = f.mapI ≫ g.mapI :=
  Hom.comp_mapHom f g .b .a

theorem Hom.compHom_mapHom {E₁ E₂ : EnrichedIdeal R} (f : E₁ ⟶ E₂) (x y z : SmithObj) :
    E₁.compHom x y z ≫ f.mapHom x z = (f.mapHom x y ⊗ₘ f.mapHom y z) ≫ E₂.compHom x y z := by
  rcases f with ⟨⟨fo, fm, fid, fcomp⟩, hfo, _, _, _⟩
  obtain rfl : fo = fun u => u := funext hfo
  change ((eqToHom (E₁.hom_obj_eq x y).symm ⊗ₘ eqToHom (E₁.hom_obj_eq y z).symm) ≫
        eComp V (Obj.of x) (Obj.of y) (Obj.of z) ≫ eqToHom (E₁.hom_obj_eq x z)) ≫
      (eqToHom (E₁.hom_obj_eq x z).symm ≫ fm (Obj.of x) (Obj.of z) ≫
        eqToHom (E₂.hom_obj_eq x z)) =
    ((eqToHom (E₁.hom_obj_eq x y).symm ≫ fm (Obj.of x) (Obj.of y) ≫
        eqToHom (E₂.hom_obj_eq x y)) ⊗ₘ
      (eqToHom (E₁.hom_obj_eq y z).symm ≫ fm (Obj.of y) (Obj.of z) ≫
        eqToHom (E₂.hom_obj_eq y z))) ≫
      ((eqToHom (E₂.hom_obj_eq x y).symm ⊗ₘ eqToHom (E₂.hom_obj_eq y z).symm) ≫
        eComp V (Obj.of x) (Obj.of y) (Obj.of z) ≫ eqToHom (E₂.hom_obj_eq x z))
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (eComp V _ _ _), fcomp]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  rfl

@[reassoc]
theorem Hom.μL_mapI {E₁ E₂ : EnrichedIdeal R} (f : E₁ ⟶ E₂) :
    E₁.μL ≫ f.mapI = (R.X ◁ f.mapI) ≫ E₂.μL := by
  simpa [id_tensorHom] using f.compHom_mapHom .b .b .a

@[reassoc]
theorem Hom.μR_mapI {E₁ E₂ : EnrichedIdeal R} (f : E₁ ⟶ E₂) :
    E₁.μR ≫ f.mapI = (f.mapI ▷ R.X) ≫ E₂.μR := by
  simpa [tensorHom_id] using f.compHom_mapHom .b .a .a

@[reassoc]
theorem Hom.νL_eq_mapI {E₁ E₂ : EnrichedIdeal R} (f : E₁ ⟶ E₂) :
    (R.X ◁ f.mapI) ≫ E₂.νL = E₁.νL := by
  simpa [id_tensorHom] using (f.compHom_mapHom .a .b .a).symm

@[reassoc (attr := simp)]
theorem Hom.mapI_comp_j {E₁ E₂ : EnrichedIdeal R} (f : E₁ ⟶ E₂) :
    f.mapI ≫ E₂.j = E₁.j := by
  rw [j_def, j_def, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, f.νL_eq_mapI]

end EnrichedIdeal

/-- Functorial extraction of a `SmithIdeal R` from an `EnrichedIdeal R`. -/
@[simps, implicit_reducible]
def toSmithIdealFunctor (R : Mon V) : EnrichedIdeal R ⥤ SmithIdeal R where
  obj E := E.toSmithIdeal
  map f :=
    { hom :=
        { hom := f.mapI
          left_act_hom := f.μL_mapI
          right_act_hom := f.μR_mapI }
      w := by ext; exact f.mapI_comp_j }
  map_id E := by ext; simp
  map_comp f g := by ext; simp

/-- Functorial construction of an `EnrichedIdeal R` from a `SmithIdeal R`. -/
@[simps obj, implicit_reducible]
def toEnrichedIdealFunctor (R : Mon V) : SmithIdeal R ⥤ EnrichedIdeal R where
  obj J := J.toEnrichedIdeal
  map {J₁ J₂} g := EnrichedIdeal.Hom.mkOfMapI g.hom.hom
    (by simp)
    (by simp)
    (by
      rw [J₁.toEnrichedIdeal_νL, J₂.toEnrichedIdeal_νL]
      change J₁.bimod.actLeft ≫ J₁.j.hom =
        (R.X ◁ g.hom.hom) ≫ J₂.bimod.actLeft ≫ J₂.j.hom
      rw [← g.hom.left_act_hom_assoc, SmithIdeal.w_hom])
    (by
      rw [J₁.toEnrichedIdeal_νR, J₂.toEnrichedIdeal_νR]
      change J₁.bimod.actRight ≫ J₁.j.hom =
        (g.hom.hom ▷ R.X) ≫ J₂.bimod.actRight ≫ J₂.j.hom
      rw [← g.hom.right_act_hom_assoc, SmithIdeal.w_hom])
  map_id J := EnrichedIdeal.hom_ext (by simp)
  map_comp f g := EnrichedIdeal.hom_ext (by simp)

@[simp] theorem toEnrichedIdealFunctor_map_mapI {R : Mon V} {J₁ J₂ : SmithIdeal R}
    (g : J₁ ⟶ J₂) : ((toEnrichedIdealFunctor R).map g).mapI = g.hom.hom := by
  dsimp [toEnrichedIdealFunctor]
  exact EnrichedIdeal.Hom.mkOfMapI_mapI _ _ _ _ _

/-- Unit natural isomorphism `𝟭 (EnrichedIdeal R) ≅ toSmithIdealFunctor R ⋙
toEnrichedIdealFunctor R`. -/
def enrichedIdealUnitIso (R : Mon V) :
    𝟭 (EnrichedIdeal R) ≅ toSmithIdealFunctor R ⋙ toEnrichedIdealFunctor R :=
  NatIso.ofComponents
    (fun E =>
      { hom := EnrichedIdeal.Hom.mkOfMapI (E₁ := E) (E₂ := E.toSmithIdeal.toEnrichedIdeal) (𝟙 E.I)
          (by simp) (by simp)
          (by
            change E.νL = (R.X ◁ 𝟙 E.I) ≫ E.toSmithIdeal.toEnrichedIdeal.νL
            rw [whiskerLeft_id, Category.id_comp, SmithIdeal.toEnrichedIdeal_νL]
            exact E.νL_eq_μL_comp_j)
          (by
            change E.νR = (𝟙 E.I ▷ R.X) ≫ E.toSmithIdeal.toEnrichedIdeal.νR
            rw [id_whiskerRight, Category.id_comp, SmithIdeal.toEnrichedIdeal_νR]
            exact E.νR_eq_μR_comp_j)
        inv := EnrichedIdeal.Hom.mkOfMapI (E₁ := E.toSmithIdeal.toEnrichedIdeal) (E₂ := E) (𝟙 E.I)
          (by simp) (by simp)
          (by
            change E.toSmithIdeal.toEnrichedIdeal.νL = (R.X ◁ 𝟙 E.I) ≫ E.νL
            rw [whiskerLeft_id, Category.id_comp, SmithIdeal.toEnrichedIdeal_νL]
            exact E.νL_eq_μL_comp_j.symm)
          (by
            change E.toSmithIdeal.toEnrichedIdeal.νR = (𝟙 E.I ▷ R.X) ≫ E.νR
            rw [id_whiskerRight, Category.id_comp, SmithIdeal.toEnrichedIdeal_νR]
            exact E.νR_eq_μR_comp_j.symm)
        hom_inv_id := EnrichedIdeal.hom_ext (by
          rw [EnrichedIdeal.comp_mapI, EnrichedIdeal.id_mapI,
            EnrichedIdeal.Hom.mkOfMapI_mapI, EnrichedIdeal.Hom.mkOfMapI_mapI]
          exact Category.comp_id (𝟙 E.I))
        inv_hom_id := EnrichedIdeal.hom_ext (by
          rw [EnrichedIdeal.comp_mapI, EnrichedIdeal.id_mapI,
            EnrichedIdeal.Hom.mkOfMapI_mapI, EnrichedIdeal.Hom.mkOfMapI_mapI]
          exact Category.comp_id (𝟙 E.I)) })
    (fun {E₁ E₂} f => EnrichedIdeal.hom_ext (by
      change (f ≫ _).mapI =
        (_ ≫ (toEnrichedIdealFunctor R).map ((toSmithIdealFunctor R).map f)).mapI
      rw [EnrichedIdeal.comp_mapI, EnrichedIdeal.comp_mapI,
        EnrichedIdeal.Hom.mkOfMapI_mapI, EnrichedIdeal.Hom.mkOfMapI_mapI,
        toEnrichedIdealFunctor_map_mapI, toSmithIdealFunctor_map_hom_hom]
      exact (Category.comp_id f.mapI).trans (Category.id_comp f.mapI).symm))

/-- Counit natural isomorphism `toEnrichedIdealFunctor R ⋙ toSmithIdealFunctor R ≅
𝟭 (SmithIdeal R)`. -/
def enrichedIdealCounitIso (R : Mon V) :
    toEnrichedIdealFunctor R ⋙ toSmithIdealFunctor R ≅ 𝟭 (SmithIdeal R) :=
  NatIso.ofComponents
    (fun J => SmithIdeal.isoMk (J₁ := J.toEnrichedIdeal.toSmithIdeal) (J₂ := J)
      (Bimod.isoOfIso (P := J.toEnrichedIdeal.toBimod) (Q := J.bimod)
        (Iso.refl J.bimod.X) (by simp) (by simp))
      (by ext; change 𝟙 J.bimod.X ≫ J.j.hom = J.toEnrichedIdeal.j; simp))
    (fun {J₁ J₂} g => by
      ext
      dsimp [Functor.comp, SmithIdeal.isoMk, Bimod.isoOfIso]
      rw [Category.comp_id, Category.id_comp, toEnrichedIdealFunctor_map_mapI])

/-- Equivalence of categories `EnrichedIdeal R ≌ SmithIdeal R` between Jeff Smith's enriched
Ideals and central `R`-`R`-bimodule morphisms. -/
def enrichedIdealCatEquivalence (R : Mon V) : EnrichedIdeal R ≌ SmithIdeal R where
  functor := toSmithIdealFunctor R
  inverse := toEnrichedIdealFunctor R
  unitIso := enrichedIdealUnitIso R
  counitIso := enrichedIdealCounitIso R
  functor_unitIso_comp E := by
    ext
    simp [enrichedIdealUnitIso, enrichedIdealCounitIso]

end Papers.arxiv_2208_07941
