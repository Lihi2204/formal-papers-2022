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

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Thin
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Categories, Examples, Words, and Special Morphisms

Formalization of Section 2 and Subsection 2.1 of
"Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
curiosa" (`arXiv:2211.14421`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Three-object thin categories (`fig-cat-01`)**: `ThreeObjType`, `ThreeObj`, `threeObjRel`,
  `instPreorderThreeObj`, `threeObj_hom_nonempty_iff`, `threeObj_isThin_and_axioms`,
  `type1_hom_nonempty_iff`, `type1_hom_self_unique`, `type2_arrow_AB`, `type2_no_arrow_BA`,
  `type2_no_arrow_AC`, `type3Diag_iso_AB`, `type3Diag_no_arrow_AC`, `type3Cap_arrows`,
  `type4Cap_chain_iff`, `type4Cap_comp_eq`, `type6_unique_hom`, `type6_all_iso`, `type6_comp_eq`
- **Non-category obstructions**: `not_categoryStruct_of_not_refl`,
  `not_categoryStruct_of_not_trans`, `fin3Lt_no_categoryStruct`, `nonTransRel`,
  `nonTransRel_no_categoryStruct`, `nonTransReflRel`, `nonTransReflRel_no_categoryStruct`
- **Standard mathematical categories**: `posHomEquiv`, `grpHomEquiv`, `rngHomEquiv`,
  `standardCategories_sanity`, `standardCategories_examples`
- **Category of words `Mots` (`fig-cat-02`)**: `WordMor`, `WordCat`, `instCategoryWordCat`,
  `wordCat_hom_def`, `wordCat_id_def`, `wordCat_comp_def`, `singleLetter`,
  `singleLetter_def`, `singleLetter_ne_id`, `word_single_ne_id`, `wordPow`,
  `wordPow_injective`, `MotsLetter`, `Mots.A_ne_id`, `Mots.S_ne_id`, `Mots.A_comp_A`,
  `Mots.A_comp_AA`, `Mots.A_comp_AAA`, `Mots.AM_comp_MAT`, `Mots.AMMAT_comp_TAS`,
  `Mots.S_comp_four`
- **Special morphisms**: `isIso_iff_exists_inverse`, `mono_iff_left_cancel`,
  `epi_iff_right_cancel`, `types_isIso_iff_bijective`, `types_mono_iff_injective`,
  `types_epi_iff_surjective`, `finFiveIso`, `finFiveIso_hom_ne_id`,
  `types_nonempty_iso_iff_card_eq`, `nonempty_iso_of_card_five`

## Source correspondence

- Section 2 (`\label{fig-cat-01}` and lines 365–448): category axioms, the six three-object
  thin preorder categories (`type1`, `type2`, `type3Diag`, `type3Cap`, `type4Cap`, `type6`),
  asymmetry of arrow existence, and irreflexive/non-transitive relation obstructions (line 428).
- Section 2 (lines 450–506): canonical bundled categories `Type u` ($\mathrm{Set}$),
  `PartOrd.{u}` ($\mathrm{Pos}$), `GrpCat.{u}` ($\mathrm{Grp}$), `RingCat.{u}` ($\mathrm{Rng}$),
  `ModuleCat.{v, u} k` ($\mathrm{Vect}$), and `TopCat.{u}` ($\mathrm{Top}$).
- Section 2 (`\label{fig-cat-02}` and lines 508–554): word category `WordCat α` (`Mots`) and
  explicit compositions on `{A, M, T, S}`.
- Subsection 2.1 (lines 557–625): characterizations of isomorphisms, monomorphisms, and
  epimorphisms in general categories and in `Type u`, plus a concrete 5-element isomorphism.

## Formalization notes

- In `fig-cat-01`, the diagram numbering `#3`, `#4`, `#5` corresponds to caption Types 5
  ($A \leftrightarrow B$), 3 ($A \to B, A \to C$), and 4 ($A \to B, A \to C, B \to C$),
  respectively; all six configurations are formalized as `ThreeObjType`.
- In `fig-cat-02`, the identity loop on `S` is printed as `1_T` in the diagram while the caption
  denotes it `1_S`.
- In Subsection 2.1 (line 614), the paragraph characterizing monomorphisms in $\mathrm{Set}$ prints
  *isomorfismos* where *monomorfismos* is meant; both `types_mono_iff_injective` and
  `types_isIso_iff_bijective` are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2211_14421

open CategoryTheory

/-! ### 1. Category axioms, three-object thin categories, and non-category obstructions -/

section ThreeObjectCategories

/-- The six thin three-object category configurations of the first figure:
`type1` (discrete), `type2` (single arrow `0 → 1`), `type3Diag` (mutual `0 ↔ 1`, diagram `#3` /
caption Type 5), `type3Cap` (fork `0 → 1, 0 → 2`, caption Type 3 / diagram `#4`),
`type4Cap` (chain `0 → 1 → 2`, caption Type 4 / diagram `#5`), and `type6` (complete). -/
inductive ThreeObjType
  | type1
  | type2
  | type3Diag
  | type3Cap
  | type4Cap
  | type6
  deriving DecidableEq

/-- Wrapper around `Fin 3` indexed by `ThreeObjType`, representing the three objects `A` (`0`),
`B` (`1`), and `C` (`2`) with their corresponding preorder structure. -/
@[ext]
structure ThreeObj (t : ThreeObjType) where
  /-- The underlying object index in `Fin 3` (`0` for `A`, `1` for `B`, `2` for `C`). -/
  val : Fin 3
  deriving DecidableEq

/-- Distinguished object `A` (`0`) in `ThreeObj t`. -/
def threeObjA (t : ThreeObjType) : ThreeObj t := ⟨0⟩

/-- Distinguished object `B` (`1`) in `ThreeObj t`. -/
def threeObjB (t : ThreeObjType) : ThreeObj t := ⟨1⟩

/-- Distinguished object `C` (`2`) in `ThreeObj t`. -/
def threeObjC (t : ThreeObjType) : ThreeObj t := ⟨2⟩

/-- The defining reachability relation on `Fin 3` for each of the six three-object thin
categories. -/
def threeObjRel : ThreeObjType → Fin 3 → Fin 3 → Prop
  | .type1, a, b => a = b
  | .type2, a, b => a = b ∨ (a = 0 ∧ b = 1)
  | .type3Diag, a, b => a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  | .type3Cap, a, b => a = b ∨ (a = 0 ∧ (b = 1 ∨ b = 2))
  | .type4Cap, a, b => a ≤ b
  | .type6, _, _ => True

/-- Decidability of the reachability relation `threeObjRel t` on `Fin 3`. -/
instance instDecidableThreeObjRel (t : ThreeObjType) (a b : Fin 3) :
    Decidable (threeObjRel t a b) := by
  cases t <;> dsimp [threeObjRel] <;> infer_instance

/-- Every configuration in `threeObjRel` is reflexive (giving identity morphisms). -/
theorem threeObjRel_refl (t : ThreeObjType) (a : Fin 3) : threeObjRel t a a := by
  cases t with
  | type1 => rfl
  | type2 => exact Or.inl rfl
  | type3Diag => exact Or.inl rfl
  | type3Cap => exact Or.inl rfl
  | type4Cap => exact le_refl a
  | type6 => trivial

/-- Every configuration in `threeObjRel` is transitive (giving arrow composition). -/
theorem threeObjRel_trans (t : ThreeObjType) {a b c : Fin 3}
    (hab : threeObjRel t a b) (hbc : threeObjRel t b c) : threeObjRel t a c := by
  cases t with
  | type1 => exact hab.trans hbc
  | type2 =>
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h0, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h0 (by decide)
  | type3Diag =>
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h10, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd h10 (by decide)
      · exact Or.inl rfl
    · rcases hbc with rfl | ⟨_, rfl⟩ | ⟨h01, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact absurd h01 (by decide)
  | type3Cap =>
    rcases hab with rfl | ⟨rfl, hb⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h0, _⟩
      · exact Or.inr ⟨rfl, hb⟩
      · exfalso
        rcases hb with rfl | rfl <;> exact absurd h0 (by decide)
  | type4Cap => exact le_trans hab hbc
  | type6 => trivial

/-- Preorder instance on `ThreeObj t` induced by `threeObjRel t`. -/
instance instPreorderThreeObj (t : ThreeObjType) : Preorder (ThreeObj t) where
  le x y := threeObjRel t x.val y.val
  le_refl x := threeObjRel_refl t x.val
  le_trans _ _ _ := threeObjRel_trans t

/-- Decidability of `≤` on `ThreeObj t`. -/
instance instDecidableLeThreeObj (t : ThreeObjType) (x y : ThreeObj t) :
    Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (threeObjRel t x.val y.val))

@[simp]
theorem threeObj_le_iff {t : ThreeObjType} {x y : ThreeObj t} :
    x ≤ y ↔ threeObjRel t x.val y.val :=
  Iff.rfl

/-- Characterization of the Hom-sets of `ThreeObj t` in terms of `threeObjRel`. -/
theorem threeObj_hom_nonempty_iff {t : ThreeObjType} {x y : ThreeObj t} :
    Nonempty (x ⟶ y) ↔ threeObjRel t x.val y.val :=
  ⟨fun ⟨f⟩ => f.le, fun h => ⟨homOfLE h⟩⟩

/-- Every `ThreeObj t` forms a small thin category via `Preorder.smallCategory`. -/
theorem threeObj_isThin_and_axioms (t : ThreeObjType) :
    Quiver.IsThin (ThreeObj t) ∧
      (∀ {x y : ThreeObj t} (f : x ⟶ y), 𝟙 x ≫ f = f ∧ f ≫ 𝟙 y = f) ∧
      (∀ {w x y z : ThreeObj t} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z),
        (f ≫ g) ≫ h = f ≫ g ≫ h) :=
  ⟨inferInstance, fun f => ⟨Category.id_comp f, Category.comp_id f⟩,
    fun f g h => Category.assoc f g h⟩

/-- In the discrete category `type1`, morphisms exist only between equal objects. -/
theorem type1_hom_nonempty_iff {x y : ThreeObj .type1} :
    Nonempty (x ⟶ y) ↔ x = y := by
  rw [threeObj_hom_nonempty_iff, threeObjRel, ThreeObj.ext_iff]

/-- Every object in `type1` has a unique endomorphism, namely the identity. -/
@[instance_reducible]
def type1_hom_self_unique (x : ThreeObj .type1) : Unique (x ⟶ x) where
  default := 𝟙 x
  uniq f := Subsingleton.elim f (𝟙 x)

/-- In `type2`, there is a morphism from `A` (`0`) to `B` (`1`). -/
def type2F : threeObjA .type2 ⟶ threeObjB .type2 :=
  homOfLE (Or.inr ⟨rfl, rfl⟩)

/-- In `type2`, there is a morphism `A ⟶ B`. -/
theorem type2_arrow_AB : Nonempty (threeObjA .type2 ⟶ threeObjB .type2) :=
  ⟨type2F⟩

/-- In `type2`, there is no morphism `B ⟶ A`, showing that `A ⟶ B` does not imply `B ⟶ A`. -/
theorem type2_no_arrow_BA : IsEmpty (threeObjB .type2 ⟶ threeObjA .type2) :=
  ⟨fun f => by
    have h : threeObjRel .type2 1 0 := f.le
    simp [threeObjRel] at h⟩

/-- In `type2`, there is no morphism `A ⟶ C`. -/
theorem type2_no_arrow_AC : IsEmpty (threeObjA .type2 ⟶ threeObjC .type2) :=
  ⟨fun f => by
    have h : threeObjRel .type2 0 2 := f.le
    simp [threeObjRel] at h⟩

/-- Forward morphism `A ⟶ B` in `type3Diag`. -/
def type3DiagF : threeObjA .type3Diag ⟶ threeObjB .type3Diag :=
  homOfLE (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Backward morphism `B ⟶ A` in `type3Diag`. -/
def type3DiagG : threeObjB .type3Diag ⟶ threeObjA .type3Diag :=
  homOfLE (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- In `type3Diag`, `A` and `B` are isomorphic via the mutual arrows `type3DiagF` and
`type3DiagG`. -/
def type3Diag_iso_AB : threeObjA .type3Diag ≅ threeObjB .type3Diag where
  hom := type3DiagF
  inv := type3DiagG

/-- In `type3Diag`, there is no arrow between `A` and `C`. -/
theorem type3Diag_no_arrow_AC : IsEmpty (threeObjA .type3Diag ⟶ threeObjC .type3Diag) :=
  ⟨fun f => by
    have h : threeObjRel .type3Diag 0 2 := f.le
    simp [threeObjRel] at h⟩

/-- Morphism `A ⟶ B` in the fork category `type3Cap`. -/
def type3CapF : threeObjA .type3Cap ⟶ threeObjB .type3Cap :=
  homOfLE (Or.inr ⟨rfl, Or.inl rfl⟩)

/-- Morphism `A ⟶ C` in the fork category `type3Cap`. -/
def type3CapH : threeObjA .type3Cap ⟶ threeObjC .type3Cap :=
  homOfLE (Or.inr ⟨rfl, Or.inr rfl⟩)

/-- In `type3Cap`, `A` maps to both `B` and `C`, while `B` and `C` have no arrows between them. -/
theorem type3Cap_arrows :
    Nonempty (threeObjA .type3Cap ⟶ threeObjB .type3Cap) ∧
      Nonempty (threeObjA .type3Cap ⟶ threeObjC .type3Cap) ∧
      IsEmpty (threeObjB .type3Cap ⟶ threeObjC .type3Cap) ∧
      IsEmpty (threeObjC .type3Cap ⟶ threeObjB .type3Cap) := by
  refine ⟨⟨type3CapF⟩, ⟨type3CapH⟩, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · have h : threeObjRel .type3Cap 1 2 := f.le
    simp [threeObjRel] at h
  · have h : threeObjRel .type3Cap 2 1 := f.le
    simp [threeObjRel] at h

/-- Explicit description of `threeObjRel .type4Cap` as reflexivity plus `0 → 1, 0 → 2, 1 → 2`. -/
theorem type4Cap_chain_iff (a b : Fin 3) :
    threeObjRel .type4Cap a b ↔ a = b ∨ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ b = 2) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  simp only [threeObjRel, Fin.le_def, Fin.ext_iff]
  change a ≤ b ↔ a = b ∨ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ b = 2)
  omega

/-- Morphism `A ⟶ B` in the chain category `type4Cap`. -/
def type4CapF : threeObjA .type4Cap ⟶ threeObjB .type4Cap :=
  homOfLE (by decide)

/-- Morphism `B ⟶ C` in the chain category `type4Cap`. -/
def type4CapI : threeObjB .type4Cap ⟶ threeObjC .type4Cap :=
  homOfLE (by decide)

/-- Morphism `A ⟶ C` in the chain category `type4Cap`. -/
def type4CapH : threeObjA .type4Cap ⟶ threeObjC .type4Cap :=
  homOfLE (by decide)

/-- In `type4Cap`, composing `A ⟶ B` with `B ⟶ C` equals the unique morphism `A ⟶ C`, while
`C ⟶ A` is empty. -/
theorem type4Cap_comp_eq :
    type4CapF ≫ type4CapI = type4CapH ∧
      IsEmpty (threeObjC .type4Cap ⟶ threeObjA .type4Cap) := by
  refine ⟨Subsingleton.elim _ _, ⟨fun f => ?_⟩⟩
  have h : (2 : Fin 3) ≤ 0 := f.le
  exact absurd h (by decide)

/-- In the complete three-object thin category `type6`, every Hom-set has a unique morphism. -/
@[instance_reducible]
def type6_unique_hom (x y : ThreeObj .type6) : Unique (x ⟶ y) where
  default := homOfLE trivial
  uniq f := Subsingleton.elim f _

/-- Every pair of objects in `type6` is isomorphic. -/
def type6_all_iso (x y : ThreeObj .type6) : x ≅ y :=
  iso_of_both_ways (homOfLE trivial) (homOfLE trivial)

/-- Any composable triple of morphisms in `type6` commutes. -/
theorem type6_comp_eq {x y z : ThreeObj .type6} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    f ≫ g = h :=
  Subsingleton.elim _ _

end ThreeObjectCategories

section NonCategoryObstructions

/-- Any non-reflexive relation cannot underlie a `CategoryStruct` (identity arrows fail). -/
theorem not_categoryStruct_of_not_refl {α : Type*} {r : α → α → Prop}
    (C : CategoryStruct α) (hr : ∀ x y, Nonempty (C.Hom x y) ↔ r x y)
    (hx : ∃ x, ¬ r x x) : False := by
  obtain ⟨x, hnx⟩ := hx
  exact hnx ((hr x x).1 ⟨C.id x⟩)

/-- Any non-transitive relation cannot underlie a `CategoryStruct` (composition fails). -/
theorem not_categoryStruct_of_not_trans {α : Type*} {r : α → α → Prop}
    (C : CategoryStruct α) (hr : ∀ x y, Nonempty (C.Hom x y) ↔ r x y)
    (ht : ∃ x y z, r x y ∧ r y z ∧ ¬ r x z) : False := by
  obtain ⟨x, y, z, hxy, hyz, hnxz⟩ := ht
  obtain ⟨f⟩ := (hr x y).2 hxy
  obtain ⟨g⟩ := (hr y z).2 hyz
  exact hnxz ((hr x z).1 ⟨C.comp f g⟩)

/-- Strict order `<` on `Fin 3` cannot form a `CategoryStruct` because it lacks identities. -/
theorem fin3Lt_no_categoryStruct (C : CategoryStruct (Fin 3))
    (hr : ∀ a b : Fin 3, Nonempty (C.Hom a b) ↔ a < b) : False :=
  not_categoryStruct_of_not_refl C hr ⟨0, lt_irrefl 0⟩

/-- Non-transitive relation on `Fin 3` with edges `0 → 1` and `1 → 2` but no edge `0 → 2`. -/
def nonTransRel (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- `nonTransRel` cannot underlie a `CategoryStruct` because composition fails at `(0, 1, 2)`. -/
theorem nonTransRel_no_categoryStruct (C : CategoryStruct (Fin 3))
    (hr : ∀ a b : Fin 3, Nonempty (C.Hom a b) ↔ nonTransRel a b) : False :=
  not_categoryStruct_of_not_trans C hr
    ⟨0, 1, 2, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by simp [nonTransRel]⟩

/-- Reflexive closure of `nonTransRel`, which has identity arrows yet still lacks composition. -/
def nonTransReflRel (a b : Fin 3) : Prop :=
  a = b ∨ nonTransRel a b

/-- `nonTransReflRel` still cannot underlie a `CategoryStruct` because composition of `0 → 1` and
`1 → 2` fails. -/
theorem nonTransReflRel_no_categoryStruct (C : CategoryStruct (Fin 3))
    (hr : ∀ a b : Fin 3, Nonempty (C.Hom a b) ↔ nonTransReflRel a b) : False :=
  not_categoryStruct_of_not_trans C hr
    ⟨0, 1, 2, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩),
      by simp [nonTransReflRel, nonTransRel]⟩

end NonCategoryObstructions

/-! ### 2. Standard mathematical categories (`Set`, `Pos`, `Grp`, `Rng`, `Vect`, `Top`) -/

section StandardCategories

universe v u

/-- Equivalence between morphisms in `PartOrd` ($\mathrm{Pos}$) and monotone maps `X →o Y`. -/
def posHomEquiv (X Y : PartOrd.{u}) : (X ⟶ Y) ≃ (X →o Y) where
  toFun f := f.hom
  invFun f := PartOrd.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem posHomEquiv_apply {X Y : PartOrd.{u}} (f : X ⟶ Y) : posHomEquiv X Y f = f.hom :=
  rfl

@[simp]
theorem posHomEquiv_symm_apply {X Y : PartOrd.{u}} (f : X →o Y) :
    (posHomEquiv X Y).symm f = PartOrd.ofHom f :=
  rfl

/-- Equivalence between morphisms in `GrpCat` ($\mathrm{Grp}$) and group homomorphisms
`X →* Y`. -/
def grpHomEquiv (X Y : GrpCat.{u}) : (X ⟶ Y) ≃ (X →* Y) where
  toFun f := f.hom
  invFun f := GrpCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem grpHomEquiv_apply {X Y : GrpCat.{u}} (f : X ⟶ Y) : grpHomEquiv X Y f = f.hom :=
  rfl

@[simp]
theorem grpHomEquiv_symm_apply {X Y : GrpCat.{u}} (f : X →* Y) :
    (grpHomEquiv X Y).symm f = GrpCat.ofHom f :=
  rfl

/-- Equivalence between morphisms in `RingCat` ($\mathrm{Rng}$) and ring homomorphisms
`R →+* S`. -/
def rngHomEquiv (R S : RingCat.{u}) : (R ⟶ S) ≃ (R →+* S) where
  toFun f := f.hom
  invFun f := RingCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rngHomEquiv_apply {R S : RingCat.{u}} (f : R ⟶ S) : rngHomEquiv R S f = f.hom :=
  rfl

@[simp]
theorem rngHomEquiv_symm_apply {R S : RingCat.{u}} (f : R →+* S) :
    (rngHomEquiv R S).symm f = RingCat.ofHom f :=
  rfl

/-- Sanity check verifying the canonical `Category` instances and morphism descriptions for
`Type u` ($\mathrm{Set}$), `PartOrd.{u}` ($\mathrm{Pos}$), `GrpCat.{u}` ($\mathrm{Grp}$),
`RingCat.{u}` ($\mathrm{Rng}$), `ModuleCat.{v, u} k` ($\mathrm{Vect}$), and
`TopCat.{u}` ($\mathrm{Top}$), including composition agreement with function/homomorphism
composition. -/
theorem standardCategories_sanity (k : Type u) [Field k] :
    (Nonempty (Category.{u} (Type u)) ∧
      ∀ {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z),
        TypeCat.homEquiv (f ≫ g) = TypeCat.homEquiv g ∘ TypeCat.homEquiv f) ∧
    (Nonempty (Category.{u} PartOrd.{u}) ∧
      ∀ {X Y Z : PartOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        posHomEquiv X Z (f ≫ g) = (posHomEquiv Y Z g).comp (posHomEquiv X Y f)) ∧
    (Nonempty (Category.{u} GrpCat.{u}) ∧
      ∀ {X Y Z : GrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        grpHomEquiv X Z (f ≫ g) = (grpHomEquiv Y Z g).comp (grpHomEquiv X Y f)) ∧
    (Nonempty (Category.{u} RingCat.{u}) ∧
      ∀ {R S T : RingCat.{u}} (f : R ⟶ S) (g : S ⟶ T),
        rngHomEquiv R T (f ≫ g) = (rngHomEquiv S T g).comp (rngHomEquiv R S f)) ∧
    (Nonempty (Category.{v} (ModuleCat.{v, u} k)) ∧
      ∀ {M N P : ModuleCat.{v, u} k} (f : M ⟶ N) (g : N ⟶ P),
        ModuleCat.homEquiv (f ≫ g) =
          (ModuleCat.homEquiv g).comp (ModuleCat.homEquiv f)) ∧
    (Nonempty (Category.{u} TopCat.{u}) ∧
      ∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        TopCat.Hom.equivContinuousMap X Z (f ≫ g) =
          (TopCat.Hom.equivContinuousMap Y Z g).comp
            (TopCat.Hom.equivContinuousMap X Y f)) := by
  refine ⟨⟨⟨inferInstance⟩, fun _ _ => rfl⟩, ⟨⟨inferInstance⟩, fun _ _ => rfl⟩,
    ⟨⟨inferInstance⟩, fun _ _ => rfl⟩, ⟨⟨inferInstance⟩, fun _ _ => rfl⟩,
    ⟨⟨inferInstance⟩, fun _ _ => rfl⟩, ⟨⟨inferInstance⟩, fun _ _ => rfl⟩⟩

/-- Concrete non-identity morphisms and composition checks in each of the six standard
categories (`Type`, `PartOrd`, `GrpCat`, `RingCat`, `ModuleCat`, `TopCat`). -/
theorem standardCategories_examples (k : Type) [Field k] :
    (let f : ℕ ⟶ ℕ := TypeCat.ofHom Nat.succ
     let g : ℕ ⟶ ℕ := TypeCat.ofHom (· * 2)
     (f ≫ g) 3 = 8) ∧
    (let X : PartOrd := PartOrd.of (Fin 3)
     let f : X ⟶ X := PartOrd.ofHom ⟨fun i => if i = 0 then 0 else 2,
       fun a b hab => by
         revert a b hab
         decide⟩
     f 0 = 0 ∧ f 1 = 2) ∧
    (let sq : GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of (Multiplicative ℤ) := GrpCat.ofHom
       { toFun := fun x => x * x
         map_one' := mul_one 1
         map_mul' := fun x y => mul_mul_mul_comm x y x y }
     (sq ≫ sq) (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (4 : ℤ)) ∧
    (let R : RingCat := RingCat.of ℤ
     let S : RingCat := RingCat.of k
     let cast : R ⟶ S := RingCat.ofHom (Int.castRingHom k)
     cast (1 + 1) = 2) ∧
    (let V : ModuleCat k := ModuleCat.of k k
     let double : V ⟶ V := ModuleCat.ofHom ((2 : k) • LinearMap.id)
     double 1 = 2) ∧
    (let T : TopCat := TopCat.discrete.obj Bool
     let swap : T ⟶ T := TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩
     (swap ≫ swap) true = true) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
  · change (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ)) *
        (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ)) =
      Multiplicative.ofAdd (4 : ℤ)
    rw [← ofAdd_add, ← ofAdd_add]
    norm_num
  · change Int.castRingHom k (1 + 1) = 2
    norm_num
  · change ((2 : k) • (LinearMap.id : k →ₗ[k] k)) 1 = 2
    simp

end StandardCategories

/-! ### 3. Category of words `Mots` (`fig-cat-02`) -/

section WordCategory

universe u

/-- Morphisms in the category of words over an alphabet `α`: either the empty identity word `id a`
at a letter `a : α`, or a nonempty word `w` beginning at `a` and ending at `b`. -/
inductive WordMor {α : Type u} : α → α → Type u
  | id (a : α) : WordMor a a
  | word {a b : α} (w : List α) (hne : w ≠ []) (hhead : w.head hne = a)
      (hlast : w.getLast hne = b) : WordMor a b

/-- Underlying list of letters of a word morphism (`[]` for the empty identity word). -/
def WordMor.toList {α : Type u} {a b : α} : WordMor a b → List α
  | .id _ => []
  | .word w _ _ _ => w

@[simp]
theorem WordMor.toList_id {α : Type u} (a : α) :
    (WordMor.id a).toList = [] :=
  rfl

@[simp]
theorem WordMor.toList_word {α : Type u} {a b : α} (w : List α) (hne : w ≠ [])
    (hhead : w.head hne = a) (hlast : w.getLast hne = b) :
    (WordMor.word w hne hhead hlast).toList = w :=
  rfl

/-- Two word morphisms with the same endpoints and underlying letter list are equal. -/
@[ext]
theorem WordMor.ext {α : Type u} {a b : α} {f g : WordMor a b}
    (h : f.toList = g.toList) : f = g := by
  cases f with
  | id =>
    cases g with
    | id => rfl
    | word w hne _ _ => exact absurd h.symm hne
  | word u hu _ _ =>
    cases g with
    | id => exact absurd h hu
    | word v hv _ _ =>
      simp only [WordMor.toList_word] at h
      subst h
      rfl

/-- Composition of word morphisms via concatenation of nonempty words (`u ++ v`), with `id`
acting as the empty word. -/
def WordMor.comp {α : Type u} {a b c : α} :
    WordMor a b → WordMor b c → WordMor a c
  | .id _, g => g
  | f, .id _ => f
  | .word u hu hhu _, .word v hv _ hlv =>
      .word (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v)
        (by simpa [List.head_append_of_ne_nil hu] using hhu)
        (by simpa [List.getLast_append_of_right_ne_nil u v hv] using hlv)

@[simp]
theorem WordMor.toList_comp {α : Type u} {a b c : α}
    (f : WordMor a b) (g : WordMor b c) :
    (f.comp g).toList = f.toList ++ g.toList := by
  cases f <;> cases g <;> simp [WordMor.comp]

/-- Composition of word morphisms is associative. -/
theorem WordMor.comp_assoc {α : Type u} {a b c d : α}
    (f : WordMor a b) (g : WordMor b c) (h : WordMor c d) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply WordMor.ext
  simp [List.append_assoc]

/-- Wrapper type equipping an alphabet `α` with the category structure of words `Mots`. -/
def WordCat (α : Type u) : Type u := α

/-- Reinterprets a letter of `α` as an object of `WordCat α`. -/
def WordCat.of {α : Type u} (a : α) : WordCat α := a

/-- Extracts the underlying letter of an object of `WordCat α`. -/
def WordCat.toLetter {α : Type u} (a : WordCat α) : α := a

@[simp]
theorem WordCat.toLetter_of {α : Type u} (a : α) : WordCat.toLetter (WordCat.of a) = a :=
  rfl

@[simp]
theorem WordCat.of_toLetter {α : Type u} (a : WordCat α) : WordCat.of (WordCat.toLetter a) = a :=
  rfl

/-- Category instance on `WordCat α` where morphisms are `WordMor` and composition concatenates
words. -/
instance instCategoryWordCat (α : Type u) : Category.{u} (WordCat α) where
  Hom a b := WordMor (WordCat.toLetter a) (WordCat.toLetter b)
  id a := WordMor.id (WordCat.toLetter a)
  comp f g := WordMor.comp f g
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := WordMor.comp_assoc f g h

/-- Definitional unfolding of the Hom type `a ⟶ b` in `WordCat α`. -/
theorem wordCat_hom_def {α : Type u} (a b : WordCat α) :
    (a ⟶ b) = WordMor (WordCat.toLetter a) (WordCat.toLetter b) :=
  rfl

/-- Definitional unfolding of the identity morphism `𝟙 a` in `WordCat α`. -/
theorem wordCat_id_def {α : Type u} (a : WordCat α) :
    𝟙 a = WordMor.id (WordCat.toLetter a) :=
  rfl

/-- Definitional unfolding of morphism composition `f ≫ g` in `WordCat α`. -/
theorem wordCat_comp_def {α : Type u} {a b c : WordCat α} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = WordMor.comp f g :=
  rfl

@[simp]
theorem wordCat_toList_id {α : Type u} (a : WordCat α) :
    WordMor.toList (𝟙 a) = [] :=
  rfl

@[simp]
theorem wordCat_toList_comp {α : Type u} {a b c : WordCat α} (f : a ⟶ b) (g : b ⟶ c) :
    WordMor.toList (f ≫ g) = WordMor.toList f ++ WordMor.toList g :=
  WordMor.toList_comp f g

/-- The one-letter word `[a]` as a morphism `WordCat.of a ⟶ WordCat.of a`. -/
def singleLetter {α : Type u} (a : α) : WordCat.of a ⟶ WordCat.of a :=
  WordMor.word [a] (List.cons_ne_nil a []) rfl rfl

/-- Definitional unfolding of `singleLetter a`. -/
theorem singleLetter_def {α : Type u} (a : α) :
    singleLetter a = WordMor.word [a] (List.cons_ne_nil a []) rfl rfl :=
  rfl

@[simp]
theorem singleLetter_toList {α : Type u} (a : α) :
    WordMor.toList (singleLetter a) = [a] :=
  rfl

/-- A one-letter word `[a]` is never equal to the empty identity morphism `𝟙 (WordCat.of a)`. -/
theorem singleLetter_ne_id {α : Type u} (a : α) :
    singleLetter a ≠ 𝟙 (WordCat.of a) := by
  intro h
  have hl : ([a] : List α) = [] :=
    congrArg (fun f : WordCat.of a ⟶ WordCat.of a => WordMor.toList f) h
  exact List.cons_ne_nil a [] hl

/-- A one-letter word at `a : WordCat α` is never equal to `𝟙 a`. -/
theorem word_single_ne_id {α : Type u} (a : WordCat α) :
    (WordMor.word [WordCat.toLetter a] (List.cons_ne_nil _ []) rfl rfl : a ⟶ a) ≠ 𝟙 a := by
  intro h
  have hl : ([WordCat.toLetter a] : List α) = [] :=
    congrArg (fun f : a ⟶ a => WordMor.toList f) h
  exact List.cons_ne_nil _ [] hl

/-- Word consisting of `n + 1` repetitions of the letter `a` in `Hom(a, a)`. -/
def wordPow {α : Type u} (a : α) (n : ℕ) : WordCat.of a ⟶ WordCat.of a :=
  WordMor.word (List.replicate (n + 1) a) (by simp) (by simp) (by simp)

@[simp]
theorem wordPow_toList {α : Type u} (a : α) (n : ℕ) :
    WordMor.toList (wordPow a n) = List.replicate (n + 1) a :=
  rfl

/-- Distinct repetition counts give distinct endomorphisms in `WordCat α`, exhibiting infinitely
many morphisms in `Hom(a, a)`. -/
theorem wordPow_injective {α : Type u} (a : α) :
    Function.Injective (wordPow a) := by
  intro m n h
  have hl : (List.replicate (m + 1) a).length = (List.replicate (n + 1) a).length :=
    congrArg (fun f : WordCat.of a ⟶ WordCat.of a => (WordMor.toList f).length) h
  simpa using hl

/-- Four-letter alphabet $\{A, M, T, S\}$ for the word category example `Mots`. -/
inductive MotsLetter
  | A
  | M
  | T
  | S
  deriving DecidableEq

namespace Mots

/-- One-letter word `A : A ⟶ A`. -/
def A : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.A :=
  singleLetter MotsLetter.A

/-- Two-letter word `AA : A ⟶ A`. -/
def AA : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.A :=
  WordMor.word [.A, .A] (by decide) rfl rfl

/-- Three-letter word `AAA : A ⟶ A`. -/
def AAA : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.A :=
  WordMor.word [.A, .A, .A] (by decide) rfl rfl

/-- Four-letter word `AAAA : A ⟶ A`. -/
def AAAA : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.A :=
  WordMor.word [.A, .A, .A, .A] (by decide) rfl rfl

/-- Word `AM : A ⟶ M`. -/
def AM : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.M :=
  WordMor.word [.A, .M] (by decide) rfl rfl

/-- Word `MAT : M ⟶ T`. -/
def MAT : WordCat.of MotsLetter.M ⟶ WordCat.of MotsLetter.T :=
  WordMor.word [.M, .A, .T] (by decide) rfl rfl

/-- Word `AMMAT : A ⟶ T`. -/
def AMMAT : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.T :=
  WordMor.word [.A, .M, .M, .A, .T] (by decide) rfl rfl

/-- Word `TAS : T ⟶ S`. -/
def TAS : WordCat.of MotsLetter.T ⟶ WordCat.of MotsLetter.S :=
  WordMor.word [.T, .A, .S] (by decide) rfl rfl

/-- Word `AMMATTAS : A ⟶ S`. -/
def AMMATTAS : WordCat.of MotsLetter.A ⟶ WordCat.of MotsLetter.S :=
  WordMor.word [.A, .M, .M, .A, .T, .T, .A, .S] (by decide) rfl rfl

/-- One-letter word `S : S ⟶ S`. -/
def S : WordCat.of MotsLetter.S ⟶ WordCat.of MotsLetter.S :=
  singleLetter MotsLetter.S

/-- Four-letter word `SSSS : S ⟶ S`. -/
def SSSS : WordCat.of MotsLetter.S ⟶ WordCat.of MotsLetter.S :=
  WordMor.word [.S, .S, .S, .S] (by decide) rfl rfl

/-- The one-letter word `A` is distinct from `𝟙 A`. -/
theorem A_ne_id : A ≠ 𝟙 (WordCat.of MotsLetter.A) :=
  singleLetter_ne_id MotsLetter.A

/-- The one-letter word `S` is distinct from `𝟙 S`. -/
theorem S_ne_id : S ≠ 𝟙 (WordCat.of MotsLetter.S) :=
  singleLetter_ne_id MotsLetter.S

/-- Composing `A` with itself yields `AA`. -/
theorem A_comp_A : A ≫ A = AA := by
  apply WordMor.ext
  rfl

/-- Composing `A` with `AA` yields `AAA`. -/
theorem A_comp_AA : A ≫ AA = AAA := by
  apply WordMor.ext
  rfl

/-- Composing `A` with `AAA` yields `AAAA`. -/
theorem A_comp_AAA : A ≫ AAA = AAAA := by
  apply WordMor.ext
  rfl

/-- Composing `AM` followed by `MAT` yields `AMMAT`. -/
theorem AM_comp_MAT : AM ≫ MAT = AMMAT := by
  apply WordMor.ext
  rfl

/-- Composing `AMMAT` followed by `TAS` yields `AMMATTAS`. -/
theorem AMMAT_comp_TAS : AMMAT ≫ TAS = AMMATTAS := by
  apply WordMor.ext
  rfl

/-- Composing `S` with itself four times yields `SSSS`. -/
theorem S_comp_four : S ≫ S ≫ S ≫ S = SSSS := by
  apply WordMor.ext
  rfl

end Mots

end WordCategory

/-! ### 4. Special morphisms: isomorphisms, monomorphisms, epimorphisms -/

section SpecialMorphisms

universe v u

/-- A morphism `f : A ⟶ B` is an isomorphism if and only if there exists a two-sided inverse
`g : B ⟶ A` with `f ≫ g = 𝟙 A` and `g ≫ f = 𝟙 B`. -/
theorem isIso_iff_exists_inverse {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    IsIso f ↔ ∃ g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

/-- A morphism `f : A ⟶ B` is a monomorphism if and only if it is left-cancellable in the paper's
composition order `f ∘ g = f ∘ h → g = h` (written `g ≫ f = h ≫ f → g = h` in Lean). -/
theorem mono_iff_left_cancel {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    Mono f ↔ ∀ {Z : C} (g h : Z ⟶ A), g ≫ f = h ≫ f → g = h :=
  ⟨fun _ => Mono.right_cancellation, fun h => ⟨h⟩⟩

/-- A morphism `f : A ⟶ B` is an epimorphism if and only if it is right-cancellable in the paper's
composition order `g ∘ f = h ∘ f → g = h` (written `f ≫ g = f ≫ h → g = h` in Lean). -/
theorem epi_iff_right_cancel {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    Epi f ↔ ∀ {Z : C} (g h : B ⟶ Z), f ≫ g = f ≫ h → g = h :=
  ⟨fun _ => Epi.left_cancellation, fun h => ⟨h⟩⟩

/-- In `Type u` ($\mathrm{Set}$), a morphism is an isomorphism if and only if its underlying
function is bijective. -/
theorem types_isIso_iff_bijective {X Y : Type u} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f := by
  rw [isIso_iff_exists_inverse]
  constructor
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨g y, ?_⟩⟩
    · have h1 := ConcreteCategory.congr_hom hfg x₁
      have h2 := ConcreteCategory.congr_hom hfg x₂
      simp only [types_comp_apply, types_id_apply] at h1 h2
      rw [← h1, ← h2, hx]
    · have hy := ConcreteCategory.congr_hom hgf y
      simpa using hy
  · intro hf
    let e : X ≃ Y := Equiv.ofBijective f hf
    refine ⟨↾e.symm, ?_, ?_⟩
    · ext x
      exact e.left_inv x
    · ext y
      exact e.right_inv y

/-- In `Type u` ($\mathrm{Set}$), a morphism is a monomorphism if and only if its underlying
function is injective. -/
theorem types_mono_iff_injective {X Y : Type u} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  rw [mono_iff_left_cancel]
  constructor
  · intro hf x₁ x₂ hx
    let g : PUnit.{u + 1} ⟶ X := ↾fun _ => x₁
    let h : PUnit.{u + 1} ⟶ X := ↾fun _ => x₂
    have hcomp : g ≫ f = h ≫ f := by
      ext
      exact hx
    exact ConcreteCategory.congr_hom (hf g h hcomp) PUnit.unit
  · intro hf Z g h hcomp
    ext z
    apply hf
    have hz := ConcreteCategory.congr_hom hcomp z
    simpa using hz

/-- In `Type u` ($\mathrm{Set}$), a morphism is an epimorphism if and only if its underlying
function is surjective. -/
theorem types_epi_iff_surjective {X Y : Type u} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  rw [epi_iff_right_cancel]
  constructor
  · intro hf y
    classical
    let g : Y ⟶ ULift.{u} Bool := ↾fun _ => ULift.up true
    let h : Y ⟶ ULift.{u} Bool := ↾fun y' => ULift.up (decide (∃ x : X, f x = y'))
    have hcomp : f ≫ g = f ≫ h := by
      ext x
      have hx : ∃ x' : X, f x' = f x := ⟨x, rfl⟩
      simp [g, h, hx]
    have hEq := congrArg ULift.down (ConcreteCategory.congr_hom (hf g h hcomp) y)
    simpa [g, h] using hEq.symm
  · intro hf Z g h hcomp
    ext y
    obtain ⟨x, rfl⟩ := hf y
    have hx := ConcreteCategory.congr_hom hcomp x
    simpa using hx

/-- Concrete non-identity isomorphism between two 5-element sets (`Fin 5 ≅ Fin 5`), given by
cyclic shift `i ↦ i + 1`. -/
def finFiveIso : (Fin 5 : Type) ≅ Fin 5 where
  hom := ↾(· + 1)
  inv := ↾(· - 1)
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun x => by
    change x + 1 - 1 = x
    revert x
    decide
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun x => by
    change x - 1 + 1 = x
    revert x
    decide

/-- `finFiveIso.hom` is a genuine non-identity isomorphism witness on `Fin 5`. -/
theorem finFiveIso_hom_ne_id :
    finFiveIso.hom ≠ 𝟙 (Fin 5 : Type) := by
  intro h
  have h0 := ConcreteCategory.congr_hom h 0
  simp [finFiveIso] at h0

/-- Two finite types in `Type` are isomorphic in `Set` if and only if they have the same
cardinality. -/
theorem types_nonempty_iso_iff_card_eq {X Y : Type} [Fintype X] [Fintype Y] :
    Nonempty (X ≅ Y) ↔ Fintype.card X = Fintype.card Y := by
  constructor
  · rintro ⟨e⟩
    exact Fintype.card_congr e.toEquiv
  · intro hcard
    exact ⟨(Fintype.equivOfCardEq hcard).toIso⟩

/-- Any two 5-element finite sets are isomorphic in `Type` ($\mathrm{Set}$). -/
theorem nonempty_iso_of_card_five {X Y : Type} [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 5) (hY : Fintype.card Y = 5) :
    Nonempty (X ≅ Y) :=
  types_nonempty_iso_iff_card_eq.2 (hX.trans hY.symm)

end SpecialMorphisms

end Papers.arxiv_2211_14421
