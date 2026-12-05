module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Morehouse, "$2$-Categories from a
   Gray Perspective", arXiv:2203.08783, https://arxiv.org/abs/2203.08783. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.BoxCategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.LaxGray
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoFunctor
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxTwoTrans
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray

/-!
# Strict Naturality, Gray-Categories, and Generalized Interchanger Coherence

Formalizes Sections 1 and 2 of Edward Morehouse's *"$2$-Categories from a Gray Perspective"*
(`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms:

1. **Strict naturality and string/surface projections (Section 1)**:
   - Naturality squares (`naturality_square`, `naturality_equality_subsingleton`), global elements
     via `Discrete PUnit` (`constObj`, `constHom`, `constHomEquiv`, `constFunctorEquiv`) and in
     `Cat` (`catTerminal`, `catConstObj`, `catConstHom`), and equivalence with the surface/cube
     equation (`naturality_surface`, `naturality_iff_surface`, `naturalityCube`).
   - Crossing parity (`crossingParityBoundary`, `two_crossings_eq_refl`, `iterated_crossings_eq`,
     `even_crossings_eq_top`, `odd_crossings_eq_bottom`) and both pairwise-crossing string paths
     (`vertical_pasting_naturality`, `triple_crossing_left_path`, `triple_crossing_right_path`,
     `hcomp_naturality_from_triple_crossing`, `triple_crossing_paths_proof_irrelevant`).
2. **Sesquicategories, $2$-categories, box-categories, and Gray-categories (Section 2)**:
   - Horizontal categories (`HorizontalTwoCell`, `HorizontalThreeCell`), middle-four exchange laws
     (`twoCategory_middle_four_exchange`, `boxCategory_middle_four_exchange₃`), and $3$-whiskering
     $2$-functors (`HomTwoCat`, `whiskerLeftTwoFunctor`, `whiskerRightTwoFunctor`).
   - Oplax interchanger laws (`grayInterchanger`, `gray_interchanger_composite_laws`,
     `gray_interchanger_whiskering_laws`, `gray_interchanger_naturality`), `TwoCat` counterexamples
     to the literal subscript `g` in the Yang–Baxter display equation, `repaired_yang_baxter`, and
     **54-perturbation coherence** (`Perturbation54`, `card_perturbation54`, `evalPerturbation54`,
     `generalizedInterchange₃`, `evalPerturbation54_eq_generalizedInterchange₃`,
     `twoCat_perturbation54_nonvacuous`).

## Source correspondence

- `content/parts/strict_naturality.tex` (Section 1):
  `\eqref{naturality square}`, `\eqref{dual naturality square}`, `\eqref{naturality surface}`,
  `\eqref{naturality cube}`, `\eqref{separated naturality cube}`, `\eqref{natural equality}`,
  `\eqref{triple crossing}`.
- `content/parts/gray_categories.tex` (Section 2):
  `\eqref{2-category horizontal category}`, `\eqref{strict 3-cell horizontal composition}`,
  `\eqref{3-cell exchange law}`, `\eqref{3-whiskering functoriality}`,
  `\eqref{composite interchangers}`, `\eqref{interchanger extremal whiskering}`,
  `\eqref{interchanger medial whiskering}`, `\eqref{interchanger naturality}`,
  `\eqref{interchanger elaboration}`, Yang–Baxter coherence, `\eqref{generalized interchangers}`.

## Formalization Notes

In `content/parts/gray_categories.tex` (`arXiv:2203.08783v1`, line
1665), the second left-hand factor is written `(1_{f ·₂ β ·₂ h} ·₂ χ_{α, g, γ})` with `g` instead
of `g'`. Theorems `yang_baxter_erratum_1cell_mismatch` and `yang_baxter_erratum_2cell_mismatch`
exhibit explicit data in `TwoCat` with `g ≠ g'` whose adjacent $1$-cell and $2$-cell boundaries are
strictly unequal (`≠`), and `repaired_yang_baxter` proves the repaired identity with `χ_{α, g', γ}`
matching the surface diagram on lines 1682–1728.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.TwoCategory CategoryTheory.BoxCategory

universe w₃ w₂ w v₁ v₂ v₃ v u₁ u₂ u₃ u

/-! ## Section 1: Strict Naturality, Global Elements in `Cat`, and Crossing Parity -/

section StrictNaturality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F G H : C ⥤ D} {I J : D ⥤ E} {A B : C}

/-- Commuting naturality square `\eqref{naturality square}` and dual
`\eqref{dual naturality square}`. -/
theorem naturality_square (α : F ⟶ G) (f : A ⟶ B) : F.map f ≫ α.app B = α.app A ≫ G.map f :=
  α.naturality f

/-- In a $1$-category, morphism equality at a string crossing is a proposition. -/
theorem naturality_equality_subsingleton (α : F ⟶ G) (f : A ⟶ B)
    (p q : F.map f ≫ α.app B = α.app A ≫ G.map f) : p = q := Subsingleton.elim p q

/-- Global element of a category `C` for an object `A : C`, as the constant functor from `1`. -/
@[expose] def constObj (A : C) : Discrete PUnit.{w + 1} ⥤ C := Functor.fromPUnit.{w} A
theorem constObj_def (A : C) : constObj.{w} A = Functor.fromPUnit.{w} A := by rfl
@[simp] theorem constObj_obj (A : C) (x : Discrete PUnit.{w + 1}) :
    (constObj.{w} A).obj x = A := by rfl
@[simp] theorem constObj_map (A : C) {x y : Discrete PUnit.{w + 1}} (u : x ⟶ y) :
    (constObj.{w} A).map u = 𝟙 A := by rfl

/-- Global element of a morphism `f : A ⟶ B` in `C` as `constObj A ⟶ constObj B`. -/
@[expose] def constHom (f : A ⟶ B) : constObj.{w} A ⟶ constObj.{w} B where
  app _ := f; naturality _ _ _ := by dsimp [constObj]; simp
theorem constHom_def (f : A ⟶ B) : (constHom.{w} f).app = fun _ => f := by rfl
@[simp] theorem constHom_app (f : A ⟶ B) (x : Discrete PUnit.{w + 1}) :
    (constHom.{w} f).app x = f := by rfl
@[simp] theorem constHom_id (A : C) : constHom.{w} (𝟙 A) = 𝟙 (constObj.{w} A) := by ext ⟨⟨⟩⟩; rfl
@[simp] theorem constHom_comp {B' : C} (f : A ⟶ B) (g : B ⟶ B') :
    constHom.{w} (f ≫ g) = constHom.{w} f ≫ constHom.{w} g := by ext ⟨⟨⟩⟩; rfl

/-- Bijection `(A ⟶ B) ≃ (constObj A ⟶ constObj B)`. -/
def constHomEquiv (A B : C) : (A ⟶ B) ≃ (constObj.{w} A ⟶ constObj.{w} B) where
  toFun := constHom.{w}; invFun η := η.app ⟨PUnit.unit⟩; left_inv _ := rfl
  right_inv η := by ext ⟨⟨⟩⟩; rfl
@[simp] theorem constHomEquiv_apply (A B : C) (f : A ⟶ B) :
    constHomEquiv.{w} A B f = constHom.{w} f := by rfl
@[simp] theorem constHomEquiv_symm_apply (A B : C) (η : constObj.{w} A ⟶ constObj.{w} B) :
    (constHomEquiv.{w} A B).symm η = η.app ⟨PUnit.unit⟩ := by rfl

/-- Equivalence `(Discrete PUnit ⥤ C) ≌ C` identifying global elements of `C` with `C`. -/
def constFunctorEquiv (C : Type u₁) [Category.{v₁} C] : (Discrete PUnit.{w + 1} ⥤ C) ≌ C :=
  Functor.equiv
theorem constFunctorEquiv_def (C : Type u₁) [Category.{v₁} C] :
    constFunctorEquiv.{w} C = Functor.equiv := by rfl

/-- Boundary morphism after `b : Bool` parity of consecutive transverse crossings. -/
def crossingParityBoundary (α : F ⟶ G) (f : A ⟶ B) : Bool → (F.obj A ⟶ G.obj B)
  | false => F.map f ≫ α.app B | true => α.app A ≫ G.map f
@[simp] theorem crossingParityBoundary_false (α : F ⟶ G) (f : A ⟶ B) :
    crossingParityBoundary α f false = F.map f ≫ α.app B := by rfl
@[simp] theorem crossingParityBoundary_true (α : F ⟶ G) (f : A ⟶ B) :
    crossingParityBoundary α f true = α.app A ≫ G.map f := by rfl

/-- Parity state after `n` consecutive transverse crossings starting from `false`. -/
def nCrossingsParity : ℕ → Bool | 0 => false | n + 1 => !(nCrossingsParity n)
@[simp] theorem nCrossingsParity_zero : nCrossingsParity 0 = false := by rfl
@[simp] theorem nCrossingsParity_succ (n : ℕ) :
    nCrossingsParity (n + 1) = !(nCrossingsParity n) := by rfl
@[simp] theorem nCrossingsParity_two_mul (k : ℕ) : nCrossingsParity (2 * k) = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, nCrossingsParity_succ, nCrossingsParity_succ, ih]; rfl
theorem nCrossingsParity_two_mul_add_one (k : ℕ) :
    nCrossingsParity (2 * k + 1) = true := by
  rw [nCrossingsParity_succ, nCrossingsParity_two_mul]; rfl

/-- Two consecutive transverse crossings yield reflexivity (`\eqref{natural equality}`). -/
theorem two_crossings_eq_refl (α : F ⟶ G) (f : A ⟶ B) :
    (α.naturality f).trans (α.naturality f).symm = rfl := Subsingleton.elim _ _

/-- Any `n` consecutive transverse crossings equate `F.map f ≫ α.app B` to the parity boundary. -/
theorem iterated_crossings_eq (α : F ⟶ G) (f : A ⟶ B) :
    ∀ n : ℕ, F.map f ≫ α.app B = crossingParityBoundary α f (nCrossingsParity n)
  | 0 => rfl
  | n + 1 => by
    refine (iterated_crossings_eq α f n).trans ?_; rw [nCrossingsParity_succ]
    cases nCrossingsParity n
    · exact α.naturality f
    · exact (α.naturality f).symm

/-- Even numbers `2 * k` of consecutive crossings yield `F.map f ≫ α.app B`. -/
theorem even_crossings_eq_top (α : F ⟶ G) (f : A ⟶ B) (k : ℕ) :
    crossingParityBoundary α f (nCrossingsParity (2 * k)) = F.map f ≫ α.app B := by simp

/-- Odd numbers `2 * k + 1` of consecutive crossings yield `α.app A ≫ G.map f`. -/
theorem odd_crossings_eq_bottom (α : F ⟶ G) (f : A ⟶ B) (k : ℕ) :
    F.map f ≫ α.app B = crossingParityBoundary α f (nCrossingsParity (2 * k + 1)) ∧
      crossingParityBoundary α f (nCrossingsParity (2 * k + 1)) = α.app A ≫ G.map f :=
  ⟨iterated_crossings_eq α f (2 * k + 1), by simp⟩

/-- Naturality of vertical composition `α ≫ β` proved via the two-crossing pasting chain. -/
theorem vertical_pasting_naturality (α : F ⟶ G) (β : G ⟶ H) (f : A ⟶ B) :
    F.map f ≫ (α ≫ β).app B = (α ≫ β).app A ≫ H.map f := by
  calc F.map f ≫ (α ≫ β).app B = (F.map f ≫ α.app B) ≫ β.app B := by simp [NatTrans.comp_app]
    _ = (α.app A ≫ G.map f) ≫ β.app B := by rw [α.naturality f]
    _ = α.app A ≫ (G.map f ≫ β.app B) := by rw [Category.assoc]
    _ = α.app A ≫ (β.app A ≫ H.map f) := by rw [β.naturality f]
    _ = (α ≫ β).app A ≫ H.map f := by simp [NatTrans.comp_app]

/-- Left-first three-crossing projection path for `\eqref{triple crossing}`. -/
theorem triple_crossing_left_path (α : F ⟶ G) (γ : I ⟶ J) (f : A ⟶ B) :
    I.map (F.map f) ≫ I.map (α.app B) ≫ γ.app (G.obj B) =
      γ.app (F.obj A) ≫ J.map (α.app A) ≫ J.map (G.map f) := by
  calc I.map (F.map f) ≫ I.map (α.app B) ≫ γ.app (G.obj B)
      = I.map (F.map f ≫ α.app B) ≫ γ.app (G.obj B) := by rw [I.map_comp, Category.assoc]
    _ = I.map (α.app A ≫ G.map f) ≫ γ.app (G.obj B) := by rw [α.naturality f]
    _ = I.map (α.app A) ≫ (I.map (G.map f) ≫ γ.app (G.obj B)) := by rw [I.map_comp, Category.assoc]
    _ = I.map (α.app A) ≫ (γ.app (G.obj A) ≫ J.map (G.map f)) := by rw [γ.naturality (G.map f)]
    _ = (I.map (α.app A) ≫ γ.app (G.obj A)) ≫ J.map (G.map f) := by rw [Category.assoc]
    _ = γ.app (F.obj A) ≫ J.map (α.app A) ≫ J.map (G.map f) := by
          rw [γ.naturality (α.app A), Category.assoc]

/-- Right-first three-crossing projection path for `\eqref{triple crossing}`. -/
theorem triple_crossing_right_path (α : F ⟶ G) (γ : I ⟶ J) (f : A ⟶ B) :
    I.map (F.map f) ≫ I.map (α.app B) ≫ γ.app (G.obj B) =
      γ.app (F.obj A) ≫ J.map (α.app A) ≫ J.map (G.map f) := by
  calc I.map (F.map f) ≫ I.map (α.app B) ≫ γ.app (G.obj B)
      = I.map (F.map f) ≫ (γ.app (F.obj B) ≫ J.map (α.app B)) := by rw [γ.naturality (α.app B)]
    _ = (I.map (F.map f) ≫ γ.app (F.obj B)) ≫ J.map (α.app B) := by rw [Category.assoc]
    _ = γ.app (F.obj A) ≫ (J.map (F.map f) ≫ J.map (α.app B)) := by
          rw [γ.naturality (F.map f), Category.assoc]
    _ = γ.app (F.obj A) ≫ J.map (F.map f ≫ α.app B) := by rw [J.map_comp]
    _ = γ.app (F.obj A) ≫ J.map (α.app A ≫ G.map f) := by rw [α.naturality f]
    _ = γ.app (F.obj A) ≫ J.map (α.app A) ≫ J.map (G.map f) := by rw [J.map_comp]

/-- Naturality of `α ◫ γ : F ⋙ I ⟶ G ⋙ J` recovered from the triple-crossing identity. -/
theorem hcomp_naturality_from_triple_crossing (α : F ⟶ G) (γ : I ⟶ J) (f : A ⟶ B) :
    (F ⋙ I).map f ≫ (α ◫ γ).app B = (α ◫ γ).app A ≫ (G ⋙ J).map f := by
  simp only [Functor.comp_map, NatTrans.hcomp_app, Category.assoc]
  rw [← γ.naturality (α.app B)]; exact triple_crossing_left_path α γ f

/-- Proof-irrelevance of the two triple-crossing derivations in a $1$-category. -/
theorem triple_crossing_paths_proof_irrelevant (α : F ⟶ G) (γ : I ⟶ J) (f : A ⟶ B) :
    triple_crossing_left_path α γ f = triple_crossing_right_path α γ f := rfl

end StrictNaturality

section CatSurfaceNaturality

/-- Local $2$-category instance on `Cat.{u, u}` for Section 1 surface-naturality theorems. -/
local instance instTwoCategoryCat : TwoCategory.{u, u} Cat.{u, u} := TwoCategory.cat
variable {C D : Type u} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D} {A B : C}

/-- The singleton $1$-category `1` inside `Cat.{u, u}`, realized as `Discrete (ULift PUnit)`. -/
@[expose] def catTerminal : Cat.{u, u} := Cat.of (Discrete (ULift.{u} PUnit.{1}))
theorem catTerminal_def : catTerminal.{u} = Cat.of (Discrete (ULift.{u} PUnit.{1})) := by rfl

/-- The unique object of `catTerminal`. -/
@[expose] def catTerminalPt : catTerminal.{u} := ⟨⟨PUnit.unit⟩⟩
theorem catTerminalPt_eq (x : catTerminal.{u}) : x = catTerminalPt.{u} := by
  rcases x with ⟨⟨⟨⟩⟩⟩; rfl

/-- Global element `1 ⟶ C` in `Cat` picking out an object `A` of a small category `C`. -/
@[expose] def catConstObj (A : C) : catTerminal.{u} ⟶ Cat.of C :=
  ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj A).toCatHom
theorem catConstObj_def (A : C) :
    catConstObj A = ((Functor.const (Discrete (ULift.{u} PUnit.{1}))).obj A).toCatHom := by rfl
@[simp] theorem catConstObj_obj (A : C) (x : catTerminal.{u}) :
    (catConstObj A).toFunctor.obj x = A := by rfl
@[simp] theorem catConstObj_map (A : C) {x y : catTerminal.{u}} (u : x ⟶ y) :
    (catConstObj A).toFunctor.map u = 𝟙 A := by rfl

/-- Global element $2$-cell `catConstObj A ⟶ catConstObj B` in `Cat` for `f : A ⟶ B`. -/
@[expose] def catConstHom (f : A ⟶ B) : catConstObj A ⟶ catConstObj B :=
  (NatTrans.mk (fun _ => f) (by intros; simp)).toCatHom₂
theorem catConstHom_def (f : A ⟶ B) : (catConstHom f).toNatTrans.app = fun _ => f := by rfl
@[simp] theorem catConstHom_app (f : A ⟶ B) (x : catTerminal.{u}) :
    (catConstHom f).toNatTrans.app x = f := by rfl

/-- Two $2$-cells out of `catTerminal` in `Cat` are equal iff their components coincide. -/
theorem catTerminal_hom₂_eq_iff {E : Cat.{u, u}} {P Q : catTerminal.{u} ⟶ E} (η₁ η₂ : P ⟶ Q) :
    η₁ = η₂ ↔ η₁.toNatTrans.app catTerminalPt = η₂.toNatTrans.app catTerminalPt := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  apply Cat.Hom₂.ext; ext x; rw [catTerminalPt_eq x]; exact h

/-- Single morphism `d : F.obj A ⟶ G.obj A` as a $2$-cell out of `catTerminal`. -/
@[expose] def catPointComponent (F G : C ⥤ D) (A : C) (d : F.obj A ⟶ G.obj A) :
    (catConstObj A ≫ F.toCatHom) ⟶ (catConstObj A ≫ G.toCatHom) :=
  (NatTrans.mk (fun _ => d)
    (fun _ _ _ => by change F.map (𝟙 A) ≫ d = d ≫ G.map (𝟙 A); simp)).toCatHom₂
@[simp] theorem catPointComponent_app (F G : C ⥤ D) (A : C) (d : F.obj A ⟶ G.obj A)
    (x : catTerminal.{u}) : (catPointComponent F G A d).toNatTrans.app x = d := by rfl

/-- Surface equation `\eqref{naturality surface}` in `Cat`. -/
theorem naturality_surface (α : F ⟶ G) (f : A ⟶ B) :
    (catConstHom f ▷₂ F.toCatHom) ≫ (catConstObj B ◁₂ α.toCatHom₂) =
      (catConstObj A ◁₂ α.toCatHom₂) ≫ (catConstHom f ▷₂ G.toCatHom) :=
  TwoCategory.whisker_exchange (catConstHom f) α.toCatHom₂

/-- Equivalence between componentwise naturality and the surface equation in `Cat`. -/
theorem naturality_iff_surface (app : ∀ X : C, F.obj X ⟶ G.obj X) (f : A ⟶ B) :
    F.map f ≫ app B = app A ≫ G.map f ↔
      (catConstHom f ▷₂ F.toCatHom) ≫ catPointComponent F G B (app B) =
        catPointComponent F G A (app A) ≫ (catConstHom f ▷₂ G.toCatHom) := by
  rw [catTerminal_hom₂_eq_iff]; rfl

/-- Surface cube `\eqref{naturality cube}` / `\eqref{separated naturality cube}` over `Cat`. -/
def naturalityCube (α : F ⟶ G) (f : A ⟶ B) :
    BoxCategory.EqThreeCell ((catConstHom f ▷₂ F.toCatHom) ≫ (catConstObj B ◁₂ α.toCatHom₂))
      ((catConstObj A ◁₂ α.toCatHom₂) ≫ (catConstHom f ▷₂ G.toCatHom)) :=
  BoxCategory.EqThreeCell.refl (naturality_surface α f)

end CatSurfaceNaturality

/-! ## Section 2: Horizontal Categories and Whiskering 2-Functors -/

section HorizontalCategoriesAndWhiskering

open Sesquicategory TwoCategory BoxCategory

/-- Object wrapper for the horizontal category `(0-cells, 2-cells)` of a `TwoCategory`. -/
structure HorizontalTwoCell (C : Type u) : Type u where
  /-- Underlying $0$-cell of `C`. -/
  obj : C

/-- Morphism in `HorizontalTwoCell C`: a $2$-cell bundled with its bounding $1$-cells. -/
structure HorizontalTwoHom {C : Type u} [TwoCategory.{w₂, v} C]
    (A B : HorizontalTwoCell C) : Type (max v w₂) where
  /-- Top/domain $1$-cell boundary. -/
  dom₁ : A.obj ⟶ B.obj
  /-- Bottom/codomain $1$-cell boundary. -/
  cod₁ : A.obj ⟶ B.obj
  /-- Underlying $2$-cell `dom₁ ⟶ cod₁`. -/
  cell : dom₁ ⟶ cod₁

theorem HorizontalTwoHom.ext {C : Type u} [TwoCategory.{w₂, v} C]
    {A B : HorizontalTwoCell C} {x y : HorizontalTwoHom A B} (hdom : x.dom₁ = y.dom₁)
    (hcod : x.cod₁ = y.cod₁) (hcell : x.cell = eqToHom hdom ≫ y.cell ≫ eqToHom hcod.symm) :
    x = y := by
  rcases x with ⟨d₁, c₁, α⟩; rcases y with ⟨d₂, c₂, β⟩
  dsimp at hdom hcod hcell; subst hdom hcod; simpa using hcell

/-- Category structure `\eqref{2-category horizontal category}` on `(0-cells, 2-cells)`. -/
instance instCategoryHorizontalTwoCell (C : Type u) [TwoCategory.{w₂, v} C] :
    Category.{max v w₂} (HorizontalTwoCell C) where
  Hom := HorizontalTwoHom; id A := ⟨𝟙 A.obj, 𝟙 A.obj, 𝟙 (𝟙 A.obj)⟩
  comp x y := ⟨x.dom₁ ≫ y.dom₁, x.cod₁ ≫ y.cod₁, x.cell ·₂ y.cell⟩
  id_comp _ := HorizontalTwoHom.ext (Category.id_comp _) (Category.id_comp _) (hComp₂_id_left _)
  comp_id _ := HorizontalTwoHom.ext (Category.comp_id _) (Category.comp_id _) (hComp₂_id_right _)
  assoc x y z := HorizontalTwoHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (hComp₂_assoc x.cell y.cell z.cell)
@[simp] theorem horizontalTwoCell_id_cell {C : Type u} [TwoCategory.{w₂, v} C]
    (A : HorizontalTwoCell C) : (𝟙 A : A ⟶ A).cell = 𝟙 (𝟙 A.obj) := by rfl

/-- Middle-four exchange law `(α ≫ γ) ·₂ (β ≫ δ) = (α ·₂ β) ≫ (γ ·₂ δ)` in a `TwoCategory`. -/
theorem twoCategory_middle_four_exchange {C : Type u} [TwoCategory.{w₂, v} C]
    {A B D : C} {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ D}
    (α : f ⟶ f') (γ : f' ⟶ f'') (β : g ⟶ g') (δ : g' ⟶ g'') :
    (α ≫ γ) ·₂ (β ≫ δ) = (α ·₂ β) ≫ (γ ·₂ δ) := middle_four_exchange α γ β δ

section BoxHorizontal

variable {C : Type u} [BoxCategory.{w₃, w₂, v} C]

/-- Object wrapper for the horizontal $3$-cell category `(1-cells, 3-cells)` in `A ⟶ B`. -/
structure HorizontalThreeCell (A B : C) : Type v where
  /-- Underlying $1$-cell `A ⟶ B`. -/
  hom₁ : A ⟶ B

/-- Morphism in `HorizontalThreeCell A B`: a $3$-cell bundled with its bounding $2$-cells. -/
structure HorizontalThreeHom {A B : C} (f f' : HorizontalThreeCell A B) : Type (max w₂ w₃) where
  /-- Top/domain $2$-cell boundary. -/
  dom₂ : f.hom₁ ⟶ f'.hom₁
  /-- Bottom/codomain $2$-cell boundary. -/
  cod₂ : f.hom₁ ⟶ f'.hom₁
  /-- Underlying $3$-cell `dom₂ ⟶ cod₂`. -/
  cell₃ : dom₂ ⟶ cod₂

theorem HorizontalThreeHom.ext {A B : C} {f f' : HorizontalThreeCell A B}
    {x y : HorizontalThreeHom f f'} (hdom : x.dom₂ = y.dom₂) (hcod : x.cod₂ = y.cod₂)
    (hcell : x.cell₃ = eqToHom hdom ≫ y.cell₃ ≫ eqToHom hcod.symm) : x = y := by
  rcases x with ⟨d₁, c₁, Γ⟩; rcases y with ⟨d₂, c₂, Δ⟩
  dsimp at hdom hcod hcell; subst hdom hcod; simpa using hcell

/-- Category structure `\eqref{strict 3-cell horizontal composition}` on `(1-cells, 3-cells)`. -/
instance instCategoryHorizontalThreeCell (A B : C) :
    Category.{max w₂ w₃} (HorizontalThreeCell A B) where
  Hom := HorizontalThreeHom; id f := ⟨𝟙 f.hom₁, 𝟙 f.hom₁, 𝟙 (𝟙 f.hom₁)⟩
  comp x y := ⟨x.dom₂ ≫ y.dom₂, x.cod₂ ≫ y.cod₂, x.cell₃ ·₃ y.cell₃⟩
  id_comp _ := HorizontalThreeHom.ext (Category.id_comp _) (Category.id_comp _) (hComp₃_id_left _)
  comp_id _ := HorizontalThreeHom.ext (Category.comp_id _) (Category.comp_id _) (hComp₃_id_right _)
  assoc x y z := HorizontalThreeHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (hComp₃_assoc x.cell₃ y.cell₃ z.cell₃)
@[simp] theorem horizontalThreeCell_id_cell₃ {A B : C} (f : HorizontalThreeCell A B) :
    (𝟙 f : f ⟶ f).cell₃ = 𝟙 (𝟙 f.hom₁) := by rfl

/-- Middle-four exchange law `\eqref{3-cell exchange law}` for $3$-cells in a `BoxCategory`. -/
theorem boxCategory_middle_four_exchange₃ {A B : C} {f f' f'' : A ⟶ B}
    {α α' α'' : f ⟶ f'} {β β' β'' : f' ⟶ f''}
    (Γ : α ⟶ α') (Φ : α' ⟶ α'') (Δ : β ⟶ β') (Ψ : β' ⟶ β'') :
    (Γ ≫ Φ) ·₃ (Δ ≫ Ψ) = (Γ ·₃ Δ) ≫ (Φ ·₃ Ψ) := middle_four_exchange₃ Γ Φ Δ Ψ

/-- Dedicated carrier for the hom $2$-category `(A ⟶ B)` of a `BoxCategory`. -/
structure HomTwoCat (A B : C) : Type v where
  /-- Underlying $1$-cell `A ⟶ B`. -/
  hom : A ⟶ B

/-- Canonical `TwoCategory` instance on `HomTwoCat A B` from `BoxCategory.homTwoCategory A B`. -/
instance instTwoCategoryHomTwoCat (A B : C) : TwoCategory.{w₃, w₂} (HomTwoCat A B) where
  Hom f g := f.hom ⟶ g.hom; id f := 𝟙 f.hom; comp α β := α ≫ β
  id_comp := Category.id_comp; comp_id := Category.comp_id; assoc := Category.assoc
  homCategory f g := cellHomCategory f.hom g.hom
  whiskerLeft α _ _ Δ := (𝟙 α) ·₃ Δ; whiskerRight Γ β := Γ ·₃ (𝟙 β)
  whiskerLeft_id := hComp₃_id; id_whiskerRight := hComp₃_id
  whiskerLeft_comp _ _ _ _ _ _ := by rw [← middle_four_exchange₃, Category.id_comp]
  comp_whiskerRight _ _ _ := by rw [← middle_four_exchange₃, Category.id_comp]
  id_whiskerLeft Γ := @id_whiskerLeft _ (homTwoCategory A B).toSesquicategory _ _ _ _ Γ
  whiskerRight_id Γ := @whiskerRight_id _ (homTwoCategory A B).toSesquicategory _ _ _ _ Γ
  comp_whiskerLeft α β _ _ Λ :=
    @comp_whiskerLeft _ (homTwoCategory A B).toSesquicategory _ _ _ _ α β _ _ Λ
  whiskerRight_comp Γ β γ :=
    @whiskerRight_comp _ (homTwoCategory A B).toSesquicategory _ _ _ _ _ _ Γ β γ
  whisker_assoc α _ _ Δ γ :=
    @whisker_assoc _ (homTwoCategory A B).toSesquicategory _ _ _ _ α _ _ Δ γ
  whisker_exchange Γ Δ := @whisker_exchange _ (homTwoCategory A B) _ _ _ _ _ _ _ Γ Δ

/-- Left whiskering along `f : A ⟶ B` as a `TwoFunctor` (`\eqref{3-whiskering functoriality}`). -/
@[expose] def whiskerLeftTwoFunctor {A B D : C} (f : A ⟶ B) :
    TwoFunctor (HomTwoCat B D) (HomTwoCat A D) where
  obj g := ⟨f ≫ g.hom⟩; map β := f ◁₂ β; map₂ Φ := f ◁₃ Φ
  map_id g := whiskerLeft_id f g.hom; map_comp := whiskerLeft_comp f
  map₂_id := whiskerLeft₃_id f; map₂_comp := whiskerLeft₃_comp f
  map₂_whiskerLeft := by
    intro _ _ _ γ _ _ Ψ
    change f ◁₃ ((𝟙 γ) ·₃ Ψ) = eqToHom (whiskerLeft_comp f γ _) ≫
      ((𝟙 (f ◁₂ γ)) ·₃ (f ◁₃ Ψ)) ≫ eqToHom (whiskerLeft_comp f γ _).symm
    rw [whiskerLeft₃_hComp₃, whiskerLeft₃_id]
  map₂_whiskerRight := by
    intro _ _ _ _ _ Φ δ
    change f ◁₃ (Φ ·₃ (𝟙 δ)) = eqToHom (whiskerLeft_comp f _ δ) ≫
      ((f ◁₃ Φ) ·₃ (𝟙 (f ◁₂ δ))) ≫ eqToHom (whiskerLeft_comp f _ δ).symm
    rw [whiskerLeft₃_hComp₃, whiskerLeft₃_id]
@[simp] theorem whiskerLeftTwoFunctor_obj_hom {A B D : C} (f : A ⟶ B) (g : HomTwoCat B D) :
    ((whiskerLeftTwoFunctor f).obj g).hom = f ≫ g.hom := by rfl
@[simp] theorem whiskerLeftTwoFunctor_map {A B D : C} (f : A ⟶ B) {g g' : HomTwoCat B D}
    (β : g ⟶ g') : (whiskerLeftTwoFunctor f).map β = f ◁₂ β := by rfl
@[simp] theorem whiskerLeftTwoFunctor_map₂ {A B D : C} (f : A ⟶ B) {g g' : HomTwoCat B D}
    {γ γ' : g ⟶ g'} (Φ : γ ⟶ γ') : (whiskerLeftTwoFunctor f).map₂ Φ = f ◁₃ Φ := by rfl

/-- Right whiskering along `g : B ⟶ D` as a `TwoFunctor` (`\eqref{3-whiskering functoriality}`). -/
@[expose] def whiskerRightTwoFunctor {A B D : C} (g : B ⟶ D) :
    TwoFunctor (HomTwoCat A B) (HomTwoCat A D) where
  obj f := ⟨f.hom ≫ g⟩; map α := α ▷₂ g; map₂ Γ := Γ ▷₃ g
  map_id f := id_whiskerRight f.hom g; map_comp α β := comp_whiskerRight α β g
  map₂_id α := id_whiskerRight₃ α g; map₂_comp Γ Γ' := comp_whiskerRight₃ Γ Γ' g
  map₂_whiskerLeft := by
    intro _ _ _ α _ _ Δ
    change ((𝟙 α) ·₃ Δ) ▷₃ g = eqToHom (comp_whiskerRight α _ g) ≫
      ((𝟙 (α ▷₂ g)) ·₃ (Δ ▷₃ g)) ≫ eqToHom (comp_whiskerRight α _ g).symm
    rw [whiskerRight₃_hComp₃, id_whiskerRight₃]
  map₂_whiskerRight := by
    intro _ _ _ _ _ Γ β
    change (Γ ·₃ (𝟙 β)) ▷₃ g = eqToHom (comp_whiskerRight _ β g) ≫
      ((Γ ▷₃ g) ·₃ (𝟙 (β ▷₂ g))) ≫ eqToHom (comp_whiskerRight _ β g).symm
    rw [whiskerRight₃_hComp₃, id_whiskerRight₃]
@[simp] theorem whiskerRightTwoFunctor_obj_hom {A B D : C} (g : B ⟶ D) (f : HomTwoCat A B) :
    ((whiskerRightTwoFunctor g).obj f).hom = f.hom ≫ g := by rfl
@[simp] theorem whiskerRightTwoFunctor_map {A B D : C} (g : B ⟶ D) {f f' : HomTwoCat A B}
    (α : f ⟶ f') : (whiskerRightTwoFunctor g).map α = α ▷₂ g := by rfl
@[simp] theorem whiskerRightTwoFunctor_map₂ {A B D : C} (g : B ⟶ D) {f f' : HomTwoCat A B}
    {α α' : f ⟶ f'} (Γ : α ⟶ α') : (whiskerRightTwoFunctor g).map₂ Γ = Γ ▷₃ g := by rfl

end BoxHorizontal

end HorizontalCategoriesAndWhiskering

/-! ## Section 2: Oplax Interchanger Laws and Yang–Baxter Erratum Counterexamples -/

section InterchangersAndYangBaxterErratum

open Sesquicategory BoxCategory OplaxGrayCategory

section Laws

variable {C : Type u} [OplaxGrayCategory.{w₃, w₂, v} C]

/-- Oplax interchanger elaboration `\eqref{interchanger elaboration}`. -/
abbrev grayInterchanger {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    (α ▷₂ g) ≫ (f' ◁₂ β) ⟶ (f ◁₂ β) ≫ (α ▷₂ g') := interchange α β

/-- Composite interchanger laws `\eqref{composite interchangers}` in both indices. -/
theorem gray_interchanger_composite_laws {A B D : C} {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ D}
    (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') (β' : g' ⟶ g'') :
    interchange (𝟙 f) β =
        eqToHom (by rw [id_whiskerRight, Category.id_comp]) ≫ 𝟙 (f ◁₂ β) ≫
          eqToHom (by rw [id_whiskerRight, Category.comp_id]) ∧
      interchange α (𝟙 g) =
        eqToHom (by rw [whiskerLeft_id, Category.comp_id]) ≫ 𝟙 (α ▷₂ g) ≫
          eqToHom (by rw [whiskerLeft_id, Category.id_comp]) ∧
      interchange (α ≫ α') β =
        eqToHom (by rw [comp_whiskerRight, Category.assoc]) ≫ ((𝟙 (α ▷₂ g)) ·₃ interchange α' β) ≫
          eqToHom (by simp only [Category.assoc]) ≫ (interchange α β ·₃ 𝟙 (α' ▷₂ g')) ≫
          eqToHom (by rw [comp_whiskerRight, Category.assoc]) ∧
      interchange α (β ≫ β') =
        eqToHom (by rw [whiskerLeft_comp, ← Category.assoc]) ≫ (interchange α β ·₃ 𝟙 (f' ◁₂ β')) ≫
          eqToHom (by simp only [Category.assoc]) ≫ ((𝟙 (f ◁₂ β)) ·₃ interchange α β') ≫
          eqToHom (by rw [whiskerLeft_comp, Category.assoc]) :=
  ⟨interchange_id_left f β, interchange_id_right α g,
   interchange_comp_left α α' β, interchange_comp_right α β β'⟩

/-- Extremal and medial whiskering laws `\eqref{interchanger extremal whiskering}` and
`\eqref{interchanger medial whiskering}`. -/
theorem gray_interchanger_whiskering_laws {A B D E : C} (f : A ⟶ B) {f₁ f₂ : A ⟶ B} (α : f₁ ⟶ f₂)
    {g₁ g₂ : B ⟶ D} (β : g₁ ⟶ g₂) (g : B ⟶ D) {h₁ h₂ : D ⟶ E} (γ : h₁ ⟶ h₂) (h : D ⟶ E) :
    interchange (f ◁₂ β) γ =
        eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ) ≫
          ((𝟙 (eqToHom (Category.assoc f g₁ h₁))) ·₃
            ((f ◁₃ interchange β γ) ·₃ (𝟙 (eqToHom (Category.assoc f g₂ h₂).symm)))) ≫
          eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ) ∧
      interchange α (β ▷₂ h) =
        eqToHom (eqToHom_whiskerRight₂_interchange_src α β h) ≫
          ((𝟙 (eqToHom (Category.assoc f₁ g₁ h).symm)) ·₃
            (((interchange α β) ▷₃ h) ·₃ (𝟙 (eqToHom (Category.assoc f₂ g₂ h))))) ≫
          eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h) ∧
      interchange (α ▷₂ g) γ =
        eqToHom (eqToHom_whiskerRight₂_left α g γ) ≫
          ((𝟙 (eqToHom (Category.assoc f₁ g h₁))) ·₃
            ((interchange α (g ◁₂ γ)) ·₃ (𝟙 (eqToHom (Category.assoc f₂ g h₂).symm)))) ≫
          eqToHom (eqToHom_whiskerLeft₂_right α g γ) :=
  ⟨interchange_whiskerLeft f β γ, interchange_whiskerRight α β h, interchange_medial α g γ⟩

/-- Interchanger naturality laws `\eqref{interchanger naturality}` in both arguments. -/
theorem gray_interchanger_naturality {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    {α α' : f ⟶ f'} {β β' : g ⟶ g'} (Γ : α ⟶ α') (Δ : β ⟶ β') :
    (((Γ ▷₃ g) ·₃ 𝟙 (f' ◁₂ β)) ≫ interchange α' β = interchange α β ≫ ((𝟙 (f ◁₂ β)) ·₃ (Γ ▷₃ g'))) ∧
      (((𝟙 (α ▷₂ g)) ·₃ (f' ◁₃ Δ)) ≫ interchange α β' =
        interchange α β ≫ ((f ◁₃ Δ) ·₃ 𝟙 (α ▷₂ g'))) :=
  ⟨interchange_natural_left Γ β, interchange_natural_right α Δ⟩

end Laws

/-- **Yang–Baxter Erratum ($1$-cell boundary mismatch)**: `sepG ≠ sepG'` in `TwoCat`, so the
codomain `(f ≫ g') ≫ h` of `(f ◁₂ β) ▷₂ h` is strictly unequal (`≠`) to the domain `f ≫ (g ≫ h)`
of the literal `χ_{α, g, γ}` on line 1665 of `gray_categories.tex`. -/
theorem yang_baxter_erratum_1cell_mismatch :
    TwoCat.sepG.{u} ≠ TwoCat.sepG'.{u} ∧
      ((𝟙 TwoCat.walkArrowTwoCat.{u} ≫ TwoCat.sepG'.{u}) ≫ 𝟙 TwoCat.walkCellTwoCat.{u}) ≠
        (𝟙 TwoCat.walkArrowTwoCat.{u} ≫ (TwoCat.sepG.{u} ≫ 𝟙 TwoCat.walkCellTwoCat.{u})) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : TwoCat.WalkCell1.p = TwoCat.WalkCell1.q := eq_of_heq
      (congr_arg_heq (fun F : TwoCat.walkArrowTwoCat.{u} ⟶ TwoCat.walkCellTwoCat.{u} =>
        (F.map (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨.step⟩).down) h)
    cases h0
  · have h0 : TwoCat.WalkCell1.q = TwoCat.WalkCell1.p := eq_of_heq
      (congr_arg_heq (fun F : TwoCat.walkArrowTwoCat.{u} ⟶ TwoCat.walkCellTwoCat.{u} =>
        (F.map (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨.step⟩).down) h)
    cases h0

/-- **Yang–Baxter Erratum ($2$-cell boundary mismatch)**: for `α = sepAlpha`, `β = sepBeta`,
`γ = 𝟙 (𝟙 walkCellTwoCat)`, even though `(f ≫ g') ≫ h = f ≫ (g ≫ h)` holds definitionally, the
codomain $2$-cell of `χ_{α, β, h} ·₃ 𝟙 (f' ◁₂ g' ◁₂ γ)` and the domain $2$-cell of the literal
line-1665 factor `𝟙 (f ◁₂ β ▷₂ h) ·₃ χ_{α, g, γ}` are strictly unequal (`≠`). -/
theorem yang_baxter_erratum_2cell_mismatch :
    let f := TwoCat.sepF.{u}; let f' := TwoCat.sepF'.{u}
    let g := TwoCat.sepG.{u}; let g' := TwoCat.sepG'.{u}; let h := 𝟙 TwoCat.walkCellTwoCat.{u}
    let α : f ⟶ f' := TwoCat.sepAlpha.{u}; let β : g ⟶ g' := TwoCat.sepBeta.{u}
    let γ : h ⟶ h := 𝟙 h
    (((f ◁₂ β) ▷₂ h) ≫ ((α ▷₂ g') ▷₂ h) ≫ (f' ◁₂ (g' ◁₂ γ))) ≠
      (((f ◁₂ β) ▷₂ h) ≫ ((α ▷₂ g) ▷₂ h) ≫ (f' ◁₂ (g ◁₂ γ))) := by
  intro f f' g g' h α β γ heq
  have happ : TwoCat.WalkCell1.q = TwoCat.WalkCell1.p :=
    congrArg (fun η => (η.app ⟨PUnit.unit⟩).down) heq
  cases happ

end InterchangersAndYangBaxterErratum

/-! ## Section 2: Repaired Yang–Baxter and 54-Perturbation Coherence Theorem -/

section PerturbationCoherence54

open Sesquicategory BoxCategory OplaxGrayCategory

/-- Finite index type `Bool × Fin 3 × Fin 3 × Fin 3` parameterizing the $54$ perturbations of
`\eqref{generalized interchangers}`. -/
abbrev Perturbation54 : Type := Bool × Fin 3 × Fin 3 × Fin 3

/-- Cardinality of `Perturbation54`: `2 * 3 * 3 * 3 = 54`. -/
theorem card_perturbation54 : Fintype.card Perturbation54 = 54 := by decide

section GeneralOplax

variable {C : Type u} [OplaxGrayCategory.{w₃, w₂, v} C]

section StepCombinators

variable {P Q : C} {u₀ u₁ u₁' u₂ u₂' u₃ : P ⟶ Q} {z : u₀ ⟶ u₃}

/-- Right-associated three-fold horizontal composition of $3$-cells `U ·₃ (V ·₃ W)`. -/
@[expose] def hComp₃₃ {a a' : u₀ ⟶ u₁} {b b' : u₁ ⟶ u₂} {c c' : u₂ ⟶ u₃}
    (U : a ⟶ a') (V : b ⟶ b') (W : c ⟶ c') : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c' := U ·₃ (V ·₃ W)
@[simp] theorem hComp₃₃_id (a : u₀ ⟶ u₁) (b : u₁ ⟶ u₂) (c : u₂ ⟶ u₃) :
    hComp₃₃ (𝟙 a) (𝟙 b) (𝟙 c) = 𝟙 (a ≫ b ≫ c) := by simp [hComp₃₃]
theorem hComp₃₃_comp {a₁ a₂ a₃ : u₀ ⟶ u₁} {b₁ b₂ b₃ : u₁ ⟶ u₂} {c₁ c₂ c₃ : u₂ ⟶ u₃}
    (U₁ : a₁ ⟶ a₂) (U₂ : a₂ ⟶ a₃) (V₁ : b₁ ⟶ b₂) (V₂ : b₂ ⟶ b₃)
    (W₁ : c₁ ⟶ c₂) (W₂ : c₂ ⟶ c₃) :
    hComp₃₃ U₁ V₁ W₁ ≫ hComp₃₃ U₂ V₂ W₂ = hComp₃₃ (U₁ ≫ U₂) (V₁ ≫ V₂) (W₁ ≫ W₂) := by
  simp only [hComp₃₃, middle_four_exchange₃]
private lemma hComp₃₃_comp_assoc {a₁ a₂ a₃ : u₀ ⟶ u₁} {b₁ b₂ b₃ : u₁ ⟶ u₂} {c₁ c₂ c₃ : u₂ ⟶ u₃}
    (U₁ : a₁ ⟶ a₂) (U₂ : a₂ ⟶ a₃) (V₁ : b₁ ⟶ b₂) (V₂ : b₂ ⟶ b₃)
    (W₁ : c₁ ⟶ c₂) (W₂ : c₂ ⟶ c₃) (Z : a₃ ≫ b₃ ≫ c₃ ⟶ z) :
    hComp₃₃ U₁ V₁ W₁ ≫ hComp₃₃ U₂ V₂ W₂ ≫ Z = hComp₃₃ (U₁ ≫ U₂) (V₁ ≫ V₂) (W₁ ≫ W₂) ≫ Z := by
  rw [← Category.assoc (hComp₃₃ U₁ V₁ W₁), hComp₃₃_comp]

/-- Apply a $3$-cell `X : a₁ ≫ b₁ ⟶ a₂ ≫ b₂` on the left two factors of `a₁ ≫ b₁ ≫ c`. -/
@[expose] def stepLeft3 {a₁ : u₀ ⟶ u₁} {b₁ : u₁ ⟶ u₂} {a₂ : u₀ ⟶ u₁'} {b₂ : u₁' ⟶ u₂}
    (X : a₁ ≫ b₁ ⟶ a₂ ≫ b₂) (c : u₂ ⟶ u₃) : a₁ ≫ b₁ ≫ c ⟶ a₂ ≫ b₂ ≫ c :=
  eqToHom (Category.assoc a₁ b₁ c).symm ≫ (X ·₃ 𝟙 c) ≫ eqToHom (Category.assoc a₂ b₂ c)

/-- Apply a $3$-cell `Y : b₁ ≫ c₁ ⟶ b₂ ≫ c₂` on the right two factors of `a ≫ b₁ ≫ c₁`. -/
@[expose] def stepRight3 (a : u₀ ⟶ u₁) {b₁ : u₁ ⟶ u₂} {c₁ : u₂ ⟶ u₃} {b₂ : u₁ ⟶ u₂'}
    {c₂ : u₂' ⟶ u₃} (Y : b₁ ≫ c₁ ⟶ b₂ ≫ c₂) : a ≫ b₁ ≫ c₁ ⟶ a ≫ b₂ ≫ c₂ := (𝟙 a) ·₃ Y

private lemma stepLeft3_natural {a₁ a₁' : u₀ ⟶ u₁} {b₁ b₁' : u₁ ⟶ u₂} {a₂ a₂' : u₀ ⟶ u₁'}
    {b₂ b₂' : u₁' ⟶ u₂} {c c' : u₂ ⟶ u₃} {U : a₁ ⟶ a₁'} {V : b₁ ⟶ b₁'} {U' : a₂ ⟶ a₂'}
    {V' : b₂ ⟶ b₂'} {X : a₁ ≫ b₁ ⟶ a₂ ≫ b₂} {X' : a₁' ≫ b₁' ⟶ a₂' ≫ b₂'}
    (hX : (U ·₃ V) ≫ X' = X ≫ (U' ·₃ V')) (W : c ⟶ c') :
    hComp₃₃ U V W ≫ stepLeft3 X' c' = stepLeft3 X c ≫ hComp₃₃ U' V' W := by
  have ha₁ : U ·₃ (V ·₃ W) = eqToHom (Category.assoc a₁ b₁ c).symm ≫ ((U ·₃ V) ·₃ W) ≫
      eqToHom (Category.assoc a₁' b₁' c') := by rw [hComp₃_assoc]; simp
  have ha₂ : U' ·₃ (V' ·₃ W) = eqToHom (Category.assoc a₂ b₂ c).symm ≫ ((U' ·₃ V') ·₃ W) ≫
      eqToHom (Category.assoc a₂' b₂' c') := by rw [hComp₃_assoc]; simp
  dsimp only [hComp₃₃, stepLeft3]; rw [ha₁, ha₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((U ·₃ V) ·₃ W), ← middle_four_exchange₃,
    ← Category.assoc (X ·₃ 𝟙 c), ← middle_four_exchange₃, Category.comp_id, Category.id_comp, hX]

private lemma stepRight3_natural {a a' : u₀ ⟶ u₁} {b₁ b₁' : u₁ ⟶ u₂} {c₁ c₁' : u₂ ⟶ u₃}
    {b₂ b₂' : u₁ ⟶ u₂'} {c₂ c₂' : u₂' ⟶ u₃} (U : a ⟶ a') {V : b₁ ⟶ b₁'} {W : c₁ ⟶ c₁'}
    {V' : b₂ ⟶ b₂'} {W' : c₂ ⟶ c₂'} {Y : b₁ ≫ c₁ ⟶ b₂ ≫ c₂} {Y' : b₁' ≫ c₁' ⟶ b₂' ≫ c₂'}
    (hY : (V ·₃ W) ≫ Y' = Y ≫ (V' ·₃ W')) :
    hComp₃₃ U V W ≫ stepRight3 a' Y' = stepRight3 a Y ≫ hComp₃₃ U V' W' := by
  dsimp only [hComp₃₃, stepRight3]
  rw [← middle_four_exchange₃, ← middle_four_exchange₃, Category.comp_id, Category.id_comp, hY]

private lemma stepLeft3_slide {a₁ a₁' : u₀ ⟶ u₁} {b₁ b₁' : u₁ ⟶ u₂} {a₂ a₂' : u₀ ⟶ u₁'}
    {b₂ b₂' : u₁' ⟶ u₂} {c c' : u₂ ⟶ u₃} {U : a₁ ⟶ a₁'} {V : b₁ ⟶ b₁'} {U' : a₂ ⟶ a₂'}
    {V' : b₂ ⟶ b₂'} {X : a₁ ≫ b₁ ⟶ a₂ ≫ b₂} {X' : a₁' ≫ b₁' ⟶ a₂' ≫ b₂'}
    (hX : (U ·₃ V) ≫ X' = X ≫ (U' ·₃ V')) (W : c ⟶ c') (Z : a₂' ≫ b₂' ≫ c' ⟶ z) :
    stepLeft3 X c ≫ hComp₃₃ U' V' W ≫ Z = hComp₃₃ U V W ≫ stepLeft3 X' c' ≫ Z := by
  rw [← Category.assoc (stepLeft3 X c), ← stepLeft3_natural hX W, Category.assoc]

private lemma stepRight3_slide {a a' : u₀ ⟶ u₁} {b₁ b₁' : u₁ ⟶ u₂} {c₁ c₁' : u₂ ⟶ u₃}
    {b₂ b₂' : u₁ ⟶ u₂'} {c₂ c₂' : u₂' ⟶ u₃} (U : a ⟶ a') {V : b₁ ⟶ b₁'} {W : c₁ ⟶ c₁'}
    {V' : b₂ ⟶ b₂'} {W' : c₂ ⟶ c₂'} {Y : b₁ ≫ c₁ ⟶ b₂ ≫ c₂} {Y' : b₁' ≫ c₁' ⟶ b₂' ≫ c₂'}
    (hY : (V ·₃ W) ≫ Y' = Y ≫ (V' ·₃ W')) (Z : a' ≫ b₂' ≫ c₂' ⟶ z) :
    stepRight3 a Y ≫ hComp₃₃ U V' W' ≫ Z = hComp₃₃ U V W ≫ stepRight3 a' Y' ≫ Z := by
  rw [← Category.assoc (stepRight3 a Y), ← stepRight3_natural U hY, Category.assoc]

private lemma hComp₃_eqToHom_conj_left {a₁ a₁' a₂ a₂' : u₀ ⟶ u₁} (c : u₁ ⟶ u₂)
    (h₁ : a₁ = a₁') (X : a₁' ⟶ a₂') (h₂ : a₂' = a₂) :
    (eqToHom h₁ ≫ X ≫ eqToHom h₂) ·₃ 𝟙 c =
      eqToHom (congrArg (· ≫ c) h₁) ≫ (X ·₃ 𝟙 c) ≫ eqToHom (congrArg (· ≫ c) h₂) := by
  subst h₁; subst h₂; simp

private lemma hComp₃_eqToHom_conj_right (a : u₀ ⟶ u₁) {b₁ b₁' b₂ b₂' : u₁ ⟶ u₂}
    (h₁ : b₁ = b₁') (Y : b₁' ⟶ b₂') (h₂ : b₂' = b₂) :
    𝟙 a ·₃ (eqToHom h₁ ≫ Y ≫ eqToHom h₂) =
      eqToHom (congrArg (a ≫ ·) h₁) ≫ (𝟙 a ·₃ Y) ≫ eqToHom (congrArg (a ≫ ·) h₂) := by
  subst h₁; subst h₂; simp

end StepCombinators

/-- **Repaired Yang–Baxter coherence identity** in any `OplaxGrayCategory`: the left-first
crossing composite (with `g'` in `interchange α (g' ◁₂ γ)`) equals the right-first composite. -/
theorem repaired_yang_baxter {A B D E : C}
    {f f' : A ⟶ B} (α : f ⟶ f') {g g' : B ⟶ D} (β : g ⟶ g') {h h' : D ⟶ E} (γ : h ⟶ h') :
    stepLeft3 (interchange α (β ▷₂ h)) (f' ◁₂ (g' ◁₂ γ)) ≫
        stepRight3 (f ◁₂ (β ▷₂ h)) (interchange α (g' ◁₂ γ)) ≫
        stepLeft3 (interchangeLeft f β γ) (α ▷₂ (g' ≫ h')) =
      stepRight3 (α ▷₂ (g ≫ h)) (interchangeLeft f' β γ) ≫
        stepLeft3 (interchange α (g ◁₂ γ)) (f' ◁₂ (β ▷₂ h')) ≫
        stepRight3 (f ◁₂ (g ◁₂ γ)) (interchange α (β ▷₂ h')) := by
  have hyb := yang_baxter α β γ
  simp only [← interchange_whiskerRight] at hyb
  dsimp only [stepLeft3, stepRight3]
  rw [interchangeLeft_def, interchangeLeft_def, hComp₃_eqToHom_conj_left, hComp₃_eqToHom_conj_right]
  have pSrc : (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) ≫ (f' ◁₂ (g' ◁₂ γ)) =
      (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ ((β ▷₂ h) ≫ (g' ◁₂ γ))) := by rw [whiskerLeft_comp]
  have pTgt : (f ◁₂ ((g ◁₂ γ) ≫ (β ▷₂ h'))) ≫ (α ▷₂ (g' ≫ h')) =
      (f ◁₂ (g ◁₂ γ)) ≫ (f ◁₂ (β ▷₂ h')) ≫ (α ▷₂ (g' ≫ h')) := by
    rw [whiskerLeft_comp, Category.assoc]
  have hyb' := congrArg (fun u => eqToHom pSrc ≫ u ≫ eqToHom pTgt) hyb
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hyb'

private def cellAfter0 {X : Type*} (x x' : X) : Fin 3 → X
  | ⟨0, _⟩ => x' | ⟨1, _⟩ => x | ⟨2, _⟩ => x
private def cellAfter1 {X : Type*} (x x' : X) : Fin 3 → X
  | ⟨0, _⟩ => x' | ⟨1, _⟩ => x' | ⟨2, _⟩ => x
private def beadSeg0 {P : Type*} [Category P] {x x' : P} (Γ : x ⟶ x') :
    ∀ i : Fin 3, x ⟶ cellAfter0 x x' i | ⟨0, _⟩ => Γ | ⟨1, _⟩ => 𝟙 x | ⟨2, _⟩ => 𝟙 x
private def beadSeg1 {P : Type*} [Category P] {x x' : P} (Γ : x ⟶ x') :
    ∀ i : Fin 3, cellAfter0 x x' i ⟶ cellAfter1 x x' i
  | ⟨0, _⟩ => 𝟙 x' | ⟨1, _⟩ => Γ | ⟨2, _⟩ => 𝟙 x
private def beadSeg2 {P : Type*} [Category P] {x x' : P} (Γ : x ⟶ x') :
    ∀ i : Fin 3, cellAfter1 x x' i ⟶ x' | ⟨0, _⟩ => 𝟙 x' | ⟨1, _⟩ => 𝟙 x' | ⟨2, _⟩ => Γ

private lemma beadSeg_comp {P : Type*} [Category P] {x x' : P} (Γ : x ⟶ x') :
    ∀ i : Fin 3, beadSeg0 Γ i ≫ beadSeg1 Γ i ≫ beadSeg2 Γ i = Γ
  | ⟨0, _⟩ => by dsimp [beadSeg0, beadSeg1, beadSeg2, cellAfter0, cellAfter1]; simp
  | ⟨1, _⟩ => by dsimp [beadSeg0, beadSeg1, beadSeg2, cellAfter0, cellAfter1]; simp
  | ⟨2, _⟩ => by dsimp [beadSeg0, beadSeg1, beadSeg2, cellAfter0, cellAfter1]; simp

private lemma interchange_natural_both {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    {α₁ α₂ : f ⟶ f'} {β₁ β₂ : g ⟶ g'} (Γ : α₁ ⟶ α₂) (Δ : β₁ ⟶ β₂) :
    ((Γ ▷₃ g) ·₃ (f' ◁₃ Δ)) ≫ interchange α₂ β₂ = interchange α₁ β₁ ≫ ((f ◁₃ Δ) ·₃ (Γ ▷₃ g')) := by
  have h₁ : (Γ ▷₃ g) ·₃ (f' ◁₃ Δ) = ((Γ ▷₃ g) ·₃ 𝟙 (f' ◁₂ β₁)) ≫ (𝟙 (α₂ ▷₂ g) ·₃ (f' ◁₃ Δ)) := by
    rw [← middle_four_exchange₃, Category.comp_id, Category.id_comp]
  have h₂ : (f ◁₃ Δ) ·₃ (Γ ▷₃ g') = (𝟙 (f ◁₂ β₁) ·₃ (Γ ▷₃ g')) ≫ ((f ◁₃ Δ) ·₃ 𝟙 (α₂ ▷₂ g')) := by
    rw [← middle_four_exchange₃, Category.id_comp, Category.comp_id]
  rw [h₁, h₂, Category.assoc, interchange_natural_right α₂ Δ,
    ← Category.assoc, interchange_natural_left Γ β₁, Category.assoc]

private lemma interchangeLeft_natural_both {A B D E : C} (u : A ⟶ B) {g g' : B ⟶ D} {h h' : D ⟶ E}
    {β₁ β₂ : g ⟶ g'} {γ₁ γ₂ : h ⟶ h'} (Δ : β₁ ⟶ β₂) (Λ : γ₁ ⟶ γ₂) :
    (((u ◁₃ (Δ ▷₃ h)) ·₃ (u ◁₃ (g' ◁₃ Λ))) ≫ interchangeLeft u β₂ γ₂) =
      (interchangeLeft u β₁ γ₁ ≫ ((u ◁₃ (g ◁₃ Λ)) ·₃ (u ◁₃ (Δ ▷₃ h')))) := by
  rw [interchangeLeft_def, interchangeLeft_def]
  have hn := congrArg (u ◁₃ ·) (interchange_natural_both Δ Λ)
  simp only [whiskerLeft₃_comp, whiskerLeft₃_hComp₃, Category.assoc] at hn
  have h1 := congrArg
    (fun x => eqToHom (whiskerLeft_comp u (β₁ ▷₂ h) (g' ◁₂ γ₁)).symm ≫ x ≫
      eqToHom (whiskerLeft_comp u (g ◁₂ γ₂) (β₂ ▷₂ h'))) hn
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h1

section TernaryPerturbations

variable {A B D E : C} {f f' : A ⟶ B} {g g' : B ⟶ D} {h h' : D ⟶ E}
  {α α' : f ⟶ f'} {β β' : g ⟶ g'} {γ γ' : h ⟶ h'}

/-- Left-first (`b = false`) perturbation composite placing `(Γ, Δ, Λ)` at segments `(i, j, k)`. -/
def evalPerturbationFalse (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) ≫ (f' ◁₂ (g' ◁₂ γ)) ⟶
      (f ◁₂ (g ◁₂ γ')) ≫ (f ◁₂ (β' ▷₂ h')) ≫ (α' ▷₂ (g' ≫ h')) :=
  hComp₃₃ (beadSeg0 Γ i ▷₃ (g ≫ h)) (f' ◁₃ (beadSeg0 Δ j ▷₃ h)) (f' ◁₃ (g' ◁₃ beadSeg0 Λ k)) ≫
    stepLeft3 (interchange (cellAfter0 α α' i) (cellAfter0 β β' j ▷₂ h))
      (f' ◁₂ (g' ◁₂ cellAfter0 γ γ' k)) ≫
    hComp₃₃ (f ◁₃ (beadSeg1 Δ j ▷₃ h)) (beadSeg1 Γ i ▷₃ (g' ≫ h))
      (𝟙 (f' ◁₂ (g' ◁₂ cellAfter0 γ γ' k))) ≫
    stepRight3 (f ◁₂ (cellAfter1 β β' j ▷₂ h))
      (interchange (cellAfter1 α α' i) (g' ◁₂ cellAfter0 γ γ' k)) ≫
    hComp₃₃ (𝟙 (f ◁₂ (cellAfter1 β β' j ▷₂ h))) (f ◁₃ (g' ◁₃ beadSeg1 Λ k))
      (𝟙 (cellAfter1 α α' i ▷₂ (g' ≫ h'))) ≫
    stepLeft3 (interchangeLeft f (cellAfter1 β β' j) (cellAfter1 γ γ' k))
      (cellAfter1 α α' i ▷₂ (g' ≫ h')) ≫
    hComp₃₃ (f ◁₃ (g ◁₃ beadSeg2 Λ k)) (f ◁₃ (beadSeg2 Δ j ▷₃ h')) (beadSeg2 Γ i ▷₃ (g' ≫ h'))

/-- Right-first (`b = true`) perturbation composite placing `(Γ, Δ, Λ)` at segments `(i, j, k)`. -/
def evalPerturbationTrue (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) ≫ (f' ◁₂ (g' ◁₂ γ)) ⟶
      (f ◁₂ (g ◁₂ γ')) ≫ (f ◁₂ (β' ▷₂ h')) ≫ (α' ▷₂ (g' ≫ h')) :=
  hComp₃₃ (beadSeg0 Γ i ▷₃ (g ≫ h)) (f' ◁₃ (beadSeg0 Δ j ▷₃ h)) (f' ◁₃ (g' ◁₃ beadSeg0 Λ k)) ≫
    stepRight3 (cellAfter0 α α' i ▷₂ (g ≫ h))
      (interchangeLeft f' (cellAfter0 β β' j) (cellAfter0 γ γ' k)) ≫
    hComp₃₃ (𝟙 (cellAfter0 α α' i ▷₂ (g ≫ h))) (f' ◁₃ (g ◁₃ beadSeg1 Λ k))
      (f' ◁₃ (beadSeg1 Δ j ▷₃ h')) ≫
    stepLeft3 (interchange (cellAfter0 α α' i) (g ◁₂ cellAfter1 γ γ' k))
      (f' ◁₂ (cellAfter1 β β' j ▷₂ h')) ≫
    hComp₃₃ (𝟙 (f ◁₂ (g ◁₂ cellAfter1 γ γ' k))) (beadSeg1 Γ i ▷₃ (g ≫ h'))
      (𝟙 (f' ◁₂ (cellAfter1 β β' j ▷₂ h'))) ≫
    stepRight3 (f ◁₂ (g ◁₂ cellAfter1 γ γ' k))
      (interchange (cellAfter1 α α' i) (cellAfter1 β β' j ▷₂ h')) ≫
    hComp₃₃ (f ◁₃ (g ◁₃ beadSeg2 Λ k)) (f ◁₃ (beadSeg2 Δ j ▷₃ h')) (beadSeg2 Γ i ▷₃ (g' ≫ h'))

/-- Evaluation of any of the $54$ perturbations `p : Perturbation54` of
`\eqref{generalized interchangers}`. -/
def evalPerturbation54 (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (p : Perturbation54) :
    (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) ≫ (f' ◁₂ (g' ◁₂ γ)) ⟶
      (f ◁₂ (g ◁₂ γ')) ≫ (f ◁₂ (β' ▷₂ h')) ≫ (α' ▷₂ (g' ≫ h')) :=
  match p with
  | (false, i, j, k) => evalPerturbationFalse Γ Δ Λ i j k
  | (true, i, j, k) => evalPerturbationTrue Γ Δ Λ i j k
@[simp] theorem evalPerturbation54_false (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    evalPerturbation54 Γ Δ Λ (false, i, j, k) = evalPerturbationFalse Γ Δ Λ i j k := by rfl
@[simp] theorem evalPerturbation54_true (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    evalPerturbation54 Γ Δ Λ (true, i, j, k) = evalPerturbationTrue Γ Δ Λ i j k := by rfl

/-- Canonical generalized ternary $3$-cell interchanger `χ_{Γ, Δ, Λ}` at `(false, 0, 0, 0)`. -/
def generalizedInterchange₃ (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') :
    (α ▷₂ (g ≫ h)) ≫ (f' ◁₂ (β ▷₂ h)) ≫ (f' ◁₂ (g' ◁₂ γ)) ⟶
      (f ◁₂ (g ◁₂ γ')) ≫ (f ◁₂ (β' ▷₂ h')) ≫ (α' ▷₂ (g' ≫ h')) := evalPerturbationFalse Γ Δ Λ 0 0 0
theorem generalizedInterchange₃_def (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') :
    generalizedInterchange₃ Γ Δ Λ = evalPerturbationFalse Γ Δ Λ 0 0 0 := by rfl

private lemma evalPerturbationFalse_normal (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    evalPerturbationFalse Γ Δ Λ i j k =
      hComp₃₃ (Γ ▷₃ (g ≫ h)) (f' ◁₃ (Δ ▷₃ h)) (f' ◁₃ (g' ◁₃ Λ)) ≫
        stepLeft3 (interchange α' (β' ▷₂ h)) (f' ◁₂ (g' ◁₂ γ')) ≫
        stepRight3 (f ◁₂ (β' ▷₂ h)) (interchange α' (g' ◁₂ γ')) ≫
        stepLeft3 (interchangeLeft f β' γ') (α' ▷₂ (g' ≫ h')) := by
  dsimp only [evalPerturbationFalse]
  rw [← stepLeft3_natural (interchangeLeft_natural_both f (beadSeg2 Δ j) (beadSeg2 Λ k))
      (beadSeg2 Γ i ▷₃ (g' ≫ h')),
    hComp₃₃_comp_assoc, Category.id_comp, Category.id_comp, ← whiskerLeft₃_comp,
    ← whiskerLeft₃_comp, stepRight3_slide (f ◁₃ (beadSeg2 Δ j ▷₃ h))
      (interchange_natural_both (beadSeg2 Γ i) (g' ◁₃ (beadSeg1 Λ k ≫ beadSeg2 Λ k))) _,
    hComp₃₃_comp_assoc, Category.id_comp, ← comp_whiskerRight₃, ← whiskerLeft₃_comp,
    ← comp_whiskerRight₃, stepLeft3_slide (interchange_natural_both (beadSeg1 Γ i ≫ beadSeg2 Γ i)
      ((beadSeg1 Δ j ≫ beadSeg2 Δ j) ▷₃ h)) (f' ◁₃ (g' ◁₃ (beadSeg1 Λ k ≫ beadSeg2 Λ k))) _,
    hComp₃₃_comp_assoc, ← comp_whiskerRight₃, ← whiskerLeft₃_comp, ← comp_whiskerRight₃,
    ← whiskerLeft₃_comp, ← whiskerLeft₃_comp, beadSeg_comp, beadSeg_comp, beadSeg_comp]

private lemma evalPerturbationTrue_normal (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (i j k : Fin 3) :
    evalPerturbationTrue Γ Δ Λ i j k =
      hComp₃₃ (Γ ▷₃ (g ≫ h)) (f' ◁₃ (Δ ▷₃ h)) (f' ◁₃ (g' ◁₃ Λ)) ≫
        stepRight3 (α' ▷₂ (g ≫ h)) (interchangeLeft f' β' γ') ≫
        stepLeft3 (interchange α' (g ◁₂ γ')) (f' ◁₂ (β' ▷₂ h')) ≫
        stepRight3 (f ◁₂ (g ◁₂ γ')) (interchange α' (β' ▷₂ h')) := by
  dsimp only [evalPerturbationTrue]
  rw [← stepRight3_natural (f ◁₃ (g ◁₃ beadSeg2 Λ k))
      (interchange_natural_both (beadSeg2 Γ i) (beadSeg2 Δ j ▷₃ h')),
    hComp₃₃_comp_assoc, Category.id_comp, Category.id_comp, ← comp_whiskerRight₃,
    stepLeft3_slide (interchange_natural_both (beadSeg1 Γ i ≫ beadSeg2 Γ i) (g ◁₃ beadSeg2 Λ k))
      (f' ◁₃ (beadSeg2 Δ j ▷₃ h')) _,
    hComp₃₃_comp_assoc, Category.id_comp, ← whiskerLeft₃_comp, ← whiskerLeft₃_comp,
    ← whiskerLeft₃_comp, ← comp_whiskerRight₃,
    stepRight3_slide ((beadSeg1 Γ i ≫ beadSeg2 Γ i) ▷₃ (g ≫ h))
      (interchangeLeft_natural_both f' (beadSeg1 Δ j ≫ beadSeg2 Δ j)
        (beadSeg1 Λ k ≫ beadSeg2 Λ k)) _,
    hComp₃₃_comp_assoc, ← comp_whiskerRight₃, ← whiskerLeft₃_comp, ← comp_whiskerRight₃,
    ← whiskerLeft₃_comp, ← whiskerLeft₃_comp, beadSeg_comp, beadSeg_comp, beadSeg_comp]

/-- **54-Perturbation Coherence Theorem** (`\eqref{generalized interchangers}`): every perturbation
`p : Perturbation54` equals `generalizedInterchange₃ Γ Δ Λ`. -/
theorem evalPerturbation54_eq_generalizedInterchange₃
    (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (p : Perturbation54) :
    evalPerturbation54 Γ Δ Λ p = generalizedInterchange₃ Γ Δ Λ := by
  rcases p with ⟨b, i, j, k⟩
  rw [generalizedInterchange₃_def, evalPerturbationFalse_normal Γ Δ Λ 0 0 0]
  cases b
  · rw [evalPerturbation54_false, evalPerturbationFalse_normal]
  · rw [evalPerturbation54_true, evalPerturbationTrue_normal, repaired_yang_baxter]

/-- Any two of the $54$ perturbations of `χ_{Γ, Δ, Λ}` are equal. -/
theorem evalPerturbation54_eq_of_perturbation
    (Γ : α ⟶ α') (Δ : β ⟶ β') (Λ : γ ⟶ γ') (p q : Perturbation54) :
    evalPerturbation54 Γ Δ Λ p = evalPerturbation54 Γ Δ Λ q := by
  rw [evalPerturbation54_eq_generalizedInterchange₃ Γ Δ Λ p,
    evalPerturbation54_eq_generalizedInterchange₃ Γ Δ Λ q]

end TernaryPerturbations

end GeneralOplax

section TwoCatNonVacuity

private def wcConst (b : Bool) : TwoCat.walkCellTwoCat.{u} ⟶ TwoCat.walkCellTwoCat.{u} where
  obj _ := ⟨⟨b⟩⟩; map _ := ⟨TwoCat.WalkCell1.id b⟩
  map₂ _ := ⟨TwoCat.WalkCell2.id (TwoCat.WalkCell1.id b)⟩
  map_id _ := rfl; map_comp _ _ := rfl; map₂_id _ := rfl; map₂_comp _ _ := rfl
  map₂_whiskerLeft := by intros; exact ULift.ext (TwoCat.walkCell2_subsingleton _ _)
  map₂_whiskerRight := by intros; exact ULift.ext (TwoCat.walkCell2_subsingleton _ _)

private def wcTransP : wcConst.{u} false ⟶ wcConst.{u} true where
  app _ := ⟨TwoCat.WalkCell1.p⟩; nat _ := ⟨TwoCat.WalkCell2.id TwoCat.WalkCell1.p⟩
  nat_id _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)
  nat_comp _ _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)
  nat_naturality _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)

private def wcTransQ : wcConst.{u} false ⟶ wcConst.{u} true where
  app _ := ⟨TwoCat.WalkCell1.q⟩; nat _ := ⟨TwoCat.WalkCell2.id TwoCat.WalkCell1.q⟩
  nat_id _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)
  nat_comp _ _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)
  nat_naturality _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)

private def wcModTheta : wcTransP.{u} ⟶ wcTransQ.{u} where
  app _ := ⟨TwoCat.WalkCell2.theta⟩; nat _ := ULift.ext (TwoCat.walkCell2_subsingleton _ _)

/-- **Non-vacuity of 54-perturbation coherence in `TwoCat`**: `wcTransP ≠ wcTransQ` on
`walkCellTwoCat` carry the non-trivial modification `wcModTheta : wcTransP ⟶ wcTransQ`, and all
$54$ perturbations coincide while mapping between strictly distinct boundary $2$-cells. -/
theorem twoCat_perturbation54_nonvacuous :
    ∃ (B : TwoCat.{u}) (f f' : B ⟶ B) (α α' : f ⟶ f') (Γ : α ⟶ α'),
      α ≠ α' ∧
      ((α ▷₂ (f ≫ f)) ≫ (f' ◁₂ (α ▷₂ f)) ≫ (f' ◁₂ (f' ◁₂ α))) ≠
        ((f ◁₂ (f ◁₂ α')) ≫ (f ◁₂ (α' ▷₂ f')) ≫ (α' ▷₂ (f' ≫ f'))) ∧
      ∀ p : Perturbation54,
        evalPerturbation54 (C := TwoCat.{u}) Γ Γ Γ p =
          generalizedInterchange₃ (C := TwoCat.{u}) Γ Γ Γ := by
  refine ⟨TwoCat.walkCellTwoCat.{u}, wcConst.{u} false, wcConst.{u} true,
    wcTransP.{u}, wcTransQ.{u}, wcModTheta.{u}, fun h => ?_, fun h => ?_,
    fun p => evalPerturbation54_eq_generalizedInterchange₃ _ _ _ p⟩
  · have h0 : TwoCat.WalkCell1.p = TwoCat.WalkCell1.q :=
      congrArg (fun η => (η.app ⟨⟨false⟩⟩).down) h
    cases h0
  · have h0 : TwoCat.WalkCell1.p = TwoCat.WalkCell1.q :=
      congrArg (fun η => (η.app ⟨⟨false⟩⟩).down) h
    cases h0

end TwoCatNonVacuity

end PerturbationCoherence54

end Papers.arxiv_2203_08783
