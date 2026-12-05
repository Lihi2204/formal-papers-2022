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

public import Papers.arxiv_2203_08783.StratifiedDiagrams

/-!
# Lax Functor Composition, Oplax Transformations, and Modifications

Formalizes Section 6 Part 4 (*"Lax Functoriality"*) of Edward Morehouse's *"$2$-Categories from a
Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms: constructs
`LaxCat₂`, `twoCatToLaxCat₂`, proves `\eqref{lax functor composition}`, `laxPathComp_comp`,
`\eqref{nullary comparitor compatibility}`, `\eqref{binary comparitor compatibility}`,
`oplaxTrans_laxPathComp_compat`, disk naturality, and modification arrow-naturality.

## Source correspondence

- `content/parts/lax_functoriality.tex` (Section 6, Part 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Bicategory CategoryTheory.Sesquicategory CategoryTheory.TwoCategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u


/-! ## 4. Composition of Lax Functors, Oplax Transformations, and Modifications -/

section LaxCompositionAndTransformations

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

section LaxCompLaws

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C]
  {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {E : Type u₃} [TwoCategory.{w₃, v₃} E]
  {K : Type u₄} [TwoCategory.{w₄, v₄} K]

/-- Left identity law for `LaxFunctor` composition between $2$-categories. -/
@[simp] theorem laxFunctor_id_comp (F : LaxFunctor C D) : (LaxFunctor.id C).comp F = F := by
  refine laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · change F.mapId A ≫ F.map₂ (𝟙 (𝟙 A)) = F.mapId A; rw [F.map₂_id, Category.comp_id]
  · change F.mapComp f g ≫ F.map₂ (𝟙 (f ≫ g)) = F.mapComp f g; rw [F.map₂_id, Category.comp_id]

/-- Right identity law for `LaxFunctor` composition between $2$-categories. -/
@[simp] theorem laxFunctor_comp_id (F : LaxFunctor C D) : F.comp (LaxFunctor.id D) = F := by
  refine laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (Category.id_comp (F.mapId A)))
    (fun f g => heq_of_eq (Category.id_comp (F.mapComp f g)))

/-- Strict associativity of `LaxFunctor` composition between $2$-categories. -/
theorem laxFunctor_comp_assoc (F : LaxFunctor C D) (G : LaxFunctor D E) (H : LaxFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · change H.mapId (G.obj (F.obj A)) ≫ H.map₂ (G.mapId (F.obj A) ≫ G.map₂ (F.mapId A)) =
      (H.mapId (G.obj (F.obj A)) ≫ H.map₂ (G.mapId (F.obj A))) ≫ H.map₂ (G.map₂ (F.mapId A))
    rw [H.map₂_comp, Category.assoc]
  · change H.mapComp (G.map (F.map f)) (G.map (F.map g)) ≫
        H.map₂ (G.mapComp (F.map f) (F.map g) ≫ G.map₂ (F.mapComp f g)) =
      (H.mapComp (G.map (F.map f)) (G.map (F.map g)) ≫
        H.map₂ (G.mapComp (F.map f) (F.map g))) ≫ H.map₂ (G.map₂ (F.mapComp f g))
    rw [H.map₂_comp, Category.assoc]

/-- Nullary comparitor of a composite lax functor (`\eqref{lax functor composition}`). -/
theorem θ₀_comp (F : LaxFunctor C D) (G : LaxFunctor D E) (A : C) :
    θ₀ (F.comp G) A = θ₀ G (F.obj A) ≫ G.map₂ (θ₀ F A) := by rfl

/-- Binary comparitor of a composite lax functor (`\eqref{lax functor composition}`). -/
theorem θ₂_comp (F : LaxFunctor C D) (G : LaxFunctor D E) {A B M : C} (f : A ⟶ B) (g : B ⟶ M) :
    θ₂ (F.comp G) f g = θ₂ G (F.map f) (F.map g) ≫ G.map₂ (θ₂ F f g) := by rfl

/-- Arrowwise image of a `ComposablePath` along a lax functor `F : LaxFunctor C D`. -/
@[expose] def ComposablePath.mapLax (F : LaxFunctor C D) :
    ∀ {A B : C}, ComposablePath C A B → ComposablePath D (F.obj A) (F.obj B)
  | _, _, .nil A => .nil (F.obj A)
  | _, _, .cons f p => .cons (F.map f) (p.mapLax F)

theorem pathComp_mapLax (F : LaxFunctor C D) :
    ∀ {A B : C} (p : ComposablePath C A B), pathComp (p.mapLax F) = mapPathComp F p
  | _, _, .nil _ => rfl
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons f (.cons g rest) =>
    congrArg (F.map f ≫ ·) (pathComp_mapLax F (.cons g rest))

theorem mapPathComp_mapLax (F : LaxFunctor C D) (G : LaxFunctor D E) :
    ∀ {A B : C} (p : ComposablePath C A B), mapPathComp G (p.mapLax F) = mapPathComp (F.comp G) p
  | _, _, .nil _ => rfl
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons f (.cons g rest) =>
    congrArg (G.map (F.map f) ≫ ·) (mapPathComp_mapLax F G (.cons g rest))

private lemma mapComp_nat_right_cast {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {D : Type u₂} [TwoCategory.{w₂, v₂} D] (G : LaxFunctor C D) {A B E : C}
    (f : A ⟶ B) {m₁ m₂ g : B ⟶ E} (hm : m₁ = m₂) (η : m₂ ⟶ g) :
    (G.map f ◁₂ G.map₂ η) ≫ θ₂ G f g =
      eqToHom (congrArg (G.map f ≫ ·) (congrArg G.map hm.symm)) ≫
        θ₂ G f m₁ ≫ G.map₂ (eqToHom (congrArg (f ≫ ·) hm) ≫ (f ◁₂ η)) := by
  subst hm
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, θ₂_apply, θ₂_apply]
  exact (G.mapComp_naturality_right f η).symm

/-- Sequential $n$-ary comparitor formula for a composite lax functor `F.comp G`. -/
theorem laxPathComp_comp (F : LaxFunctor C D) (G : LaxFunctor D E) :
    ∀ {A B : C} (p : ComposablePath C A B),
      laxPathComp (F.comp G) p =
        eqToHom (mapPathComp_mapLax F G p).symm ≫
          laxPathComp G (p.mapLax F) ≫
          eqToHom (congrArg G.map (pathComp_mapLax F p)) ≫
          G.map₂ (laxPathComp F p)
  | _, _, .nil A => by
    dsimp only [ComposablePath.mapLax, mapPathComp, pathComp]
    simp only [laxPathComp_nil]
    change θ₀ (F.comp G) A = eqToHom rfl ≫ θ₀ G (F.obj A) ≫ eqToHom rfl ≫ G.map₂ (θ₀ F A)
    simp only [eqToHom_refl, Category.id_comp]; exact θ₀_comp F G A
  | _, _, .cons f (.nil _) => by
    dsimp only [ComposablePath.mapLax, mapPathComp, pathComp]
    change laxPathComp (F.comp G) (.single f) =
      eqToHom _ ≫ laxPathComp G (.single (F.map f)) ≫ eqToHom _ ≫
        G.map₂ (laxPathComp F (.single f))
    simp only [laxPathComp_single]
    change 𝟙 (G.map (F.map f)) =
      eqToHom rfl ≫ 𝟙 (G.map (F.map f)) ≫ eqToHom rfl ≫ G.map₂ (𝟙 (F.map f))
    simp only [eqToHom_refl, Category.id_comp, G.map₂_id]
  | _, _, .cons f (.cons g rest) => by
    let tail := ComposablePath.cons g rest
    have ih := laxPathComp_comp F G tail
    have hpe : pathComp (tail.mapLax F) = mapPathComp F tail := pathComp_mapLax F tail
    have hL : laxPathComp (F.comp G) (.cons f tail) =
        ((G.map (F.map f) ◁₂ laxPathComp (F.comp G) tail) ≫
          θ₂ G (F.map f) (F.map (pathComp tail))) ≫ G.map₂ (θ₂ F f (pathComp tail)) := by
      rw [laxPathComp_cons_cons, θ₂_comp]; exact (Category.assoc _ _ _).symm
    have hnat := mapComp_nat_right_cast G (F.map f) hpe (laxPathComp F tail)
    have hw : G.map (F.map f) ◁₂ laxPathComp (F.comp G) tail =
        eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫
          (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
          (G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) := by
      have h0 : G.map (F.map f) ◁₂ laxPathComp (F.comp G) tail =
          G.map (F.map f) ◁₂ (eqToHom (mapPathComp_mapLax F G tail).symm ≫
            laxPathComp G (tail.mapLax F) ≫
            eqToHom (congrArg G.map (pathComp_mapLax F tail)) ≫
            G.map₂ (laxPathComp F tail)) :=
        congrArg (G.map (F.map f) ◁₂ ·) ih
      have h1 := Sesquicategory.whiskerLeft_comp (G.map (F.map f))
        (eqToHom (mapPathComp_mapLax F G tail).symm)
        (laxPathComp G (tail.mapLax F) ≫ eqToHom (congrArg G.map (pathComp_mapLax F tail)) ≫
          G.map₂ (laxPathComp F tail))
      have h2 := Sesquicategory.whiskerLeft_comp (G.map (F.map f))
        (laxPathComp G (tail.mapLax F))
        (eqToHom (congrArg G.map (pathComp_mapLax F tail)) ≫ G.map₂ (laxPathComp F tail))
      have h3 := Sesquicategory.whiskerLeft_comp (G.map (F.map f))
        (eqToHom (congrArg G.map (pathComp_mapLax F tail))) (G.map₂ (laxPathComp F tail))
      have he1 : G.map (F.map f) ◁₂ eqToHom (mapPathComp_mapLax F G tail).symm =
          eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm :=
        Sesquicategory.whiskerLeft_eqToHom _ _
      have he2 : G.map (F.map f) ◁₂ eqToHom (congrArg G.map hpe) =
          eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) :=
        Sesquicategory.whiskerLeft_eqToHom _ _
      exact h0.trans (h1.trans ((congrArg₂ (· ≫ ·) he1
        (h2.trans (congrArg (_ ≫ ·) (h3.trans (congrArg (· ≫ _) he2)))))))
    have hmid1 : ((G.map (F.map f) ◁₂ laxPathComp (F.comp G) tail) ≫
          θ₂ G (F.map f) (F.map (pathComp tail))) ≫ G.map₂ (θ₂ F f (pathComp tail)) =
        eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫
          (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
            ((G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) ≫
              θ₂ G (F.map f) (F.map (pathComp tail)))) ≫
          G.map₂ (θ₂ F f (pathComp tail)) := by
      have ha := congrArg (· ≫ θ₂ G (F.map f) (F.map (pathComp tail))) hw
      have hb0 := Category.assoc
        (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm)
        ((G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
          (G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)))
        (θ₂ G (F.map f) (F.map (pathComp tail)))
      have hb1 := congrArg (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫ ·)
        (Category.assoc (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F))
          (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
            (G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)))
          (θ₂ G (F.map f) (F.map (pathComp tail))))
      have hb2 := congrArg (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫
          (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫ ·)
        (Category.assoc (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)))
          (G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail))
          (θ₂ G (F.map f) (F.map (pathComp tail))))
      have hb := hb0.trans (hb1.trans hb2)
      have hc := Category.assoc
        (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm)
        ((G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
            ((G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) ≫
              θ₂ G (F.map f) (F.map (pathComp tail)))))
        (G.map₂ (θ₂ F f (pathComp tail)))
      have hd := congrArg (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫ ·)
        (Category.assoc (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F))
          (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
            ((G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) ≫
              θ₂ G (F.map f) (F.map (pathComp tail))))
          (G.map₂ (θ₂ F f (pathComp tail))))
      exact (congrArg (· ≫ G.map₂ (θ₂ F f (pathComp tail))) (ha.trans hb)).trans (hc.trans hd)
    have hmid2 : eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
          ((G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) ≫
            θ₂ G (F.map f) (F.map (pathComp tail))) =
        θ₂ G (F.map f) (pathComp (tail.mapLax F)) ≫
          G.map₂ (eqToHom (congrArg (F.map f ≫ ·) hpe) ≫ (F.map f ◁₂ laxPathComp F tail)) := by
      rw [hnat, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hlhs : G.map₂ (eqToHom (congrArg (F.map f ≫ ·) hpe) ≫
          (F.map f ◁₂ laxPathComp F tail)) ≫ G.map₂ (θ₂ F f (pathComp tail)) =
        eqToHom (congrArg G.map (pathComp_mapLax F (.cons f tail))) ≫
          G.map₂ ((F.map f ◁₂ laxPathComp F tail) ≫ θ₂ F f (pathComp tail)) := by
      rw [G.map₂_comp, PrelaxFunctor.map₂_eqToHom, Category.assoc, ← G.map₂_comp]; rfl
    refine hL.trans (hmid1.trans ?_)
    have hmid3 : eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫
          (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          (eqToHom (congrArg (G.map (F.map f) ≫ ·) (congrArg G.map hpe)) ≫
            ((G.map (F.map f) ◁₂ G.map₂ (laxPathComp F tail)) ≫
              θ₂ G (F.map f) (F.map (pathComp tail)))) ≫
          G.map₂ (θ₂ F f (pathComp tail)) =
        eqToHom (mapPathComp_mapLax F G (.cons f (.cons g rest))).symm ≫
          ((G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
            θ₂ G (F.map f) (pathComp (tail.mapLax F))) ≫
          eqToHom (congrArg G.map (pathComp_mapLax F (.cons f (.cons g rest)))) ≫
          G.map₂ ((F.map f ◁₂ laxPathComp F tail) ≫ θ₂ F f (pathComp tail)) := by
      have ha0 := congrArg (· ≫ G.map₂ (θ₂ F f (pathComp tail))) hmid2
      have ha1 := Category.assoc
        (θ₂ G (F.map f) (pathComp (tail.mapLax F)))
        (G.map₂ (eqToHom (congrArg (F.map f ≫ ·) hpe) ≫ (F.map f ◁₂ laxPathComp F tail)))
        (G.map₂ (θ₂ F f (pathComp tail)))
      have ha2 := congrArg (θ₂ G (F.map f) (pathComp (tail.mapLax F)) ≫ ·) hlhs
      have ha3 := Category.assoc
        (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F))
        (θ₂ G (F.map f) (pathComp (tail.mapLax F)))
        (eqToHom (congrArg G.map (pathComp_mapLax F (.cons f tail))) ≫
          G.map₂ ((F.map f ◁₂ laxPathComp F tail) ≫ θ₂ F f (pathComp tail)))
      exact congrArg
        (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫
          (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫ ·)
        (ha0.trans (ha1.trans ha2)) |>.trans
          (congrArg (eqToHom (mapPathComp_mapLax F G (.cons f tail)).symm ≫ ·) ha3.symm)
    have hR1 : laxPathComp G ((ComposablePath.cons f (.cons g rest)).mapLax F) =
        (G.map (F.map f) ◁₂ laxPathComp G (tail.mapLax F)) ≫
          θ₂ G (F.map f) (pathComp (tail.mapLax F)) :=
      laxPathComp_cons_cons G (F.map f) (F.map g) (rest.mapLax F)
    have hR2 : laxPathComp F (ComposablePath.cons f (.cons g rest)) =
        (F.map f ◁₂ laxPathComp F tail) ≫ θ₂ F f (pathComp tail) :=
      laxPathComp_cons_cons F f g rest
    rw [hR1, hR2]
    exact hmid3

end LaxCompLaws

/-! ### Bundled category `LaxCat₂` of small $2$-categories and lax functors -/

/-- Bundled small strict $2$-category viewed as an object of `LaxCat₂.{u}`. -/
structure LaxCat₂ : Type (u + 1) where
  /-- Underlying $0$-cell carrier type. -/
  Carrier : Type u
  /-- Underlying `TwoCategory` structure on `Carrier`. -/
  [instTwoCategory : TwoCategory.{u, u} Carrier]

namespace LaxCat₂

scoped[Papers.arxiv_2203_08783] attribute [instance] LaxCat₂.instTwoCategory
open scoped Papers.arxiv_2203_08783
attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

instance instCoeSort : CoeSort LaxCat₂.{u} (Type u) := ⟨LaxCat₂.Carrier⟩

/-- Construct an object of `LaxCat₂` from a type equipped with `TwoCategory.{u, u}`. -/
@[expose] def of (C : Type u) [TwoCategory.{u, u} C] : LaxCat₂.{u} := ⟨C⟩
/-- View a bundled `TwoCat.{u}` as an object of `LaxCat₂.{u}`. -/
@[expose] def ofTwoCat (C : TwoCat.{u}) : LaxCat₂.{u} := @LaxCat₂.mk C.Carrier C.instTwoCategory
/-- Underlying `TwoCat.{u}` of an object of `LaxCat₂.{u}`. -/
@[expose] def toTwoCat (C : LaxCat₂.{u}) : TwoCat.{u} := @TwoCat.mk C.Carrier C.instTwoCategory

@[simp, grind =] theorem of_carrier (C : Type u) [TwoCategory.{u, u} C] : (of C).Carrier = C := rfl
@[simp, grind =] theorem ofTwoCat_carrier (C : TwoCat.{u}) :
    (ofTwoCat C).Carrier = C.Carrier := rfl
@[simp, grind =] theorem toTwoCat_carrier (C : LaxCat₂.{u}) :
    (toTwoCat C).Carrier = C.Carrier := rfl

/-- Category structure on `LaxCat₂.{u}` with `LaxFunctor`s as morphisms. -/
instance instCategoryLaxCat₂ : Category.{u} LaxCat₂.{u} where
  Hom C D := LaxFunctor C.Carrier D.Carrier
  id C := LaxFunctor.id C.Carrier
  comp F G := F.comp G
  id_comp := laxFunctor_id_comp
  comp_id := laxFunctor_comp_id
  assoc := laxFunctor_comp_assoc

@[simp, grind =] theorem id_obj (C : LaxCat₂.{u}) (A : C) : (𝟙 C : C ⟶ C).obj A = A := rfl
@[simp, grind =] theorem id_map (C : LaxCat₂.{u}) {A B : C} (f : A ⟶ B) :
    (𝟙 C : C ⟶ C).map f = f := rfl
@[simp, grind =] theorem id_map₂ (C : LaxCat₂.{u}) {A B : C} {f g : A ⟶ B} (α : f ⟶ g) :
    (𝟙 C : C ⟶ C).map₂ α = α := rfl
@[simp, grind =] theorem comp_obj {C D E : LaxCat₂.{u}} (F : C ⟶ D) (G : D ⟶ E) (A : C) :
    (F ≫ G).obj A = G.obj (F.obj A) := rfl
@[simp, grind =] theorem comp_map {C D E : LaxCat₂.{u}} (F : C ⟶ D) (G : D ⟶ E) {A B : C}
    (f : A ⟶ B) : (F ≫ G).map f = G.map (F.map f) := rfl
@[simp, grind =] theorem comp_map₂ {C D E : LaxCat₂.{u}} (F : C ⟶ D) (G : D ⟶ E) {A B : C}
    {f g : A ⟶ B} (α : f ⟶ g) : (F ≫ G).map₂ α = G.map₂ (F.map₂ α) := rfl

end LaxCat₂

/-- Canonical faithful inclusion functor `TwoCat.{u} ⥤ LaxCat₂.{u}`. -/
def twoCatToLaxCat₂ : TwoCat.{u} ⥤ LaxCat₂.{u} where
  obj := LaxCat₂.ofTwoCat
  map F := twoFunctorToLaxFunctor F
  map_id C :=
    laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
      (fun _ => HEq.rfl) (fun _ _ => HEq.rfl)
  map_comp {C D E} F G := by
    refine laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
      (fun A => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
    · change eqToHom ((F ≫ G).map_id A).symm =
        eqToHom (G.map_id (F.obj A)).symm ≫ G.map₂ (eqToHom (F.map_id A).symm)
      rw [TwoFunctor.map₂_eqToHom, eqToHom_trans]; rfl
    · change eqToHom ((F ≫ G).map_comp f g).symm =
        eqToHom (G.map_comp (F.map f) (F.map g)).symm ≫ G.map₂ (eqToHom (F.map_comp f g).symm)
      rw [TwoFunctor.map₂_eqToHom, eqToHom_trans]; rfl

/-! ### Oplax transformations and modifications between lax functors -/

section OplaxTransAndMod

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C] {D : Type u₂} [TwoCategory.{w₂, v₂} D]
  {F G : LaxFunctor C D}

/-- Disk naturality of `α : Lax.OplaxTrans F G` (`\eqref{transformation naturality for disks}`). -/
theorem oplaxTrans_disk_naturality (α : Lax.OplaxTrans F G) {A B : C} {f f' : A ⟶ B}
    (φ : f ⟶ f') :
    (F.map₂ φ ·₂ 𝟙 (α.app B)) ≫ α.naturality f' =
      α.naturality f ≫ (𝟙 (α.app A) ·₂ G.map₂ φ) := by
  rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂]; exact α.naturality_naturality φ

/-- Nullary comparitor compatibility (`\eqref{nullary comparitor compatibility}`) for
`α : Lax.OplaxTrans F G`. -/
theorem oplaxTrans_nullary_comp_compat (α : Lax.OplaxTrans F G) (A : C) :
    (θ₀ F A ·₂ 𝟙 (α.app A)) ≫ α.naturality (𝟙 A) =
      eqToHom ((Category.id_comp (α.app A)).trans (Category.comp_id (α.app A)).symm) ≫
        (𝟙 (α.app A) ·₂ θ₀ G A) := by
  have h := α.naturality_id A
  change (F.mapId A ▷₂ α.app A) ≫ α.naturality (𝟙 A) =
    eqToHom (Category.id_comp (α.app A)) ≫ eqToHom (Category.comp_id (α.app A)).symm ≫
      (α.app A ◁₂ G.mapId A) at h
  simpa [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂, θ₀_apply, eqToHom_trans_assoc] using h

/-- Binary comparitor compatibility (`\eqref{binary comparitor compatibility}`) for
`α : Lax.OplaxTrans F G`. -/
theorem oplaxTrans_binary_comp_compat (α : Lax.OplaxTrans F G) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) :
    (θ₂ F f g ·₂ 𝟙 (α.app E)) ≫ α.naturality (f ≫ g) =
      eqToHom (Category.assoc (F.map f) (F.map g) (α.app E)) ≫
        (𝟙 (F.map f) ·₂ α.naturality g) ≫
        eqToHom (Category.assoc (F.map f) (α.app B) (G.map g)).symm ≫
        (α.naturality f ·₂ 𝟙 (G.map g)) ≫
        eqToHom (Category.assoc (α.app A) (G.map f) (G.map g)) ≫
        (𝟙 (α.app A) ·₂ θ₂ G f g) := by
  have h := α.naturality_comp f g
  change (F.mapComp f g ▷₂ α.app E) ≫ α.naturality (f ≫ g) =
    eqToHom (Category.assoc (F.map f) (F.map g) (α.app E)) ≫ (F.map f ◁₂ α.naturality g) ≫
      eqToHom (Category.assoc (F.map f) (α.app B) (G.map g)).symm ≫
      (α.naturality f ▷₂ G.map g) ≫ eqToHom (Category.assoc (α.app A) (G.map f) (G.map g)) ≫
      (α.app A ◁₂ G.mapComp f g) at h
  simpa [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂, θ₂_apply] using h

/-- Iterated crossing $2$-cell `mapPathComp F p ≫ α.app B ⟶ α.app A ≫ mapPathComp G p` of
`α : Lax.OplaxTrans F G` across an $n$-arrow path `p`. -/
def oplaxTransPathNat (α : Lax.OplaxTrans F G) :
    ∀ {A B : C} (p : ComposablePath C A B),
      mapPathComp F p ≫ α.app B ⟶ α.app A ≫ mapPathComp G p
  | _, _, .nil A =>
      eqToHom ((Category.id_comp (α.app A)).trans (Category.comp_id (α.app A)).symm)
  | _, _, .cons f (.nil _) => α.naturality f
  | _, _, .cons f (.cons g rest) =>
      eqToHom (Category.assoc (F.map f) (mapPathComp F (.cons g rest)) (α.app _)) ≫
        (𝟙 (F.map f) ·₂ oplaxTransPathNat α (.cons g rest)) ≫
        eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G (.cons g rest))).symm ≫
        (α.naturality f ·₂ 𝟙 (mapPathComp G (.cons g rest))) ≫
        eqToHom (Category.assoc (α.app _) (G.map f) (mapPathComp G (.cons g rest)))

private lemma whiskerLeft_whiskerRight_eqToHom_comm {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {A B E K : C} (f : A ⟶ B) {g₁ g₂ : B ⟶ E} (α : g₁ ⟶ g₂) (h : E ⟶ K) :
    (f ◁₂ (α ▷₂ h)) ≫ eqToHom (Category.assoc f g₂ h).symm =
      eqToHom (Category.assoc f g₁ h).symm ≫ (f ◁₂ α) ▷₂ h := by
  rw [Sesquicategory.whisker_assoc]; simp

private lemma whiskerLeft_comp_eqToHom_swap {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {A B E K : C} (f : A ⟶ B) (g : B ⟶ E) {h₁ h₂ : E ⟶ K} (α : h₁ ⟶ h₂) :
    (f ◁₂ (g ◁₂ α)) ≫ eqToHom (Category.assoc f g h₂).symm =
      eqToHom (Category.assoc f g h₁).symm ≫ ((f ≫ g) ◁₂ α) := by
  rw [Sesquicategory.comp_whiskerLeft]; simp

/-- $n$-ary comparitor compatibility for `α : Lax.OplaxTrans F G`. -/
theorem oplaxTrans_laxPathComp_compat (α : Lax.OplaxTrans F G) :
    ∀ {A B : C} (p : ComposablePath C A B),
      (laxPathComp F p ·₂ 𝟙 (α.app B)) ≫ α.naturality (pathComp p) =
        oplaxTransPathNat α p ≫ (𝟙 (α.app A) ·₂ laxPathComp G p)
  | _, _, .nil A => by
    dsimp only [mapPathComp, pathComp, oplaxTransPathNat]
    rw [laxPathComp_nil, laxPathComp_nil]
    exact oplaxTrans_nullary_comp_compat α A
  | _, _, .cons f (.nil _) => by
    dsimp only [mapPathComp, pathComp, oplaxTransPathNat]
    change (laxPathComp F (.single f) ·₂ 𝟙 (α.app _)) ≫ α.naturality f =
      α.naturality f ≫ (𝟙 (α.app _) ·₂ laxPathComp G (.single f))
    simp only [laxPathComp_single]
    change (𝟙 (F.map f) ·₂ 𝟙 (α.app _)) ≫ α.naturality f =
      α.naturality f ≫ (𝟙 (α.app _) ·₂ 𝟙 (G.map f))
    rw [TwoCategory.id_hComp₂, Sesquicategory.whiskerLeft_id, TwoCategory.hComp₂_id,
      Sesquicategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  | A, E, .cons f (.cons g rest) => by
    let tail := ComposablePath.cons g rest
    have ih := oplaxTrans_laxPathComp_compat α tail
    rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂] at ih
    have hbin := oplaxTrans_binary_comp_compat α f (pathComp tail)
    rw [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂] at hbin
    have h1 : (laxPathComp F (.cons f (.cons g rest)) ·₂ 𝟙 (α.app E)) ≫
          α.naturality (pathComp (.cons f (.cons g rest))) =
        ((F.map f ◁₂ laxPathComp F tail) ▷₂ α.app E) ≫
          (eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E)) ≫
            (F.map f ◁₂ α.naturality (pathComp tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm ≫
            (α.naturality f ▷₂ G.map (pathComp tail)) ≫
            eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail))) := by
      have hm := Sesquicategory.comp_whiskerRight (F.map f ◁₂ laxPathComp F tail)
        (θ₂ F f (pathComp tail)) (α.app E)
      have h1a : (laxPathComp F (.cons f (.cons g rest)) ·₂ 𝟙 (α.app E)) =
          ((F.map f ◁₂ laxPathComp F tail) ▷₂ α.app E) ≫
            (θ₂ F f (pathComp tail) ▷₂ α.app E) := by
        rw [laxPathComp_cons_cons F f g rest]
        exact (TwoCategory.hComp₂_id _ (α.app E)).trans hm
      have h1b : (θ₂ F f (pathComp tail) ▷₂ α.app E) ≫
            α.naturality (pathComp (.cons f (.cons g rest))) =
          eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E)) ≫
            (F.map f ◁₂ α.naturality (pathComp tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm ≫
            (α.naturality f ▷₂ G.map (pathComp tail)) ≫
            eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail)) := by
        have hbin' := oplaxTrans_binary_comp_compat α f (pathComp tail)
        rw [TwoCategory.hComp₂_id, TwoCategory.hComp₂_id, TwoCategory.id_hComp₂,
          TwoCategory.id_hComp₂] at hbin'
        exact hbin'
      exact (congrArg (· ≫ α.naturality _) h1a).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1b))
    have hcomm1 : ((F.map f ◁₂ laxPathComp F tail) ▷₂ α.app E) ≫
          eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E)) =
        eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫
          (F.map f ◁₂ (laxPathComp F tail ▷₂ α.app E)) := by
      have h0 := whiskerLeft_whiskerRight_eqToHom_comm (F.map f) (laxPathComp F tail) (α.app E)
      have h1' := congrArg (eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫ · ≫
        eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E))) h0.symm
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h1'
    have hw : (F.map f ◁₂ (laxPathComp F tail ▷₂ α.app E)) ≫
          (F.map f ◁₂ α.naturality (pathComp tail)) =
        (F.map f ◁₂ oplaxTransPathNat α tail) ≫
          (F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) := by
      rw [← Sesquicategory.whiskerLeft_comp, ih, Sesquicategory.whiskerLeft_comp]
    have hswap1 := whiskerLeft_comp_eqToHom_swap (F.map f) (α.app _) (laxPathComp G tail)
    have hwx := TwoCategory.whisker_exchange (α.naturality f) (laxPathComp G tail)
    have hswap2 := Sesquicategory.comp_whiskerLeft (α.app A) (G.map f) (laxPathComp G tail)
    have h2' : ((α.app A ≫ G.map f) ◁₂ laxPathComp G tail) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) =
        eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail)) ≫
          (α.app A ◁₂ (G.map f ◁₂ laxPathComp G tail)) := by
      rw [hswap2]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hstepA : (laxPathComp F (.cons f (.cons g rest)) ·₂ 𝟙 (α.app E)) ≫
          α.naturality (pathComp (.cons f (.cons g rest))) =
        (((F.map f ◁₂ laxPathComp F tail) ▷₂ α.app E) ≫
          eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E))) ≫
          (F.map f ◁₂ α.naturality (pathComp tail)) ≫
          eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm ≫
          (α.naturality f ▷₂ G.map (pathComp tail)) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail)) :=
      h1.trans (Category.assoc _ _ _).symm
    have hstepB : (((F.map f ◁₂ laxPathComp F tail) ▷₂ α.app E) ≫
          eqToHom (Category.assoc (F.map f) (F.map (pathComp tail)) (α.app E))) ≫
          (F.map f ◁₂ α.naturality (pathComp tail)) ≫
          eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm ≫
          (α.naturality f ▷₂ G.map (pathComp tail)) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail)) =
        eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫
          (F.map f ◁₂ oplaxTransPathNat α tail) ≫
          ((F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm) ≫
          (α.naturality f ▷₂ G.map (pathComp tail)) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail)) := by
      rw [hcomm1]; simp only [Category.assoc]
      rw [← Category.assoc (F.map f ◁₂ (laxPathComp F tail ▷₂ α.app E)), hw]
      simp only [Category.assoc]
    have hstepC : eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫
          (F.map f ◁₂ oplaxTransPathNat α tail) ≫
          ((F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm) ≫
          (α.naturality f ▷₂ G.map (pathComp tail)) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail)) =
        oplaxTransPathNat α (.cons f (.cons g rest)) ≫
          (𝟙 (α.app A) ·₂ laxPathComp G (.cons f (.cons g rest))) := by
      have ha0 : (F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm =
          eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
            ((F.map f ≫ α.app _) ◁₂ laxPathComp G tail) := hswap1
      have hwx' : ((F.map f ≫ α.app _) ◁₂ laxPathComp G tail) ≫
            (α.naturality f ▷₂ G.map (pathComp tail)) =
          (α.naturality f ▷₂ mapPathComp G tail) ≫
            ((α.app A ≫ G.map f) ◁₂ laxPathComp G tail) := hwx.symm
      have ha1 : ((F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm) ≫
            (α.naturality f ▷₂ G.map (pathComp tail)) =
          eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
            (α.naturality f ▷₂ mapPathComp G tail) ≫
            ((α.app A ≫ G.map f) ◁₂ laxPathComp G tail) :=
        (congrArg (· ≫ (α.naturality f ▷₂ G.map (pathComp tail))) ha0).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hwx'))
      have ha2 := congrArg
        (· ≫ (eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail)))) ha1
      have h2b := congrArg (· ≫ (α.app A ◁₂ θ₂ G f (pathComp tail))) h2'
      have h2c : ((α.app A ≫ G.map f) ◁₂ laxPathComp G tail) ≫
            (eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
              (α.app A ◁₂ θ₂ G f (pathComp tail))) =
          eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail)) ≫
            (α.app A ◁₂ (G.map f ◁₂ laxPathComp G tail)) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail)) :=
        (Category.assoc _ _ _).symm.trans (h2b.trans (Category.assoc _ _ _))
      have ha3 : (eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
            (α.naturality f ▷₂ mapPathComp G tail) ≫
            ((α.app A ≫ G.map f) ◁₂ laxPathComp G tail)) ≫
            (eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
              (α.app A ◁₂ θ₂ G f (pathComp tail))) =
          eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
            (α.naturality f ▷₂ mapPathComp G tail) ≫
            eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail)) ≫
            (α.app A ◁₂ (G.map f ◁₂ laxPathComp G tail)) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail)) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans
            (congrArg ((α.naturality f ▷₂ mapPathComp G tail) ≫ ·) h2c)))
      have ha : (F.map f ◁₂ oplaxTransPathNat α tail) ≫
            ((F.map f ◁₂ (α.app _ ◁₂ laxPathComp G tail)) ≫
              eqToHom (Category.assoc (F.map f) (α.app _) (G.map (pathComp tail))).symm) ≫
            (α.naturality f ▷₂ G.map (pathComp tail)) ≫
            eqToHom (Category.assoc (α.app A) (G.map f) (G.map (pathComp tail))) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail)) =
          (F.map f ◁₂ oplaxTransPathNat α tail) ≫
            eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
            (α.naturality f ▷₂ mapPathComp G tail) ≫
            eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail)) ≫
            (α.app A ◁₂ (G.map f ◁₂ laxPathComp G tail)) ≫
            (α.app A ◁₂ θ₂ G f (pathComp tail)) :=
        congrArg ((F.map f ◁₂ oplaxTransPathNat α tail) ≫ ·)
          ((Category.assoc _ _ _).symm.trans (ha2.trans ha3))
      have hb := congrArg
        (eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫ ·) ha
      refine hb.trans ?_
      conv_rhs => rw [laxPathComp_cons_cons]
      change (eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫
          (F.map f ◁₂ oplaxTransPathNat α tail) ≫
          eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
          (α.naturality f ▷₂ mapPathComp G tail) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail)) ≫
          (α.app A ◁₂ (G.map f ◁₂ laxPathComp G tail)) ≫
          (α.app A ◁₂ θ₂ G f (pathComp tail))) =
        (eqToHom (Category.assoc (F.map f) (mapPathComp F tail) (α.app E)) ≫
          (𝟙 (F.map f) ·₂ oplaxTransPathNat α tail) ≫
          eqToHom (Category.assoc (F.map f) (α.app _) (mapPathComp G tail)).symm ≫
          (α.naturality f ·₂ 𝟙 (mapPathComp G tail)) ≫
          eqToHom (Category.assoc (α.app A) (G.map f) (mapPathComp G tail))) ≫
          (𝟙 (α.app A) ·₂ ((G.map f ◁₂ laxPathComp G tail) ≫ θ₂ G f (pathComp tail)))
      simp only [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id, Sesquicategory.whiskerLeft_comp,
        Category.assoc]
    exact hstepA.trans (hstepB.trans hstepC)

/-- Arrow naturality (`\eqref{modification naturality for arrows}`) of a modification
`Γ : Lax.OplaxTrans.Modification α β`. -/
theorem oplaxModification_arrow_naturality {α β : Lax.OplaxTrans F G}
    (Γ : Lax.OplaxTrans.Modification α β) {A B : C} (f : A ⟶ B) :
    (𝟙 (F.map f) ·₂ Γ.app B) ≫ β.naturality f = α.naturality f ≫ (Γ.app A ·₂ 𝟙 (G.map f)) := by
  rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]; exact Γ.naturality f

/-- Construct a `Lax.OplaxTrans.Modification α β` purely from object components satisfying
arrow naturality. -/
def oplaxModificationOfArrowNat {α β : Lax.OplaxTrans F G}
    (app : ∀ A : C, α.app A ⟶ β.app A)
    (hnat : ∀ {A B : C} (f : A ⟶ B),
      (𝟙 (F.map f) ·₂ app B) ≫ β.naturality f = α.naturality f ≫ (app A ·₂ 𝟙 (G.map f))) :
    Lax.OplaxTrans.Modification α β where
  app := app
  naturality f := by have h := hnat f; rwa [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id] at h

@[simp, grind =] theorem oplaxModificationOfArrowNat_app {α β : Lax.OplaxTrans F G}
    (app : ∀ A : C, α.app A ⟶ β.app A)
    (hnat : ∀ {A B : C} (f : A ⟶ B),
      (𝟙 (F.map f) ·₂ app B) ≫ β.naturality f = α.naturality f ≫ (app A ·₂ 𝟙 (G.map f)))
    (A : C) : (oplaxModificationOfArrowNat app hnat).app A = app A := by rfl

end OplaxTransAndMod

end LaxCompositionAndTransformations

end Papers.arxiv_2203_08783
