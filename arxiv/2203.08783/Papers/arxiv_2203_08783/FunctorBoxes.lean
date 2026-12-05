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

public import Papers.arxiv_2203_08783.LaxTransformations

/-!
# Functor Boxes and 4-Wire Tree Composition for $2$-Categories

Formalizes Section 6 Part 5 (*"Lax Functoriality"*) of Edward Morehouse's *"$2$-Categories from a
Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms, building on
`LaxFunctoriality`, `StratifiedDiagrams`, and `LaxTransformations`: defines `laxBox` and
`oplaxBox`, proves unary wire identity, comparitor specializations, unit/associativity/fusion
laws, 4-wire tree composition (`lax_box_four_wire_tree_comp`), and the extended top-boundary
precomposition (`lax_box_four_wire_extended_top_precomp`).

## Source correspondence

- `content/parts/lax_functoriality.tex` (Section 6, Part 5,
  lines 1634–2176).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Bicategory CategoryTheory.Sesquicategory CategoryTheory.TwoCategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u


/-! ## 5. Functor Boxes and 4-Wire Tree Composition -/

section FunctorBoxes

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C] {D : Type u₂} [TwoCategory.{w₂, v₂} D]

/-- A **lax functor box** `laxBox F p φ : mapPathComp F p ⟶ F.map g`. -/
def laxBox (F : LaxFunctor C D) {A B : C} (p : ComposablePath C A B) {g : A ⟶ B}
    (φ : pathComp p ⟶ g) : mapPathComp F p ⟶ F.map g :=
  laxPathComp F p ≫ F.map₂ φ

@[simp, grind =] theorem laxBox_apply (F : LaxFunctor C D) {A B : C} (p : ComposablePath C A B)
    {g : A ⟶ B} (φ : pathComp p ⟶ g) : laxBox F p φ = laxPathComp F p ≫ F.map₂ φ := by rfl

/-- Codomain composite `F f₁ ≫ ⋯ ≫ F fₙ` in `D` along `p` for an `OplaxFunctor`. -/
@[expose] def mapOplaxPathComp (F : OplaxFunctor C D) :
    ∀ {A B : C}, ComposablePath C A B → (F.obj A ⟶ F.obj B)
  | _, _, .nil A => 𝟙 (F.obj A)
  | _, _, .cons f (.nil _) => F.map f
  | _, _, .cons f (.cons g rest) => F.map f ≫ mapOplaxPathComp F (.cons g rest)

/-- Dual $n$-ary oplax comparitor `F.map (pathComp p) ⟶ mapOplaxPathComp F p`. -/
def oplaxPathComp (F : OplaxFunctor C D) :
    ∀ {A B : C} (p : ComposablePath C A B), F.map (pathComp p) ⟶ mapOplaxPathComp F p
  | _, _, .nil A => oplaxθ₀ F A
  | _, _, .cons f (.nil _) => 𝟙 (F.map f)
  | _, _, .cons f (.cons g rest) =>
      oplaxθ₂ F f (pathComp (.cons g rest)) ≫ (F.map f ◁₂ oplaxPathComp F (.cons g rest))

@[simp, grind =] theorem oplaxPathComp_nil (F : OplaxFunctor C D) (A : C) :
    oplaxPathComp F (.nil A) = oplaxθ₀ F A := by rfl
@[simp, grind =] theorem oplaxPathComp_single (F : OplaxFunctor C D) {A B : C} (f : A ⟶ B) :
    oplaxPathComp F (.single f) = 𝟙 (F.map f) := by rfl
@[simp, grind =] theorem oplaxPathComp_pair (F : OplaxFunctor C D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) : oplaxPathComp F (.pair f g) = oplaxθ₂ F f g := by
  change oplaxθ₂ F f g ≫ (F.map f ◁₂ 𝟙 (F.map g)) = oplaxθ₂ F f g
  rw [Sesquicategory.whiskerLeft_id, Category.comp_id]

/-- Dual **oplax functor box** `oplaxBox F q φ : F.map f ⟶ mapOplaxPathComp F q`. -/
def oplaxBox (F : OplaxFunctor C D) {A B : C} {f : A ⟶ B} (q : ComposablePath C A B)
    (φ : f ⟶ pathComp q) : F.map f ⟶ mapOplaxPathComp F q :=
  F.map₂ φ ≫ oplaxPathComp F q

@[simp, grind =] theorem oplaxBox_apply (F : OplaxFunctor C D) {A B : C} {f : A ⟶ B}
    (q : ComposablePath C A B) (φ : f ⟶ pathComp q) :
    oplaxBox F q φ = F.map₂ φ ≫ oplaxPathComp F q := by rfl

/-- Unary wire identity for `laxBox`: `laxBox F (.single f) φ = F.map₂ φ`. -/
@[simp] theorem laxBox_single (F : LaxFunctor C D) {A B : C} {f g : A ⟶ B} (φ : f ⟶ g) :
    laxBox F (.single f) φ = F.map₂ φ :=
  (laxBox_apply F (.single f) φ).trans
    ((congrArg (· ≫ F.map₂ φ) (laxPathComp_single F f)).trans (Category.id_comp (F.map₂ φ)))

/-- Unary wire identity for `oplaxBox`: `oplaxBox F (.single g) φ = F.map₂ φ`. -/
@[simp] theorem oplaxBox_single (F : OplaxFunctor C D) {A B : C} {f g : A ⟶ B} (φ : f ⟶ g) :
    oplaxBox F (.single g) φ = F.map₂ φ := Category.comp_id (F.map₂ φ)

/-- Identity-disk specialization of `laxBox`: `laxBox F p (𝟙 (pathComp p)) = laxPathComp F p`. -/
theorem laxBox_id (F : LaxFunctor C D) {A B : C} (p : ComposablePath C A B) :
    laxBox F p (𝟙 (pathComp p)) = laxPathComp F p := by
  rw [laxBox_apply, F.map₂_id, Category.comp_id]

/-- Nullary comparitor box specialization (`laxBox F (.nil A) (𝟙 (𝟙 A)) = θ₀ F A`). -/
@[simp] theorem laxBox_nil_id (F : LaxFunctor C D) (A : C) :
    laxBox F (.nil A) (𝟙 (𝟙 A)) = θ₀ F A :=
  (laxBox_id F (.nil A)).trans (laxPathComp_nil F A)

/-- Binary comparitor box specialization (`laxBox F (.pair f g) (𝟙 (f ≫ g)) = θ₂ F f g`). -/
@[simp] theorem laxBox_pair_id (F : LaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    laxBox F (.pair f g) (𝟙 (f ≫ g)) = θ₂ F f g :=
  (laxBox_id F (.pair f g)).trans (laxPathComp_pair F f g)

/-- Dual oplax box identity-disk specializations. -/
theorem oplaxBox_id (F : OplaxFunctor C D) {A B : C} (q : ComposablePath C A B) :
    oplaxBox F q (𝟙 (pathComp q)) = oplaxPathComp F q := by
  rw [oplaxBox_apply, F.map₂_id, Category.id_comp]

@[simp] theorem oplaxBox_nil_id (F : OplaxFunctor C D) (A : C) :
    oplaxBox F (.nil A) (𝟙 (𝟙 A)) = oplaxθ₀ F A :=
  (oplaxBox_id F (.nil A)).trans (oplaxPathComp_nil F A)

@[simp] theorem oplaxBox_pair_id (F : OplaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    oplaxBox F (.pair f g) (𝟙 (f ≫ g)) = oplaxθ₂ F f g :=
  (oplaxBox_id F (.pair f g)).trans (oplaxPathComp_pair F f g)

private lemma laxBox_pair_typed (F : LaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E)
    {k : A ⟶ E} (φ : f ≫ g ⟶ k) :
    (laxBox F (.pair f g) φ : F.map f ≫ F.map g ⟶ F.map k) = θ₂ F f g ≫ F.map₂ φ :=
  congrArg (· ≫ F.map₂ φ) (laxPathComp_pair F f g)

/-- Left unit law for lax functor boxes. -/
theorem laxBox_left_unit (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    eqToHom (Category.id_comp (F.map f)).symm ≫
        (laxBox F (.nil A) (𝟙 (𝟙 A)) ·₂ 𝟙 (F.map f)) ≫
        laxBox F (.pair (𝟙 A) f) (eqToHom (Category.id_comp f)) =
      𝟙 (F.map f) := by
  rw [laxBox_nil_id]
  exact (congrArg (fun x => eqToHom (Category.id_comp (F.map f)).symm ≫
    (θ₀ F A ·₂ 𝟙 (F.map f)) ≫ x) (laxBox_pair_typed F (𝟙 A) f (eqToHom (Category.id_comp f)))).trans
    (by rw [PrelaxFunctor.map₂_eqToHom]; exact comparitor_left_unit F f)

/-- Right unit law for lax functor boxes. -/
theorem laxBox_right_unit (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    eqToHom (Category.comp_id (F.map f)).symm ≫
        (𝟙 (F.map f) ·₂ laxBox F (.nil B) (𝟙 (𝟙 B))) ≫
        laxBox F (.pair f (𝟙 B)) (eqToHom (Category.comp_id f)) =
      𝟙 (F.map f) := by
  rw [laxBox_nil_id]
  exact (congrArg (fun x => eqToHom (Category.comp_id (F.map f)).symm ≫
    (𝟙 (F.map f) ·₂ θ₀ F B) ≫ x) (laxBox_pair_typed F f (𝟙 B) (eqToHom (Category.comp_id f)))).trans
    (by rw [PrelaxFunctor.map₂_eqToHom]; exact comparitor_right_unit F f)

/-- Associative law for lax functor boxes. -/
theorem laxBox_assoc (F : LaxFunctor C D) {A B E K : C} (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ K) :
    (laxBox F (.pair f g) (𝟙 (f ≫ g)) ·₂ 𝟙 (F.map h)) ≫
        laxBox F (.pair (f ≫ g) h) (eqToHom (Category.assoc f g h)) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h)) ≫
        (𝟙 (F.map f) ·₂ laxBox F (.pair g h) (𝟙 (g ≫ h))) ≫
        laxBox F (.pair f (g ≫ h)) (𝟙 (f ≫ (g ≫ h))) := by
  have h1 : (laxBox F (.pair f g) (𝟙 (f ≫ g)) : F.map f ≫ F.map g ⟶ F.map (f ≫ g)) = θ₂ F f g :=
    laxBox_pair_id F f g
  have h2 : (laxBox F (.pair (f ≫ g) h) (eqToHom (Category.assoc f g h)) :
      F.map (f ≫ g) ≫ F.map h ⟶ F.map (f ≫ g ≫ h)) =
      θ₂ F (f ≫ g) h ≫ F.map₂ (eqToHom (Category.assoc f g h)) :=
    laxBox_pair_typed F (f ≫ g) h (eqToHom (Category.assoc f g h))
  have h3 : (laxBox F (.pair g h) (𝟙 (g ≫ h)) : F.map g ≫ F.map h ⟶ F.map (g ≫ h)) = θ₂ F g h :=
    laxBox_pair_id F g h
  have h4 : (laxBox F (.pair f (g ≫ h)) (𝟙 (f ≫ (g ≫ h))) :
      F.map f ≫ F.map (g ≫ h) ⟶ F.map (f ≫ g ≫ h)) = θ₂ F f (g ≫ h) :=
    laxBox_pair_id F f (g ≫ h)
  change ((laxBox F (.pair f g) (𝟙 (f ≫ g)) : F.map f ≫ F.map g ⟶ F.map (f ≫ g)) ·₂
          𝟙 (F.map h)) ≫
        (laxBox F (.pair (f ≫ g) h) (eqToHom (Category.assoc f g h)) :
          F.map (f ≫ g) ≫ F.map h ⟶ F.map (f ≫ g ≫ h)) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h)) ≫
        (𝟙 (F.map f) ·₂ (laxBox F (.pair g h) (𝟙 (g ≫ h)) :
          F.map g ≫ F.map h ⟶ F.map (g ≫ h))) ≫
        (laxBox F (.pair f (g ≫ h)) (𝟙 (f ≫ (g ≫ h))) :
          F.map f ≫ F.map (g ≫ h) ⟶ F.map (f ≫ g ≫ h))
  rw [h1, h2, h3, h4, PrelaxFunctor.map₂_eqToHom]
  simpa [Category.assoc] using comparitor_assoc F f g h

/-- General binary tree-composition fusion of lax functor boxes. -/
theorem laxBox_node_comp (F : LaxFunctor C D) {A B E : C}
    (p₁ : ComposablePath C A B) (p₂ : ComposablePath C B E)
    {m₁ : A ⟶ B} {m₂ : B ⟶ E} {k : A ⟶ E}
    (φ : pathComp p₁ ⟶ m₁) (ψ : pathComp p₂ ⟶ m₂) (χ : m₁ ≫ m₂ ⟶ k) :
    (laxBox F p₁ φ ·₂ laxBox F p₂ ψ) ≫ laxBox F (.pair m₁ m₂) χ =
      eqToHom (mapPathComp_append F p₁ p₂).symm ≫
        laxBox F (p₁.append p₂) (eqToHom (pathComp_append p₁ p₂) ≫ (φ ·₂ ψ) ≫ χ) := by
  have h1 : laxBox F p₁ φ = laxPathComp F p₁ ≫ F.map₂ φ := rfl
  have h2 : laxBox F p₂ ψ = laxPathComp F p₂ ≫ F.map₂ ψ := rfl
  have h3 : (laxBox F (.pair m₁ m₂) χ : F.map m₁ ≫ F.map m₂ ⟶ F.map k) =
      θ₂ F m₁ m₂ ≫ F.map₂ χ := laxBox_pair_typed F m₁ m₂ χ
  have h4 : (laxBox F p₁ φ ·₂ laxBox F p₂ ψ) ≫
        (laxBox F (.pair m₁ m₂) χ : F.map m₁ ≫ F.map m₂ ⟶ F.map k) =
      ((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫ θ₂ F (pathComp p₁) (pathComp p₂)) ≫
        F.map₂ ((φ ·₂ ψ) ≫ χ) := by
    calc (laxBox F p₁ φ ·₂ laxBox F p₂ ψ) ≫
          (laxBox F (.pair m₁ m₂) χ : F.map m₁ ≫ F.map m₂ ⟶ F.map k)
        = ((laxPathComp F p₁ ≫ F.map₂ φ) ·₂ (laxPathComp F p₂ ≫ F.map₂ ψ)) ≫
            (θ₂ F m₁ m₂ ≫ F.map₂ χ) :=
          congrArg₂ (· ≫ ·) (congrArg₂ TwoCategory.hComp₂ h1 h2) h3
      _ = ((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫
            ((F.map₂ φ ·₂ F.map₂ ψ) ≫ θ₂ F m₁ m₂)) ≫ F.map₂ χ := by
          rw [TwoCategory.middle_four_exchange, Category.assoc]; simp only [Category.assoc]
      _ = ((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫
            (θ₂ F (pathComp p₁) (pathComp p₂) ≫ F.map₂ (φ ·₂ ψ))) ≫ F.map₂ χ := by
          rw [comparitor_comp_naturality F φ ψ]
      _ = ((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫ θ₂ F (pathComp p₁) (pathComp p₂)) ≫
            F.map₂ ((φ ·₂ ψ) ≫ χ) := by
          rw [F.map₂_comp]; simp only [Category.assoc]
  have hr : laxBox F (p₁.append p₂) (eqToHom (pathComp_append p₁ p₂) ≫ (φ ·₂ ψ) ≫ χ) =
      eqToHom (mapPathComp_append F p₁ p₂) ≫
        (((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫ θ₂ F (pathComp p₁) (pathComp p₂)) ≫
          F.map₂ ((φ ·₂ ψ) ≫ χ)) := by
    rw [laxBox_apply, laxPathComp_append, F.map₂_comp, PrelaxFunctor.map₂_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact h4.trans (by rw [hr, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-! ### 4-wire functor-box tree composition and extended top-boundary remark -/

/-- Middle-wires whiskered disk `𝟙 f' ·₂ σ ·₂ 𝟙 i'` between balanced 4-wire composites. -/
def whiskerMidBalanced {A₀ B₁ A₂ B₃ A₄ M₂ : C}
    (f' : A₀ ⟶ B₁) {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} (i' : B₃ ⟶ A₄)
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃} (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    (f' ≫ g') ≫ (h' ≫ i') ⟶ (f' ≫ g'') ≫ (h'' ≫ i') :=
  eqToHom (by simp only [Category.assoc]) ≫ (f' ◁₂ (σ ▷₂ i')) ≫
    eqToHom (by simp only [Category.assoc])

/-- Middle-wires whiskered disk targeting right-nested `pathComp (.quad f' g'' h'' i')`. -/
def whiskerMidQuad {A₀ B₁ A₂ B₃ A₄ M₂ : C}
    (f' : A₀ ⟶ B₁) {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} (i' : B₃ ⟶ A₄)
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃} (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    (f' ≫ g') ≫ (h' ≫ i') ⟶ pathComp (.quad f' g'' h'' i') :=
  whiskerMidBalanced f' i' σ ≫ eqToHom (by
    change (f' ≫ g'') ≫ (h'' ≫ i') = f' ≫ g'' ≫ h'' ≫ i'
    simp only [Category.assoc])

/-- Exact 3-step relational calculation (`lines 1974–1985` of Section 6):
middle-four exchange → comparitor composition naturality → balanced 4-wire tree evaluation. -/
theorem lax_box_four_wire_relational_calc (F : LaxFunctor C D)
    {A₀ A₁ A₂ A₃ A₄ B₁ B₃ M₂ : C}
    {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₃ ⟶ A₄}
    {f' : A₀ ⟶ B₁} {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} {i' : B₃ ⟶ A₄}
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃}
    (φ : f ≫ g ⟶ f' ≫ g') (ψ : h ≫ i ⟶ h' ≫ i') (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidBalanced f' i' σ) =
      evalComparitorTree F (.node (.node (.wire f) (.wire g)) (.node (.wire h) (.wire i))) ≫
        F.map₂ ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ) := by
  have h1 : (laxBox F (.pair f g) φ : F.map f ≫ F.map g ⟶ F.map (f' ≫ g')) =
      θ₂ F f g ≫ F.map₂ φ := laxBox_pair_typed F f g φ
  have h2 : (laxBox F (.pair h i) ψ : F.map h ≫ F.map i ⟶ F.map (h' ≫ i')) =
      θ₂ F h i ≫ F.map₂ ψ := laxBox_pair_typed F h i ψ
  have h3 : (laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidBalanced f' i' σ) :
        F.map (f' ≫ g') ≫ F.map (h' ≫ i') ⟶ F.map ((f' ≫ g'') ≫ (h'' ≫ i'))) =
      θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ) :=
    laxBox_pair_typed F (f' ≫ g') (h' ≫ i') (whiskerMidBalanced f' i' σ)
  have hstep1 : (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidBalanced f' i' σ) =
      ((θ₂ F f g ≫ F.map₂ φ) ·₂ (θ₂ F h i ≫ F.map₂ ψ)) ≫
        (θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ)) :=
    congrArg₂ (· ≫ ·) (congrArg₂ TwoCategory.hComp₂ h1 h2) h3
  have hstep2 : ((θ₂ F f g ≫ F.map₂ φ) ·₂ (θ₂ F h i ≫ F.map₂ ψ)) ≫
        (θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ)) =
      (θ₂ F f g ·₂ θ₂ F h i) ≫ ((F.map₂ φ ·₂ F.map₂ ψ) ≫ θ₂ F (f' ≫ g') (h' ≫ i')) ≫
        F.map₂ (whiskerMidBalanced f' i' σ) := by
    have hm := TwoCategory.middle_four_exchange (θ₂ F f g) (F.map₂ φ) (θ₂ F h i) (F.map₂ ψ)
    have ha := congrArg (· ≫ (θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ))) hm
    have hb := Category.assoc (θ₂ F f g ·₂ θ₂ F h i) (F.map₂ φ ·₂ F.map₂ ψ)
      (θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ))
    have hc := congrArg ((θ₂ F f g ·₂ θ₂ F h i) ≫ ·)
      (Category.assoc (F.map₂ φ ·₂ F.map₂ ψ) (θ₂ F (f' ≫ g') (h' ≫ i'))
        (F.map₂ (whiskerMidBalanced f' i' σ))).symm
    exact ha.trans (hb.trans hc)
  have hstep3 : (θ₂ F f g ·₂ θ₂ F h i) ≫ ((F.map₂ φ ·₂ F.map₂ ψ) ≫ θ₂ F (f' ≫ g') (h' ≫ i')) ≫
        F.map₂ (whiskerMidBalanced f' i' σ) =
      ((θ₂ F f g ·₂ θ₂ F h i) ≫ θ₂ F (f ≫ g) (h ≫ i)) ≫
        F.map₂ ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ) := by
    have hnat1 := congrArg (· ≫ F.map₂ (whiskerMidBalanced f' i' σ))
      (comparitor_comp_naturality F φ ψ).symm
    have hnat2 := Category.assoc (θ₂ F (f ≫ g) (h ≫ i)) (F.map₂ (φ ·₂ ψ))
      (F.map₂ (whiskerMidBalanced f' i' σ))
    have hnat3 := congrArg (θ₂ F (f ≫ g) (h ≫ i) ≫ ·)
      (F.map₂_comp (φ ·₂ ψ) (whiskerMidBalanced f' i' σ)).symm
    exact (congrArg ((θ₂ F f g ·₂ θ₂ F h i) ≫ ·) (hnat1.trans (hnat2.trans hnat3))).trans
      (Category.assoc _ _ _).symm
  have heval : evalComparitorTree F
      (.node (.node (.wire f) (.wire g)) (.node (.wire h) (.wire i))) =
      (θ₂ F f g ·₂ θ₂ F h i) ≫ θ₂ F (f ≫ g) (h ≫ i) := by
    change (((𝟙 (F.map f) ·₂ 𝟙 (F.map g)) ≫ θ₂ F f g) ·₂
        ((𝟙 (F.map h) ·₂ 𝟙 (F.map i)) ≫ θ₂ F h i)) ≫ θ₂ F (f ≫ g) (h ≫ i) =
      (θ₂ F f g ·₂ θ₂ F h i) ≫ θ₂ F (f ≫ g) (h ≫ i)
    rw [TwoCategory.id_hComp₂, TwoCategory.id_hComp₂, Sesquicategory.whiskerLeft_id,
      Sesquicategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
  exact hstep1.trans (hstep2.trans (hstep3.trans
    (congrArg (· ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ)) heval.symm)))

/-- 4-wire functor-box tree composition theorem (`\eqref{functor box example}` /
`\eqref{compositor sheet example}`). -/
theorem lax_box_four_wire_tree_comp (F : LaxFunctor C D)
    {A₀ A₁ A₂ A₃ A₄ B₁ B₃ M₂ : C}
    {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₃ ⟶ A₄}
    {f' : A₀ ⟶ B₁} {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} {i' : B₃ ⟶ A₄}
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃}
    (φ : f ≫ g ⟶ f' ≫ g') (ψ : h ≫ i ⟶ h' ≫ i') (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h ≫ F.map i)) ≫
        laxBox F (.quad f g h i)
          (eqToHom (Category.assoc f g (h ≫ i)).symm ≫ (φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
  let t4 : ComparitorTree C A₀ A₄ := .node (.node (.wire f) (.wire g)) (.node (.wire h) (.wire i))
  have heq_quad : (f' ≫ g'') ≫ (h'' ≫ i') = pathComp (.quad f' g'' h'' i') := by
    change (f' ≫ g'') ≫ (h'' ≫ i') = f' ≫ g'' ≫ h'' ≫ i'; simp only [Category.assoc]
  have hwmq : whiskerMidQuad f' i' σ = whiskerMidBalanced f' i' σ ≫ eqToHom heq_quad := rfl
  have hlhs : (laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidBalanced f' i' σ) :
          F.map (f' ≫ g') ≫ F.map (h' ≫ i') ⟶ F.map ((f' ≫ g'') ≫ (h'' ≫ i'))) ≫
        F.map₂ (eqToHom heq_quad) =
      (laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) :
        F.map (f' ≫ g') ≫ F.map (h' ≫ i') ⟶ F.map (pathComp (.quad f' g'' h'' i'))) := by
    have h1 := congrArg (· ≫ F.map₂ (eqToHom heq_quad))
      (laxBox_pair_typed F (f' ≫ g') (h' ≫ i') (whiskerMidBalanced f' i' σ))
    have h2 : (θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidBalanced f' i' σ)) ≫
          F.map₂ (eqToHom heq_quad) =
        θ₂ F (f' ≫ g') (h' ≫ i') ≫ F.map₂ (whiskerMidQuad f' i' σ) := by
      rw [Category.assoc, ← F.map₂_comp, hwmq]
    exact h1.trans
      (h2.trans (laxBox_pair_typed F (f' ≫ g') (h' ≫ i') (whiskerMidQuad f' i' σ)).symm)
  have hcalc' : (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) =
      evalComparitorTree F t4 ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
    have h1 := congrArg (· ≫ F.map₂ (eqToHom heq_quad)) (lax_box_four_wire_relational_calc F φ ψ σ)
    have h2 : ((laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
          laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidBalanced f' i' σ)) ≫
          F.map₂ (eqToHom heq_quad) =
        (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
          laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hlhs)
    have h3 : (evalComparitorTree F t4 ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ)) ≫
          F.map₂ (eqToHom heq_quad) =
        evalComparitorTree F t4 ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
      have hm : F.map₂ ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ) ≫ F.map₂ (eqToHom heq_quad) =
          F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) :=
        (F.map₂_comp ((φ ·₂ ψ) ≫ whiskerMidBalanced f' i' σ) (eqToHom heq_quad)).symm.trans
          (congrArg F.map₂ (Category.assoc (φ ·₂ ψ) _ (eqToHom heq_quad)))
      exact (Category.assoc _ _ _).trans (congrArg (evalComparitorTree F t4 ≫ ·) hm)
    exact h2.symm.trans (h1.trans h3)
  have hcoh := laxPathComp_tree_coherence F t4
  have hdom : treeDomComp t4 = pathComp (.quad f g h i) := treeDomComp_eq_pathComp t4
  have hrhs_box : laxBox F (.quad f g h i)
        (eqToHom (Category.assoc f g (h ≫ i)).symm ≫ (φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) =
      laxPathComp F (treeFlatten t4) ≫
        eqToHom (congrArg F.map hdom).symm ≫
        F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
    have hm : F.map₂ (eqToHom (Category.assoc f g (h ≫ i)).symm ≫
          (φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) =
        eqToHom (congrArg F.map hdom).symm ≫
          F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
      rw [F.map₂_comp]
      have heq0 : F.map₂ (eqToHom (Category.assoc f g (h ≫ i)).symm) =
          eqToHom (congrArg F.map hdom).symm := by
        rw [PrelaxFunctor.map₂_eqToHom]; rfl
      exact congrArg (· ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ)) heq0
    exact (laxBox_apply F (.quad f g h i) _).trans
      (congrArg (laxPathComp F (treeFlatten t4) ≫ ·) hm)
  have heq_tmd : (eqToHom (treeMapDom_eq_mapPathComp F t4) :
        treeMapDom F t4 ⟶ mapPathComp F (treeFlatten t4)) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h ≫ F.map i)) := rfl
  have h4 := congrArg (· ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ)) hcoh
  have h5 : (eqToHom (treeMapDom_eq_mapPathComp F t4) ≫ laxPathComp F (treeFlatten t4) ≫
        eqToHom (congrArg F.map hdom).symm) ≫
        F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h ≫ F.map i)) ≫
        laxBox F (.quad f g h i)
          (eqToHom (Category.assoc f g (h ≫ i)).symm ≫ (φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ) := by
    exact (congrArg (· ≫ F.map₂ ((φ ·₂ ψ) ≫ whiskerMidQuad f' i' σ))
      (congrArg (· ≫ laxPathComp F (treeFlatten t4) ≫ eqToHom (congrArg F.map hdom).symm)
        heq_tmd)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans hrhs_box.symm)))
  exact hcalc'.trans (h4.trans h5)

/-- Extended-top-boundary 4-wire diagram (Section 6, lines 2112–2175). -/
def extendedTopFourWire (F : LaxFunctor C D)
    {A₀ A₁ A₂ A₃ A₄ B₁ B₃ M₂ : C}
    {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₃ ⟶ A₄}
    {f' : A₀ ⟶ B₁} {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} {i' : B₃ ⟶ A₄}
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃}
    (φ : f ≫ g ⟶ f' ≫ g') (ψ : h ≫ i ⟶ h' ≫ i') (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    F.map (f ≫ g) ≫ F.map (h ≫ i) ⟶ F.map (pathComp (.quad f' g'' h'' i')) :=
  (laxBox F (.single (f ≫ g)) φ ·₂ laxBox F (.single (h ≫ i)) ψ) ≫
    laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ)

/-- Precomposing `extendedTopFourWire F φ ψ σ` with `θ₂ F f g ·₂ θ₂ F h i` recovers the 4-wire
functor-box tree composite `\eqref{functor box example}`. -/
theorem lax_box_four_wire_extended_top_precomp (F : LaxFunctor C D)
    {A₀ A₁ A₂ A₃ A₄ B₁ B₃ M₂ : C}
    {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₃ ⟶ A₄}
    {f' : A₀ ⟶ B₁} {g' : B₁ ⟶ A₂} {h' : A₂ ⟶ B₃} {i' : B₃ ⟶ A₄}
    {g'' : B₁ ⟶ M₂} {h'' : M₂ ⟶ B₃}
    (φ : f ≫ g ⟶ f' ≫ g') (ψ : h ≫ i ⟶ h' ≫ i') (σ : g' ≫ h' ⟶ g'' ≫ h'') :
    (θ₂ F f g ·₂ θ₂ F h i) ≫ extendedTopFourWire F φ ψ σ =
      (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) := by
  have h1 : laxBox F (.single (f ≫ g)) φ = F.map₂ φ := laxBox_single F φ
  have h2 : laxBox F (.single (h ≫ i)) ψ = F.map₂ ψ := laxBox_single F ψ
  have h3 : (laxBox F (.pair f g) φ : F.map f ≫ F.map g ⟶ F.map (f' ≫ g')) =
      θ₂ F f g ≫ F.map₂ φ := laxBox_pair_typed F f g φ
  have h4 : (laxBox F (.pair h i) ψ : F.map h ≫ F.map i ⟶ F.map (h' ≫ i')) =
      θ₂ F h i ≫ F.map₂ ψ := laxBox_pair_typed F h i ψ
  have hleft : (θ₂ F f g ·₂ θ₂ F h i) ≫ extendedTopFourWire F φ ψ σ =
      ((θ₂ F f g ·₂ θ₂ F h i) ≫ (F.map₂ φ ·₂ F.map₂ ψ)) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) := by
    exact (congrArg (fun x => (θ₂ F f g ·₂ θ₂ F h i) ≫ (x ≫ _))
      (congrArg₂ TwoCategory.hComp₂ h1 h2)).trans (Category.assoc _ _ _).symm
  have hright : ((θ₂ F f g ≫ F.map₂ φ) ·₂ (θ₂ F h i ≫ F.map₂ ψ)) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) =
      (laxBox F (.pair f g) φ ·₂ laxBox F (.pair h i) ψ) ≫
        laxBox F (.pair (f' ≫ g') (h' ≫ i')) (whiskerMidQuad f' i' σ) :=
    congrArg (· ≫ _) (congrArg₂ TwoCategory.hComp₂ h3 h4).symm
  exact hleft.trans (by
    rw [← TwoCategory.middle_four_exchange]; exact hright)

/-- Witness on `natSqLaxFunctor` that sliding `φ` and `ψ` above the upper boxes strictly changes
the top boundary $1$-cell (`8 ≠ 4`). -/
theorem natSqLaxFunctor_extended_top_boundary_ne :
    let f : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (1 : Nat)
    natSqLaxFunctor.map (f ≫ f) ≫ natSqLaxFunctor.map (f ≫ f) ≠
      (natSqLaxFunctor.map f ≫ natSqLaxFunctor.map f) ≫
        (natSqLaxFunctor.map f ≫ natSqLaxFunctor.map f) := by
  intro f hc
  change ((1 + 1) * (1 + 1) + (1 + 1) * (1 + 1) : Nat) =
    (1 * 1 + 1 * 1) + (1 * 1 + 1 * 1) at hc
  omega

end FunctorBoxes

end Papers.arxiv_2203_08783
