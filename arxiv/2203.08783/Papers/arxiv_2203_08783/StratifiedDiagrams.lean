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

public import Papers.arxiv_2203_08783.LaxFunctoriality

/-!
# $n$-ary Lax Comparitors, Tree Coherence, and Stratified Diagram Sliding

Formalizes Section 6 Part 3 (`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms:
`ComposablePath` (`ArrowChain`), `pathComp`, `mapPathComp`, `laxPathComp`, tree coherence
(`laxPathComp_tree_coherence`), unary/4-way binary sliding, and $n$-stratum independent disk
sliding (`stratified_independent_sliding`; see `lax_functoriality.tex`).
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Bicategory CategoryTheory.Sesquicategory CategoryTheory.TwoCategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

/-! ## 3. $n$-ary Lax Comparitors, Tree Coherence, and Stratified Diagram Sliding -/

section NaryComparitorsAndSliding

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- A composable path of consecutive $1$-cells `f₁, …, fₙ` from `A` to `B` in a category `C`. -/
inductive ComposablePath (C : Type u₁) [Category.{v₁} C] : C → C → Type (max u₁ v₁)
  | nil (A : C) : ComposablePath C A A
  | cons {A B E : C} (f : A ⟶ B) (p : ComposablePath C B E) : ComposablePath C A E

/-- Alias `ArrowChain` for `ComposablePath`. -/
abbrev ArrowChain (C : Type u₁) [Category.{v₁} C] : C → C → Type (max u₁ v₁) := ComposablePath C

namespace ComposablePath

section CategoryOps

variable {C : Type u₁} [Category.{v₁} C]

/-- Single-arrow path `[f]`. -/
@[expose] def single {A B : C} (f : A ⟶ B) : ComposablePath C A B := .cons f (.nil B)
/-- Binary composable arrow path `[f, g]`. -/
@[expose] def pair {A B E : C} (f : A ⟶ B) (g : B ⟶ E) : ComposablePath C A E := .cons f (single g)
/-- Ternary composable arrow path `[f, g, h]`. -/
@[expose] def triple {A B E K : C} (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ K) : ComposablePath C A K :=
  .cons f (pair g h)
/-- Quaternary composable arrow path `[f, g, h, i]`. -/
@[expose] def quad {A₀ A₁ A₂ A₃ A₄ : C}
    (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (i : A₃ ⟶ A₄) : ComposablePath C A₀ A₄ :=
  .cons f (triple g h i)

/-- Length (number of $1$-cells) of a `ComposablePath`. -/
@[expose] def length : ∀ {A B : C}, ComposablePath C A B → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

@[simp, grind =] theorem length_nil (A : C) : (nil A).length = 0 := rfl
@[simp, grind =] theorem length_cons {A B E : C} (f : A ⟶ B) (p : ComposablePath C B E) :
    (cons f p).length = p.length + 1 := rfl

/-- Concatenation of two composable arrow paths. -/
@[expose] def append : ∀ {A B E : C}, ComposablePath C A B → ComposablePath C B E →
    ComposablePath C A E
  | _, _, _, .nil _, q => q
  | _, _, _, .cons f p, q => .cons f (p.append q)

@[simp, grind =] theorem nil_append {A B : C} (q : ComposablePath C A B) :
    (nil A).append q = q := rfl
@[simp, grind =] theorem cons_append {A B E K : C} (f : A ⟶ B) (p : ComposablePath C B E)
    (q : ComposablePath C E K) : (cons f p).append q = cons f (p.append q) := rfl
@[simp, grind =] theorem append_nil : ∀ {A B : C} (p : ComposablePath C A B), p.append (nil B) = p
  | _, _, .nil _ => rfl
  | _, _, .cons f p => congrArg (cons f) (append_nil p)
@[simp, grind =] theorem append_assoc : ∀ {A B E K : C} (p : ComposablePath C A B)
    (q : ComposablePath C B E) (r : ComposablePath C E K),
    (p.append q).append r = p.append (q.append r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons f p, q, r => congrArg (cons f) (append_assoc p q r)

end CategoryOps

end ComposablePath

section PathEvaluation

variable {C : Type u₁} [Category.{v₁} C]

/-- Domain composite $1$-cell in `C` of a `ComposablePath`, avoiding trailing `≫ 𝟙 _`. -/
@[expose] def pathComp : ∀ {A B : C}, ComposablePath C A B → (A ⟶ B)
  | _, _, .nil A => 𝟙 A
  | _, _, .cons f (.nil _) => f
  | _, _, .cons f (.cons g rest) => f ≫ pathComp (.cons g rest)

@[simp, grind =] theorem pathComp_nil (A : C) : pathComp (.nil A) = 𝟙 A := rfl
@[simp, grind =] theorem pathComp_single {A B : C} (f : A ⟶ B) : pathComp (.single f) = f := rfl
@[simp, grind =] theorem pathComp_cons_cons {A B E K : C} (f : A ⟶ B) (g : B ⟶ E)
    (rest : ComposablePath C E K) :
    pathComp (.cons f (.cons g rest)) = f ≫ pathComp (.cons g rest) := rfl
@[simp, grind =] theorem pathComp_pair {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    pathComp (.pair f g) = f ≫ g := rfl

theorem pathComp_cons_eq {A B E : C} (f : A ⟶ B) (p : ComposablePath C B E) :
    pathComp (.cons f p) = f ≫ pathComp p := by
  cases p with | nil _ => exact (Category.comp_id f).symm | cons _ _ => rfl

theorem pathComp_append : ∀ {A B E : C} (p : ComposablePath C A B) (q : ComposablePath C B E),
    pathComp (p.append q) = pathComp p ≫ pathComp q
  | _, _, _, .nil _, q => (Category.id_comp (pathComp q)).symm
  | _, _, _, .cons f p, q => by
    rw [ComposablePath.cons_append, pathComp_cons_eq, pathComp_cons_eq, pathComp_append p q,
      Category.assoc]

end PathEvaluation

section LaxPathComparitor

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C] {D : Type u₂} [TwoCategory.{w₂, v₂} D]

/-- Codomain composite `F f₁ ≫ ⋯ ≫ F fₙ` in `D` of the arrow-by-arrow images of `p`. -/
@[expose] def mapPathComp (F : LaxFunctor C D) :
    ∀ {A B : C}, ComposablePath C A B → (F.obj A ⟶ F.obj B)
  | _, _, .nil A => 𝟙 (F.obj A)
  | _, _, .cons f (.nil _) => F.map f
  | _, _, .cons f (.cons g rest) => F.map f ≫ mapPathComp F (.cons g rest)

@[simp, grind =] theorem mapPathComp_nil (F : LaxFunctor C D) (A : C) :
    mapPathComp F (.nil A) = 𝟙 (F.obj A) := rfl
@[simp, grind =] theorem mapPathComp_single (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    mapPathComp F (.single f) = F.map f := rfl
@[simp, grind =] theorem mapPathComp_cons_cons (F : LaxFunctor C D) {A B E K : C}
    (f : A ⟶ B) (g : B ⟶ E) (rest : ComposablePath C E K) :
    mapPathComp F (.cons f (.cons g rest)) = F.map f ≫ mapPathComp F (.cons g rest) := rfl
@[simp, grind =] theorem mapPathComp_pair (F : LaxFunctor C D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) : mapPathComp F (.pair f g) = F.map f ≫ F.map g := rfl

theorem mapPathComp_cons_eq (F : LaxFunctor C D) {A B E : C} (f : A ⟶ B)
    (p : ComposablePath C B E) : mapPathComp F (.cons f p) = F.map f ≫ mapPathComp F p := by
  cases p with | nil _ => exact (Category.comp_id (F.map f)).symm | cons _ _ => rfl

theorem mapPathComp_append (F : LaxFunctor C D) :
    ∀ {A B E : C} (p : ComposablePath C A B) (q : ComposablePath C B E),
      mapPathComp F (p.append q) = mapPathComp F p ≫ mapPathComp F q
  | _, _, _, .nil _, q => (Category.id_comp (mapPathComp F q)).symm
  | _, _, _, .cons f p, q => by
    rw [ComposablePath.cons_append, mapPathComp_cons_eq, mapPathComp_cons_eq,
      mapPathComp_append F p q, Category.assoc]

/-- The $n$-ary lax comparitor disk `θ⟨f₁, …, fₙ⟩ : mapPathComp F p ⟶ F.map (pathComp p)`. -/
def laxPathComp (F : LaxFunctor C D) :
    ∀ {A B : C} (p : ComposablePath C A B), mapPathComp F p ⟶ F.map (pathComp p)
  | _, _, .nil A => θ₀ F A
  | _, _, .cons f (.nil _) => 𝟙 (F.map f)
  | _, _, .cons f (.cons g rest) =>
      (F.map f ◁₂ laxPathComp F (.cons g rest)) ≫ θ₂ F f (pathComp (.cons g rest))

/-- Nullary lax comparitor component (`\eqref{nullary lax comparitor component}`). -/
@[simp, grind =] theorem laxPathComp_nil (F : LaxFunctor C D) (A : C) :
    laxPathComp F (.nil A) = θ₀ F A := by rfl

/-- Unary lax comparitor component (`laxPathComp F (.single f) = 𝟙 (F.map f)`). -/
@[simp, grind =] theorem laxPathComp_single (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    laxPathComp F (.single f) = 𝟙 (F.map f) := by rfl

theorem laxPathComp_cons_cons (F : LaxFunctor C D) {A B E K : C}
    (f : A ⟶ B) (g : B ⟶ E) (rest : ComposablePath C E K) :
    laxPathComp F (.cons f (.cons g rest)) =
      (F.map f ◁₂ laxPathComp F (.cons g rest)) ≫ θ₂ F f (pathComp (.cons g rest)) := by rfl

/-- Binary lax comparitor component (`\eqref{binary lax comparitor component}`). -/
@[simp, grind =] theorem laxPathComp_pair (F : LaxFunctor C D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) : laxPathComp F (.pair f g) = θ₂ F f g := by
  change (F.map f ◁₂ 𝟙 (F.map g)) ≫ θ₂ F f g = θ₂ F f g
  rw [Sesquicategory.whiskerLeft_id, Category.id_comp]

/-- Strict $2$-functor image of `pathComp p` equals `mapPathComp (twoFunctorToLaxFunctor F) p`. -/
theorem twoFunctor_map_pathComp (F : TwoFunctor C D) :
    ∀ {A B : C} (p : ComposablePath C A B),
      F.map (pathComp p) = mapPathComp (twoFunctorToLaxFunctor F) p
  | _, _, .nil A => F.map_id A
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons f (.cons g rest) =>
    (F.map_comp f (pathComp (.cons g rest))).trans
      (congrArg (F.map f ≫ ·) (twoFunctor_map_pathComp F (.cons g rest)))

/-- For a strict $2$-functor `F`, every $n$-ary lax comparitor is `eqToHom`. -/
theorem laxPathComp_twoFunctorToLaxFunctor (F : TwoFunctor C D) :
    ∀ {A B : C} (p : ComposablePath C A B),
      laxPathComp (twoFunctorToLaxFunctor F) p = eqToHom (twoFunctor_map_pathComp F p).symm
  | _, _, .nil A => by rw [laxPathComp_nil, θ₀_apply]; rfl
  | _, _, .cons f (.nil _) => by
    change 𝟙 (F.map f) = eqToHom rfl; rw [eqToHom_refl]
  | _, _, .cons f (.cons g rest) => by
    have ih := laxPathComp_twoFunctorToLaxFunctor F (.cons g rest)
    have h1 : (twoFunctorToLaxFunctor F).map f ◁₂
          laxPathComp (twoFunctorToLaxFunctor F) (.cons g rest) =
        (twoFunctorToLaxFunctor F).map f ◁₂
          eqToHom (twoFunctor_map_pathComp F (.cons g rest)).symm :=
      congrArg ((twoFunctorToLaxFunctor F).map f ◁₂ ·) ih
    have h2 : (twoFunctorToLaxFunctor F).map f ◁₂
          eqToHom (twoFunctor_map_pathComp F (.cons g rest)).symm =
        eqToHom (congrArg ((twoFunctorToLaxFunctor F).map f ≫ ·)
          (twoFunctor_map_pathComp F (.cons g rest)).symm) :=
      Sesquicategory.whiskerLeft_eqToHom _ _
    have h3 : θ₂ (twoFunctorToLaxFunctor F) f (pathComp (.cons g rest)) =
        eqToHom (F.map_comp f (pathComp (.cons g rest))).symm := rfl
    change ((twoFunctorToLaxFunctor F).map f ◁₂
          laxPathComp (twoFunctorToLaxFunctor F) (.cons g rest)) ≫
        θ₂ (twoFunctorToLaxFunctor F) f (pathComp (.cons g rest)) =
      eqToHom (twoFunctor_map_pathComp F (.cons f (.cons g rest))).symm
    rw [h1, h2, h3]
    exact eqToHom_trans _ _

private lemma eq_of_heq_hom₂ {H : Type*} [Category H] {X₁ X₂ Y₁ Y₂ : H}
    {α : X₁ ⟶ Y₁} {β : X₂ ⟶ Y₂} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (h : HEq α β) :
    α = eqToHom hX ≫ β ≫ eqToHom hY.symm := by subst hX; subst hY; simp [eq_of_heq h]

private lemma heq_of_eq_hom₂ {H : Type*} [Category H] {X₁ X₂ Y₁ Y₂ : H}
    {α : X₁ ⟶ Y₁} {β : X₂ ⟶ Y₂} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (h : α = eqToHom hX ≫ β ≫ eqToHom hY.symm) : HEq α β := by subst hX; subst hY; simpa using h

private lemma heq_vcomp₂ {H : Type*} [Category H] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : H}
    {α₁ : X₁ ⟶ Y₁} {α₂ : X₂ ⟶ Y₂} {β₁ : Y₁ ⟶ Z₁} {β₂ : Y₂ ⟶ Z₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (α₁ ≫ β₁) (α₂ ≫ β₂) := by subst hX; subst hY; subst hZ; cases hα; cases hβ; exact HEq.rfl

private lemma heq_hComp₂ {A B E : D} {f₁ f₂ f₁' f₂' : A ⟶ B} {g₁ g₂ g₁' g₂' : B ⟶ E}
    {α₁ : f₁ ⟶ f₁'} {α₂ : f₂ ⟶ f₂'} {β₁ : g₁ ⟶ g₁'} {β₂ : g₂ ⟶ g₂'}
    (hf : f₁ = f₂) (hf' : f₁' = f₂') (hg : g₁ = g₂) (hg' : g₁' = g₂')
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) : HEq (α₁ ·₂ β₁) (α₂ ·₂ β₂) := by
  subst hf; subst hf'; subst hg; subst hg'; cases hα; cases hβ; exact HEq.rfl

private lemma heq_θ₂_congr (F : LaxFunctor C D) {A B E : C}
    {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ E} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    HEq (θ₂ F f₁ g₁) (θ₂ F f₂ g₂) := by subst hf; subst hg; exact HEq.rfl

private lemma comparitor_left_unit_heq (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    HEq ((θ₀ F A ·₂ 𝟙 (F.map f)) ≫ θ₂ F (𝟙 A) f) (𝟙 (F.map f)) := by
  refine heq_of_eq_hom₂ (Category.id_comp (F.map f)) (congrArg F.map (Category.id_comp f)) ?_
  rw [TwoCategory.hComp₂_id, comparitor_left_unit_eq]; simp

private lemma comparitor_right_unit_heq (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    HEq ((𝟙 (F.map f) ·₂ θ₀ F B) ≫ θ₂ F f (𝟙 B)) (𝟙 (F.map f)) := by
  refine heq_of_eq_hom₂ (Category.comp_id (F.map f)) (congrArg F.map (Category.comp_id f)) ?_
  rw [TwoCategory.id_hComp₂, comparitor_right_unit_eq]; simp

private lemma comparitor_assoc_heq (F : LaxFunctor C D) {A B E K : C}
    (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ K) :
    HEq ((θ₂ F f g ·₂ 𝟙 (F.map h)) ≫ θ₂ F (f ≫ g) h)
      ((𝟙 (F.map f) ·₂ θ₂ F g h) ≫ θ₂ F f (g ≫ h)) := by
  refine heq_of_eq_hom₂ (Category.assoc (F.map f) (F.map g) (F.map h))
    (congrArg F.map (Category.assoc f g h)) ?_
  simpa [Category.assoc] using
    comparitor_assoc F f g h =≫ eqToHom (congrArg F.map (Category.assoc f g h)).symm

private lemma laxPathComp_append_heq (F : LaxFunctor C D) :
    ∀ {A B E : C} (p : ComposablePath C A B) (q : ComposablePath C B E),
      HEq (laxPathComp F (p.append q))
        ((laxPathComp F p ·₂ laxPathComp F q) ≫ θ₂ F (pathComp p) (pathComp q))
  | A, _, E, .nil _, q => by
    dsimp only [ComposablePath.append, mapPathComp, pathComp]; rw [laxPathComp_nil]
    rw [TwoCategory.hComp₂_eq_whiskerLeft_comp_whiskerRight, Category.assoc,
      ← TwoCategory.hComp₂_id (θ₀ F A) _]
    have h₁ : HEq (𝟙 (F.obj A) ◁₂ laxPathComp F q) (laxPathComp F q) :=
      heq_of_eq_hom₂ (Category.id_comp _) (Category.id_comp _) (Sesquicategory.id_whiskerLeft _)
    exact (heq_of_eq (Category.comp_id _).symm).trans
      (heq_vcomp₂ (Category.id_comp _) (Category.id_comp _) (congrArg F.map (Category.id_comp _))
        h₁ (comparitor_left_unit_heq F (pathComp q))).symm
  | A, B, _, .cons f (.nil _), .nil _ => by
    dsimp only [ComposablePath.append, mapPathComp, pathComp]
    change HEq (laxPathComp F (.single f))
      ((laxPathComp F (.single f) ·₂ laxPathComp F (.nil B)) ≫ θ₂ F f (𝟙 B))
    rw [laxPathComp_single, laxPathComp_nil]; exact (comparitor_right_unit_heq F f).symm
  | A, B, E, .cons f (.nil _), .cons g rest => by
    dsimp only [ComposablePath.append, mapPathComp, pathComp]
    change HEq (laxPathComp F (.cons f (.cons g rest)))
      ((𝟙 (F.map f) ·₂ laxPathComp F (.cons g rest)) ≫ θ₂ F f (pathComp (.cons g rest)))
    rw [TwoCategory.id_hComp₂]; exact HEq.rfl
  | A, B, E, .cons f (.cons g p'), q => by
    let r := ComposablePath.cons g p'
    change HEq (laxPathComp F (.cons f (r.append q)))
      ((laxPathComp F (.cons f r) ·₂ laxPathComp F q) ≫ θ₂ F (pathComp (.cons f r)) (pathComp q))
    have hstep : laxPathComp F (.cons f (r.append q)) =
        (F.map f ◁₂ laxPathComp F (r.append q)) ≫ θ₂ F f (pathComp (r.append q)) := rfl
    rw [hstep]
    have hw : HEq (F.map f ◁₂ laxPathComp F (r.append q))
        (𝟙 (F.map f) ·₂ ((laxPathComp F r ·₂ laxPathComp F q) ≫
          θ₂ F (pathComp r) (pathComp q))) :=
      (heq_of_eq (TwoCategory.id_hComp₂ (F.map f) _).symm).trans
        (heq_hComp₂ rfl rfl (mapPathComp_append F r q) (congrArg F.map (pathComp_append r q))
          HEq.rfl (laxPathComp_append_heq F r q))
    have h1 := heq_vcomp₂ (congrArg (F.map f ≫ ·) (mapPathComp_append F r q))
      (congrArg (F.map f ≫ F.map ·) (pathComp_append r q))
      (congrArg (fun x => F.map (f ≫ x)) (pathComp_append r q))
      hw (heq_θ₂_congr F rfl (pathComp_append r q))
    have hmid : (𝟙 (F.map f) ·₂ ((laxPathComp F r ·₂ laxPathComp F q) ≫
          θ₂ F (pathComp r) (pathComp q))) ≫ θ₂ F f (pathComp r ≫ pathComp q) =
        (𝟙 (F.map f) ·₂ (laxPathComp F r ·₂ laxPathComp F q)) ≫
          ((𝟙 (F.map f) ·₂ θ₂ F (pathComp r) (pathComp q)) ≫
            θ₂ F f (pathComp r ≫ pathComp q)) := by
      have hm := TwoCategory.middle_four_exchange (𝟙 (F.map f)) (𝟙 (F.map f))
        (laxPathComp F r ·₂ laxPathComp F q) (θ₂ F (pathComp r) (pathComp q))
      rw [Category.id_comp] at hm; rw [hm, Category.assoc]
    rw [hmid] at h1
    have hre : HEq (𝟙 (F.map f) ·₂ (laxPathComp F r ·₂ laxPathComp F q))
        ((𝟙 (F.map f) ·₂ laxPathComp F r) ·₂ laxPathComp F q) :=
      (heq_of_eq_hom₂ (Category.assoc _ _ _) (Category.assoc _ _ _)
        (TwoCategory.hComp₂_assoc _ _ _)).symm
    have h2 := heq_vcomp₂ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
      (congrArg F.map (Category.assoc f (pathComp r) (pathComp q)).symm)
      hre (comparitor_assoc_heq F f (pathComp r) (pathComp q)).symm
    have hend : ((𝟙 (F.map f) ·₂ laxPathComp F r) ·₂ laxPathComp F q) ≫
          ((θ₂ F f (pathComp r) ·₂ 𝟙 (F.map (pathComp q))) ≫
            θ₂ F (f ≫ pathComp r) (pathComp q)) =
        (laxPathComp F (.cons f r) ·₂ laxPathComp F q) ≫
          θ₂ F (pathComp (.cons f r)) (pathComp q) := by
      have hm := TwoCategory.middle_four_exchange
        (𝟙 (F.map f) ·₂ laxPathComp F r) (θ₂ F f (pathComp r))
        (laxPathComp F q) (𝟙 (F.map (pathComp q)))
      rw [Category.comp_id] at hm
      rw [← Category.assoc, ← hm]
      change (((𝟙 (F.map f) ·₂ laxPathComp F r) ≫ θ₂ F f (pathComp r)) ·₂ laxPathComp F q) ≫
          θ₂ F (f ≫ pathComp r) (pathComp q) =
        (((F.map f ◁₂ laxPathComp F r) ≫ θ₂ F f (pathComp r)) ·₂ laxPathComp F q) ≫
          θ₂ F (f ≫ pathComp r) (pathComp q)
      rw [TwoCategory.id_hComp₂]
    exact h1.trans (h2.trans (heq_of_eq hend))

/-- Path-concatenation splitting formula for $n$-ary lax comparitors. -/
theorem laxPathComp_append (F : LaxFunctor C D) {A B E : C}
    (p : ComposablePath C A B) (q : ComposablePath C B E) :
    laxPathComp F (p.append q) =
      eqToHom (mapPathComp_append F p q) ≫
        ((laxPathComp F p ·₂ laxPathComp F q) ≫ θ₂ F (pathComp p) (pathComp q)) ≫
        eqToHom (congrArg F.map (pathComp_append p q)).symm :=
  eq_of_heq_hom₂ (mapPathComp_append F p q) (congrArg F.map (pathComp_append p q))
    (laxPathComp_append_heq F p q)

/-- Binary parenthesization trees over composable $1$-cells (including empty leaves for `θ₀`). -/
inductive ComparitorTree (C : Type u₁) [Category.{v₁} C] : C → C → Type (max u₁ v₁)
  | empty (A : C) : ComparitorTree C A A
  | wire {A B : C} (f : A ⟶ B) : ComparitorTree C A B
  | node {A B E : C} (t₁ : ComparitorTree C A B) (t₂ : ComparitorTree C B E) :
      ComparitorTree C A E

/-- Underlying composable arrow path obtained by flattening a `ComparitorTree`. -/
@[expose] def treeFlatten : ∀ {A B : C}, ComparitorTree C A B → ComposablePath C A B
  | _, _, .empty A => .nil A
  | _, _, .wire f => .single f
  | _, _, .node t₁ t₂ => (treeFlatten t₁).append (treeFlatten t₂)

/-- Parenthesized domain $1$-cell composite of a `ComparitorTree` in `C`. -/
@[expose] def treeDomComp : ∀ {A B : C}, ComparitorTree C A B → (A ⟶ B)
  | _, _, .empty A => 𝟙 A
  | _, _, .wire f => f
  | _, _, .node t₁ t₂ => treeDomComp t₁ ≫ treeDomComp t₂

/-- Parenthesized codomain $1$-cell composite of `F`-images for a `ComparitorTree` in `D`. -/
@[expose] def treeMapDom (F : LaxFunctor C D) : ∀ {A B : C}, ComparitorTree C A B →
    (F.obj A ⟶ F.obj B)
  | _, _, .empty A => 𝟙 (F.obj A)
  | _, _, .wire f => F.map f
  | _, _, .node t₁ t₂ => treeMapDom F t₁ ≫ treeMapDom F t₂

theorem treeDomComp_eq_pathComp :
    ∀ {A B : C} (t : ComparitorTree C A B), treeDomComp t = pathComp (treeFlatten t)
  | _, _, .empty _ => rfl
  | _, _, .wire _ => rfl
  | _, _, .node t₁ t₂ => by
    rw [treeDomComp, treeFlatten, pathComp_append, treeDomComp_eq_pathComp t₁,
      treeDomComp_eq_pathComp t₂]

theorem treeMapDom_eq_mapPathComp (F : LaxFunctor C D) :
    ∀ {A B : C} (t : ComparitorTree C A B), treeMapDom F t = mapPathComp F (treeFlatten t)
  | _, _, .empty _ => rfl
  | _, _, .wire _ => rfl
  | _, _, .node t₁ t₂ => by
    rw [treeMapDom, treeFlatten, mapPathComp_append, treeMapDom_eq_mapPathComp F t₁,
      treeMapDom_eq_mapPathComp F t₂]

/-- Recursive evaluation of a binary parenthesization tree of `θ₀` and `θ₂` comparitors. -/
@[expose] def evalComparitorTree (F : LaxFunctor C D) :
    ∀ {A B : C} (t : ComparitorTree C A B), treeMapDom F t ⟶ F.map (treeDomComp t)
  | _, _, .empty A => θ₀ F A
  | _, _, .wire f => 𝟙 (F.map f)
  | _, _, .node t₁ t₂ =>
      (evalComparitorTree F t₁ ·₂ evalComparitorTree F t₂) ≫ θ₂ F (treeDomComp t₁) (treeDomComp t₂)

private lemma evalComparitorTree_heq_laxPathComp (F : LaxFunctor C D) :
    ∀ {A B : C} (t : ComparitorTree C A B),
      HEq (evalComparitorTree F t) (laxPathComp F (treeFlatten t))
  | _, _, .empty _ => HEq.rfl
  | _, _, .wire _ => HEq.rfl
  | _, _, .node t₁ t₂ => by
    have hh := heq_hComp₂ (treeMapDom_eq_mapPathComp F t₁)
      (congrArg F.map (treeDomComp_eq_pathComp t₁)) (treeMapDom_eq_mapPathComp F t₂)
      (congrArg F.map (treeDomComp_eq_pathComp t₂))
      (evalComparitorTree_heq_laxPathComp F t₁) (evalComparitorTree_heq_laxPathComp F t₂)
    have hv := heq_vcomp₂
      (congrArg₂ CategoryStruct.comp (treeMapDom_eq_mapPathComp F t₁)
        (treeMapDom_eq_mapPathComp F t₂))
      (congrArg₂ (fun x y => F.map x ≫ F.map y) (treeDomComp_eq_pathComp t₁)
        (treeDomComp_eq_pathComp t₂))
      (congrArg F.map (congrArg₂ CategoryStruct.comp (treeDomComp_eq_pathComp t₁)
        (treeDomComp_eq_pathComp t₂)))
      hh (heq_θ₂_congr F (treeDomComp_eq_pathComp t₁) (treeDomComp_eq_pathComp t₂))
    exact hv.trans (laxPathComp_append_heq F (treeFlatten t₁) (treeFlatten t₂)).symm

/-- Binary parenthesization tree coherence: every `ComparitorTree` evaluates to `laxPathComp`. -/
theorem laxPathComp_tree_coherence (F : LaxFunctor C D) {A B : C} (t : ComparitorTree C A B) :
    evalComparitorTree F t =
      eqToHom (treeMapDom_eq_mapPathComp F t) ≫ laxPathComp F (treeFlatten t) ≫
        eqToHom (congrArg F.map (treeDomComp_eq_pathComp t)).symm :=
  eq_of_heq_hom₂ (treeMapDom_eq_mapPathComp F t) (congrArg F.map (treeDomComp_eq_pathComp t))
    (evalComparitorTree_heq_laxPathComp F t)

/-- Any two comparitor trees with identical flattened arrow paths evaluate to the same $2$-cell
modulo strict $1$-cell reassociation. -/
theorem evalComparitorTree_eq_of_flatten_eq (F : LaxFunctor C D) {A B : C}
    (t₁ t₂ : ComparitorTree C A B) (hflat : treeFlatten t₁ = treeFlatten t₂) :
    evalComparitorTree F t₁ =
      eqToHom (by rw [treeMapDom_eq_mapPathComp, treeMapDom_eq_mapPathComp, hflat]) ≫
        evalComparitorTree F t₂ ≫
        eqToHom (congrArg F.map (by
          rw [treeDomComp_eq_pathComp, treeDomComp_eq_pathComp, hflat])).symm := by
  have hm : HEq (laxPathComp F (treeFlatten t₁)) (laxPathComp F (treeFlatten t₂)) := by rw [hflat]
  exact eq_of_heq_hom₂
    (by rw [treeMapDom_eq_mapPathComp, treeMapDom_eq_mapPathComp, hflat])
    (congrArg F.map (by rw [treeDomComp_eq_pathComp, treeDomComp_eq_pathComp, hflat]))
    ((evalComparitorTree_heq_laxPathComp F t₁).trans
      (hm.trans (evalComparitorTree_heq_laxPathComp F t₂).symm))

/-! ### Stratified diagrams and independent disk sliding -/

/-- Unary comparitor sliding (`laxPathComp F (.single f) ≫ F.map₂ φ = F.map₂ φ`). -/
theorem lax_unary_sliding (F : LaxFunctor C D) {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    laxPathComp F (.single f) ≫ F.map₂ φ = F.map₂ φ ∧
      F.map₂ φ ≫ laxPathComp F (.single f') = F.map₂ φ ∧
      laxPathComp F (.single f) ≫ F.map₂ φ = F.map₂ φ ≫ laxPathComp F (.single f') := by simp

/-- Binary sliding with `φ` above `θ₂` and `ψ` below `θ₂`. -/
theorem lax_binary_sliding_left_above_right_below (F : LaxFunctor C D) {A B E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    (F.map₂ φ ·₂ 𝟙 (F.map g)) ≫ θ₂ F f' g ≫ F.map₂ (𝟙 f' ·₂ ψ) =
      θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) := by
  have h₁ := (comparitor_comp_naturality F φ (𝟙 g)).symm
  rw [F.map₂_id] at h₁
  rw [← Category.assoc, h₁, Category.assoc, ← F.map₂_comp,
    ← TwoCategory.middle_four_exchange, Category.comp_id, Category.id_comp]

/-- Binary sliding with `φ` below `θ₂` and `ψ` above `θ₂`. -/
theorem lax_binary_sliding_left_below_right_above (F : LaxFunctor C D) {A B E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    (𝟙 (F.map f) ·₂ F.map₂ ψ) ≫ θ₂ F f g' ≫ F.map₂ (φ ·₂ 𝟙 g') =
      θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) := by
  have h₁ := (comparitor_comp_naturality F (𝟙 f) ψ).symm
  rw [F.map₂_id] at h₁
  rw [← Category.assoc, h₁, Category.assoc, ← F.map₂_comp,
    ← TwoCategory.middle_four_exchange, Category.id_comp, Category.comp_id]

/-- Full 4-way binary sliding across `θ₂`. -/
theorem lax_binary_four_way_sliding (F : LaxFunctor C D) {A B E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    (F.map₂ φ ·₂ F.map₂ ψ) ≫ θ₂ F f' g' = θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) ∧
      (F.map₂ φ ·₂ 𝟙 (F.map g)) ≫ θ₂ F f' g ≫ F.map₂ (𝟙 f' ·₂ ψ) =
        θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) ∧
      (𝟙 (F.map f) ·₂ F.map₂ ψ) ≫ θ₂ F f g' ≫ F.map₂ (φ ·₂ 𝟙 g') =
        θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) :=
  ⟨(comparitor_comp_naturality F φ ψ).symm,
    lax_binary_sliding_left_above_right_below F φ ψ,
    lax_binary_sliding_left_below_right_above F φ ψ⟩

/-- A vertical chain of composable $2$-cells in a single hom-category `A ⟶ B`. -/
inductive VerticalChain (C : Type u₁) [TwoCategory.{w₁, v₁} C] {A B : C} :
    (A ⟶ B) → (A ⟶ B) → Type (max v₁ w₁)
  | nil (f : A ⟶ B) : VerticalChain C f f
  | cons {f g h : A ⟶ B} (φ : f ⟶ g) (c : VerticalChain C g h) : VerticalChain C f h

/-- Vertical composite in `C` of a `VerticalChain`. -/
def vChainComp {A B : C} : ∀ {f g : A ⟶ B}, VerticalChain C f g → (f ⟶ g)
  | _, _, .nil f => 𝟙 f
  | _, _, .cons φ c => φ ≫ vChainComp c

@[simp, grind =] theorem vChainComp_nil {A B : C} (f : A ⟶ B) : vChainComp (.nil f) = 𝟙 f := by rfl
@[simp, grind =] theorem vChainComp_cons {A B : C} {f g h : A ⟶ B} (φ : f ⟶ g)
    (c : VerticalChain C g h) : vChainComp (.cons φ c) = φ ≫ vChainComp c := by rfl

/-- Codomain vertical composite in `D` of the `F.map₂`-images of a `VerticalChain`. -/
def mapVChainComp (F : LaxFunctor C D) {A B : C} :
    ∀ {f g : A ⟶ B}, VerticalChain C f g → (F.map f ⟶ F.map g)
  | _, _, .nil f => 𝟙 (F.map f)
  | _, _, .cons φ c => F.map₂ φ ≫ mapVChainComp F c

@[simp] theorem mapVChainComp_eq_map₂ (F : LaxFunctor C D) {A B : C} :
    ∀ {f g : A ⟶ B} (c : VerticalChain C f g), mapVChainComp F c = F.map₂ (vChainComp c)
  | _, _, .nil f => (F.map₂_id f).symm
  | _, _, .cons φ c => by
    change F.map₂ φ ≫ mapVChainComp F c = F.map₂ (φ ≫ vChainComp c)
    rw [F.map₂_comp, mapVChainComp_eq_map₂ F c]

/-- Concatenation of vertical chains in a single stratum. -/
@[expose] def VerticalChain.append {A B : C} :
    ∀ {f g h : A ⟶ B}, VerticalChain C f g → VerticalChain C g h → VerticalChain C f h
  | _, _, _, .nil _, c₂ => c₂
  | _, _, _, .cons φ c₁, c₂ => .cons φ (c₁.append c₂)

@[simp] theorem vChainComp_append {A B : C} :
    ∀ {f g h : A ⟶ B} (c₁ : VerticalChain C f g) (c₂ : VerticalChain C g h),
      vChainComp (c₁.append c₂) = vChainComp c₁ ≫ vChainComp c₂
  | _, _, _, .nil _, c₂ => (Category.id_comp (vChainComp c₂)).symm
  | _, _, _, .cons φ c₁, c₂ => by
    change φ ≫ vChainComp (c₁.append c₂) = (φ ≫ vChainComp c₁) ≫ vChainComp c₂
    rw [vChainComp_append c₁ c₂, Category.assoc]

/-- An $n$-stratum stratified diagram between parallel arrow paths `p` and `p'` in `C`. -/
inductive StratifiedDiagram (C : Type u₁) [TwoCategory.{w₁, v₁} C] :
    {A B : C} → ComposablePath C A B → ComposablePath C A B → Type (max u₁ v₁ w₁)
  | nil (A : C) : StratifiedDiagram C (.nil A) (.nil A)
  | cons {A B E : C} {f f' : A ⟶ B} {p p' : ComposablePath C B E}
      (col : VerticalChain C f f') (rest : StratifiedDiagram C p p') :
      StratifiedDiagram C (.cons f p) (.cons f' p')

/-- Domain composite $2$-cell `pathComp p ⟶ pathComp p'` in `C` of a `StratifiedDiagram`. -/
def stratifiedComp : ∀ {A B : C} {p p' : ComposablePath C A B},
    StratifiedDiagram C p p' → (pathComp p ⟶ pathComp p')
  | _, _, _, _, .nil A => 𝟙 (𝟙 A)
  | _, _, _, _, .cons col (.nil _) => vChainComp col
  | _, _, _, _, .cons col (.cons col₂ rest) => vChainComp col ·₂ stratifiedComp (.cons col₂ rest)

/-- Codomain composite $2$-cell `mapPathComp F p ⟶ mapPathComp F p'` in `D`. -/
def mapStratifiedComp (F : LaxFunctor C D) : ∀ {A B : C} {p p' : ComposablePath C A B},
    StratifiedDiagram C p p' → (mapPathComp F p ⟶ mapPathComp F p')
  | _, _, _, _, .nil A => 𝟙 (𝟙 (F.obj A))
  | _, _, _, _, .cons col (.nil _) => mapVChainComp F col
  | _, _, _, _, .cons col (.cons col₂ rest) =>
      mapVChainComp F col ·₂ mapStratifiedComp F (.cons col₂ rest)

@[simp, grind =] theorem stratifiedComp_nil (A : C) :
    stratifiedComp (StratifiedDiagram.nil (C := C) A) = 𝟙 (𝟙 A) := by rfl
@[simp, grind =] theorem stratifiedComp_single {A B : C} {f f' : A ⟶ B}
    (col : VerticalChain C f f') :
    stratifiedComp (.cons col (StratifiedDiagram.nil (C := C) B)) = vChainComp col := by rfl
@[simp, grind =] theorem stratifiedComp_cons_cons {A B E K : C} {f f' : A ⟶ B} {g g' : B ⟶ E}
    {p p' : ComposablePath C E K} (col₁ : VerticalChain C f f') (col₂ : VerticalChain C g g')
    (rest : StratifiedDiagram C p p') :
    stratifiedComp (.cons col₁ (.cons col₂ rest)) =
      vChainComp col₁ ·₂ stratifiedComp (.cons col₂ rest) := by rfl

@[simp, grind =] theorem mapStratifiedComp_nil (F : LaxFunctor C D) (A : C) :
    mapStratifiedComp F (StratifiedDiagram.nil (C := C) A) = 𝟙 (𝟙 (F.obj A)) := by rfl
@[simp, grind =] theorem mapStratifiedComp_single (F : LaxFunctor C D) {A B : C} {f f' : A ⟶ B}
    (col : VerticalChain C f f') :
    mapStratifiedComp F (.cons col (StratifiedDiagram.nil (C := C) B)) =
      mapVChainComp F col := by rfl
@[simp, grind =] theorem mapStratifiedComp_cons_cons (F : LaxFunctor C D) {A B E K : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} {p p' : ComposablePath C E K}
    (col₁ : VerticalChain C f f') (col₂ : VerticalChain C g g') (rest : StratifiedDiagram C p p') :
    mapStratifiedComp F (.cons col₁ (.cons col₂ rest)) =
      mapVChainComp F col₁ ·₂ mapStratifiedComp F (.cons col₂ rest) := by rfl

/-- Columnwise vertical concatenation of two `StratifiedDiagram`s sharing a middle path `m`. -/
@[expose] def StratifiedDiagram.vcomp :
    ∀ {A B : C} {p m p' : ComposablePath C A B},
      StratifiedDiagram C p m → StratifiedDiagram C m p' → StratifiedDiagram C p p'
  | _, _, _, _, _, .nil A, .nil _ => .nil A
  | _, _, _, _, _, .cons col₁ rest₁, .cons col₂ rest₂ =>
      .cons (col₁.append col₂) (rest₁.vcomp rest₂)

theorem stratifiedComp_vcomp :
    ∀ {A B : C} {p m p' : ComposablePath C A B}
      (S₁ : StratifiedDiagram C p m) (S₂ : StratifiedDiagram C m p'),
      stratifiedComp (S₁.vcomp S₂) = stratifiedComp S₁ ≫ stratifiedComp S₂
  | _, _, _, _, _, .nil A, .nil _ => (Category.id_comp (𝟙 (𝟙 A))).symm
  | _, _, _, _, _, .cons col₁ (.nil _), .cons col₂ (.nil _) => vChainComp_append col₁ col₂
  | _, _, _, _, _, .cons col₁ (.cons next₁ rest₁), .cons col₂ (.cons next₂ rest₂) => by
    change vChainComp (col₁.append col₂) ·₂
        stratifiedComp ((StratifiedDiagram.cons next₁ rest₁).vcomp (.cons next₂ rest₂)) =
      (vChainComp col₁ ·₂ stratifiedComp (.cons next₁ rest₁)) ≫
        (vChainComp col₂ ·₂ stratifiedComp (.cons next₂ rest₂))
    rw [vChainComp_append, stratifiedComp_vcomp (.cons next₁ rest₁) (.cons next₂ rest₂),
      TwoCategory.middle_four_exchange]

/-- Naturality of `laxPathComp F` with respect to any $n$-stratum `StratifiedDiagram`. -/
theorem laxPathComp_stratified_naturality (F : LaxFunctor C D) :
    ∀ {A B : C} {p p' : ComposablePath C A B} (S : StratifiedDiagram C p p'),
      laxPathComp F p ≫ F.map₂ (stratifiedComp S) = mapStratifiedComp F S ≫ laxPathComp F p'
  | _, _, _, _, .nil A => by
    dsimp only [mapPathComp, pathComp]
    rw [laxPathComp_nil, stratifiedComp_nil, mapStratifiedComp_nil, comparitor_unit_naturality,
      Category.id_comp]
  | _, _, _, _, .cons (A := A) (B := B) col (.nil _) => by
    change 𝟙 (F.map _) ≫ F.map₂ (vChainComp col) = mapVChainComp F col ≫ 𝟙 (F.map _)
    rw [mapVChainComp_eq_map₂, Category.id_comp, Category.comp_id]
  | _, _, _, _, .cons (f := f₁) (f' := f₁') col₁
      (.cons (B := B₂) (E := E) (f := f₂) (f' := f₂') (p := p₂) (p' := p₂') col₂ rest) => by
    let tail : StratifiedDiagram C (.cons f₂ p₂) (.cons f₂' p₂') := .cons col₂ rest
    have ih := laxPathComp_stratified_naturality F tail
    have hm₁ := TwoCategory.middle_four_exchange (𝟙 (F.map f₁)) (F.map₂ (vChainComp col₁))
      (laxPathComp F (.cons f₂ p₂)) (F.map₂ (stratifiedComp tail))
    rw [Category.id_comp, TwoCategory.id_hComp₂] at hm₁
    have hm₂ := TwoCategory.middle_four_exchange (F.map₂ (vChainComp col₁)) (𝟙 (F.map f₁'))
      (mapStratifiedComp F tail) (laxPathComp F (.cons f₂' p₂'))
    rw [Category.comp_id, TwoCategory.id_hComp₂] at hm₂
    change ((F.map f₁ ◁₂ laxPathComp F (.cons f₂ p₂)) ≫ θ₂ F f₁ (pathComp (.cons f₂ p₂))) ≫
        F.map₂ (vChainComp col₁ ·₂ stratifiedComp tail) =
      (mapVChainComp F col₁ ·₂ mapStratifiedComp F tail) ≫
        ((F.map f₁' ◁₂ laxPathComp F (.cons f₂' p₂')) ≫ θ₂ F f₁' (pathComp (.cons f₂' p₂')))
    rw [mapVChainComp_eq_map₂, Category.assoc, comparitor_comp_naturality, ← Category.assoc,
      ← Category.assoc, ← hm₁, ih, hm₂]

/-- General $n$-stratum split invariance for `StratifiedDiagram`. -/
theorem stratified_split_sliding_eq (F : LaxFunctor C D) {A B : C}
    {p m p' : ComposablePath C A B} (S₁ : StratifiedDiagram C p m)
    (S₂ : StratifiedDiagram C m p') :
    mapStratifiedComp F S₁ ≫ laxPathComp F m ≫ F.map₂ (stratifiedComp S₂) =
      laxPathComp F p ≫ F.map₂ (stratifiedComp (S₁.vcomp S₂)) := by
  rw [← Category.assoc, ← laxPathComp_stratified_naturality F S₁, Category.assoc,
    ← F.map₂_comp, ← stratifiedComp_vcomp]

/-- Intermediate arrow path when sliding strata selected by `mask : List Bool`. -/
@[expose] def maskMidPath : ∀ {A B : C} {p p' : ComposablePath C A B},
    List Bool → StratifiedDiagram C p p' → ComposablePath C A B
  | _, _, _, _, _, .nil A => .nil A
  | _, _, _, _, [], .cons (f := f) _ rest => .cons f (maskMidPath [] rest)
  | _, _, _, _, true :: bs, .cons (f' := f') _ rest => .cons f' (maskMidPath bs rest)
  | _, _, _, _, false :: bs, .cons (f := f) _ rest => .cons f (maskMidPath bs rest)

/-- Portion of `S` placed above the comparitor according to `mask : List Bool`. -/
@[expose] def maskAboveDiagram : ∀ {A B : C} {p p' : ComposablePath C A B} (mask : List Bool)
    (S : StratifiedDiagram C p p'), StratifiedDiagram C p (maskMidPath mask S)
  | _, _, _, _, _, .nil A => .nil A
  | _, _, _, _, [], .cons (f := f) _ rest => .cons (.nil f) (maskAboveDiagram [] rest)
  | _, _, _, _, true :: bs, .cons col rest => .cons col (maskAboveDiagram bs rest)
  | _, _, _, _, false :: bs, .cons (f := f) _ rest => .cons (.nil f) (maskAboveDiagram bs rest)

/-- Portion of `S` placed below the comparitor according to `mask : List Bool`. -/
@[expose] def maskBelowDiagram : ∀ {A B : C} {p p' : ComposablePath C A B} (mask : List Bool)
    (S : StratifiedDiagram C p p'), StratifiedDiagram C (maskMidPath mask S) p'
  | _, _, _, _, _, .nil A => .nil A
  | _, _, _, _, [], .cons col rest => .cons col (maskBelowDiagram [] rest)
  | _, _, _, _, true :: bs, .cons (f' := f') _ rest => .cons (.nil f') (maskBelowDiagram bs rest)
  | _, _, _, _, false :: bs, .cons col rest => .cons col (maskBelowDiagram bs rest)

private lemma vChain_append_nil {A B : C} :
    ∀ {f g : A ⟶ B} (c : VerticalChain C f g), c.append (.nil g) = c
  | _, _, .nil _ => rfl
  | _, _, .cons φ c => congrArg (VerticalChain.cons φ) (vChain_append_nil c)

private lemma maskAbove_vcomp_maskBelow :
    ∀ {A B : C} {p p' : ComposablePath C A B} (mask : List Bool) (S : StratifiedDiagram C p p'),
      (maskAboveDiagram mask S).vcomp (maskBelowDiagram mask S) = S
  | _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, [], .cons _ rest =>
    congrArg (StratifiedDiagram.cons _) (maskAbove_vcomp_maskBelow [] rest)
  | _, _, _, _, true :: bs, .cons col rest => by
    change StratifiedDiagram.cons (col.append (.nil _)) _ = _
    rw [vChain_append_nil, maskAbove_vcomp_maskBelow bs rest]
  | _, _, _, _, false :: bs, .cons _ rest =>
    congrArg (StratifiedDiagram.cons _) (maskAbove_vcomp_maskBelow bs rest)

/-- Codomain evaluation in `D` of `S` positioned relative to `laxPathComp F` via `mask`. -/
def evalStratifiedByMask (F : LaxFunctor C D) {A B : C} {p p' : ComposablePath C A B}
    (mask : List Bool) (S : StratifiedDiagram C p p') : mapPathComp F p ⟶ F.map (pathComp p') :=
  mapStratifiedComp F (maskAboveDiagram mask S) ≫
    laxPathComp F (maskMidPath mask S) ≫ F.map₂ (stratifiedComp (maskBelowDiagram mask S))

/-- Independent $n$-stratum disk sliding theorem: every mask partition yields the same $2$-cell. -/
theorem stratified_independent_sliding (F : LaxFunctor C D) {A B : C}
    {p p' : ComposablePath C A B} (mask : List Bool) (S : StratifiedDiagram C p p') :
    evalStratifiedByMask F mask S = laxPathComp F p ≫ F.map₂ (stratifiedComp S) := by
  rw [evalStratifiedByMask, stratified_split_sliding_eq, maskAbove_vcomp_maskBelow]

theorem evalStratifiedByMask_eq (F : LaxFunctor C D) {A B : C} {p p' : ComposablePath C A B}
    (mask₁ mask₂ : List Bool) (S : StratifiedDiagram C p p') :
    evalStratifiedByMask F mask₁ S = evalStratifiedByMask F mask₂ S := by
  rw [stratified_independent_sliding, stratified_independent_sliding]

end LaxPathComparitor

end NaryComparitorsAndSliding

end Papers.arxiv_2203_08783
