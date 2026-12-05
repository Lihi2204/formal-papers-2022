module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.SingleObj

/-!
# Shared Categorical and CDU Definitions for Universal Causality

This module establishes the foundational categorical definitions shared across the formalization of
Sridhar Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`), stated
on canonical `Mathlib` category-theoretic carriers.

## Main declarations

* `Papers.arxiv_2212_08981.QuiverEdge`: Bundled directed edge in a `Quiver` with `src` and `tgt`
  projections, together with `ComposableQuiverPairs` modeling $A \times_O A$.
* `Papers.arxiv_2212_08981.IntSingleObj`: The single-object category attached to $(\mathbb{Z}, +)$
  as a groupoid (`SingleObj (Multiplicative ℤ)`).
* `Papers.arxiv_2212_08981.IsBothInvertible`, `IsCausallyIsomorphicChange`,
  `IsCausalNonIsomorphicEffect`: Left-and-right invertibility characterization of categorical
  isomorphism and causal isomorphism / non-isomorphic effect predicates.
* `Papers.arxiv_2212_08981.IsUniversalArrow`: Universal arrow $\langle r, u : c \to S r \rangle$
  from an object $c$ to a functor $S : D \to C$, bridged to `StructuredArrow.IsUniversal`.
* `Papers.arxiv_2212_08981.IsCategoryOfFractions`, `IsLiteralAllIsoFractions`: Strict universal
  property of the category of fractions $\mathcal{C}(\Sigma^{-1})$ alongside the literal
  unrestricted-arrow variant analyzed in `README.md#formalization-notes`.
* `Papers.arxiv_2212_08981.IsLiftingSolution`, `HasLeftLiftingWrtClass`,
  `HasRightLiftingWrtClass`: Lifting problem solutions and class-level left/right lifting predicates
  bridged to `CommSq.LiftStruct` and `MorphismProperty.llp`/`rlp`.
* `Papers.arxiv_2212_08981.CDUCategory`, `IsCDUFunctor`, `CDUFunctor`: Copy-discard-uniform
  symmetric monoidal categories extending `CategoryTheory.CopyDiscardCategory` and structure-
  preserving symmetric monoidal functors between them.

## Source correspondence

* `uci.tex`, lines 291–306 (`\label{cat-defn}`, quiver composable
  pairs, $(\mathbb{Z}, +)$ single-object groupoid, categorical isomorphism and causally isomorphic /
  non-isomorphic effects).
* `uci.tex`, lines 331–337 (universal arrows).
* `uci.tex`, lines 347–353 (category of fractions).
* `uci.tex`, lines 362–398 and 908–910 (lifting problems, solutions,
  and left/right lifting properties with respect to morphisms and morphism classes).
* `uci.tex`, lines 788–790 (CDU symmetric monoidal categories and
  CDU functors).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory MonoidalCategory CopyDiscardCategory ComonObj

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section QuiverAndIsomorphism

/-- A bundled arrow in a `Quiver`, recording its domain (`src`), codomain (`tgt`), and underlying
arrow (`hom`). -/
@[ext]
structure QuiverEdge (O : Type u) [Quiver.{v} O] where
  /-- Source object $s(f) \in O$. -/
  src : O
  /-- Target object $t(f) \in O$. -/
  tgt : O
  /-- Underlying directed arrow from `src` to `tgt`. -/
  hom : src ⟶ tgt

/-- The fiber-product set $A \times_O A = \{ \langle g, f \rangle \mid s(g) = t(f) \}$ of
composable pairs of arrows in a directed multigraph (`Quiver`). -/
def ComposableQuiverPairs (O : Type u) [Quiver.{v} O] :
    Set (QuiverEdge O × QuiverEdge O) :=
  { p | p.1.src = p.2.tgt }

lemma composableQuiverPairs_def (O : Type u) [Quiver.{v} O] :
    ComposableQuiverPairs O = { p | p.1.src = p.2.tgt } := by rfl

@[simp]
lemma mem_composableQuiverPairs_iff {O : Type u} [Quiver.{v} O]
    {p : QuiverEdge O × QuiverEdge O} :
    p ∈ ComposableQuiverPairs O ↔ p.1.src = p.2.tgt := by rfl

/-- Composition $(g, f) \mapsto g \circ f$ on composable pairs of bundled arrows in a category. -/
@[expose]
def composeQuiverPair {C : Type u} [Category.{v} C]
    (p : ComposableQuiverPairs C) : QuiverEdge C where
  src := p.1.2.src
  tgt := p.1.1.tgt
  hom := p.1.2.hom ≫ eqToHom (mem_composableQuiverPairs_iff.mp p.2).symm ≫ p.1.1.hom

@[simp]
lemma composeQuiverPair_src {C : Type u} [Category.{v} C] (p : ComposableQuiverPairs C) :
    (composeQuiverPair p).src = p.1.2.src := by rfl

@[simp]
lemma composeQuiverPair_tgt {C : Type u} [Category.{v} C] (p : ComposableQuiverPairs C) :
    (composeQuiverPair p).tgt = p.1.1.tgt := by rfl

/-- Identity arrow assignment $c \mapsto \mathrm{id}_c$ as a bundled `QuiverEdge` in a category. -/
@[expose]
def idQuiverEdge {C : Type u} [Category.{v} C] (c : C) : QuiverEdge C where
  src := c
  tgt := c
  hom := 𝟙 c

@[simp]
lemma idQuiverEdge_src {C : Type u} [Category.{v} C] (c : C) :
    (idQuiverEdge c).src = c := by rfl

@[simp]
lemma idQuiverEdge_tgt {C : Type u} [Category.{v} C] (c : C) :
    (idQuiverEdge c).tgt = c := by rfl

@[simp]
lemma idQuiverEdge_hom {C : Type u} [Category.{v} C] (c : C) :
    (idQuiverEdge c).hom = 𝟙 c := by rfl

/-- The single-object category attached to the additive group $(\mathbb{Z}, +)$, realized on
`CategoryTheory.SingleObj (Multiplicative ℤ)`, where every integer arrow is invertible. -/
abbrev IntSingleObj : Type := SingleObj (Multiplicative ℤ)

/-- Every morphism in `IntSingleObj` (representing an integer under addition) is an isomorphism. -/
theorem isIso_intSingleObj_hom (n : Multiplicative ℤ) :
    IsIso (X := SingleObj.star (Multiplicative ℤ))
      (Y := SingleObj.star (Multiplicative ℤ)) n :=
  inferInstance

/-- A morphism $f : X \to Y$ is both left-invertible ($g \circ f = \mathrm{id}_X$, i.e.
`f ≫ g = 𝟙 X`) and right-invertible ($f \circ h = \mathrm{id}_Y$, i.e. `h ≫ f = 𝟙 Y`). -/
def IsBothInvertible {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  (∃ g : Y ⟶ X, f ≫ g = 𝟙 X) ∧ (∃ h : Y ⟶ X, h ≫ f = 𝟙 Y)

lemma isBothInvertible_def {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsBothInvertible f = ((∃ g : Y ⟶ X, f ≫ g = 𝟙 X) ∧ (∃ h : Y ⟶ X, h ≫ f = 𝟙 Y)) := by rfl

@[simp]
lemma isBothInvertible_iff {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y} :
    IsBothInvertible f ↔ (∃ g : Y ⟶ X, f ≫ g = 𝟙 X) ∧ (∃ h : Y ⟶ X, h ≫ f = 𝟙 Y) := by rfl

/-- A morphism in any category is both left-invertible and right-invertible if and only if it is an
isomorphism (`IsIso`). -/
theorem isBothInvertible_iff_isIso {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsBothInvertible f ↔ IsIso f := by
  constructor
  · rintro ⟨⟨g, hfg⟩, ⟨h, hhf⟩⟩
    have hgh : h = g := by
      calc
        h = h ≫ 𝟙 X := (Category.comp_id h).symm
        _ = h ≫ (f ≫ g) := by rw [hfg]
        _ = (h ≫ f) ≫ g := (Category.assoc h f g).symm
        _ = 𝟙 Y ≫ g := by rw [hhf]
        _ = g := Category.id_comp g
    subst hgh
    exact ⟨⟨h, hfg, hhf⟩⟩
  · intro hf
    exact ⟨⟨inv f, IsIso.hom_inv_id f⟩, ⟨inv f, IsIso.inv_hom_id f⟩⟩

/-- Two objects $X$ and $Y$ in a category are isomorphic in the sense of admitting a morphism
$f : X \to Y$ that is both left-invertible and right-invertible if and only if `Nonempty (X ≅ Y)`.
-/
theorem exists_isBothInvertible_iff_nonempty_iso {C : Type u} [Category.{v} C] (X Y : C) :
    (∃ f : X ⟶ Y, IsBothInvertible f) ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨f, hf⟩
    have : IsIso f := (isBothInvertible_iff_isIso f).mp hf
    exact ⟨asIso f⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, (isBothInvertible_iff_isIso e.hom).mpr inferInstance⟩

/-- A *causally isomorphic change* transforms a causal object $Y$ into an object $\hat{Y}$ that is
isomorphic to $Y$ ($\hat{Y} \cong Y$). -/
def IsCausallyIsomorphicChange {C : Type u} [Category.{v} C] (Y YHat : C) : Prop :=
  Nonempty (YHat ≅ Y)

lemma isCausallyIsomorphicChange_def {C : Type u} [Category.{v} C] (Y YHat : C) :
    IsCausallyIsomorphicChange Y YHat = Nonempty (YHat ≅ Y) := by rfl

@[simp]
lemma isCausallyIsomorphicChange_iff {C : Type u} [Category.{v} C] {Y YHat : C} :
    IsCausallyIsomorphicChange Y YHat ↔ Nonempty (YHat ≅ Y) := by rfl

/-- A *causal non-isomorphic effect* transforms a causal object $Y$ into an object $\hat{Y}$ that
is not isomorphic to $Y$ ($\hat{Y} \not\cong Y$). -/
def IsCausalNonIsomorphicEffect {C : Type u} [Category.{v} C] (Y YHat : C) : Prop :=
  IsEmpty (YHat ≅ Y)

lemma isCausalNonIsomorphicEffect_def {C : Type u} [Category.{v} C] (Y YHat : C) :
    IsCausalNonIsomorphicEffect Y YHat = IsEmpty (YHat ≅ Y) := by rfl

@[simp]
lemma isCausalNonIsomorphicEffect_iff {C : Type u} [Category.{v} C] {Y YHat : C} :
    IsCausalNonIsomorphicEffect Y YHat ↔ IsEmpty (YHat ≅ Y) := by rfl

/-- Causally non-isomorphic effect is the exact negation of causally isomorphic change. -/
theorem isCausalNonIsomorphicEffect_iff_not_isomorphic {C : Type u} [Category.{v} C]
    (Y YHat : C) :
    IsCausalNonIsomorphicEffect Y YHat ↔ ¬ IsCausallyIsomorphicChange Y YHat := by
  simp [not_nonempty_iff]

end QuiverAndIsomorphism

section UniversalArrowsAndFractions

/-- Given a functor $S : D \to C$ and an object $c \in C$, a pair $\langle r, u : c \to S r \rangle$
is a *universal arrow* from $c$ to $S$ if for every object $d \in D$ and morphism
$f : c \to S d$, there exists a unique morphism $f' : r \to d$ in $D$ such that
$S(f') \circ u = f$ (in diagram order, `u ≫ S.map f' = f`). -/
def IsUniversalArrow {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (S : D ⥤ C) (c : C) (r : D) (u : c ⟶ S.obj r) : Prop :=
  ∀ (d : D) (f : c ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f

lemma isUniversalArrow_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (S : D ⥤ C) (c : C) (r : D) (u : c ⟶ S.obj r) :
    IsUniversalArrow S c r u =
      ∀ (d : D) (f : c ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f := by rfl

@[simp]
lemma isUniversalArrow_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {S : D ⥤ C} {c : C} {r : D} {u : c ⟶ S.obj r} :
    IsUniversalArrow S c r u ↔
      ∀ (d : D) (f : c ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f := by rfl

/-- `IsUniversalArrow S c r u` holds if and only if `StructuredArrow.mk u` is an initial
(`StructuredArrow.IsUniversal`) object in `StructuredArrow c S`. -/
theorem isUniversalArrow_iff_structuredArrow_isUniversal
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (S : D ⥤ C) (c : C) (r : D) (u : c ⟶ S.obj r) :
    IsUniversalArrow S c r u ↔
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk u)) := by
  constructor
  · intro hu
    refine ⟨Limits.IsInitial.ofUniqueHom
      (fun g ↦ StructuredArrow.homMk (hu g.right g.hom).choose (hu g.right g.hom).choose_spec.1)
      (fun g m ↦ ?_)⟩
    ext
    exact (hu g.right g.hom).choose_spec.2 m.right m.w
  · rintro ⟨hInit⟩ d f
    simpa using hInit.existsUnique (StructuredArrow.mk f)

/-- A functor $\phi : \mathcal{C} \to \mathcal{L}$ exhibits $\mathcal{L}$ as the *strict category
of fractions* $\mathcal{C}(\Sigma^{-1})$ with respect to target categories in universe `(v₃, u₃)`
if $\phi$ inverts every morphism in $\Sigma$ and every functor $F : \mathcal{C} \to \mathcal{D}$
inverting $\Sigma$ factors uniquely as $F = \phi \⋙ G$. -/
def IsCategoryOfFractions {C : Type u₁} [Category.{v₁} C]
    {LCat : Type u₂} [Category.{v₂} LCat]
    (Sigma : MorphismProperty C) (φ : C ⥤ LCat) : Prop :=
  Sigma.IsInvertedBy φ ∧
    ∀ (D : Type u₁) [Category.{v₁} D] (F : C ⥤ D),
      Sigma.IsInvertedBy F → ∃! G : LCat ⥤ D, φ ⋙ G = F

lemma isCategoryOfFractions_def {C : Type u₁} [Category.{v₁} C]
    {LCat : Type u₂} [Category.{v₂} LCat]
    (Sigma : MorphismProperty C) (φ : C ⥤ LCat) :
    IsCategoryOfFractions Sigma φ =
      (Sigma.IsInvertedBy φ ∧
        ∀ (D : Type u₁) [Category.{v₁} D] (F : C ⥤ D),
          Sigma.IsInvertedBy F → ∃! G : LCat ⥤ D, φ ⋙ G = F) := by rfl

/-- `IsCategoryOfFractions Sigma φ` is equivalent to `Sigma.IsInvertedBy φ` together with Mathlib's
`Localization.StrictUniversalPropertyFixedTarget φ Sigma D` for every target category `D`. -/
theorem isCategoryOfFractions_iff_strictUniversalProperty
    {C : Type u₁} [Category.{v₁} C] {LCat : Type u₂} [Category.{v₂} LCat]
    (Sigma : MorphismProperty C) (φ : C ⥤ LCat) :
    IsCategoryOfFractions Sigma φ ↔
      Sigma.IsInvertedBy φ ∧
        ∀ (D : Type u₁) [Category.{v₁} D],
          Nonempty (Localization.StrictUniversalPropertyFixedTarget φ Sigma D) := by
  constructor
  · rintro ⟨hInv, hUniv⟩
    refine ⟨hInv, fun D _ ↦ ⟨{
      inverts := hInv
      lift := fun F hF ↦ (hUniv D F hF).choose
      fac := fun F hF ↦ (hUniv D F hF).choose_spec.1
      uniq := fun F G hFG ↦ by
        have hF : Sigma.IsInvertedBy (φ ⋙ G) := fun X Y f hf ↦ by
          have : IsIso (φ.map f) := hInv f hf
          dsimp
          infer_instance
        exact (hUniv D (φ ⋙ G) hF).unique hFG rfl }⟩⟩
  · rintro ⟨hInv, hProp⟩
    refine ⟨hInv, fun D _ F hF ↦ ?_⟩
    obtain ⟨P⟩ := hProp D
    exact ⟨P.lift F hF, P.fac F hF, fun G hG ↦ P.uniq G (P.lift F hF) (hG.trans (P.fac F hF).symm)⟩

/-- Literal unguarded reading of condition (1) in `uci.tex` lines 349–351 where $\phi(f)$ is
required to be an isomorphism for *every* morphism $f$ of $\mathcal{C}$ rather than $f \in \Sigma$.
Used in `UniversalLifting.lean` to witness the source erratum when $\mathcal{C}$ is not a groupoid.
-/
def IsLiteralAllIsoFractions {C : Type u₁} [Category.{v₁} C]
    {LCat : Type u₂} [Category.{v₂} LCat]
    (Sigma : MorphismProperty C) (φ : C ⥤ LCat) : Prop :=
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (φ.map f)) ∧
    ∀ (D : Type u₁) [Category.{v₁} D] (F : C ⥤ D),
      Sigma.IsInvertedBy F → ∃! G : LCat ⥤ D, φ ⋙ G = F

lemma isLiteralAllIsoFractions_def {C : Type u₁} [Category.{v₁} C]
    {LCat : Type u₂} [Category.{v₂} LCat]
    (Sigma : MorphismProperty C) (φ : C ⥤ LCat) :
    IsLiteralAllIsoFractions Sigma φ =
      ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (φ.map f)) ∧
        ∀ (D : Type u₁) [Category.{v₁} D] (F : C ⥤ D),
          Sigma.IsInvertedBy F → ∃! G : LCat ⥤ D, φ ⋙ G = F) := by rfl

end UniversalArrowsAndFractions

section LiftingProblems

/-- A morphism $h : B \to X$ is a *solution* to the lifting problem (`CommSq μ f p ν`) if
$h \circ f = \mu$ (`f ≫ h = μ`) and $p \circ h = \nu$ (`h ≫ p = ν`). -/
def IsLiftingSolution {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    (_sq : CommSq μ f p ν) (h : B ⟶ X) : Prop :=
  f ≫ h = μ ∧ h ≫ p = ν

lemma isLiftingSolution_def {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    (sq : CommSq μ f p ν) (h : B ⟶ X) :
    IsLiftingSolution sq h = (f ≫ h = μ ∧ h ≫ p = ν) := by rfl

@[simp]
lemma isLiftingSolution_iff {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    {sq : CommSq μ f p ν} {h : B ⟶ X} :
    IsLiftingSolution sq h ↔ f ≫ h = μ ∧ h ≫ p = ν := by rfl

/-- Solutions to a commutative square `sq` correspond bijectively to `sq.LiftStruct`. -/
def liftingSolutionEquivLiftStruct {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    (sq : CommSq μ f p ν) :
    { h : B ⟶ X // IsLiftingSolution sq h } ≃ sq.LiftStruct where
  toFun s := ⟨s.1, s.2.1, s.2.2⟩
  invFun l := ⟨l.l, l.fac_left, l.fac_right⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma liftingSolutionEquivLiftStruct_apply_l {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    (sq : CommSq μ f p ν) (s : { h : B ⟶ X // IsLiftingSolution sq h }) :
    (liftingSolutionEquivLiftStruct sq s).l = s.1 := by rfl

@[simp]
lemma liftingSolutionEquivLiftStruct_symm_apply_coe {C : Type u} [Category.{v} C] {A B X Y : C}
    {μ : A ⟶ X} {f : A ⟶ B} {p : X ⟶ Y} {ν : B ⟶ Y}
    (sq : CommSq μ f p ν) (l : sq.LiftStruct) :
    ((liftingSolutionEquivLiftStruct sq).symm l : B ⟶ X) = l.l := by rfl

/-- A morphism $f : A \to B$ has the *left lifting property* with respect to a class $S$ of
morphisms (`MorphismProperty C`) if `HasLiftingProperty f p` holds for every $p \in S$. -/
abbrev HasLeftLiftingWrtClass {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) {A B : C} (f : A ⟶ B) : Prop :=
  S.llp f

/-- A morphism $p : X \to Y$ has the *right lifting property* with respect to a class $S$ of
morphisms (`MorphismProperty C`) if `HasLiftingProperty f p` holds for every $f \in S$. -/
abbrev HasRightLiftingWrtClass {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) {X Y : C} (p : X ⟶ Y) : Prop :=
  S.rlp p

end LiftingProblems

section CDUCategories

/-- A *CDU category* (copy, discard, and uniform) is a symmetric monoidal copy-discard category
(`CategoryTheory.CopyDiscardCategory`) equipped on every object $A$ with a uniform state morphism
$U_A : I \to A$ compatible with the monoidal unit, tensor products, and discarding
($D_A \circ U_A = \mathrm{id}_I$). -/
class CDUCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    extends CopyDiscardCategory C where
  /-- Uniform state morphism $U_X : \mathbb{I} \to X$ on each object $X$. -/
  uniform : (X : C) → (𝟙_ C ⟶ X)
  /-- Uniform state on the monoidal unit is the identity. -/
  uniform_unit : uniform (𝟙_ C) = 𝟙 (𝟙_ C) := by cat_disch
  /-- Uniform state on a tensor product is the monoidal product of uniform states. -/
  uniform_tensor (X Y : C) :
    uniform (X ⊗ Y) = (λ_ (𝟙_ C)).inv ≫ (uniform X ⊗ₘ uniform Y) := by cat_disch
  /-- Discarding a uniform state yields the identity on the monoidal unit. -/
  uniform_discard (X : C) : uniform X ≫ ε[X] = 𝟙 (𝟙_ C) := by cat_disch

attribute [simp] CDUCategory.uniform_unit
attribute [reassoc (attr := simp)] CDUCategory.uniform_discard

/-- A symmetric monoidal (`Functor.Braided`) functor $F : C \to D$ between CDU categories is a
*CDU functor* if it preserves copy ($\Delta_X$), discard ($\varepsilon_X$), and uniform states
($U_X$) coherently with its monoidal structure morphisms. -/
class IsCDUFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    (F : C ⥤ D) [F.Braided] : Prop where
  /-- Preservation of the copy morphism $\Delta_X : X \to X \otimes X$. -/
  map_copy (X : C) : F.map Δ[X] = Δ[F.obj X] ≫ Functor.LaxMonoidal.μ F X X := by cat_disch
  /-- Preservation of the discarding morphism $\varepsilon_X : X \to \mathbb{I}$. -/
  map_discard (X : C) : F.map ε[X] = ε[F.obj X] ≫ Functor.LaxMonoidal.ε F := by cat_disch
  /-- Preservation of the uniform state $U_X : \mathbb{I} \to X$. -/
  map_uniform (X : C) :
    Functor.LaxMonoidal.ε F ≫ F.map (CDUCategory.uniform X) =
      CDUCategory.uniform (F.obj X) := by cat_disch

/-- Bundled symmetric monoidal functor between CDU categories preserving copy, discard, and
uniform state morphisms. -/
structure CDUFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D] where
  /-- Underlying functor $C \to D$. -/
  toFunctor : C ⥤ D
  /-- Symmetric monoidal (`Braided`) structure on `toFunctor`. -/
  [braided : toFunctor.Braided]
  /-- Compatibility with copy, discard, and uniform morphisms. -/
  [isCDU : IsCDUFunctor toFunctor]

instance CDUFunctor.instBraided {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [CDUCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    (F : CDUFunctor C D) : F.toFunctor.Braided := F.braided

instance CDUFunctor.instIsCDUFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [CDUCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    (F : CDUFunctor C D) : IsCDUFunctor F.toFunctor := F.isCDU

/-- The identity functor on a `CDUCategory` is a CDU functor. -/
instance instIsCDUFunctorId (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] : IsCDUFunctor (𝟭 C) where
  map_copy _ := by simp
  map_discard _ := by simp
  map_uniform _ := by simp

/-- Composition of braided CDU functors is a CDU functor. -/
instance instIsCDUFunctorComp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory.{v₃} E] [CDUCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [G.Braided] [IsCDUFunctor F] [IsCDUFunctor G] :
    IsCDUFunctor (F ⋙ G) where
  map_copy X := by
    simp [IsCDUFunctor.map_copy, Functor.LaxMonoidal.comp_μ]
  map_discard X := by
    simp [IsCDUFunctor.map_discard, Functor.LaxMonoidal.comp_ε]
  map_uniform X := by
    simp [Functor.LaxMonoidal.comp_ε, Category.assoc, ← G.map_comp, IsCDUFunctor.map_uniform]

end CDUCategories

end Papers.arxiv_2212_08981
