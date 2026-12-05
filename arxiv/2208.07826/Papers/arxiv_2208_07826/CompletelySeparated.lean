module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Papers.arxiv_2208_07826.FunctionInducedInequality

/-!
# Sets Completely Separated by Functions and Affine Morphisms

This module formalizes Section 4 (, up to ) and the
subcategory inclusions of Section 8 (`main.tex:3215`) of Iosif Petrakis, *Sets completely
separated by functions in Bishop Set Theory* (`arXiv:2208.07826`): completely separated sets
`(\mathbf{X}; F)`, affine arrows `\mathrm{Aff}((\mathbf{X}; F), (\mathbf{Y}; G))`, the full
subcategory `\mathbf{SetComplSep}` of `\mathbf{SetIneq}`, the subcategory `\mathbf{SetAffine}`,
canonical examples `(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})` and `(\mathbf{Z}; U_0(Z))`,
and closure under products, function sets, and subsets.

## Main declarations

- `ComplSepSet`, `ComplSepSet.ofInduced`, `ComplSepSet.isApartness`, `ComplSepSet.isTight`:
  completely separated sets `(\mathbf{X}; F)`.
- `IsAffine`, `AffineFun`, `ExtFunSet.affineSet`, `AffineHom`, `AffineSet`,
  `ComplSepSet.instCategory`, `AffineSet.instCategory`: affine arrows, `\mathbf{SetComplSep}`,
  and `\mathbf{SetAffine}`.
- `complSepToIneqFunctor`, `full_complSepToIneqFunctor`, `faithful_complSepToIneqFunctor`,
  `affineToComplSepFunctor`, `faithful_affineToComplSepFunctor`,
  `not_full_affineToComplSepFunctor`, `not_isAffine_const_real`,
  `not_exists_complSepSet_boolEmpty`: functorial inclusions
  `\mathbf{SetAffine} \subset \mathbf{SetComplSep} \subset \mathbf{SetIneq}` and strictness
  witnesses (`main.tex:1797, 1810-1814, 3215`).
- `ComplSepSet.real`, `ComplSepSet.ofMetric`: canonical completely separated sets
  (`main.tex:1806-1807`).
- `ComplSepSet.tensorProd`, `ComplSepSet.prod`, `ComplSepSet.affineProdIsLimit`,
  `ComplSepSet.arrowSepSet`, `ComplSepSet.funSet`, `ComplSepSet.pullbackSepSet`,
  `ComplSepSet.sub`, `ComplSepSet.bishopSubsetSepSet`, `ComplSepSet.ofBishopSubset`,
  `ComplSepSet.affineBishopSubsetIncl`: closure of `\mathbf{SetComplSep}` under products,
  function sets, and subsets.

## Source correspondence

-  (`main.tex:1768-1814`): `ComplSepSet`, `IsAffine`, `AffineFun`,
  `ExtFunSet.affineSet`, `ComplSepSet.instCategory`, `AffineSet.instCategory`,
  `ComplSepSet.real`, `ComplSepSet.ofMetric`, `ComplSepSet.sepFunToAffine`,
  `AffineFun.toStrongExtFun`.
-  (`main.tex:1818-1884`): `ComplSepSet.prod` and
  `ComplSepSet.affineProdIsLimit` (`(i)`), `ComplSepSet.funSet` (`(ii)`),
  `ComplSepSet.sub` and `ComplSepSet.ofBishopSubset` (`(iii)`).
- `main.tex:1797, 3215`: `complSepToIneqFunctor`, `full_complSepToIneqFunctor`,
  `faithful_complSepToIneqFunctor`, `affineToComplSepFunctor`,
  `faithful_affineToComplSepFunctor`, `not_full_affineToComplSepFunctor`,
  `not_isAffine_const_real`, `not_exists_complSepSet_boolEmpty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Completely separated sets -/

/-- A completely separated set `(\mathbf{X}; F)`: a set with an
inequality `\mathbf{X}` together with an extensional subset `F ⊆ \mathbb{F}(X)` such that
`\neq_X` equals `\neq_{(X, F)}` and `\neq_{(X, F)}` is tight. -/
@[ext]
structure ComplSepSet : Type (u + 1) where
  /-- The underlying set with an inequality `(X, =_X, \neq_X)`. -/
  toIneqSet : IneqSet.{u}
  /-- The separating extensional subset `F ⊆ \mathbb{F}(X)`. -/
  sepSet : RealFunSet toIneqSet.toBishopSet
  /-- `\neq_X` agrees with `\neq_{(X, F)}`. -/
  ne_iff_induced' : ∀ x x' : toIneqSet,
    toIneqSet.ne x x' ↔ inducedNe toIneqSet.toBishopSet (Y := IneqSet.real) sepSet x x'
  /-- `\neq_{(X, F)}` is tight: `x =_{(X, F)} x' → x =_X x'`. -/
  tight_induced' : ∀ ⦃x x' : toIneqSet⦄,
    inducedEq toIneqSet.toBishopSet sepSet x x' → x ≈ x'

/-- Coercion from a `ComplSepSet` to its underlying carrier type. -/
instance : CoeSort ComplSepSet.{u} (Type u) := ⟨fun X ↦ X.toIneqSet⟩

/-- The `Setoid` equality relation carried by a `ComplSepSet`. -/
instance (X : ComplSepSet.{u}) : Setoid X := X.toIneqSet.toBishopSet.setoid

namespace ComplSepSet

section Basic

variable (X : ComplSepSet.{u})

lemma hasInducedIneq :
    X.toIneqSet.HasInducedIneq (Y := IneqSet.real) X.sepSet :=
  X.ne_iff_induced'

lemma ne_iff_induced (x x' : X) :
    X.toIneqSet.ne x x' ↔ inducedNe X.toIneqSet.toBishopSet (Y := IneqSet.real) X.sepSet x x' :=
  X.ne_iff_induced' x x'

lemma isSeparating : X.sepSet.IsSeparating :=
  X.tight_induced'

/-- The equality `=_X` equals the induced equality `=_{(X, F)}` on a completely separated set. -/
lemma rel_iff_inducedEq {x x' : X} :
    x ≈ x' ↔ inducedEq X.toIneqSet.toBishopSet X.sepSet x x' :=
  rel_iff_inducedEq_of_isSeparating X.isSeparating

/-- Every completely separated set carries an apartness relation (`(v)`). -/
lemma isApartness : X.toIneqSet.IsApartness :=
  isApartness_of_hasInducedIneq IneqSet.isApartness_real X.hasInducedIneq

/-- Every completely separated set is tight (`(vi)`). -/
lemma isTight : X.toIneqSet.IsTight :=
  fun x x' hne ↦ X.isSeparating
    (inducedByInduced_real_isTight _ _ fun h' ↦ hne ((X.ne_iff_induced x x').mpr h'))

/-- Every `f ∈ F` is strongly extensional on `(X, \neq_X)`. -/
lemma sepFun_isStronglyExtensional {f : BishopFun X.toIneqSet.toBishopSet BishopSet.real}
    (hf : f ∈ X.sepSet) : IsStronglyExtensional (Y := IneqSet.real) f :=
  fun x x' hne ↦ (X.ne_iff_induced x x').mpr ⟨f, hf, hne⟩

/-- Construct a `ComplSepSet` from a `BishopSet` and a separating `RealFunSet`. -/
abbrev ofInduced (B : BishopSet.{u}) (F : RealFunSet B) (hF : F.IsSeparating) :
    ComplSepSet.{u} where
  toIneqSet := IneqSet.inducedBy (Y := IneqSet.real) B F
  sepSet := F
  ne_iff_induced' _ _ := Iff.rfl
  tight_induced' := hF

end Basic

end ComplSepSet

/-! ### 2. Affine arrows, `\mathbf{SetComplSep}`, and `\mathbf{SetAffine}` -/

/-- A function `h : X → Y` is affine between completely separated sets `(\mathbf{X}; F)` and
`(\mathbf{Y}; G)` when `g ∘ h ∈ F` for every `g ∈ G`. -/
def IsAffine {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet) : Prop :=
  ∀ g ∈ Y.sepSet, g.comp h ∈ X.sepSet

@[simp]
lemma isAffine_iff {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet) :
    IsAffine h ↔ ∀ g ∈ Y.sepSet, g.comp h ∈ X.sepSet := Iff.rfl

/-- An affine arrow `h : (\mathbf{X}; F) → (\mathbf{Y}; G)`. -/
@[ext]
structure AffineFun (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) : Type (max u v) where
  /-- The underlying equality-preserving function. -/
  toBishopFun : BishopFun X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet
  /-- Pullback property `∀ g ∈ G, g ∘ h ∈ F`. -/
  affine' : ∀ g ∈ Y.sepSet, g.comp toBishopFun ∈ X.sepSet

/-- Coercion and extensionality of `AffineFun` as a `FunLike` map. -/
instance {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}} :
    FunLike (AffineFun X Y) X.toIneqSet.toBishopSet.carrier Y.toIneqSet.toBishopSet.carrier where
  coe f := f.toBishopFun
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.ext _ _ (congrFun h)

namespace AffineFun

section Basic

variable {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}} {Z : ComplSepSet.{w}}

@[simp]
lemma coe_toBishopFun (f : AffineFun X Y) (x : X) : f.toBishopFun x = f x := rfl

lemma map_rel (f : AffineFun X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' :=
  f.toBishopFun.map_rel h

lemma affine (f : AffineFun X Y) {g : BishopFun Y.toIneqSet.toBishopSet BishopSet.real}
    (hg : g ∈ Y.sepSet) : g.comp f.toBishopFun ∈ X.sepSet :=
  f.affine' g hg

/-- Every affine arrow between completely separated sets is strongly extensional
(`main.tex:1810-1811`). -/
def toStrongExtFun (f : AffineFun X Y) : StrongExtFun X.toIneqSet Y.toIneqSet where
  toBishopFun := f.toBishopFun
  strongExt' x x' hne := by
    rcases (Y.ne_iff_induced (f x) (f x')).mp hne with ⟨g, hg, hne_g⟩
    exact (X.ne_iff_induced x x').mpr ⟨g.comp f.toBishopFun, f.affine hg, hne_g⟩

@[simp]
lemma toStrongExtFun_apply (f : AffineFun X Y) (x : X) : f.toStrongExtFun x = f x := rfl

/-- Pointwise setoid on `AffineFun X Y`. -/
instance instSetoid : Setoid (AffineFun X Y) :=
  Setoid.comap AffineFun.toBishopFun BishopFun.instSetoid

@[simp]
lemma rel_iff (f g : AffineFun X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity affine arrow. -/
def id (X : ComplSepSet.{u}) : AffineFun X X where
  toBishopFun := BishopFun.id X.toIneqSet.toBishopSet
  affine' _ hg := hg

@[simp]
lemma id_apply (X : ComplSepSet.{u}) (x : X) : id X x = x := rfl

/-- Composition of affine arrows. -/
def comp (g : AffineFun Y Z) (f : AffineFun X Y) : AffineFun X Z where
  toBishopFun := g.toBishopFun.comp f.toBishopFun
  affine' k hk := by
    have h1 : k.comp (g.toBishopFun.comp f.toBishopFun) = (k.comp g.toBishopFun).comp
        f.toBishopFun := rfl
    rw [h1]
    exact f.affine (g.affine hk)

@[simp]
lemma comp_apply (g : AffineFun Y Z) (f : AffineFun X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end Basic

end AffineFun

/-- The extensional subset `\mathrm{Aff}((\mathbf{X}; F), (\mathbf{Y}; G))` of affine arrows
(`main.tex:1803`). -/
def ExtFunSet.affineSet (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) :
    ExtFunSet X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet where
  carrier := {h | IsAffine (X := X) (Y := Y) h}
  ext' _ _ hh hrel g hg := X.sepSet.mem_of_rel (hh g hg) fun x ↦ g.map_rel (hrel x)

@[simp]
lemma ExtFunSet.mem_affineSet {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet) :
    h ∈ ExtFunSet.affineSet X Y ↔ IsAffine (X := X) (Y := Y) h := Iff.rfl

/-- Morphisms in `\mathbf{SetAffine}`: affine arrows modulo pointwise equivalence. -/
abbrev AffineHom (X Y : ComplSepSet.{u}) : Type u :=
  Quotient (AffineFun.instSetoid (X := X) (Y := Y))

namespace AffineHom

/-- Quotient representative of an `AffineFun`. -/
def mk {X Y : ComplSepSet.{u}} (f : AffineFun X Y) : AffineHom X Y :=
  Quotient.mk AffineFun.instSetoid f

@[simp]
lemma mk_eq_mk {X Y : ComplSepSet.{u}} (f g : AffineFun X Y) :
    mk f = mk g ↔ ∀ x : X, f x ≈ g x :=
  Quotient.eq (r := AffineFun.instSetoid)

/-- Composition of `AffineHom` morphisms. -/
def comp {X Y Z : ComplSepSet.{u}} (f : AffineHom X Y) (g : AffineHom Y Z) :
    AffineHom X Z :=
  Quotient.liftOn₂ f g (fun f' g' ↦ mk (g'.comp f')) fun f₁ _g₁ _f₂ g₂ hf hg ↦
    Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))

@[simp]
lemma comp_mk {X Y Z : ComplSepSet.{u}} (f : AffineFun X Y) (g : AffineFun Y Z) :
    comp (mk f) (mk g) = mk (g.comp f) := rfl

end AffineHom

/-- The full subcategory `\mathbf{SetComplSep}` of `\mathbf{SetIneq}`. -/
instance ComplSepSet.instCategory : CategoryTheory.Category.{u, u + 1} ComplSepSet.{u} where
  Hom X Y := StrongExtHom X.toIneqSet Y.toIneqSet
  id X := StrongExtHom.mk (StrongExtFun.id X.toIneqSet)
  comp f g := StrongExtHom.comp f g
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

/-- Object wrapper for `\mathbf{SetAffine}` so `\mathbf{SetAffine}` and `\mathbf{SetComplSep}`
carry distinct `Category` instances. -/
@[ext]
structure AffineSet : Type (u + 1) where
  /-- The underlying completely separated set. -/
  toComplSepSet : ComplSepSet.{u}

/-- Coercion from an `AffineSet` to its underlying carrier type. -/
instance : CoeSort AffineSet.{u} (Type u) := ⟨fun X ↦ X.toComplSepSet⟩

/-- The `Setoid` equality relation carried by an `AffineSet`. -/
instance (X : AffineSet.{u}) : Setoid X := X.toComplSepSet.toIneqSet.toBishopSet.setoid

/-- The category `\mathbf{SetAffine}` of completely separated sets and affine arrows. -/
instance AffineSet.instCategory : CategoryTheory.Category.{u, u + 1} AffineSet.{u} where
  Hom X Y := AffineHom X.toComplSepSet Y.toComplSepSet
  id X := AffineHom.mk (AffineFun.id X.toComplSepSet)
  comp f g := AffineHom.comp f g
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

/-- Full and faithful embedding `\mathbf{SetComplSep} ↪ \mathbf{SetIneq}`. -/
def complSepToIneqFunctor : CategoryTheory.Functor ComplSepSet.{u} IneqSet.{u} where
  obj X := X.toIneqSet
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Fullness of `\mathbf{SetComplSep} ↪ \mathbf{SetIneq}` (`main.tex:1797, 3215`). -/
lemma full_complSepToIneqFunctor : complSepToIneqFunctor.{u}.Full where
  map_surjective f := ⟨f, rfl⟩

/-- Faithfulness of `\mathbf{SetComplSep} ↪ \mathbf{SetIneq}` (`main.tex:1797, 3215`). -/
lemma faithful_complSepToIneqFunctor : complSepToIneqFunctor.{u}.Faithful where
  map_injective h := h

/-- Faithful embedding `\mathbf{SetAffine} ↪ \mathbf{SetComplSep}`. -/
def affineToComplSepFunctor : CategoryTheory.Functor AffineSet.{u} ComplSepSet.{u} where
  obj X := X.toComplSepSet
  map f := Quotient.liftOn f (fun f' ↦ StrongExtHom.mk f'.toStrongExtFun) fun _ _ h ↦
    Quotient.sound h
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- Faithfulness of `\mathbf{SetAffine} ↪ \mathbf{SetComplSep}` (`main.tex:3215`). -/
lemma faithful_affineToComplSepFunctor : affineToComplSepFunctor.{u}.Faithful where
  map_injective {X Y f g} h := by
    induction f using Quotient.inductionOn with | _ f' =>
    induction g using Quotient.inductionOn with | _ g' =>
    change StrongExtHom.mk f'.toStrongExtFun = StrongExtHom.mk g'.toStrongExtFun at h
    exact Quotient.sound ((StrongExtHom.mk_eq_mk _ _).mp h)

/-! ### 3. Canonical examples (`main.tex:1806-1814`) -/

namespace ComplSepSet

/-- `(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\}) ∈ \mathbf{SetComplSep}` (`main.tex:1806`). -/
def real : ComplSepSet.{0} where
  toIneqSet := IneqSet.real
  sepSet := RealFunSet.idSingleton
  ne_iff_induced' a b := RealFunSet.real_hasInducedIneq_idSingleton a b
  tight_induced' := RealFunSet.idSingleton_isSeparating

/-- Every `f ∈ F` is an affine arrow `(\mathbf{X}; F) → (\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})`
(`main.tex:1808-1809`). -/
def sepFunToAffine {X : ComplSepSet.{u}}
    (f : BishopFun X.toIneqSet.toBishopSet BishopSet.real) (hf : f ∈ X.sepSet) :
    AffineFun X real where
  toBishopFun := f
  affine' g hg := by
    have hrel : BishopFun.id BishopSet.real ≈ g := (RealFunSet.mem_idSingleton g).mp hg
    exact X.sepSet.mem_of_rel hf fun x ↦ hrel (f x)

/-- `(\mathbf{Z}; U_0(Z)) ∈ \mathbf{SetComplSep}` for any pseudometric space `(Z, d)`
(`main.tex:1807`). -/
def ofMetric (Z : Type u) [PseudoMetricSpace Z] : ComplSepSet.{u} where
  toIneqSet := IneqSet.ofMetric Z
  sepSet := RealFunSet.distSet Z
  ne_iff_induced' := RealFunSet.distSet_hasInducedIneq Z
  tight_induced' := RealFunSet.distSet_isSeparating Z

end ComplSepSet

/-- Witness that `\mathbf{SetAffine} \subset \mathbf{SetComplSep}` is strict (`main.tex:1811-1814`):
constant maps on `(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})` are strongly extensional yet not
affine. -/
theorem not_isAffine_const_real (c : ℝ) :
    ¬ IsAffine (X := ComplSepSet.real) (Y := ComplSepSet.real)
      (BishopFun.const BishopSet.real c) := by
  intro h
  have hid := h (BishopFun.id BishopSet.real) ((RealFunSet.mem_idSingleton _).mpr (Setoid.refl _))
  have hrel : BishopFun.id BishopSet.real ≈ (BishopFun.id BishopSet.real).comp
      (BishopFun.const BishopSet.real c) := (RealFunSet.mem_idSingleton _).mp hid
  have h0 : (0 : ℝ) = c := hrel (0 : ℝ)
  have h1 : (1 : ℝ) = c := hrel (1 : ℝ)
  exact zero_ne_one (h0.trans h1.symm)

/-- The inclusion functor `\mathbf{SetAffine} ↪ \mathbf{SetComplSep}` is not full
(`main.tex:1811-1814, 3215`). -/
theorem not_full_affineToComplSepFunctor : ¬ affineToComplSepFunctor.{0}.Full := by
  intro hfull
  let R : AffineSet.{0} := AffineSet.mk ComplSepSet.real
  let c0 : StrongExtHom ComplSepSet.real.toIneqSet ComplSepSet.real.toIneqSet :=
    StrongExtHom.mk (StrongExtFun.const IneqSet.real (0 : ℝ))
  rcases hfull.map_surjective (X := R) (Y := R) c0 with ⟨f, hf⟩
  induction f using Quotient.inductionOn with | _ f' =>
  have heq : StrongExtHom.mk f'.toStrongExtFun = c0 := hf
  have hrel : f'.toBishopFun ≈ BishopFun.const BishopSet.real (0 : ℝ) :=
    (StrongExtHom.mk_eq_mk _ _).mp heq
  have haff : IsAffine (X := ComplSepSet.real) (Y := ComplSepSet.real)
      (BishopFun.const BishopSet.real (0 : ℝ)) :=
    (ExtFunSet.mem_affineSet _).mp
      ((ExtFunSet.affineSet ComplSepSet.real ComplSepSet.real).mem_of_rel f'.affine' hrel)
  exact not_isAffine_const_real 0 haff

/-- Witness that `\mathbf{SetComplSep} \subset \mathbf{SetIneq}` is strict: `boolEmptyIneqSet`
is not isomorphic in `\mathbf{SetIneq}` to the underlying `IneqSet` of any `ComplSepSet`. -/
theorem not_exists_complSepSet_boolEmpty :
    ¬ ∃ X : ComplSepSet.{0}, X.toIneqSet = boolEmptyIneqSet := by
  rintro ⟨X, hX⟩
  apply not_isTight_boolEmptyIneqSet
  rw [← hX]
  exact X.isTight

/-! ### 4. Proposition : products, function sets, and subsets -/

namespace ComplSepSet

section Fcl1

/-- Separating set `F ⊗ G := \{f ∘ \mathrm{pr}_X | f ∈ F\} ∪ \{g ∘ \mathrm{pr}_Y | g ∈ G\}`
(`(i)`). -/
def tensorProd (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) :
    RealFunSet (X.toIneqSet.toBishopSet.prod Y.toIneqSet.toBishopSet) :=
  RealFunSet.ofSet
    {h | (∃ f ∈ X.sepSet, h = f.comp (BishopFun.fst _ _)) ∨
      (∃ g ∈ Y.sepSet, h = g.comp (BishopFun.snd _ _))}

@[simp]
lemma mem_tensorProd {X : ComplSepSet.{u}} {Y : ComplSepSet.{v}}
    {h : BishopFun (X.toIneqSet.toBishopSet.prod Y.toIneqSet.toBishopSet) BishopSet.real} :
    h ∈ tensorProd X Y ↔
      (∃ f ∈ X.sepSet, h = f.comp (BishopFun.fst _ _)) ∨
        (∃ g ∈ Y.sepSet, h = g.comp (BishopFun.snd _ _)) := Iff.rfl

/-- Proposition `(i)`: the product `(\mathbf{X} × \mathbf{Y}; F ⊗ G)` is a
completely separated set. -/
def prod (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) : ComplSepSet.{max u v} where
  toIneqSet := X.toIneqSet.prod Y.toIneqSet
  sepSet := tensorProd X Y
  ne_iff_induced' p q := by
    constructor
    · rintro (hx | hy)
      · rcases (X.ne_iff_induced p.1 q.1).mp hx with ⟨f, hf, hne⟩
        exact ⟨f.comp (BishopFun.fst _ _), Or.inl ⟨f, hf, rfl⟩, hne⟩
      · rcases (Y.ne_iff_induced p.2 q.2).mp hy with ⟨g, hg, hne⟩
        exact ⟨g.comp (BishopFun.snd _ _), Or.inr ⟨g, hg, rfl⟩, hne⟩
    · rintro ⟨h, hh, hne⟩
      rcases hh with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · exact Or.inl ((X.ne_iff_induced p.1 q.1).mpr ⟨f, hf, hne⟩)
      · exact Or.inr ((Y.ne_iff_induced p.2 q.2).mpr ⟨g, hg, hne⟩)
  tight_induced' p q heq := by
    refine ⟨X.isSeparating fun f hf ↦ ?_, Y.isSeparating fun g hg ↦ ?_⟩
    · exact heq (f.comp (BishopFun.fst _ _)) (Or.inl ⟨f, hf, rfl⟩)
    · exact heq (g.comp (BishopFun.snd _ _)) (Or.inr ⟨g, hg, rfl⟩)

/-- First projection `(X × Y; F ⊗ G) → (X; F)` is an affine arrow (`(i)`). -/
def affineFst (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) : AffineFun (prod X Y) X where
  toBishopFun := BishopFun.fst X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet
  affine' f hf := Or.inl ⟨f, hf, rfl⟩

@[simp]
lemma affineFst_apply (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) (p : X × Y) :
    affineFst X Y p = p.1 := rfl

/-- Second projection `(X × Y; F ⊗ G) → (Y; G)` is an affine arrow (`(i)`). -/
def affineSnd (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) : AffineFun (prod X Y) Y where
  toBishopFun := BishopFun.snd X.toIneqSet.toBishopSet Y.toIneqSet.toBishopSet
  affine' g hg := Or.inr ⟨g, hg, rfl⟩

@[simp]
lemma affineSnd_apply (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) (p : X × Y) :
    affineSnd X Y p = p.2 := rfl

/-- Categorical product universal property in `\mathbf{SetAffine}` (`main.tex:1831`,
footnote 4). -/
def affineProdIsLimit (X Y : AffineSet.{u}) :
    CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.BinaryFan.mk
        (P := AffineSet.mk (prod X.toComplSepSet Y.toComplSepSet))
        (AffineHom.mk (affineFst X.toComplSepSet Y.toComplSepSet))
        (AffineHom.mk (affineSnd X.toComplSepSet Y.toComplSepSet))) := by
  refine CategoryTheory.Limits.BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ Quotient.liftOn₂ f g
      (fun f' g' ↦ AffineHom.mk
        { toBishopFun :=
            { toFun := fun t ↦ (f' t, g' t)
              map_rel' := fun _ _ ht ↦ ⟨f'.map_rel ht, g'.map_rel ht⟩ }
          affine' := fun h hh ↦ by
            rcases hh with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
            · exact f'.affine hk
            · exact g'.affine hk })
      (fun f₁ _g₁ _f₂ g₂ hf hg ↦ Quotient.sound fun t ↦ ⟨hf t, hg t⟩))
    (fun {T} f g ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      exact Quotient.sound fun t ↦ Setoid.refl _)
    (fun {T} f g ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      exact Quotient.sound fun t ↦ Setoid.refl _)
    (fun {T} f g m hm₁ hm₂ ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      induction m using Quotient.inductionOn with | _ m' =>
      have h1 : ∀ t, (m' t).1 ≈ f' t := Quotient.exact hm₁
      have h2 : ∀ t, (m' t).2 ≈ g' t := Quotient.exact hm₂
      exact Quotient.sound fun t ↦ ⟨h1 t, h2 t⟩)

/-- Evaluation functional `\phi_{x, g}(h) := g(h(x))` on `\mathbb{F}(X, Y)`
(`(ii)`). -/
def evalArrowFun (X : BishopSet.{u}) {Y : ComplSepSet.{v}} (x : X)
    (g : BishopFun Y.toIneqSet.toBishopSet BishopSet.real) :
    BishopFun (X.funSet Y.toIneqSet.toBishopSet) BishopSet.real where
  toFun h := g (h x)
  map_rel' _ _ hrel := g.map_rel (hrel x)

@[simp]
lemma evalArrowFun_apply (X : BishopSet.{u}) {Y : ComplSepSet.{v}} (x : X)
    (g : BishopFun Y.toIneqSet.toBishopSet BishopSet.real)
    (h : BishopFun X Y.toIneqSet.toBishopSet) :
    evalArrowFun X x g h = g (h x) := rfl

/-- Separating set `F → G := \{\phi_{x, g} | x ∈ X, g ∈ G\}` (`(ii)`). -/
def arrowSepSet (X : BishopSet.{u}) (Y : ComplSepSet.{v}) :
    RealFunSet (X.funSet Y.toIneqSet.toBishopSet) :=
  RealFunSet.ofSet {φ | ∃ (x : X) (g : BishopFun Y.toIneqSet.toBishopSet BishopSet.real),
    g ∈ Y.sepSet ∧ φ = evalArrowFun X x g}

@[simp]
lemma mem_arrowSepSet (X : BishopSet.{u}) (Y : ComplSepSet.{v})
    {φ : BishopFun (X.funSet Y.toIneqSet.toBishopSet) BishopSet.real} :
    φ ∈ arrowSepSet X Y ↔
      ∃ (x : X) (g : BishopFun Y.toIneqSet.toBishopSet BishopSet.real),
        g ∈ Y.sepSet ∧ φ = evalArrowFun X x g := Iff.rfl

/-- Proposition `(ii)`: `(\mathbb{F}(X, Y), =, \neq; F → G)` is a
completely separated set. -/
def funSet (X : ComplSepSet.{u}) (Y : ComplSepSet.{v}) : ComplSepSet.{max u v} where
  toIneqSet := IneqSet.funSet X.toIneqSet.toBishopSet Y.toIneqSet
  sepSet := arrowSepSet X.toIneqSet.toBishopSet Y
  ne_iff_induced' h h' := by
    constructor
    · rintro ⟨x, hx⟩
      rcases (Y.ne_iff_induced (h x) (h' x)).mp hx with ⟨g, hg, hne⟩
      exact ⟨evalArrowFun _ x g, ⟨x, g, hg, rfl⟩, hne⟩
    · rintro ⟨φ, ⟨x, g, hg, rfl⟩, hne⟩
      exact ⟨x, (Y.ne_iff_induced (h x) (h' x)).mpr ⟨g, hg, hne⟩⟩
  tight_induced' h h' heq x :=
    Y.isSeparating fun g hg ↦ heq (evalArrowFun _ x g) ⟨x, g, hg, rfl⟩

/-- Pullback separating set `F ∘ i_A := \{f ∘ i_A | f ∈ F\}` (`(iii)`). -/
def pullbackSepSet (X : ComplSepSet.{u}) {A : Type v} (i : A → X) :
    RealFunSet (bishopSetComap X.toIneqSet.toBishopSet i) :=
  RealFunSet.ofSet {h | ∃ f ∈ X.sepSet, h = f.comp (bishopFunComapIncl _ i)}

@[simp]
lemma mem_pullbackSepSet (X : ComplSepSet.{u}) {A : Type v} (i : A → X)
    {h : BishopFun (bishopSetComap X.toIneqSet.toBishopSet i) BishopSet.real} :
    h ∈ pullbackSepSet X i ↔
      ∃ f ∈ X.sepSet, h = f.comp (bishopFunComapIncl _ i) := Iff.rfl

/-- Proposition `(iii)`: `(A, =_A, \neq_A; F ∘ i_A)` is completely separated. -/
def sub (X : ComplSepSet.{u}) {A : Type v} (i : A → X) : ComplSepSet.{v} where
  toIneqSet := X.toIneqSet.sub i
  sepSet := pullbackSepSet X i
  ne_iff_induced' a a' := by
    constructor
    · intro ha
      rcases (X.ne_iff_induced (i a) (i a')).mp ha with ⟨f, hf, hne⟩
      exact ⟨f.comp (bishopFunComapIncl _ i), ⟨f, hf, rfl⟩, hne⟩
    · rintro ⟨h, ⟨f, hf, rfl⟩, hne⟩
      exact (X.ne_iff_induced (i a) (i a')).mpr ⟨f, hf, hne⟩
  tight_induced' a a' heq :=
    X.isSeparating fun f hf ↦ heq (f.comp (bishopFunComapIncl _ i)) ⟨f, hf, rfl⟩

/-- The subset inclusion `i_A : (A; F ∘ i_A) → (X; F)` is an affine arrow
(`(iii)`). -/
def affineSubIncl (X : ComplSepSet.{u}) {A : Type v} (i : A → X) :
    AffineFun (sub X i) X where
  toBishopFun := bishopFunComapIncl X.toIneqSet.toBishopSet i
  affine' f hf := ⟨f, hf, rfl⟩

@[simp]
lemma affineSubIncl_apply (X : ComplSepSet.{u}) {A : Type v} (i : A → X) (a : A) :
    affineSubIncl X i a = i a := rfl

/-- Pullback separating set `F ∘ i_A := \{f ∘ i_A | f ∈ F\}` for a `BishopSubset`
`(A, i_A) ⊆ X` (`(iii)`). -/
def bishopSubsetSepSet (X : ComplSepSet.{u})
    (A : BishopSubset.{v, u} X.toIneqSet.toBishopSet) : RealFunSet A.carrier :=
  RealFunSet.ofSet {h | ∃ f ∈ X.sepSet, h = f.comp A.emb}

@[simp]
lemma mem_bishopSubsetSepSet (X : ComplSepSet.{u})
    (A : BishopSubset.{v, u} X.toIneqSet.toBishopSet)
    {h : BishopFun A.carrier BishopSet.real} :
    h ∈ bishopSubsetSepSet X A ↔ ∃ f ∈ X.sepSet, h = f.comp A.emb := Iff.rfl

/-- Proposition `(iii)`: a `BishopSubset` `(A, i_A) ⊆ X` equipped with
`F ∘ i_A` is completely separated. -/
def ofBishopSubset (X : ComplSepSet.{u})
    (A : BishopSubset.{v, u} X.toIneqSet.toBishopSet) : ComplSepSet.{v} where
  toIneqSet := X.toIneqSet.ofBishopSubset A
  sepSet := bishopSubsetSepSet X A
  ne_iff_induced' a a' := by
    constructor
    · intro ha
      rcases (X.ne_iff_induced (A.emb a) (A.emb a')).mp ha with ⟨f, hf, hne⟩
      exact ⟨f.comp A.emb, ⟨f, hf, rfl⟩, hne⟩
    · rintro ⟨h, ⟨f, hf, rfl⟩, hne⟩
      exact (X.ne_iff_induced (A.emb a) (A.emb a')).mpr ⟨f, hf, hne⟩
  tight_induced' _ _ heq :=
    A.isEmbedding_emb (X.isSeparating fun f hf ↦ heq (f.comp A.emb) ⟨f, hf, rfl⟩)

/-- The subset embedding `i_A : (A; F ∘ i_A) → (X; F)` of a `BishopSubset` is an affine arrow
(`(iii)`). -/
def affineBishopSubsetIncl (X : ComplSepSet.{u})
    (A : BishopSubset.{v, u} X.toIneqSet.toBishopSet) :
    AffineFun (ofBishopSubset X A) X where
  toBishopFun := A.emb
  affine' f hf := ⟨f, hf, rfl⟩

@[simp]
lemma affineBishopSubsetIncl_apply (X : ComplSepSet.{u})
    (A : BishopSubset.{v, u} X.toIneqSet.toBishopSet) (a : A.carrier) :
    affineBishopSubsetIncl X A a = A.emb a := rfl

end Fcl1

end ComplSepSet

end Papers.arxiv_2208_07826
