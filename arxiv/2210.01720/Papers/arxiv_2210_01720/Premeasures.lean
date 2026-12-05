module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.Data.PFun
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Papers.arxiv_2210_01720.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Premeasures, Premeasurable Spaces, and Total Categorical Representations

Formalization of Section 6.1 and the shared premeasurable-space, partial-map, and premeasure
carriers for Section 6.2 of `arXiv:2210.01720`, representing premeasures on `(X, ℬ)` as strict
transformations on countable singleton-containing premeasurable spaces.

## Main declarations
- `mkPosetBicategory`: constructor for locally posetal strict bicategories.
- `PremeasurableSpace`, `cofiniteAlgebra`, `PremeasurableHom`, `CountableFinSet`,
  `CountablePreMble`.
- `PartPreMbleHom`, `PartPreMble`, `CountablePartFinSet`, `CountablePartPreMble`,
  `injPartMorphism`.
- `Premeasure`, `OuterPremeasure`, `InnerPremeasure`, `OuterPremeasure.bar`,
  `OuterPremeasure.restrict`, `InnerPremeasure.under`.
- `tsum_sSup_of_directedOn`: preservation of directed joins by infinite sums in `ℝ≥0∞`.
- `totalF`, `totalG`, `Premeasure.toTotalStrictTrans`, `premeasureOrderIsoTotal`,
  `CountablePreMble.hasFiniteWidePullbacks`, `CountablePreMble.hasPullbacks`,
  `CountablePreMble.forget_preservesFiniteWidePullbacks`,
  `CountablePreMble.forget_preservesPullbacks`, `totalF_preservesWidePullback`,
  `totalG_preservesDirectedSup`.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 6.1 (Propositions 6.1 and 6.4, Theorem 6.2, Lemma 6.3) and shared
  carriers for Section 6.2.

## Formalization Notes
- Lemma 6.3 fails on `Set_c^f` (`CountableFinSet`); it holds on the repaired domain category
  `CountablePreMble`. Both `CountableFinSet` and `CountablePartFinSet` are retained for formal
  counterexamples.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory Limits Function
open scoped ENNReal

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w u

/-- Build a locally posetal `Bicategory` from a strict composition law compatible with the hom
partial order. -/
@[expose, instance_reducible] def mkPosetBicategory {C : Type (u + 1)} (Hom : C → C → Type u)
    [∀ X Y, PartialOrder (Hom X Y)]
    (id : ∀ X, Hom X X) (comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
    (id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f)
    (comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f)
    (assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
      comp (comp f g) h = comp f (comp g h))
    (comp_mono : ∀ {X Y Z} {f₁ f₂ : Hom X Y} {g₁ g₂ : Hom Y Z},
      f₁ ≤ f₂ → g₁ ≤ g₂ → comp f₁ g₁ ≤ comp f₂ g₂) :
    Bicategory.{u, u} C where
  Hom := Hom
  id := id
  comp := comp
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := homOfLE (comp_mono le_rfl (leOfHom η))
  whiskerRight η _ := homOfLE (comp_mono (leOfHom η) le_rfl)
  associator f g h := eqToIso (assoc f g h)
  leftUnitor f := eqToIso (id_comp f)
  rightUnitor f := eqToIso (comp_id f)
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-! ### Section 1: Premeasurable Spaces and Total Maps -/

/-- A premeasurable space is a set equipped with an algebra of subsets. -/
structure PremeasurableSpace where
  /-- Underlying type of points. -/
  carrier : Type u
  /-- Algebra of premeasurable subsets. -/
  sets : Set (Set carrier)
  /-- Witness that `sets` is a set algebra. -/
  isSetAlgebra : MeasureTheory.IsSetAlgebra sets

/-- The algebra of finite and cofinite subsets of `A`. -/
def cofiniteAlgebra (A : Type u) : Set (Set A) := { s | s.Finite ∨ sᶜ.Finite }

@[simp]
lemma mem_cofiniteAlgebra_iff {A : Type u} {s : Set A} :
    s ∈ cofiniteAlgebra A ↔ s.Finite ∨ sᶜ.Finite := by rfl

lemma isSetAlgebra_cofiniteAlgebra (A : Type u) :
    MeasureTheory.IsSetAlgebra (cofiniteAlgebra A) where
  empty_mem := Or.inl Set.finite_empty
  compl_mem _ hs := hs.elim (fun h ↦ Or.inr (by simpa using h)) Or.inl
  union_mem _ _ hs ht := by
    rcases hs with hs | hs
    · exact ht.elim (fun ht ↦ Or.inl (hs.union ht))
        (fun ht ↦ Or.inr (ht.subset fun _ hx hxt ↦ hx (Or.inr hxt)))
    · exact Or.inr (hs.subset fun _ hx hxs ↦ hx (Or.inl hxs))

lemma singleton_mem_cofiniteAlgebra {A : Type u} (a : A) :
    ({a} : Set A) ∈ cofiniteAlgebra A := Or.inl (Set.finite_singleton a)

/-- The premeasurable space `(A, 𝓕_A)` equipped with the finite-cofinite algebra. -/
@[expose] def PremeasurableSpace.cofinite (A : Type u) : PremeasurableSpace.{u} where
  carrier := A
  sets := cofiniteAlgebra A
  isSetAlgebra := isSetAlgebra_cofiniteAlgebra A

@[simp]
lemma PremeasurableSpace.cofinite_carrier (A : Type u) :
    (PremeasurableSpace.cofinite A).carrier = A := by rfl

@[simp]
lemma PremeasurableSpace.cofinite_sets (A : Type u) :
    (PremeasurableSpace.cofinite A).sets = cofiniteAlgebra A := by rfl

/-- A premeasurable map `f : X → Y` between premeasurable spaces. -/
structure PremeasurableHom (X Y : PremeasurableSpace.{u}) where
  /-- Underlying function. -/
  toFun : X.carrier → Y.carrier
  /-- Preimages of premeasurable sets are premeasurable. -/
  preimage_mem : ∀ {s : Set Y.carrier}, s ∈ Y.sets → toFun ⁻¹' s ∈ X.sets

namespace PremeasurableHom

instance instFunLike {X Y : PremeasurableSpace.{u}} :
    FunLike (PremeasurableHom X Y) X.carrier Y.carrier where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
lemma ext {X Y : PremeasurableSpace.{u}} {f g : PremeasurableHom X Y}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp]
lemma coe_mk {X Y : PremeasurableSpace.{u}} (f : X.carrier → Y.carrier)
    (hf : ∀ {s : Set Y.carrier}, s ∈ Y.sets → f ⁻¹' s ∈ X.sets) (x : X.carrier) :
    (⟨f, hf⟩ : PremeasurableHom X Y) x = f x := by rfl

/-- Identity premeasurable map. -/
def id (X : PremeasurableSpace.{u}) : PremeasurableHom X X where
  toFun x := x
  preimage_mem hs := hs

/-- Diagram-order composition of premeasurable maps. -/
def comp {X Y Z : PremeasurableSpace.{u}}
    (f : PremeasurableHom X Y) (g : PremeasurableHom Y Z) : PremeasurableHom X Z where
  toFun x := g (f x)
  preimage_mem hs := f.preimage_mem (g.preimage_mem hs)

@[simp] lemma id_apply (X : PremeasurableSpace.{u}) (x : X.carrier) : id X x = x := by rfl
@[simp] lemma comp_apply {X Y Z : PremeasurableSpace.{u}}
    (f : PremeasurableHom X Y) (g : PremeasurableHom Y Z) (x : X.carrier) :
    f.comp g x = g (f x) := by rfl
@[simp] lemma id_comp {X Y : PremeasurableSpace.{u}} (f : PremeasurableHom X Y) :
    (id X).comp f = f := by ext x; rfl
@[simp] lemma comp_id {X Y : PremeasurableSpace.{u}} (f : PremeasurableHom X Y) :
    f.comp (id Y) = f := by ext x; rfl
lemma comp_assoc {W X Y Z : PremeasurableSpace.{u}}
    (f : PremeasurableHom W X) (g : PremeasurableHom X Y) (h : PremeasurableHom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext x; rfl

/-- Discrete partial order on `PremeasurableHom X Y` (`f ≤ g ↔ f = g`). -/
instance instPartialOrder {X Y : PremeasurableSpace.{u}} :
    PartialOrder (PremeasurableHom X Y) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp] lemma le_iff {X Y : PremeasurableSpace.{u}} {f g : PremeasurableHom X Y} :
    f ≤ g ↔ f = g := by rfl

end PremeasurableHom

instance PremeasurableSpace.instBicategory :
    Bicategory.{u, u} PremeasurableSpace.{u} :=
  mkPosetBicategory PremeasurableHom PremeasurableHom.id PremeasurableHom.comp
    (fun f ↦ PremeasurableHom.id_comp f) (fun f ↦ PremeasurableHom.comp_id f)
    (fun f g h ↦ PremeasurableHom.comp_assoc f g h)
    (fun hf hg ↦ by cases hf; cases hg; rfl)

instance PremeasurableSpace.instStrict : Bicategory.Strict PremeasurableSpace.{u} where
  id_comp f := PremeasurableHom.id_comp f
  comp_id f := PremeasurableHom.comp_id f
  assoc f g h := PremeasurableHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance PremeasurableSpace.instFunLikeHom {X Y : PremeasurableSpace.{u}} :
    FunLike (X ⟶ Y) X.carrier Y.carrier :=
  PremeasurableHom.instFunLike

instance PremeasurableSpace.instPartialOrderHom {X Y : PremeasurableSpace.{u}} :
    PartialOrder (X ⟶ Y) :=
  PremeasurableHom.instPartialOrder

/-- The category `Set_c^f` of countable sets and finite maps. -/
structure CountableFinSet where
  /-- Underlying countable type. -/
  carrier : Type u
  /-- Countability witness. -/
  countable : Countable carrier

attribute [local instance] CountableFinSet.countable

instance CountableFinSet.instBicategory : Bicategory.{u, u} CountableFinSet.{u} :=
  mkPosetBicategory
    (fun A B ↦ PremeasurableHom (.cofinite A.carrier) (.cofinite B.carrier))
    (fun A ↦ PremeasurableHom.id (.cofinite A.carrier))
    (fun f g ↦ f.comp g)
    (fun f ↦ PremeasurableHom.id_comp f) (fun f ↦ PremeasurableHom.comp_id f)
    (fun f g h ↦ PremeasurableHom.comp_assoc f g h)
    (fun hf hg ↦ by cases hf; cases hg; rfl)

instance CountableFinSet.instStrict : Bicategory.Strict CountableFinSet.{u} where
  id_comp f := PremeasurableHom.id_comp f
  comp_id f := PremeasurableHom.comp_id f
  assoc f g h := PremeasurableHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance CountableFinSet.instFunLikeHom {A B : CountableFinSet.{u}} :
    FunLike (A ⟶ B) A.carrier B.carrier :=
  PremeasurableHom.instFunLike

instance CountableFinSet.instPartialOrderHom {A B : CountableFinSet.{u}} :
    PartialOrder (A ⟶ B) :=
  PremeasurableHom.instPartialOrder

/-- The strict 2-category `PreMble_c` of countable premeasurable spaces containing all singletons.
-/
structure CountablePreMble extends PremeasurableSpace.{u} where
  /-- Countability of the underlying set. -/
  countable : Countable carrier
  /-- Every singleton is premeasurable. -/
  singleton_mem : ∀ a : carrier, {a} ∈ sets

attribute [local instance] CountablePreMble.countable

namespace CountablePreMble

/-- The algebra of a `CountablePreMble` contains the finite-cofinite algebra. -/
lemma cofiniteAlgebra_subset (A : CountablePreMble.{u}) : cofiniteAlgebra A.carrier ⊆ A.sets := by
  intro s hs
  have hfin : ∀ t : Set A.carrier, t.Finite → t ∈ A.sets := fun t ht ↦ by
    have heq : t = ⋃ a ∈ ht.toFinset, ({a} : Set A.carrier) := by ext x; simp [ht.mem_toFinset]
    rw [heq]
    exact A.isSetAlgebra.biUnion_mem ht.toFinset fun a _ ↦ A.singleton_mem a
  exact hs.elim (hfin s) (fun h ↦ by simpa using A.isSetAlgebra.compl_mem (hfin sᶜ h))

/-- Canonical `CountablePreMble` on a countable type using the finite-cofinite algebra. -/
@[expose] def ofCofinite (A : Type u) [Countable A] : CountablePreMble.{u} where
  toPremeasurableSpace := PremeasurableSpace.cofinite A
  countable := inferInstanceAs (Countable A)
  singleton_mem := singleton_mem_cofiniteAlgebra

instance instBicategory : Bicategory.{u, u} CountablePreMble.{u} :=
  mkPosetBicategory (fun A B ↦ PremeasurableHom A.toPremeasurableSpace B.toPremeasurableSpace)
    (fun A ↦ PremeasurableHom.id A.toPremeasurableSpace) (fun f g ↦ f.comp g)
    (fun f ↦ PremeasurableHom.id_comp f) (fun f ↦ PremeasurableHom.comp_id f)
    (fun f g h ↦ PremeasurableHom.comp_assoc f g h)
    (fun hf hg ↦ by cases hf; cases hg; rfl)

instance instStrict : Bicategory.Strict CountablePreMble.{u} where
  id_comp f := PremeasurableHom.id_comp f
  comp_id f := PremeasurableHom.comp_id f
  assoc f g h := PremeasurableHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance instFunLikeHom {A B : CountablePreMble.{u}} :
    FunLike (A ⟶ B) A.carrier B.carrier :=
  PremeasurableHom.instFunLike

lemma coe_mk_hom {A B : CountablePreMble.{u}} (f : A.carrier → B.carrier)
    (hf : ∀ {s : Set B.carrier}, s ∈ B.sets → f ⁻¹' s ∈ A.sets) (x : A.carrier) :
    (⟨f, hf⟩ : A ⟶ B) x = f x := by rfl

instance instPartialOrderHom {A B : CountablePreMble.{u}} :
    PartialOrder (A ⟶ B) :=
  PremeasurableHom.instPartialOrder

/-- Inclusion functor `i : PreMble_c ⥤ PreMble`. -/
@[expose] def forget : CountablePreMble.{u} ⥤ PremeasurableSpace.{u} where
  obj A := A.toPremeasurableSpace
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma forget_obj (A : CountablePreMble.{u}) :
    forget.obj A = A.toPremeasurableSpace := by rfl
@[simp] lemma forget_map {A B : CountablePreMble.{u}} (f : A ⟶ B) : forget.map f = f := by rfl

end CountablePreMble

/-- Full and faithful embedding `Set_c^f ⥤ PreMble_c`. -/
def CountableFinSet.toCountablePreMble : CountableFinSet.{u} ⥤ CountablePreMble.{u} where
  obj A := CountablePreMble.ofCofinite A.carrier
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Section 2: Partial Premeasurable Maps -/

/-- A premeasurable partial map `f : X →. Y` between premeasurable spaces. -/
structure PartPreMbleHom (X Y : PremeasurableSpace.{u}) where
  /-- Underlying partial function. -/
  toFun : X.carrier →. Y.carrier
  /-- Preimages of premeasurable sets are premeasurable. -/
  preimage_mem : ∀ {s : Set Y.carrier}, s ∈ Y.sets → toFun.preimage s ∈ X.sets

namespace PartPreMbleHom

@[ext]
lemma ext {X Y : PremeasurableSpace.{u}} {f g : PartPreMbleHom X Y}
    (h : ∀ x y, y ∈ f.toFun x ↔ y ∈ g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact PFun.ext h

/-- Identity premeasurable partial map. -/
def id (X : PremeasurableSpace.{u}) : PartPreMbleHom X X where
  toFun := PFun.id X.carrier
  preimage_mem {s} hs := by
    have hpre : (PFun.id X.carrier).preimage s = s := by ext x; simp [PFun.mem_preimage]
    simpa [hpre] using hs

/-- Diagram-order composition of premeasurable partial maps. -/
def comp {X Y Z : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) (g : PartPreMbleHom Y Z) : PartPreMbleHom X Z where
  toFun := g.toFun.comp f.toFun
  preimage_mem {s} hs := by rw [PFun.preimage_comp]; exact f.preimage_mem (g.preimage_mem hs)

lemma id_toFun (X : PremeasurableSpace.{u}) :
    (id X).toFun = PFun.id X.carrier := by rfl
lemma comp_toFun {X Y Z : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) (g : PartPreMbleHom Y Z) :
    (f.comp g).toFun = g.toFun.comp f.toFun := by rfl
@[simp] lemma mem_id_iff (X : PremeasurableSpace.{u}) (x y : X.carrier) :
    y ∈ (id X).toFun x ↔ x = y := by
  simp [id, eq_comm]
@[simp] lemma mem_comp_iff {X Y Z : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) (g : PartPreMbleHom Y Z) (x : X.carrier) (z : Z.carrier) :
    z ∈ (f.comp g).toFun x ↔ ∃ y, y ∈ f.toFun x ∧ z ∈ g.toFun y := by
  change z ∈ (f.toFun x).bind g.toFun ↔ _
  exact Part.mem_bind_iff
@[simp] lemma id_comp {X Y : PremeasurableSpace.{u}} (f : PartPreMbleHom X Y) :
    (id X).comp f = f := by ext x y; simp
@[simp] lemma comp_id {X Y : PremeasurableSpace.{u}} (f : PartPreMbleHom X Y) :
    f.comp (id Y) = f := by ext x y; simp
lemma comp_assoc {W X Y Z : PremeasurableSpace.{u}}
    (f : PartPreMbleHom W X) (g : PartPreMbleHom X Y) (h : PartPreMbleHom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext w z
  simp only [mem_comp_iff]
  exact ⟨fun ⟨y, ⟨x, hwx, hxy⟩, hyz⟩ ↦ ⟨x, hwx, y, hxy, hyz⟩,
    fun ⟨x, hwx, y, hxy, hyz⟩ ↦ ⟨y, ⟨x, hwx, hxy⟩, hyz⟩⟩

/-- Extension partial order on premeasurable partial maps. -/
instance instPartialOrder {X Y : PremeasurableSpace.{u}} :
    PartialOrder (PartPreMbleHom X Y) where
  le f g := ∀ x y, y ∈ f.toFun x → y ∈ g.toFun x
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ x y h := h₂ x y (h₁ x y h)
  le_antisymm _ _ h₁ h₂ := ext fun x y ↦ ⟨h₁ x y, h₂ x y⟩

lemma le_iff {X Y : PremeasurableSpace.{u}} {f g : PartPreMbleHom X Y} :
    f ≤ g ↔ ∀ x y, y ∈ f.toFun x → y ∈ g.toFun x := by rfl

lemma comp_mono {X Y Z : PremeasurableSpace.{u}}
    {f₁ f₂ : PartPreMbleHom X Y} {g₁ g₂ : PartPreMbleHom Y Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁.comp g₁ ≤ f₂.comp g₂ := fun x z h ↦ by
  rcases (mem_comp_iff f₁ g₁ x z).mp h with ⟨y, hy, hz⟩
  exact (mem_comp_iff f₂ g₂ x z).mpr ⟨y, hf x y hy, hg y z hz⟩

/-- Lift a total premeasurable map to a partial premeasurable map. -/
def ofTotal {X Y : PremeasurableSpace.{u}} (f : PremeasurableHom X Y) : PartPreMbleHom X Y where
  toFun := f.toFun
  preimage_mem {s} hs := by rw [PFun.coe_preimage]; exact f.preimage_mem hs

@[simp] lemma mem_ofTotal_iff {X Y : PremeasurableSpace.{u}} (f : PremeasurableHom X Y)
    (x : X.carrier) (y : Y.carrier) : y ∈ (ofTotal f).toFun x ↔ f x = y := by
  change y ∈ Part.some (f x) ↔ f x = y
  rw [Part.mem_some_iff, eq_comm]

end PartPreMbleHom

/-- Strict 2-category `PartPreMble` of premeasurable spaces and premeasurable partial maps. -/
structure PartPreMble where
  /-- Underlying premeasurable space. -/
  toPremeasurableSpace : PremeasurableSpace.{u}

instance PartPreMble.instBicategory : Bicategory.{u, u} PartPreMble.{u} :=
  mkPosetBicategory (fun X Y ↦ PartPreMbleHom X.toPremeasurableSpace Y.toPremeasurableSpace)
    (fun X ↦ PartPreMbleHom.id X.toPremeasurableSpace) (fun f g ↦ f.comp g)
    (fun f ↦ PartPreMbleHom.id_comp f) (fun f ↦ PartPreMbleHom.comp_id f)
    (fun f g h ↦ PartPreMbleHom.comp_assoc f g h)
    (fun hf hg ↦ PartPreMbleHom.comp_mono hf hg)

instance PartPreMble.instStrict : Bicategory.Strict PartPreMble.{u} where
  id_comp f := PartPreMbleHom.id_comp f
  comp_id f := PartPreMbleHom.comp_id f
  assoc f g h := PartPreMbleHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance PartPreMble.instPartialOrderHom {X Y : PartPreMble.{u}} :
    PartialOrder (X ⟶ Y) :=
  PartPreMbleHom.instPartialOrder

/-- The strict 2-category `Part_c^f` of countable sets and finite partial maps. -/
structure CountablePartFinSet where
  /-- Underlying countable type. -/
  carrier : Type u
  /-- Countability witness. -/
  countable : Countable carrier

attribute [local instance] CountablePartFinSet.countable

instance CountablePartFinSet.instBicategory :
    Bicategory.{u, u} CountablePartFinSet.{u} :=
  mkPosetBicategory
    (fun A B ↦ PartPreMbleHom (.cofinite A.carrier) (.cofinite B.carrier))
    (fun A ↦ PartPreMbleHom.id (.cofinite A.carrier)) (fun f g ↦ f.comp g)
    (fun f ↦ PartPreMbleHom.id_comp f) (fun f ↦ PartPreMbleHom.comp_id f)
    (fun f g h ↦ PartPreMbleHom.comp_assoc f g h)
    (fun hf hg ↦ PartPreMbleHom.comp_mono hf hg)

instance CountablePartFinSet.instStrict : Bicategory.Strict CountablePartFinSet.{u} where
  id_comp f := PartPreMbleHom.id_comp f
  comp_id f := PartPreMbleHom.comp_id f
  assoc f g h := PartPreMbleHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance CountablePartFinSet.instPartialOrderHom {A B : CountablePartFinSet.{u}} :
    PartialOrder (A ⟶ B) :=
  PartPreMbleHom.instPartialOrder

/-- The strict 2-category `PartPreMble_c` of countable premeasurable spaces containing all
singletons, with premeasurable partial maps and extension-order 2-cells. -/
structure CountablePartPreMble extends PremeasurableSpace.{u} where
  /-- Countability of the underlying set. -/
  countable : Countable carrier
  /-- Every singleton is premeasurable. -/
  singleton_mem : ∀ a : carrier, {a} ∈ sets

attribute [local instance] CountablePartPreMble.countable

namespace CountablePartPreMble

/-- Canonical `CountablePartPreMble` on a countable type using the finite-cofinite algebra. -/
@[expose] def ofCofinite (A : Type u) [Countable A] : CountablePartPreMble.{u} where
  toPremeasurableSpace := PremeasurableSpace.cofinite A
  countable := inferInstanceAs (Countable A)
  singleton_mem := singleton_mem_cofiniteAlgebra

instance instBicategory : Bicategory.{u, u} CountablePartPreMble.{u} :=
  mkPosetBicategory (fun A B ↦ PartPreMbleHom A.toPremeasurableSpace B.toPremeasurableSpace)
    (fun A ↦ PartPreMbleHom.id A.toPremeasurableSpace) (fun f g ↦ f.comp g)
    (fun f ↦ PartPreMbleHom.id_comp f) (fun f ↦ PartPreMbleHom.comp_id f)
    (fun f g h ↦ PartPreMbleHom.comp_assoc f g h)
    (fun hf hg ↦ PartPreMbleHom.comp_mono hf hg)

instance instStrict : Bicategory.Strict CountablePartPreMble.{u} where
  id_comp f := PartPreMbleHom.id_comp f
  comp_id f := PartPreMbleHom.comp_id f
  assoc f g h := PartPreMbleHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance instPartialOrderHom {A B : CountablePartPreMble.{u}} :
    PartialOrder (A ⟶ B) :=
  PartPreMbleHom.instPartialOrder

/-- Inclusion functor `j : PartPreMble_c ⥤ PartPreMble`. -/
@[expose] def forget : CountablePartPreMble.{u} ⥤ PartPreMble.{u} where
  obj A := ⟨A.toPremeasurableSpace⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma forget_obj (A : CountablePartPreMble.{u}) :
    forget.obj A = ⟨A.toPremeasurableSpace⟩ := by rfl
@[simp] lemma forget_map {A B : CountablePartPreMble.{u}} (f : A ⟶ B) : forget.map f = f := by rfl

end CountablePartPreMble

/-- Full and faithful embedding `Part_c^f ⥤ PartPreMble_c`. -/
def CountablePartFinSet.toCountablePartPreMble :
    CountablePartFinSet.{u} ⥤ CountablePartPreMble.{u} where
  obj A := CountablePartPreMble.ofCofinite A.carrier
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The collection `Σ` of injective premeasurable partial maps in `CountablePartPreMble`. -/
def injPartMorphism : MorphismSet CountablePartPreMble.{u} :=
  fun f ↦ ∀ ⦃x₁ x₂ y⦄, y ∈ f.toFun x₁ → y ∈ f.toFun x₂ → x₁ = x₂

@[simp] lemma injPartMorphism_iff {A B : CountablePartPreMble.{u}} (f : A ⟶ B) :
    injPartMorphism f ↔ ∀ ⦃x₁ x₂ y⦄, y ∈ f.toFun x₁ → y ∈ f.toFun x₂ → x₁ = x₂ := by rfl

/-! ### Section 3: Premeasures, Outer Premeasures, and Inner Premeasures -/

/-- A premeasure on `(X, ℬ)`: countably additive on disjoint unions in `ℬ` with `μ(∅) = 0`. -/
structure Premeasure (X : Type u) {ℬ : Set (Set X)} (hℬ : MeasureTheory.IsSetAlgebra ℬ) where
  /-- Underlying valuation on `ℬ`. -/
  toFun : { B : Set X // B ∈ ℬ } → ℝ≥0∞
  /-- Value on the empty set is zero. -/
  map_empty : toFun ⟨∅, hℬ.empty_mem⟩ = 0
  /-- Countable additivity on pairwise disjoint sequences whose union lies in `ℬ`. -/
  m_iUnion : ∀ (B : ℕ → { s : Set X // s ∈ ℬ }),
    Pairwise (Disjoint on fun n ↦ (B n).1) →
    (hU : (⋃ n, (B n).1) ∈ ℬ) → toFun ⟨⋃ n, (B n).1, hU⟩ = ∑' n, toFun (B n)

/-- An outer premeasure on `(X, ℬ)`: monotone, countably subadditive, with `μ(∅) = 0`. -/
structure OuterPremeasure (X : Type u) {ℬ : Set (Set X)} (hℬ : MeasureTheory.IsSetAlgebra ℬ) where
  /-- Underlying valuation on `ℬ`. -/
  toFun : { B : Set X // B ∈ ℬ } → ℝ≥0∞
  /-- Monotonicity with respect to inclusion. -/
  mono : Monotone toFun
  /-- Value on the empty set is zero. -/
  map_empty : toFun ⟨∅, hℬ.empty_mem⟩ = 0
  /-- Countable subadditivity on pairwise disjoint sequences whose union lies in `ℬ`. -/
  subadd : ∀ (B : ℕ → { s : Set X // s ∈ ℬ }),
    Pairwise (Disjoint on fun n ↦ (B n).1) →
    (hU : (⋃ n, (B n).1) ∈ ℬ) → toFun ⟨⋃ n, (B n).1, hU⟩ ≤ ∑' n, toFun (B n)

/-- An inner premeasure on `(X, ℬ)`: monotone, countably superadditive, with `μ(∅) = 0`. -/
structure InnerPremeasure (X : Type u) {ℬ : Set (Set X)} (hℬ : MeasureTheory.IsSetAlgebra ℬ) where
  /-- Underlying valuation on `ℬ`. -/
  toFun : { B : Set X // B ∈ ℬ } → ℝ≥0∞
  /-- Monotonicity with respect to inclusion. -/
  mono : Monotone toFun
  /-- Value on the empty set is zero. -/
  map_empty : toFun ⟨∅, hℬ.empty_mem⟩ = 0
  /-- Countable superadditivity on pairwise disjoint sequences whose union lies in `ℬ`. -/
  superadd : ∀ (B : ℕ → { s : Set X // s ∈ ℬ }),
    Pairwise (Disjoint on fun n ↦ (B n).1) →
    (hU : (⋃ n, (B n).1) ∈ ℬ) → ∑' n, toFun (B n) ≤ toFun ⟨⋃ n, (B n).1, hU⟩

private lemma exists_nat_reindexing {X : Type u} {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) {ι : Type*} [Countable ι]
    (B : ι → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun i ↦ (B i).1))
    (f : { s : Set X // s ∈ ℬ } → ℝ≥0∞) (hf0 : f ⟨∅, hℬ.empty_mem⟩ = 0) :
    ∃ B' : ℕ → { s : Set X // s ∈ ℬ },
      Pairwise (Disjoint on fun n ↦ (B' n).1) ∧
      (⋃ n, (B' n).1) = (⋃ i, (B i).1) ∧ (∑' n, f (B' n)) = ∑' i, f (B i) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let B' : ℕ → { s : Set X // s ∈ ℬ } :=
    fun n ↦ if h : ∃ i, e i = n then B h.choose else ⟨∅, hℬ.empty_mem⟩
  refine ⟨B', ?_, ?_, ?_⟩
  · intro m n hmn
    simp only [Function.onFun, B']
    split_ifs with hm hn hn
    · exact hdisj fun h ↦ hmn (by rw [← hm.choose_spec, ← hn.choose_spec, h])
    · exact Disjoint.symm disjoint_bot_left
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · ext x
    simp only [Set.mem_iUnion, B']
    refine ⟨?_, fun ⟨i, hx⟩ ↦ ⟨e i, ?_⟩⟩
    · rintro ⟨n, hx⟩; split_ifs at hx with hn
      · exact ⟨hn.choose, hx⟩
      · exact False.elim hx
    · split_ifs with h
      · rwa [he h.choose_spec]
      · exact False.elim (h ⟨i, rfl⟩)
  · refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1)
        (fun _ _ h ↦ Subtype.ext (he h)) ?_ ?_
    · intro n hn
      simp only [Function.mem_support, ne_eq, B'] at hn
      split_ifs at hn with h
      · exact ⟨⟨h.choose, hn⟩, h.choose_spec⟩
      · exact False.elim (hn hf0)
    · intro i
      simp only [B']
      split_ifs with h
      · rw [he h.choose_spec]
      · exact False.elim (h ⟨i.1, rfl⟩)

namespace Premeasure

variable {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}

instance instFunLike : FunLike (Premeasure X hℬ) { B : Set X // B ∈ ℬ } ℝ≥0∞ where
  coe := toFun
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

@[ext] lemma ext {μ₁ μ₂ : Premeasure X hℬ} (h : ∀ B, μ₁ B = μ₂ B) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

instance instPartialOrder : PartialOrder (Premeasure X hℬ) where
  le μ₁ μ₂ := ∀ B, μ₁ B ≤ μ₂ B
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ B := (h₁ B).trans (h₂ B)
  le_antisymm _ _ h₁ h₂ := ext fun B ↦ le_antisymm (h₁ B) (h₂ B)

lemma le_iff {μ₁ μ₂ : Premeasure X hℬ} : μ₁ ≤ μ₂ ↔ ∀ B, μ₁ B ≤ μ₂ B := by rfl

/-- Finite additivity of a premeasure on two disjoint premeasurable sets. -/
lemma m_union (μ : Premeasure X hℬ) {A B : { s : Set X // s ∈ ℬ }} (hAB : Disjoint A.1 B.1) :
    μ ⟨A.1 ∪ B.1, hℬ.union_mem A.2 B.2⟩ = μ A + μ B := by
  let seq : ℕ → { s : Set X // s ∈ ℬ } := fun | 0 => A | 1 => B | _ + 2 => ⟨∅, hℬ.empty_mem⟩
  have hdisj : Pairwise (Disjoint on fun n ↦ (seq n).1) := fun m n hmn ↦ by
    match m, n with
    | 0, 1 => exact hAB
    | 1, 0 => exact hAB.symm
    | 0, 0 | 1, 1 => exact False.elim (hmn rfl)
    | _ + 2, _ => exact disjoint_bot_left
    | _, _ + 2 => exact disjoint_bot_right
  have hU : (⋃ n, (seq n).1) = A.1 ∪ B.1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)⟩
    rintro ⟨n, hx⟩
    match n with | 0 => exact Or.inl hx | 1 => exact Or.inr hx | _ + 2 => exact hx.elim
  have hsum : ∑' n, μ (seq n) = μ A + μ B := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [seq]
    · intro n hn; match n with | 0 | 1 => simp at hn | _ + 2 => exact μ.map_empty
  have hm := μ.m_iUnion seq hdisj (hU ▸ hℬ.union_mem A.2 B.2)
  have hsub : (⟨A.1 ∪ B.1, hℬ.union_mem A.2 B.2⟩ : { s : Set X // s ∈ ℬ }) =
      ⟨⋃ n, (seq n).1, hU ▸ hℬ.union_mem A.2 B.2⟩ := Subtype.ext hU.symm
  rw [hsub]
  exact hm.trans hsum

/-- Every premeasure is monotone. -/
lemma mono (μ : Premeasure X hℬ) : Monotone μ := fun A B hAB ↦ by
  have hm := μ.m_union (A := A) (B := ⟨B.1 \ A.1, hℬ.sdiff_mem B.2 A.2⟩)
    disjoint_sdiff_self_right
  have hB : (⟨A.1 ∪ (B.1 \ A.1), hℬ.union_mem A.2 (hℬ.sdiff_mem B.2 A.2)⟩ :
      { s : Set X // s ∈ ℬ }) = B := Subtype.ext (Set.union_sdiff_cancel hAB)
  rw [hB] at hm; rw [hm]; exact le_self_add

/-- Countable additivity of a premeasure over any countable index type. -/
lemma m_iUnion_countable (μ : Premeasure X hℬ) {ι : Type*} [Countable ι]
    (B : ι → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun i ↦ (B i).1))
    (hU : (⋃ i, (B i).1) ∈ ℬ) : μ ⟨⋃ i, (B i).1, hU⟩ = ∑' i, μ (B i) := by
  obtain ⟨B', hdisj', hEq, hsum⟩ := exists_nat_reindexing hℬ B hdisj μ μ.map_empty
  have hm := μ.m_iUnion B' hdisj' (hEq ▸ hU)
  have hsub : (⟨⋃ i, (B i).1, hU⟩ : { s : Set X // s ∈ ℬ }) =
      ⟨⋃ n, (B' n).1, hEq ▸ hU⟩ := Subtype.ext hEq.symm
  rw [hsub]
  exact hm.trans hsum

/-- View a premeasure as an outer premeasure. -/
def toOuterPremeasure (μ : Premeasure X hℬ) : OuterPremeasure X hℬ where
  toFun := μ.toFun
  mono := μ.mono
  map_empty := μ.map_empty
  subadd B hdisj hU := (μ.m_iUnion B hdisj hU).le

/-- View a premeasure as an inner premeasure. -/
def toInnerPremeasure (μ : Premeasure X hℬ) : InnerPremeasure X hℬ where
  toFun := μ.toFun
  mono := μ.mono
  map_empty := μ.map_empty
  superadd B hdisj hU := (μ.m_iUnion B hdisj hU).ge

instance instOrderBot : OrderBot (Premeasure X hℬ) where
  bot := ⟨fun _ ↦ 0, rfl, fun _ _ _ ↦ by simp⟩
  bot_le _ _ := zero_le

noncomputable instance instOrderTop : OrderTop (Premeasure X hℬ) where
  top :=
    { toFun := fun B ↦ by classical exact if B.1 = ∅ then 0 else ⊤
      map_empty := by simp
      m_iUnion := fun B _ hU ↦ by
        classical
        split_ifs with h
        · symm; rw [tsum_eq_zero_iff]; intro n
          simp [Set.eq_empty_of_subset (Set.subset_iUnion _ n) h]
        · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
          have hn : (B n).1 ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxn⟩
          exact (tsum_eq_top_of_eq_top ⟨n, by simp [hn]⟩).symm }
  le_top μ B := by
    classical
    change μ B ≤ if B.1 = ∅ then 0 else ⊤
    split_ifs with h
    · have hB : B = ⟨∅, hℬ.empty_mem⟩ := Subtype.ext h
      rw [hB]
      exact le_of_eq μ.map_empty
    · exact le_top

/-- The top premeasure vanishes on empty sets. -/
lemma top_apply_of_eq_empty {B : { s : Set X // s ∈ ℬ }} (h : B.1 = ∅) :
    (⊤ : Premeasure X hℬ) B = 0 := by
  have hB : B = ⟨∅, hℬ.empty_mem⟩ := Subtype.ext h
  rw [hB]
  exact (⊤ : Premeasure X hℬ).map_empty

/-- The top premeasure takes value `⊤` on every nonempty premeasurable set. -/
lemma top_apply_of_ne_empty {B : { s : Set X // s ∈ ℬ }} (h : B.1 ≠ ∅) :
    (⊤ : Premeasure X hℬ) B = ⊤ := by
  classical
  change (if B.1 = ∅ then 0 else ⊤) = ⊤
  simp [h]

end Premeasure

namespace OuterPremeasure

variable {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}

instance instFunLike : FunLike (OuterPremeasure X hℬ) { B : Set X // B ∈ ℬ } ℝ≥0∞ where
  coe := toFun
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

@[ext] lemma ext {μ₁ μ₂ : OuterPremeasure X hℬ} (h : ∀ B, μ₁ B = μ₂ B) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

instance instPartialOrder : PartialOrder (OuterPremeasure X hℬ) where
  le μ₁ μ₂ := ∀ B, μ₁ B ≤ μ₂ B
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ B := (h₁ B).trans (h₂ B)
  le_antisymm _ _ h₁ h₂ := ext fun B ↦ le_antisymm (h₁ B) (h₂ B)

lemma le_iff {μ₁ μ₂ : OuterPremeasure X hℬ} : μ₁ ≤ μ₂ ↔ ∀ B, μ₁ B ≤ μ₂ B := by rfl

/-- Countable subadditivity of an outer premeasure over any countable index type. -/
lemma subadd_countable (μ : OuterPremeasure X hℬ) {ι : Type*} [Countable ι]
    (B : ι → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun i ↦ (B i).1))
    (hU : (⋃ i, (B i).1) ∈ ℬ) : μ ⟨⋃ i, (B i).1, hU⟩ ≤ ∑' i, μ (B i) := by
  obtain ⟨B', hdisj', hEq, hsum⟩ := exists_nat_reindexing hℬ B hdisj μ μ.map_empty
  have hs := μ.subadd B' hdisj' (hEq ▸ hU)
  have hsub : (⟨⋃ i, (B i).1, hU⟩ : { s : Set X // s ∈ ℬ }) =
      ⟨⋃ n, (B' n).1, hEq ▸ hU⟩ := Subtype.ext hEq.symm
  rw [hsub, ← hsum]; exact hs

/-- The supremum formula `μ̄(B) = sup { ∑_n μ(B_n) | ⋃̇_n B_n ⊆ B }`. -/
noncomputable def bar (μ : OuterPremeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) : ℝ≥0∞ :=
  ⨆ (f : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (f n).1))
    (_ : (⋃ n, (f n).1) ⊆ B.1), ∑' n, μ (f n)

lemma bar_def (μ : OuterPremeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) :
    μ.bar B = ⨆ (f : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (f n).1))
      (_ : (⋃ n, (f n).1) ⊆ B.1), ∑' n, μ (f n) := by rfl

/-- Restrict an outer premeasure from a larger set algebra `𝒞` to `ℬ ⊆ 𝒞`. -/
def restrict {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (h : ℬ ⊆ 𝒞) (μ : OuterPremeasure X h𝒞) : OuterPremeasure X hℬ where
  toFun B := μ ⟨B.1, h B.2⟩
  mono _ _ hAB := μ.mono hAB
  map_empty := μ.map_empty
  subadd B hdisj hU := μ.subadd (fun n ↦ ⟨(B n).1, h (B n).2⟩) hdisj (h hU)

@[simp] lemma restrict_apply {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (h : ℬ ⊆ 𝒞) (μ : OuterPremeasure X h𝒞) (B : { s : Set X // s ∈ ℬ }) :
    μ.restrict (hℬ := hℬ) h B = μ ⟨B.1, h B.2⟩ := by rfl

instance instOrderBot : OrderBot (OuterPremeasure X hℬ) where
  bot := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, rfl, fun _ _ _ ↦ by simp⟩
  bot_le _ _ := zero_le

noncomputable instance instOrderTop : OrderTop (OuterPremeasure X hℬ) where
  top := (⊤ : Premeasure X hℬ).toOuterPremeasure
  le_top μ B := by
    classical
    change μ B ≤ if B.1 = ∅ then 0 else ⊤
    split_ifs with h
    · have hB : B = ⟨∅, hℬ.empty_mem⟩ := Subtype.ext h
      rw [hB]
      exact le_of_eq μ.map_empty
    · exact le_top

end OuterPremeasure

namespace InnerPremeasure

variable {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}

instance instFunLike : FunLike (InnerPremeasure X hℬ) { B : Set X // B ∈ ℬ } ℝ≥0∞ where
  coe := toFun
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

@[ext] lemma ext {μ₁ μ₂ : InnerPremeasure X hℬ} (h : ∀ B, μ₁ B = μ₂ B) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

instance instPartialOrder : PartialOrder (InnerPremeasure X hℬ) where
  le μ₁ μ₂ := ∀ B, μ₁ B ≤ μ₂ B
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ B := (h₁ B).trans (h₂ B)
  le_antisymm _ _ h₁ h₂ := ext fun B ↦ le_antisymm (h₁ B) (h₂ B)

lemma le_iff {μ₁ μ₂ : InnerPremeasure X hℬ} : μ₁ ≤ μ₂ ↔ ∀ B, μ₁ B ≤ μ₂ B := by rfl

/-- Countable superadditivity of an inner premeasure over any countable index type. -/
lemma superadd_countable (μ : InnerPremeasure X hℬ) {ι : Type*} [Countable ι]
    (B : ι → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun i ↦ (B i).1))
    (hU : (⋃ i, (B i).1) ∈ ℬ) : ∑' i, μ (B i) ≤ μ ⟨⋃ i, (B i).1, hU⟩ := by
  obtain ⟨B', hdisj', hEq, hsum⟩ := exists_nat_reindexing hℬ B hdisj μ μ.map_empty
  have hs := μ.superadd B' hdisj' (hEq ▸ hU)
  have hsub : (⟨⋃ i, (B i).1, hU⟩ : { s : Set X // s ∈ ℬ }) =
      ⟨⋃ n, (B' n).1, hEq ▸ hU⟩ := Subtype.ext hEq.symm
  rw [hsub, ← hsum]; exact hs

/-- The infimum formula `μ̲(B) = inf { ∑_n μ(B_n) | B ⊆ ⋃̇_n B_n }`. -/
noncomputable def under (μ : InnerPremeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) : ℝ≥0∞ :=
  ⨅ (f : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (f n).1))
    (_ : B.1 ⊆ ⋃ n, (f n).1), ∑' n, μ (f n)

lemma under_def (μ : InnerPremeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) :
    μ.under B = ⨅ (f : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (f n).1))
      (_ : B.1 ⊆ ⋃ n, (f n).1), ∑' n, μ (f n) := by rfl

instance instOrderBot : OrderBot (InnerPremeasure X hℬ) where
  bot := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, rfl, fun _ _ _ ↦ by simp⟩
  bot_le _ _ := zero_le

noncomputable instance instOrderTop : OrderTop (InnerPremeasure X hℬ) where
  top := (⊤ : Premeasure X hℬ).toInnerPremeasure
  le_top μ B := by
    classical
    change μ B ≤ if B.1 = ∅ then 0 else ⊤
    split_ifs with h
    · have hB : B = ⟨∅, hℬ.empty_mem⟩ := Subtype.ext h
      rw [hB]
      exact le_of_eq μ.map_empty
    · exact le_top

end InnerPremeasure

namespace Premeasure

variable {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}

@[simp] lemma toOuterPremeasure_apply (μ : Premeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) :
    μ.toOuterPremeasure B = μ B := by rfl

@[simp] lemma toInnerPremeasure_apply (μ : Premeasure X hℬ) (B : { s : Set X // s ∈ ℬ }) :
    μ.toInnerPremeasure B = μ B := by rfl

/-- Monotone inclusion `M(X, ℬ) → M_≤(X, ℬ)`. -/
def toOuterOrderHom : Premeasure X hℬ →o OuterPremeasure X hℬ := ⟨toOuterPremeasure, fun _ _ h ↦ h⟩

/-- Monotone inclusion `M(X, ℬ) → M_≥(X, ℬ)`. -/
def toInnerOrderHom : Premeasure X hℬ →o InnerPremeasure X hℬ := ⟨toInnerPremeasure, fun _ _ h ↦ h⟩

end Premeasure

/-! ### Section 4: Directed Joins of Infinite Sums in `ℝ≥0∞` -/

/-- Infinite sums in `ℝ≥0∞` commute with nonempty directed suprema. -/
lemma tsum_sSup_of_directedOn {α : Type*} {S : Set (α → ℝ≥0∞)}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ∑' a : α, (sSup S) a = ⨆ p ∈ S, ∑' a : α, p a := by
  classical
  have : Nonempty S := hne.to_subtype
  have hfin : ∀ t : Finset α, ∑ a ∈ t, (⨆ p : S, p.1 a) = ⨆ p : S, ∑ a ∈ t, p.1 a := by
    intro t; induction t using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ENNReal.iSup_add_iSup]
      · exact iSup_congr fun p ↦ (Finset.sum_insert ha).symm
      · intro p q
        obtain ⟨r, hr, hpr, hqr⟩ := hdir p.1 p.2 q.1 q.2
        exact ⟨⟨r, hr⟩, add_le_add (hpr a) (Finset.sum_le_sum fun x _ ↦ hqr x)⟩
  have hpt : ∀ a : α, (sSup S) a = ⨆ p : S, p.1 a := fun a ↦ by rw [sSup_apply]
  simp_rw [hpt, tsum_eq_iSup_sum]
  calc ⨆ t : Finset α, ∑ a ∈ t, (⨆ p : S, p.1 a)
      = ⨆ t : Finset α, ⨆ p : S, ∑ a ∈ t, p.1 a := iSup_congr hfin
    _ = ⨆ p : S, ⨆ t : Finset α, ∑ a ∈ t, p.1 a := iSup_comm
    _ = ⨆ p ∈ S, ⨆ t : Finset α, ∑ a ∈ t, p a := by rw [iSup_subtype']

/-! ### Section 5: Section 6.1 — Total Representation of Premeasures -/

/-- The strict 2-functor `F_ℬ : PreMble_c → Pos` sending `A` to `PreMble(X, A)`. -/
@[expose] def totalF (X : PremeasurableSpace.{u}) :
    StrictPosetFunctor.{u, u, u + 1, u} CountablePreMble.{u} where
  obj A := PremeasurableHom X A.toPremeasurableSpace
  instPartialOrder _ := inferInstance
  map f := ⟨fun x ↦ x.comp f, fun _ _ h ↦ by cases h; rfl⟩
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl
  map₂ η _ := by cases leOfHom η; rfl

@[simp] lemma totalF_map_apply (X : PremeasurableSpace.{u}) {A B : CountablePreMble.{u}}
    (f : A ⟶ B) (x : (totalF X).obj A) : (totalF X).map f x = x.comp f := by rfl

@[instance_reducible]
instance (priority := low) instFunLikeTotalF {X : PremeasurableSpace.{u}}
    {A : CountablePreMble.{u}} :
    FunLike ((totalF X).obj A) X.carrier A.carrier :=
  PremeasurableHom.instFunLike

/-- The strict 2-functor `G : PreMble_c → Pos` sending `A` to `A → [0, ∞]`. -/
@[expose] noncomputable def totalG :
    StrictPosetFunctor.{u, u, u + 1, u} CountablePreMble.{u} where
  obj A := A.carrier → ℝ≥0∞
  instPartialOrder _ := inferInstance
  map f := ⟨fun p b ↦ ∑' a : { a : _ // f a = b }, p a.1,
    fun _ _ h b ↦ tsum_le_tsum fun a ↦ h a.1⟩
  map_id A := by
    ext p a
    change ∑' x : { x : A.carrier // x = a }, p x.1 = p a
    exact tsum_eq_single (⟨a, rfl⟩ : { x : A.carrier // x = a }) fun ⟨x, hx'⟩ hx ↦ by
      cases hx'; exact (hx rfl).elim
  map_comp {A B D} f g := by
    ext p d
    change ∑' a : { a : A.carrier // g (f a) = d }, p a.1 =
      ∑' b : { b : B.carrier // g b = d }, ∑' a : { a : A.carrier // f a = b.1 }, p a.1
    let T := Σ b : { b : B.carrier // g b = d }, { a : A.carrier // f a = b.1 }
    let e : { a : A.carrier // g (f a) = d } ≃ T :=
      ⟨fun a ↦ ⟨⟨f a.1, a.2⟩, ⟨a.1, rfl⟩⟩, fun s ↦ ⟨s.2.1, (congrArg g s.2.2).trans s.1.2⟩,
       fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, hab⟩⟩ ↦ by cases hab; rfl⟩
    exact (Equiv.tsum_eq e (fun s : T ↦ p s.2.1)).trans (tsum_sigma' (fun s : T ↦ p s.2.1))
  map₂ η _ := by cases leOfHom η; rfl

@[simp] lemma totalG_map_apply {A B : CountablePreMble.{u}} (f : A ⟶ B) (p : totalG.obj A)
    (b : B.carrier) : totalG.map f p b = ∑' a : { a : A.carrier // f a = b }, p a.1 := by rfl

@[instance_reducible]
noncomputable instance instCompleteLatticeTotalG (A : CountablePreMble.{u}) :
    CompleteLattice (totalG.obj A) :=
  inferInstanceAs (CompleteLattice (A.carrier → ℝ≥0∞))

/-- Proposition 6.1: Every premeasure `μ` induces a strict transformation `τ^μ : F_ℬ → G`. -/
noncomputable def Premeasure.toTotalStrictTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : Premeasure X hℬ) :
    StrictPosetTrans (totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor totalG where
  app A :=
    { obj := fun x a ↦ μ ⟨x.toFun ⁻¹' {a}, x.preimage_mem (A.singleton_mem a)⟩
      map := fun {x y} h ↦ homOfLE (by
        have heq : (x : PremeasurableHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace) = y :=
          leOfHom (X := PremeasurableHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace) h
        cases heq
        exact le_rfl)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  strict {A B} f x := by
    let x' : PremeasurableHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    funext b
    change ∑' a : { a : A.carrier // f a = b },
      μ ⟨x'.toFun ⁻¹' {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩ =
      μ ⟨(x'.comp f).toFun ⁻¹' {b}, (x'.comp f).preimage_mem (B.singleton_mem b)⟩
    have hdisj : Pairwise (Disjoint on fun a : { a : A.carrier // f a = b } ↦
        x'.toFun ⁻¹' {a.1}) := by
      intro a₁ a₂ hne
      change Disjoint (x'.toFun ⁻¹' {a₁.1}) (x'.toFun ⁻¹' {a₂.1})
      rw [Set.disjoint_left]; intro u hu₁ hu₂
      exact hne (Subtype.ext ((hu₁ : x' u = a₁.1).symm.trans hu₂))
    have hU : (⋃ a : { a : A.carrier // f a = b }, x'.toFun ⁻¹' {a.1}) =
        (x'.comp f).toFun ⁻¹' {b} := by
      ext u; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨a, ha⟩, hua⟩ ↦ ?_, fun hu ↦ ⟨⟨x' u, hu⟩, rfl⟩⟩
      change f (x'.toFun u) = b
      rw [hua]; exact ha
    symm
    have hm := μ.m_iUnion_countable
      (fun a : { a : A.carrier // f a = b } ↦
        ⟨x'.toFun ⁻¹' {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩)
      hdisj (hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b))
    convert hm using 2; exact Subtype.ext hU.symm

@[simp] lemma Premeasure.toTotalStrictTrans_app_obj {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : Premeasure X hℬ)
    (A : CountablePreMble.{u}) (x : (totalF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    ((μ.toTotalStrictTrans.app A).obj x) a =
      μ ⟨x.toFun ⁻¹' {a}, x.preimage_mem (A.singleton_mem a)⟩ := by rfl

private abbrev twoTotalObj : CountablePreMble.{u} :=
  CountablePreMble.ofCofinite (ULift.{u} (Fin 2))
private abbrev oneTotalObj : CountablePreMble.{u} :=
  CountablePreMble.ofCofinite (ULift.{u} PUnit)
private abbrev natTotalObj : CountablePreMble.{u} :=
  CountablePreMble.ofCofinite (ULift.{u} ℕ)

private lemma preimage_fin2_mem {X : Type u} {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (g : X → ULift.{u} (Fin 2)) (h1 : g ⁻¹' {⟨1⟩} ∈ ℬ) {S : Set (ULift.{u} (Fin 2))} :
    g ⁻¹' S ∈ ℬ := by
  by_cases h0 : (⟨0⟩ : ULift.{u} (Fin 2)) ∈ S <;> by_cases h1S : (⟨1⟩ : ULift.{u} (Fin 2)) ∈ S
  · have : S = Set.univ := by ext ⟨i⟩; fin_cases i <;> simp [h0, h1S]
    simpa [this] using hℬ.univ_mem
  · have : g ⁻¹' S = (g ⁻¹' {⟨1⟩})ᶜ := by
      ext x; rcases hx : g x with ⟨i⟩; fin_cases i <;> simp [hx, h0, h1S]
    rw [this]; exact hℬ.compl_mem h1
  · have : g ⁻¹' S = g ⁻¹' {⟨1⟩} := by
      ext x; rcases hx : g x with ⟨i⟩; fin_cases i <;> simp [hx, h0, h1S]
    rwa [this]
  · have : S = ∅ := by ext ⟨i⟩; fin_cases i <;> simp [h0, h1S]
    simpa [this] using hℬ.empty_mem

private noncomputable def totalIndicatorHom {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (B : { s : Set X // s ∈ ℬ }) :
    PremeasurableHom ⟨X, ℬ, hℬ⟩ twoTotalObj.toPremeasurableSpace :=
  let g : X → ULift.{u} (Fin 2) := fun x ↦ by classical exact if x ∈ B.1 then ⟨1⟩ else ⟨0⟩
  ⟨g, fun _ ↦ by
    classical
    refine preimage_fin2_mem hℬ g ?_
    have : g ⁻¹' {⟨1⟩} = B.1 := by ext x; by_cases hx : x ∈ B.1 <;> simp [g, hx]
    rw [this]; exact B.2⟩

private lemma totalIndicatorHom_preimage {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (B : { s : Set X // s ∈ ℬ }) :
    (totalIndicatorHom (hℬ := hℬ) B).toFun ⁻¹' {⟨1⟩} = B.1 := by
  classical
  ext x
  change (if x ∈ B.1 then (⟨1⟩ : ULift.{u} (Fin 2)) else ⟨0⟩) = ⟨1⟩ ↔ x ∈ B.1
  by_cases hx : x ∈ B.1 <;> simp [hx]

/-- Theorem 6.2: Order isomorphism `M(X, ℬ) ≃o [F_ℬ, G]_s` on `PreMble_c`. -/
noncomputable def premeasureOrderIsoTotal (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    Premeasure X hℬ ≃o StrictPosetTrans (totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor totalG where
  toFun := Premeasure.toTotalStrictTrans
  invFun τ :=
    { toFun := fun B ↦ ((τ.app twoTotalObj).obj (totalIndicatorHom B)) ⟨1⟩
      map_empty := by
        let t : oneTotalObj.{u} ⟶ twoTotalObj.{u} :=
          ⟨fun _ ↦ ⟨0⟩, fun _ ↦ Or.inl (Set.toFinite _)⟩
        let fOne : X → oneTotalObj.{u}.carrier := fun _ ↦ ⟨PUnit.unit⟩
        let cX : PremeasurableHom ⟨X, ℬ, hℬ⟩ oneTotalObj.toPremeasurableSpace :=
          ⟨fOne, fun {S} _ ↦ by
            by_cases h : (⟨PUnit.unit⟩ : oneTotalObj.{u}.carrier) ∈ S
            · have hpre : fOne ⁻¹' S = Set.univ := by ext; exact iff_true_intro h
              rw [hpre]; exact hℬ.univ_mem
            · have hpre : fOne ⁻¹' S = ∅ := by ext; exact iff_false_intro h
              rw [hpre]; exact hℬ.empty_mem⟩
        have hcomp : (((totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map t).toFunctor.obj cX) =
            totalIndicatorHom (hℬ := hℬ) ⟨∅, hℬ.empty_mem⟩ :=
          PremeasurableHom.ext fun x ↦ by
            change (⟨0⟩ : ULift.{u} (Fin 2)) =
              @ite _ (x ∈ (∅ : Set X)) (Classical.propDecidable _) ⟨1⟩ ⟨0⟩
            simp
        have hst := congrFun (τ.strict t cX) ⟨1⟩
        rw [hcomp] at hst
        rw [← hst]
        change ∑' a : { a : ULift.{u} PUnit // t a = ⟨1⟩ }, ((τ.app oneTotalObj).obj cX) a.1 = 0
        have : IsEmpty { a : ULift.{u} PUnit // t a = ⟨1⟩ } :=
          ⟨fun a ↦ by have h : (⟨0⟩ : ULift.{u} (Fin 2)) = ⟨1⟩ := a.2; cases h⟩
        exact tsum_empty
      m_iUnion := fun B hdisj hU ↦ by
        classical
        let g : X → ULift.{u} ℕ :=
          fun x ↦ if h : ∃ n, x ∈ (B n).1 then ⟨h.choose + 1⟩ else ⟨0⟩
        have hg_sing : ∀ k : ULift.{u} ℕ, g ⁻¹' {k} ∈ ℬ := fun ⟨k⟩ ↦ by
          cases k with
          | zero =>
            have : g ⁻¹' {⟨0⟩} = (⋃ n, (B n).1)ᶜ := by
              ext x; by_cases hx : ∃ n, x ∈ (B n).1
              · simp [g, hx]
              · push Not at hx; simp [g, hx]
            rw [this]; exact hℬ.compl_mem hU
          | succ m =>
            have : g ⁻¹' {⟨m + 1⟩} = (B m).1 := by
              ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
              split_ifs with hx
              · refine ⟨fun hEq ↦ ?_, fun hxm ↦ ?_⟩
                · have hcm : hx.choose = m := by simpa using hEq
                  exact hcm ▸ hx.choose_spec
                · have hcm : hx.choose = m := by
                    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hx.choose_spec hxm
                  simp [hcm]
              · exact ⟨fun h0 ↦ (by cases h0), fun hxm ↦ False.elim (hx ⟨m, hxm⟩)⟩
            rw [this]; exact (B m).2
        let pNat : PremeasurableHom ⟨X, ℬ, hℬ⟩ natTotalObj.toPremeasurableSpace :=
          ⟨g, fun {S} hS ↦ by
            have hfin : ∀ T : Set (ULift.{u} ℕ), T.Finite → g ⁻¹' T ∈ ℬ := fun T hT ↦ by
              have : g ⁻¹' T = ⋃ k ∈ hT.toFinset, g ⁻¹' {k} := by
                ext x; simp [hT.mem_toFinset]
              rw [this]; exact hℬ.biUnion_mem hT.toFinset fun k _ ↦ hg_sing k
            exact hS.elim (hfin S) (fun h ↦ by
              let S' : Set (ULift.{u} ℕ) := S
              have hc := hℬ.compl_mem (hfin S'ᶜ h)
              change g ⁻¹' S' ∈ ℬ
              rwa [Set.preimage_compl, compl_compl] at hc)⟩
        let f0 : ULift.{u} ℕ → ULift.{u} (Fin 2) := fun k ↦ if k.down = 0 then ⟨0⟩ else ⟨1⟩
        let s0 : natTotalObj.{u} ⟶ twoTotalObj.{u} :=
          ⟨f0, fun _ ↦ preimage_fin2_mem (isSetAlgebra_cofiniteAlgebra _) f0 (by
            have : f0 ⁻¹' {⟨1⟩} = ({⟨0⟩} : Set (ULift.{u} ℕ))ᶜ := by
              ext ⟨k⟩; cases k <;> simp [f0]
            rw [this]; exact Or.inr (by simp))⟩
        let fn : ℕ → ULift.{u} ℕ → ULift.{u} (Fin 2) :=
          fun n k ↦ if k.down = n + 1 then ⟨1⟩ else ⟨0⟩
        let sn : ℕ → (natTotalObj.{u} ⟶ twoTotalObj.{u}) := fun n ↦
          ⟨fn n, fun _ ↦ preimage_fin2_mem (isSetAlgebra_cofiniteAlgebra _) (fn n) (by
            have : (fn n) ⁻¹' {⟨1⟩} = {⟨n + 1⟩} := by
              ext ⟨k⟩; by_cases hk : k = n + 1 <;> simp [fn, hk]
            rw [this]; exact Or.inl (Set.finite_singleton _))⟩
        have hs0 : (((totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map s0).toFunctor.obj pNat) =
            totalIndicatorHom (hℬ := hℬ) ⟨⋃ n, (B n).1, hU⟩ :=
          PremeasurableHom.ext fun x ↦ by
            change f0 (g x) = if x ∈ ⋃ n, (B n).1 then ⟨1⟩ else ⟨0⟩
            by_cases hx : ∃ n, x ∈ (B n).1
            · simp [g, f0, hx]
            · simp [g, f0, hx]
        have hsn : ∀ n,
            (((totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map (sn n)).toFunctor.obj pNat) =
            totalIndicatorHom (hℬ := hℬ) (B n) := fun n ↦
          PremeasurableHom.ext fun x ↦ by
            change fn n (g x) = if x ∈ (B n).1 then ⟨1⟩ else ⟨0⟩
            by_cases hx : ∃ m, x ∈ (B m).1
            · by_cases hxn : x ∈ (B n).1
              · have hcm : hx.choose = n := by
                  by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hx.choose_spec hxn
                simp [g, fn, hx, hxn, hcm]
              · have hcm : hx.choose ≠ n := fun h ↦ hxn (h ▸ hx.choose_spec)
                simp [g, fn, hx, hxn, hcm]
            · have hxn : x ∉ (B n).1 := fun h ↦ hx ⟨n, h⟩
              simp [g, fn, hx, hxn]
        have hU_eq : ((τ.app twoTotalObj).obj (totalIndicatorHom ⟨⋃ n, (B n).1, hU⟩)) ⟨1⟩ =
            ∑' n : ℕ, ((τ.app natTotalObj).obj pNat) ⟨n + 1⟩ := by
          have hst := congrFun (τ.strict s0 pNat) ⟨1⟩
          rw [hs0] at hst
          rw [← hst]
          change ∑' k : { k : ULift.{u} ℕ // s0 k = ⟨1⟩ }, ((τ.app natTotalObj).obj pNat) k.1 = _
          let e : ℕ ≃ { k : ULift.{u} ℕ // s0 k = ⟨1⟩ } :=
            ⟨fun n ↦ ⟨⟨n + 1⟩, by change f0 ⟨n + 1⟩ = ⟨1⟩; simp [f0]⟩, fun k ↦ k.1.down - 1,
             fun _ ↦ rfl, fun ⟨⟨k⟩, hk⟩ ↦ by
               cases k with
               | zero => change f0 ⟨0⟩ = ⟨1⟩ at hk; simp [f0] at hk
               | succ _ => rfl⟩
          exact (Equiv.tsum_eq e (fun k ↦ ((τ.app natTotalObj).obj pNat) k.1)).symm
        have hBn_eq : ∀ n, ((τ.app twoTotalObj).obj (totalIndicatorHom (B n))) ⟨1⟩ =
            ((τ.app natTotalObj).obj pNat) ⟨n + 1⟩ := fun n ↦ by
          have hst := congrFun (τ.strict (sn n) pNat) ⟨1⟩
          rw [hsn n] at hst
          rw [← hst]
          change ∑' k : { k : ULift.{u} ℕ // sn n k = ⟨1⟩ }, ((τ.app natTotalObj).obj pNat) k.1 = _
          exact tsum_eq_single
            (⟨⟨n + 1⟩, by change fn n ⟨n + 1⟩ = (⟨1⟩ : ULift.{u} (Fin 2)); simp [fn]⟩ :
              { k : ULift.{u} ℕ // sn n k = ⟨1⟩ })
            fun ⟨⟨k⟩, hk⟩ hne ↦ by
              exfalso; apply hne; apply Subtype.ext; by_contra hne'
              have hkn : k ≠ n + 1 := fun h ↦ hne' (by simp [h])
              change fn n ⟨k⟩ = (⟨1⟩ : ULift.{u} (Fin 2)) at hk
              simp [fn, hkn] at hk
        rw [hU_eq]; exact tsum_congr fun n ↦ (hBn_eq n).symm }
  left_inv μ := by
    ext B; change μ ⟨(totalIndicatorHom (hℬ := hℬ) B).toFun ⁻¹' {⟨1⟩}, _⟩ = μ B
    congr 1; exact Subtype.ext (totalIndicatorHom_preimage B)
  right_inv τ := by
    apply StrictPosetTrans.ext; intro A x; funext a₀; classical
    let x' : PremeasurableHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    let fa : A.carrier → ULift.{u} (Fin 2) := fun a ↦ if a = a₀ then ⟨1⟩ else ⟨0⟩
    let sa : A ⟶ twoTotalObj.{u} :=
      ⟨fa, fun _ ↦ preimage_fin2_mem A.isSetAlgebra fa (by
        have : fa ⁻¹' {⟨1⟩} = {a₀} := by ext a; by_cases ha : a = a₀ <;> simp [fa, ha]
        rw [this]; exact A.singleton_mem a₀)⟩
    have hcomp : (((totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map sa).toFunctor.obj x) =
        totalIndicatorHom (hℬ := hℬ) ⟨x'.toFun ⁻¹' {a₀}, x'.preimage_mem (A.singleton_mem a₀)⟩ :=
      PremeasurableHom.ext fun _ ↦ rfl
    have hst := congrFun (τ.strict sa x) ⟨1⟩
    rw [hcomp] at hst
    change ((τ.app twoTotalObj).obj
      (totalIndicatorHom ⟨x'.toFun ⁻¹' {a₀}, x'.preimage_mem (A.singleton_mem a₀)⟩)) ⟨1⟩ =
      ((τ.app A).obj x) a₀
    rw [← hst]
    change ∑' a : { a : A.carrier // sa a = ⟨1⟩ }, ((τ.app A).obj x) a.1 = _
    exact tsum_eq_single
      (⟨a₀, by change fa a₀ = (⟨1⟩ : ULift.{u} (Fin 2)); simp [fa]⟩ :
        { a : A.carrier // sa a = ⟨1⟩ })
      fun ⟨a, ha⟩ hne ↦ by
        exfalso; apply hne; apply Subtype.ext; by_contra hne'
        change fa a = (⟨1⟩ : ULift.{u} (Fin 2)) at ha
        simp [fa, hne'] at ha
  map_rel_iff' {μ₁ μ₂} := by
    refine ⟨fun h B ↦ ?_, fun h A x a ↦ h ⟨x.toFun ⁻¹' {a}, x.preimage_mem (A.singleton_mem a)⟩⟩
    have h1 := h twoTotalObj (totalIndicatorHom B) ⟨1⟩
    change μ₁ ⟨(totalIndicatorHom (hℬ := hℬ) B).toFun ⁻¹' {⟨1⟩}, _⟩ ≤
      μ₂ ⟨(totalIndicatorHom (hℬ := hℬ) B).toFun ⁻¹' {⟨1⟩}, _⟩ at h1
    have hsub : (⟨(totalIndicatorHom (hℬ := hℬ) B).toFun ⁻¹' {⟨1⟩},
        (totalIndicatorHom (hℬ := hℬ) B).preimage_mem (twoTotalObj.singleton_mem ⟨1⟩)⟩ :
        { s : Set X // s ∈ ℬ }) = B := Subtype.ext (totalIndicatorHom_preimage B)
    simpa [hsub] using h1

/-! ### Section 6: Lemma 6.3 (Repaired) and Proposition 6.4 -/

/-- Equivalence between `WalkingCospan` and `WidePullbackShape Bool`, used to obtain binary
pullbacks from finite wide pullbacks. -/
def walkingCospanEquivWidePullbackBool : WalkingCospan ≌ WidePullbackShape Bool :=
  WidePullbackShape.equivalenceOfEquiv Bool
    ⟨fun | .left => true | .right => false,
     fun | true => .left | false => .right,
     fun | .left => rfl | .right => rfl,
     fun | true => rfl | false => rfl⟩

section TotalWidePullbacks

variable {I : Type} [Finite I]

/-- Explicit finite wide pullback object in `CountablePreMble`, equipped with the set algebra
generated by preimages along the projections. -/
@[expose] def totalWidePullbackObj (A : CountablePreMble.{u}) (C : I → CountablePreMble.{u})
    (f : ∀ i : I, C i ⟶ A) : CountablePreMble.{u} :=
  let carrier := { p : A.carrier × (∀ i : I, (C i).carrier) // ∀ i, f i (p.2 i) = p.1 }
  let gens : Set (Set carrier) :=
    { s | ∃ t ∈ A.sets, s = (fun p : carrier ↦ p.1.1) ⁻¹' t } ∪
      ⋃ i : I, { s | ∃ t ∈ (C i).sets, s = (fun p : carrier ↦ p.1.2 i) ⁻¹' t }
  { carrier := carrier
    sets := MeasureTheory.generateSetAlgebra gens
    isSetAlgebra := MeasureTheory.isSetAlgebra_generateSetAlgebra
    countable := by
      have : Countable (∀ i : I, (C i).carrier) := by
        obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
        have : Countable (∀ k : Fin n, (C (e.symm k)).carrier) := inferInstance
        exact Countable.of_equiv _ (Equiv.piCongrLeft' (fun i ↦ (C i).carrier) e).symm
      infer_instance
    singleton_mem := fun p ↦ by
      classical
      have : Fintype I := Fintype.ofFinite I
      have hsing : ({p} : Set carrier) =
          ((fun q : carrier ↦ q.1.1) ⁻¹' {p.1.1}) ∩
            ⋂ i ∈ (Finset.univ : Finset I), (fun q : carrier ↦ q.1.2 i) ⁻¹' {p.1.2 i} := by
        ext q; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_iInter, Finset.mem_univ, forall_true_left]
        exact ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩,
          fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 (funext h2))⟩
      rw [hsing]
      refine MeasureTheory.isSetAlgebra_generateSetAlgebra.inter_mem
        (MeasureTheory.self_subset_generateSetAlgebra (Or.inl ⟨{p.1.1}, A.singleton_mem _, rfl⟩))
        (MeasureTheory.isSetAlgebra_generateSetAlgebra.biInter_mem Finset.univ fun i _ ↦ ?_)
      exact MeasureTheory.self_subset_generateSetAlgebra
        (Or.inr (Set.mem_iUnion.mpr ⟨i, {p.1.2 i}, (C i).singleton_mem _, rfl⟩)) }

/-- Construct a point of `totalWidePullbackObj A C f` from compatible coordinates. -/
def totalWidePullbackMk {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}}
    {f : ∀ i : I, C i ⟶ A} (a : A.carrier) (c : ∀ i : I, (C i).carrier)
    (h : ∀ i, f i (c i) = a) : (totalWidePullbackObj A C f).carrier :=
  ⟨(a, c), h⟩

/-- Base projection `totalWidePullbackObj A C f ⟶ A` of the wide pullback cone. -/
def totalWidePullbackBase (A : CountablePreMble.{u}) (C : I → CountablePreMble.{u})
    (f : ∀ i : I, C i ⟶ A) : totalWidePullbackObj A C f ⟶ A :=
  ⟨fun p ↦ p.1.1, fun hs ↦ MeasureTheory.self_subset_generateSetAlgebra (Or.inl ⟨_, hs, rfl⟩)⟩

/-- Component projection `totalWidePullbackObj A C f ⟶ C i` of the wide pullback cone. -/
def totalWidePullbackPi (A : CountablePreMble.{u}) (C : I → CountablePreMble.{u})
    (f : ∀ i : I, C i ⟶ A) (i : I) : totalWidePullbackObj A C f ⟶ C i :=
  ⟨fun p ↦ p.1.2 i, fun hs ↦
    MeasureTheory.self_subset_generateSetAlgebra (Or.inr (Set.mem_iUnion.mpr ⟨i, _, hs, rfl⟩))⟩

@[simp] lemma totalWidePullbackBase_mk {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}}
    {f : ∀ i : I, C i ⟶ A} (a : A.carrier) (c : ∀ i : I, (C i).carrier)
    (h : ∀ i, f i (c i) = a) :
    totalWidePullbackBase A C f (totalWidePullbackMk a c h) = a := by rfl

@[simp] lemma totalWidePullbackPi_mk {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}}
    {f : ∀ i : I, C i ⟶ A} (a : A.carrier) (c : ∀ i : I, (C i).carrier)
    (h : ∀ i, f i (c i) = a) (i : I) :
    totalWidePullbackPi A C f i (totalWidePullbackMk a c h) = c i := by rfl

/-- Compatibility of the projections on every point of `totalWidePullbackObj`. -/
lemma totalWidePullback_cond {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}}
    {f : ∀ i : I, C i ⟶ A} (q : (totalWidePullbackObj A C f).carrier) (i : I) :
    f i (totalWidePullbackPi A C f i q) = totalWidePullbackBase A C f q :=
  q.2 i

/-- Extensionality for points of `totalWidePullbackObj`. -/
lemma totalWidePullback_ext {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}}
    {f : ∀ i : I, C i ⟶ A} {q₁ q₂ : (totalWidePullbackObj A C f).carrier}
    (hb : totalWidePullbackBase A C f q₁ = totalWidePullbackBase A C f q₂)
    (hp : ∀ i, totalWidePullbackPi A C f i q₁ = totalWidePullbackPi A C f i q₂) :
    q₁ = q₂ :=
  Subtype.ext (Prod.ext hb (funext hp))

private def totalWidePullbackCone (A : CountablePreMble.{u}) (C : I → CountablePreMble.{u})
    (f : ∀ i : I, C i ⟶ A) : WidePullbackCone f :=
  WidePullbackCone.mk (totalWidePullbackBase A C f) (totalWidePullbackPi A C f)
    fun i ↦ PremeasurableHom.ext fun p ↦ p.2 i

/-- Universal lift into `totalWidePullbackObj` from any premeasurable space `W`. -/
def totalWidePullbackLiftPreMble {A : CountablePreMble.{u}}
    {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PremeasurableSpace.{u}}
    (b : W ⟶ A.toPremeasurableSpace) (g : ∀ i : I, W ⟶ (C i).toPremeasurableSpace)
    (w : ∀ i, g i ≫ f i = b) : W ⟶ (totalWidePullbackObj A C f).toPremeasurableSpace :=
  let h : W.carrier → (totalWidePullbackObj A C f).carrier :=
    fun x ↦ ⟨(b x, fun i ↦ g i x), fun i ↦ congrFun (congrArg DFunLike.coe (w i)) x⟩
  ⟨h, fun {s} hs ↦ by
    have halg : MeasureTheory.IsSetAlgebra { u | h ⁻¹' u ∈ W.sets } :=
      ⟨by simpa using W.isSetAlgebra.empty_mem,
       fun _ hu ↦ by simpa [Set.preimage_compl] using W.isSetAlgebra.compl_mem hu,
       fun _ _ hu hv ↦ by simpa [Set.preimage_union] using W.isSetAlgebra.union_mem hu hv⟩
    refine halg.generateSetAlgebra_subset ?_ hs
    rintro u (⟨t, ht, rfl⟩ | hu)
    · exact b.preimage_mem ht
    · obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hu; exact (g i).preimage_mem ht⟩

@[simp] lemma totalWidePullbackLiftPreMble_base_apply {A : CountablePreMble.{u}}
    {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PremeasurableSpace.{u}}
    (b : W ⟶ A.toPremeasurableSpace) (g : ∀ i : I, W ⟶ (C i).toPremeasurableSpace)
    (w : ∀ i, g i ≫ f i = b) (x : W.carrier) :
    totalWidePullbackBase A C f (totalWidePullbackLiftPreMble b g w x) = b x := by rfl

@[simp] lemma totalWidePullbackLiftPreMble_pi_apply {A : CountablePreMble.{u}}
    {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PremeasurableSpace.{u}}
    (b : W ⟶ A.toPremeasurableSpace) (g : ∀ i : I, W ⟶ (C i).toPremeasurableSpace)
    (w : ∀ i, g i ≫ f i = b) (i : I) (x : W.carrier) :
    totalWidePullbackPi A C f i (totalWidePullbackLiftPreMble b g w x) = g i x := by rfl

@[simp] lemma totalWidePullbackLiftPreMble_comp_base {A : CountablePreMble.{u}}
    {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PremeasurableSpace.{u}}
    (b : W ⟶ A.toPremeasurableSpace) (g : ∀ i : I, W ⟶ (C i).toPremeasurableSpace)
    (w : ∀ i, g i ≫ f i = b) :
    (totalWidePullbackLiftPreMble b g w).comp (totalWidePullbackBase A C f) = b :=
  PremeasurableHom.ext fun x ↦ totalWidePullbackLiftPreMble_base_apply b g w x

@[simp] lemma totalWidePullbackLiftPreMble_comp_pi {A : CountablePreMble.{u}}
    {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PremeasurableSpace.{u}}
    (b : W ⟶ A.toPremeasurableSpace) (g : ∀ i : I, W ⟶ (C i).toPremeasurableSpace)
    (w : ∀ i, g i ≫ f i = b) (i : I) :
    (totalWidePullbackLiftPreMble b g w).comp (totalWidePullbackPi A C f i) = g i :=
  PremeasurableHom.ext fun x ↦ totalWidePullbackLiftPreMble_pi_apply b g w i x

private def totalWidePullbackIsLimitPreMble (A : CountablePreMble.{u})
    (C : I → CountablePreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    IsLimit (CountablePreMble.forget.mapCone (totalWidePullbackCone A C f)) :=
  IsLimit.mk
    (fun s ↦ totalWidePullbackLiftPreMble (f := f) (s.π.app none) (fun i ↦ s.π.app (some i))
      (fun i ↦ s.w (.term i)))
    (fun _ j ↦ match j with
      | none => PremeasurableHom.ext fun _ ↦ rfl
      | some _ => PremeasurableHom.ext fun _ ↦ rfl)
    fun _ _ hm ↦ PremeasurableHom.ext fun x ↦ Subtype.ext
      (Prod.ext (congrFun (congrArg PremeasurableHom.toFun (hm none)) x)
        (funext fun i ↦ congrFun (congrArg PremeasurableHom.toFun (hm (some i))) x))

private def totalWidePullbackIsLimit (A : CountablePreMble.{u})
    (C : I → CountablePreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    IsLimit (totalWidePullbackCone A C f) :=
  WidePullbackCone.IsLimit.mk _
    (fun s ↦ totalWidePullbackLiftPreMble (f := f) s.base s.π s.condition)
    (fun _ ↦ PremeasurableHom.ext fun _ ↦ rfl) (fun _ _ ↦ PremeasurableHom.ext fun _ ↦ rfl)
    fun _ _ hbase hpi ↦ PremeasurableHom.ext fun x ↦ Subtype.ext
      (Prod.ext (congrFun (congrArg DFunLike.coe hbase) x)
        (funext fun i ↦ congrFun (congrArg DFunLike.coe (hpi i)) x))

private instance hasLimitsOfShape_total_type0 :
    HasLimitsOfShape (WidePullbackShape I) CountablePreMble.{u} where
  has_limit F := by
    have : HasLimit (WidePullbackShape.wideCospan (F.obj none) (fun i ↦ F.obj (some i))
        (fun i ↦ F.map (.term i))) :=
      ⟨⟨totalWidePullbackCone _ _ _, totalWidePullbackIsLimit _ _ _⟩⟩
    exact hasLimit_of_iso (WidePullbackShape.diagramIsoWideCospan F).symm

private instance preservesLimitsOfShape_total_type0 :
    PreservesLimitsOfShape (WidePullbackShape I) CountablePreMble.forget.{u} where
  preservesLimit {F} := by
    have : PreservesLimit (WidePullbackShape.wideCospan (F.obj none)
        (fun i ↦ F.obj (some i)) (fun i ↦ F.map (.term i))) CountablePreMble.forget.{u} :=
      preservesLimit_of_preserves_limit_cone (totalWidePullbackIsLimit _ _ _)
        (totalWidePullbackIsLimitPreMble _ _ _)
    exact preservesLimit_of_iso_diagram CountablePreMble.forget.{u}
      (WidePullbackShape.diagramIsoWideCospan F).symm

end TotalWidePullbacks

/-- Lemma 6.3 (repaired on `CountablePreMble`): `CountablePreMble` has all finite wide pullbacks.
-/
instance CountablePreMble.hasFiniteWidePullbacks (I : Type w) [Finite I] :
    HasLimitsOfShape (WidePullbackShape I) CountablePreMble.{u} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact hasLimitsOfShape_of_equivalence (WidePullbackShape.equivalenceOfEquiv (Fin n) e).symm

/-- Lemma 6.3 (repaired): `CountablePreMble` has all binary pullbacks. -/
instance CountablePreMble.hasPullbacks : HasPullbacks CountablePreMble.{u} :=
  hasLimitsOfShape_of_equivalence walkingCospanEquivWidePullbackBool.symm

/-- Lemma 6.3 (repaired): `CountablePreMble.forget` preserves all finite wide pullbacks. -/
instance CountablePreMble.forget_preservesFiniteWidePullbacks (I : Type w) [Finite I] :
    PreservesLimitsOfShape (WidePullbackShape I) CountablePreMble.forget.{u} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact preservesLimitsOfShape_of_equiv (WidePullbackShape.equivalenceOfEquiv (Fin n) e).symm
    CountablePreMble.forget.{u}

/-- Lemma 6.3 (repaired): `CountablePreMble.forget` preserves binary pullbacks. -/
instance CountablePreMble.forget_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan CountablePreMble.forget.{u} :=
  preservesLimitsOfShape_of_equiv walkingCospanEquivWidePullbackBool.symm
    CountablePreMble.forget.{u}

/-- `totalF X` preserves finite wide pullbacks on premeasurable maps. -/
lemma totalF_preservesWidePullback (X : PremeasurableSpace.{u}) {I : Type w} [Finite I]
    {A : CountablePreMble.{u}} {C : I → CountablePreMble.{u}} {f : ∀ i : I, C i ⟶ A}
    {c : WidePullbackCone f} (hc : IsLimit c)
    (x : (totalF X).obj A) (y : ∀ i : I, (totalF X).obj (C i))
    (hxy : ∀ i, (totalF X).map (f i) (y i) = x) :
    ∃! z : (totalF X).obj c.pt,
      (totalF X).map c.base z = x ∧ ∀ i, (totalF X).map (c.π i) z = y i := by
  have hc' := isLimitOfPreserves CountablePreMble.forget hc
  let s : Cone (WidePullbackShape.wideCospan A C f ⋙ CountablePreMble.forget) :=
    WidePullbackShape.mkCone (X := X) x y hxy
  refine ⟨hc'.lift s, ⟨hc'.fac s none, fun i ↦ hc'.fac s (some i)⟩, ?_⟩
  rintro z ⟨hzb, hzp⟩
  exact hc'.uniq s z fun j ↦ match j with | none => hzb | some i => hzp i

/-- Proposition 6.4: For every morphism `f` in `CountablePreMble`, `totalG.map f` preserves
`ℵ₀`-directed joins. -/
theorem totalG_preservesDirectedSup {A B : CountablePreMble.{u}} (f : A ⟶ B)
    (S : Set (totalG.obj A)) (hS : IsKappaDirected Cardinal.aleph0.{u} S) :
    totalG.map f (sSup S) = sSup (totalG.map f '' S) := by
  obtain ⟨hne, hdir⟩ := isKappaDirected_aleph0_iff.mp hS
  let S₀ : Set (A.carrier → ℝ≥0∞) := S
  let push : (A.carrier → ℝ≥0∞) → (B.carrier → ℝ≥0∞) :=
    fun p b ↦ ∑' a : { a : A.carrier // f a = b }, p a.1
  let T : Set (B.carrier → ℝ≥0∞) := push '' S₀
  change push (sSup S₀) = sSup T
  funext b
  rw [sSup_apply]
  let S' : Set ({ a : A.carrier // f a = b } → ℝ≥0∞) := (fun p a ↦ p a.1) '' S₀
  have hdir' : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
    exact ⟨fun a ↦ r a.1, ⟨r, hr, rfl⟩, fun a ↦ hpr a.1, fun a ↦ hqr a.1⟩
  have hSup : ∀ a : { a : A.carrier // f a = b }, (sSup S₀) a.1 = (sSup S') a := fun a ↦ by
    rw [sSup_apply, sSup_apply]
    exact le_antisymm
      (iSup_le fun ⟨p, hp⟩ ↦ le_iSup_of_le ⟨fun a ↦ p a.1, ⟨p, hp, rfl⟩⟩ le_rfl)
      (iSup_le fun ⟨_, ⟨p, hp, rfl⟩⟩ ↦ le_iSup_of_le ⟨p, hp⟩ le_rfl)
  calc ∑' a : { a : A.carrier // f a = b }, (sSup S₀) a.1
      = ∑' a : { a : A.carrier // f a = b }, (sSup S') a := tsum_congr hSup
    _ = ⨆ q ∈ S', ∑' a : { a : A.carrier // f a = b }, q a :=
        tsum_sSup_of_directedOn (hne.image _) hdir'
    _ = ⨆ p ∈ S₀, push p b := by rw [iSup_image]
    _ = ⨆ q ∈ T, q b := by rw [iSup_image]
    _ = ⨆ q : T, q.1 b := iSup_subtype'

end Papers.arxiv_2210_01720
