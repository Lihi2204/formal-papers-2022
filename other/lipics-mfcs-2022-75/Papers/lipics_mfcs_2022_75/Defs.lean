module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Finite.Range

/-!
# Core Definitions for Cohomological CSP and Structure Isomorphism

Core definitions for the presheaf-theoretic and cohomological framework of
Adam Ó Conghaile, *Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`), Sections 2–4.

## Main definitions

* `Papers.«lipics-mfcs-2022-75».SubsetsLE`: subsets of a type `A` of cardinality at most `k`
  (`A^{\le k}`).
* `Papers.«lipics-mfcs-2022-75».PartialHom` and `Papers.«lipics-mfcs-2022-75».PartialIso`:
  partial homomorphisms and partial isomorphisms between relational structures.
* `Papers.«lipics-mfcs-2022-75».homPresheaf`, `Papers.«lipics-mfcs-2022-75».isoPresheaf`,
  `Papers.«lipics-mfcs-2022-75».localHomPresheaf`, `Papers.«lipics-mfcs-2022-75».localIsoPresheaf`:
  the presheaves `ℋ(A, B)`, `ℐ(A, B)`, `ℋ_k(A, B)`, and `ℐ_k(A, B)`.
* `Papers.«lipics-mfcs-2022-75».GlobalSection` and `Papers.«lipics-mfcs-2022-75».Subpresheaf`:
  global sections `𝕀 ⟹ ℱ` and subpresheaves with their complete lattice structure.
* `Papers.«lipics-mfcs-2022-75».Forth`, `Papers.«lipics-mfcs-2022-75».KConsistent`,
  `Papers.«lipics-mfcs-2022-75».BijForth`, `Papers.«lipics-mfcs-2022-75».KWLEquiv`:
  the `k`-consistency (`→_k`) and `k`-Weisfeiler–Leman (`≡_k`) relations.
* `Papers.«lipics-mfcs-2022-75».Subpresheaf.freeAbelianPresheaf`,
  `Papers.«lipics-mfcs-2022-75».ZGlobalSection`, `Papers.«lipics-mfcs-2022-75».ZExt`,
  `Papers.«lipics-mfcs-2022-75».ZBext`: the abelian presheaf `ℤ𝒮`, `ℤ`-linear global sections,
  `ℤ`-extendability, and `ℤ`-bi-extendability.
* `Papers.«lipics-mfcs-2022-75».CohomKConsistent` (`→_k^ℤ`, Definition 4) and
  `Papers.«lipics-mfcs-2022-75».CohomKWLEquiv` (`≡_k^ℤ`, Definition 6).
-/

public section

universe u v w w' w''

open CategoryTheory FirstOrder Language Opposite

namespace Papers.lipics_mfcs_2022_75

/-! ### Arity bounds and `k`-bounded subset covers -/

/-- A first-order language `L` has relational arity at most `k` if every relation symbol has
arity `≤ k`. -/
def HasArityLE (L : Language.{u, v}) (k : ℕ) : Prop :=
  ∀ {n : ℕ}, L.Relations n → n ≤ k

theorem HasArityLE.le {L : Language.{u, v}} {k : ℕ} (h : HasArityLE L k) {n : ℕ}
    (R : L.Relations n) : n ≤ k := h R

theorem hasArityLE_iff {L : Language.{u, v}} {k : ℕ} :
    HasArityLE L k ↔ ∀ {n : ℕ}, L.Relations n → n ≤ k := by rfl

/-- The cover `A^{\le k}` of finite subsets of `A` of cardinality at most `k`. -/
@[ext]
structure SubsetsLE (A : Type u) (k : ℕ) where
  /-- The underlying subset of `A`. -/
  carrier : Set A
  /-- Finiteness of the subset. -/
  finite : carrier.Finite
  /-- Cardinality bound `carrier.ncard ≤ k`. -/
  ncard_le : carrier.ncard ≤ k

namespace SubsetsLE

variable {A : Type u} {k : ℕ}

instance : PartialOrder (SubsetsLE A k) :=
  PartialOrder.lift SubsetsLE.carrier (fun _ _ h ↦ SubsetsLE.ext h)

theorem le_iff {U V : SubsetsLE A k} : U ≤ V ↔ U.carrier ⊆ V.carrier := by rfl

/-- The empty subset `∅ ∈ A^{\le k}`. -/
def empty : SubsetsLE A k where
  carrier := ∅
  finite := Set.finite_empty
  ncard_le := by simp

@[simp]
theorem carrier_empty : (empty : SubsetsLE A k).carrier = ∅ := by rfl

theorem not_mem_empty {x : A} (hx : x ∈ (empty : SubsetsLE A k).carrier) : False := by
  rw [carrier_empty] at hx
  exact hx

instance : OrderBot (SubsetsLE A k) where
  bot := empty
  bot_le _ := by
    rw [le_iff, carrier_empty]
    exact Set.empty_subset _

@[simp]
theorem bot_eq_empty : (⊥ : SubsetsLE A k) = empty := by rfl

/-- Intersection of two elements of `A^{\le k}`. -/
def inter (U V : SubsetsLE A k) : SubsetsLE A k where
  carrier := U.carrier ∩ V.carrier
  finite := U.finite.inter_of_left V.carrier
  ncard_le := (Set.ncard_le_ncard Set.inter_subset_left U.finite).trans U.ncard_le

@[simp]
theorem carrier_inter (U V : SubsetsLE A k) : (U.inter V).carrier = U.carrier ∩ V.carrier := by rfl

theorem inter_le_left (U V : SubsetsLE A k) : U.inter V ≤ U := by
  exact Set.inter_subset_left

theorem inter_le_right (U V : SubsetsLE A k) : U.inter V ≤ V := by
  exact Set.inter_subset_right

/-- Singleton `{a} ∈ A^{\le k}` when `1 ≤ k`. -/
def singleton (a : A) (hk : 1 ≤ k) : SubsetsLE A k where
  carrier := {a}
  finite := Set.finite_singleton a
  ncard_le := by simpa using hk

@[simp]
theorem carrier_singleton (a : A) (hk : 1 ≤ k) : (singleton a hk).carrier = {a} := by rfl

theorem mem_singleton (a : A) (hk : 1 ≤ k) : a ∈ (singleton a hk).carrier := by
  rw [carrier_singleton]
  exact Set.mem_singleton a

theorem singleton_le_of_mem {U : SubsetsLE A k} {a : A} (ha : a ∈ U.carrier) (hk : 1 ≤ k) :
    singleton a hk ≤ U := by
  rw [le_iff, carrier_singleton]
  exact Set.singleton_subset_iff.2 ha

/-- Unordered pair `{a, b} ∈ A^{\le k}` when `2 ≤ k`. -/
def pair (a b : A) (hk : 2 ≤ k) : SubsetsLE A k where
  carrier := {a, b}
  finite := (Set.finite_singleton b).insert a
  ncard_le := (Set.ncard_insert_le a {b}).trans (by simpa using hk)

@[simp]
theorem carrier_pair (a b : A) (hk : 2 ≤ k) : (pair a b hk).carrier = {a, b} := by rfl

theorem mem_pair_left (a b : A) (hk : 2 ≤ k) : a ∈ (pair a b hk).carrier := by
  rw [carrier_pair]
  exact Set.mem_insert a {b}

theorem mem_pair_right (a b : A) (hk : 2 ≤ k) : b ∈ (pair a b hk).carrier := by
  rw [carrier_pair]
  exact Set.mem_insert_of_mem a (Set.mem_singleton b)

/-- Inserting one element into `U ∈ A^{\le k}` when `U.carrier.ncard < k`. -/
def insert (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) : SubsetsLE A k where
  carrier := Set.insert a U.carrier
  finite := U.finite.insert a
  ncard_le := (Set.ncard_insert_le a U.carrier).trans (Nat.succ_le_of_lt hU)

@[simp]
theorem carrier_insert (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) :
    (U.insert a hU).carrier = Set.insert a U.carrier := by rfl

theorem mem_insert_iff (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) {x : A} :
    x ∈ (U.insert a hU).carrier ↔ x = a ∨ x ∈ U.carrier := by
  rw [carrier_insert]
  rfl

theorem mem_insert_self (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) :
    a ∈ (U.insert a hU).carrier := by
  rw [carrier_insert]
  exact Set.mem_insert a U.carrier

theorem mem_insert_of_mem (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) {x : A}
    (hx : x ∈ U.carrier) : x ∈ (U.insert a hU).carrier := by
  rw [carrier_insert]
  exact Set.mem_insert_of_mem a hx

theorem le_insert (U : SubsetsLE A k) (a : A) (hU : U.carrier.ncard < k) :
    U ≤ U.insert a hU := by
  exact Set.subset_insert a U.carrier

/-- Lifting `U ∈ A^{\le k'}` into `A^{\le k}` when `k' ≤ k`. -/
@[expose]
def castLE {k' : ℕ} (hkk : k' ≤ k) (U : SubsetsLE A k') : SubsetsLE A k where
  carrier := U.carrier
  finite := U.finite
  ncard_le := U.ncard_le.trans hkk

@[simp]
theorem carrier_castLE {k' : ℕ} (hkk : k' ≤ k) (U : SubsetsLE A k') :
    (U.castLE hkk).carrier = U.carrier := by rfl

/-- The range of a tuple `x : Fin n → A` lies in `A^{\le k}` whenever `n ≤ k`. -/
def ofTuple {n : ℕ} (x : Fin n → A) (hn : n ≤ k) : SubsetsLE A k where
  carrier := Set.range x
  finite := Set.finite_range x
  ncard_le := by
    calc
      (Set.range x).ncard = (x '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n := by simp
      _ ≤ k := hn

@[simp]
theorem carrier_ofTuple {n : ℕ} (x : Fin n → A) (hn : n ≤ k) :
    (ofTuple x hn).carrier = Set.range x := by rfl

theorem mem_ofTuple {n : ℕ} (x : Fin n → A) (hn : n ≤ k) (i : Fin n) :
    x i ∈ (ofTuple x hn).carrier := by
  rw [carrier_ofTuple]
  exact ⟨i, rfl⟩

end SubsetsLE

/-! ### Partial homomorphisms and partial isomorphisms -/

/-- A partial homomorphism `s : A ⇀ B` with domain `U ⊆ A` between `L`-structures `A` and `B`:
a function `U → B` preserving all relations of `L` on tuples in `U`. -/
@[ext]
structure PartialHom (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (U : Set A) where
  /-- The underlying function on `U`. -/
  toFun : U → B
  /-- Preservation of relations on tuples with entries in `U`. -/
  map_rel' : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → U),
    Structure.RelMap R (fun i ↦ (x i : A)) → Structure.RelMap R (fun i ↦ toFun (x i))

namespace PartialHom

/-- The identity partial homomorphism on `U ⊆ A`. -/
def id (L : Language.{u, v}) (A : Type w) [L.Structure A] (U : Set A) : PartialHom L A A U where
  toFun x := x.1
  map_rel' _ _ hx := hx

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
  [L.Structure A] [L.Structure B] [L.Structure C]

instance {U : Set A} : FunLike (PartialHom L A B U) U B where
  coe := PartialHom.toFun
  coe_injective _ _ h := PartialHom.ext h

theorem map_rel {U : Set A} (s : PartialHom L A B U) {n : ℕ} (R : L.Relations n) (x : Fin n → U)
    (hx : Structure.RelMap R (fun i ↦ (x i : A))) :
    Structure.RelMap R (fun i ↦ s (x i)) :=
  s.map_rel' R x hx

/-- Restriction of a partial homomorphism to a subset `U' ⊆ U`. -/
def restrict {U' U : Set A} (h : U' ⊆ U) (s : PartialHom L A B U) : PartialHom L A B U' where
  toFun x := s ⟨x.1, h x.2⟩
  map_rel' R x hx := s.map_rel R (fun i ↦ ⟨(x i).1, h (x i).2⟩) hx

@[simp]
theorem restrict_apply {U' U : Set A} (h : U' ⊆ U) (s : PartialHom L A B U) (x : U') :
    s.restrict h x = s ⟨x.1, h x.2⟩ := by rfl

@[simp]
theorem restrict_id {U : Set A} (s : PartialHom L A B U) :
    s.restrict (Set.Subset.refl U) = s := by rfl

@[simp]
theorem restrict_comp {U'' U' U : Set A} (h₁ : U'' ⊆ U') (h₂ : U' ⊆ U) (s : PartialHom L A B U) :
    (s.restrict h₂).restrict h₁ = s.restrict (h₁.trans h₂) := by rfl

/-- Restriction of a total `L`-homomorphism `f : A →[L] B` to a subset `U ⊆ A`. -/
def ofHom (f : A →[L] B) (U : Set A) : PartialHom L A B U where
  toFun x := f x.1
  map_rel' R x hx := f.map_rel R (fun i ↦ (x i : A)) hx

@[simp]
theorem ofHom_apply (f : A →[L] B) (U : Set A) (x : U) : ofHom f U x = f x.1 := by rfl

@[simp]
theorem restrict_ofHom (f : A →[L] B) {U' U : Set A} (h : U' ⊆ U) :
    (ofHom f U).restrict h = ofHom f U' := by rfl

@[simp]
theorem id_apply (U : Set A) (x : U) : PartialHom.id L A U x = x.1 := by rfl

/-- The image of a partial homomorphism on `U ∈ A^{\le k}` belongs to `B^{\le k}`. -/
def imageSubsetsLE {k : ℕ} {U : SubsetsLE A k} (s : PartialHom L A B U.carrier) :
    SubsetsLE B k where
  carrier := Set.range s
  finite :=
    have : Finite U.carrier := U.finite.to_subtype
    Set.finite_range s
  ncard_le := by
    have : Finite U.carrier := U.finite.to_subtype
    calc
      (Set.range s).ncard = (s '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set U.carrier).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card U.carrier := Set.ncard_univ U.carrier
      _ = U.carrier.ncard := (Set.ncard_def U.carrier).symm
      _ ≤ k := U.ncard_le

@[simp]
theorem carrier_imageSubsetsLE {k : ℕ} {U : SubsetsLE A k} (s : PartialHom L A B U.carrier) :
    s.imageSubsetsLE.carrier = Set.range s := by rfl

theorem imageSubsetsLE_restrict_le {k : ℕ} {U' U : SubsetsLE A k} (h : U' ≤ U)
    (s : PartialHom L A B U.carrier) :
    (s.restrict h).imageSubsetsLE ≤ s.imageSubsetsLE := by
  rintro b ⟨x, rfl⟩
  exact ⟨⟨x.1, h x.2⟩, rfl⟩

/-- Composition of `s : PartialHom L A B U` with `t : PartialHom L B C V` when `range s ⊆ V`. -/
def comp {U : Set A} {V : Set B} (t : PartialHom L B C V) (s : PartialHom L A B U)
    (h : Set.range s ⊆ V) : PartialHom L A C U where
  toFun x := t ⟨s x, h ⟨x, rfl⟩⟩
  map_rel' R x hx := t.map_rel R (fun i ↦ ⟨s (x i), h ⟨x i, rfl⟩⟩) (s.map_rel R x hx)

@[simp]
theorem comp_apply {U : Set A} {V : Set B} (t : PartialHom L B C V) (s : PartialHom L A B U)
    (h : Set.range s ⊆ V) (x : U) :
    (t.comp s h) x = t ⟨s x, h ⟨x, rfl⟩⟩ := by rfl

theorem restrict_comp_eq {U' U : Set A} {V' V : Set B} (hU : U' ⊆ U) (hV : V' ⊆ V)
    (t : PartialHom L B C V) (s : PartialHom L A B U)
    (h : Set.range s ⊆ V) (h' : Set.range (s.restrict hU) ⊆ V') :
    (t.comp s h).restrict hU = (t.restrict hV).comp (s.restrict hU) h' := by
  ext x
  rfl

/-- Cast the domain of a partial homomorphism along a set equality. -/
def castDom {U V : Set A} (h : U = V) (s : PartialHom L A B U) : PartialHom L A B V :=
  s.restrict h.symm.subset

@[simp]
theorem castDom_rfl {U : Set A} (s : PartialHom L A B U) : s.castDom rfl = s := by rfl

end PartialHom

/-- A partial isomorphism `s : A ⇀ B` with domain `U ⊆ A`: an injective partial homomorphism
that also reflects all relations of `L` on tuples in `U`. -/
@[ext]
structure PartialIso (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (U : Set A) extends PartialHom L A B U where
  /-- Injectivity on `U`. -/
  inj' : Function.Injective toFun
  /-- Reflection of relations on tuples with entries in `U`. -/
  map_rel_rev' : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → U),
    Structure.RelMap R (fun i ↦ toFun (x i)) → Structure.RelMap R (fun i ↦ (x i : A))

namespace PartialIso

/-- The identity partial isomorphism on `U ⊆ A`. -/
def id (L : Language.{u, v}) (A : Type w) [L.Structure A] (U : Set A) : PartialIso L A A U where
  toPartialHom := PartialHom.id L A U
  inj' _ _ h := Subtype.ext h
  map_rel_rev' _ _ hx := hx

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
  [L.Structure A] [L.Structure B] [L.Structure C]

instance {U : Set A} : FunLike (PartialIso L A B U) U B where
  coe s := s.toFun
  coe_injective _ _ h := PartialIso.ext h

@[simp]
theorem coe_toPartialHom {U : Set A} (s : PartialIso L A B U) (x : U) :
    s.toPartialHom x = s x := by rfl

theorem injective {U : Set A} (s : PartialIso L A B U) : Function.Injective s := s.inj'

theorem map_rel_iff {U : Set A} (s : PartialIso L A B U) {n : ℕ} (R : L.Relations n)
    (x : Fin n → U) :
    Structure.RelMap R (fun i ↦ s (x i)) ↔ Structure.RelMap R (fun i ↦ (x i : A)) :=
  ⟨s.map_rel_rev' R x, s.map_rel' R x⟩

/-- Restriction of a partial isomorphism to a subset `U' ⊆ U`. -/
def restrict {U' U : Set A} (h : U' ⊆ U) (s : PartialIso L A B U) : PartialIso L A B U' where
  toPartialHom := s.toPartialHom.restrict h
  inj' x y hxy :=
    Subtype.ext (congrArg (Subtype.val : U → A)
      (s.injective (a₁ := ⟨x.1, h x.2⟩) (a₂ := ⟨y.1, h y.2⟩) hxy))
  map_rel_rev' R x hx := s.map_rel_rev' R (fun i ↦ ⟨(x i).1, h (x i).2⟩) hx

@[simp]
theorem restrict_apply {U' U : Set A} (h : U' ⊆ U) (s : PartialIso L A B U) (x : U') :
    s.restrict h x = s ⟨x.1, h x.2⟩ := by rfl

@[simp]
theorem restrict_id {U : Set A} (s : PartialIso L A B U) :
    s.restrict (Set.Subset.refl U) = s := by rfl

@[simp]
theorem restrict_comp {U'' U' U : Set A} (h₁ : U'' ⊆ U') (h₂ : U' ⊆ U) (s : PartialIso L A B U) :
    (s.restrict h₂).restrict h₁ = s.restrict (h₁.trans h₂) := by rfl

@[simp]
theorem toPartialHom_restrict {U' U : Set A} (h : U' ⊆ U) (s : PartialIso L A B U) :
    (s.restrict h).toPartialHom = s.toPartialHom.restrict h := by rfl

/-- Restriction of a total `L`-isomorphism `e : A ≃[L] B` to a subset `U ⊆ A`. -/
def ofEquiv (e : A ≃[L] B) (U : Set A) : PartialIso L A B U where
  toPartialHom := PartialHom.ofHom e.toHom U
  inj' _ _ h := Subtype.ext (e.injective h)
  map_rel_rev' R x hx := (e.map_rel R (fun i ↦ (x i : A))).1 hx

@[simp]
theorem ofEquiv_apply (e : A ≃[L] B) (U : Set A) (x : U) : ofEquiv e U x = e x.1 := by rfl

@[simp]
theorem restrict_ofEquiv (e : A ≃[L] B) {U' U : Set A} (h : U' ⊆ U) :
    (ofEquiv e U).restrict h = ofEquiv e U' := by rfl

@[simp]
theorem id_apply (U : Set A) (x : U) : PartialIso.id L A U x = x.1 := by rfl

/-- Image of a partial isomorphism on `U ∈ A^{\le k}` as an element of `B^{\le k}`. -/
def imageSubsetsLE {k : ℕ} {U : SubsetsLE A k} (s : PartialIso L A B U.carrier) :
    SubsetsLE B k :=
  s.toPartialHom.imageSubsetsLE

@[simp]
theorem carrier_imageSubsetsLE {k : ℕ} {U : SubsetsLE A k} (s : PartialIso L A B U.carrier) :
    s.imageSubsetsLE.carrier = Set.range s := by rfl

/-- The inverse partial isomorphism `s⁻¹ : B ⇀ A` with domain `range s`. -/
noncomputable def symm {U : Set A} (s : PartialIso L A B U) : PartialIso L B A (Set.range s) where
  toFun y := ((Equiv.ofInjective s s.injective).symm y).1
  map_rel' R y hy := by
    have hfun : (fun i ↦ s ((Equiv.ofInjective s s.injective).symm (y i))) =
        (fun i ↦ (y i : B)) := by
      funext i
      exact congrArg Subtype.val ((Equiv.ofInjective s s.injective).apply_symm_apply (y i))
    exact s.map_rel_rev' R (fun i ↦ (Equiv.ofInjective s s.injective).symm (y i)) (hfun.symm ▸ hy)
  inj' _ _ h :=
    (Equiv.ofInjective s s.injective).symm.injective (Subtype.ext h)
  map_rel_rev' R y hy := by
    have hfun : (fun i ↦ s ((Equiv.ofInjective s s.injective).symm (y i))) =
        (fun i ↦ (y i : B)) := by
      funext i
      exact congrArg Subtype.val ((Equiv.ofInjective s s.injective).apply_symm_apply (y i))
    exact hfun ▸ s.map_rel' R (fun i ↦ (Equiv.ofInjective s s.injective).symm (y i)) hy

@[simp]
theorem symm_apply_apply {U : Set A} (s : PartialIso L A B U) (x : U) :
    s.symm ⟨s x, ⟨x, rfl⟩⟩ = x.1 := by
  change ((Equiv.ofInjective s s.injective).symm (Equiv.ofInjective s s.injective x)).1 = x.1
  rw [Equiv.symm_apply_apply]

theorem symm_mem {U : Set A} (s : PartialIso L A B U) (y : Set.range s) : s.symm y ∈ U :=
  ((Equiv.ofInjective s s.injective).symm y).2

@[simp]
theorem apply_symm_apply {U : Set A} (s : PartialIso L A B U) (y : Set.range s) :
    s ⟨s.symm y, s.symm_mem y⟩ = y.1 := by
  change (Equiv.ofInjective s s.injective ((Equiv.ofInjective s s.injective).symm y)).1 = y.1
  rw [Equiv.apply_symm_apply]

@[simp]
theorem range_symm {U : Set A} (s : PartialIso L A B U) : Set.range s.symm = U := by
  ext a
  constructor
  · rintro ⟨y, rfl⟩
    exact s.symm_mem y
  · intro ha
    exact ⟨⟨s ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩, s.symm_apply_apply ⟨a, ha⟩⟩

/-- Cast the domain of a partial isomorphism along a set equality. -/
def castDom {U V : Set A} (h : U = V) (s : PartialIso L A B U) : PartialIso L A B V :=
  s.restrict h.symm.subset

@[simp]
theorem castDom_apply {U V : Set A} (h : U = V) (s : PartialIso L A B U) (x : V) :
    s.castDom h x = s ⟨x.1, h ▸ x.2⟩ := by rfl

@[simp]
theorem castDom_rfl {U : Set A} (s : PartialIso L A B U) : s.castDom rfl = s := by rfl

/-- The inverse of `s : PartialIso L A B U.carrier` with domain `s.imageSubsetsLE.carrier`. -/
noncomputable def symmOnImage {k : ℕ} {U : SubsetsLE A k} (s : PartialIso L A B U.carrier) :
    PartialIso L B A s.imageSubsetsLE.carrier :=
  s.symm.castDom (s.carrier_imageSubsetsLE).symm

@[simp]
theorem symmOnImage_apply {k : ℕ} {U : SubsetsLE A k} (s : PartialIso L A B U.carrier)
    (y : s.imageSubsetsLE.carrier) :
    s.symmOnImage y = s.symm ⟨y.1, s.carrier_imageSubsetsLE ▸ y.2⟩ := by rfl

theorem symmOnImage_imageSubsetsLE {k : ℕ} {U : SubsetsLE A k} (s : PartialIso L A B U.carrier) :
    s.symmOnImage.imageSubsetsLE = U := by
  ext a
  exact Set.ext_iff.1 s.range_symm a

theorem castDom_symm_symm {U : Set A} (s : PartialIso L A B U) :
    s.symm.symm.castDom s.range_symm = s := by
  apply DFunLike.ext
  intro x
  have hmem : s x ∈ Set.range s := ⟨x, rfl⟩
  have harg : (⟨x.1, s.range_symm.symm ▸ x.2⟩ : Set.range s.symm) =
      ⟨s.symm ⟨s x, hmem⟩, ⟨⟨s x, hmem⟩, rfl⟩⟩ := by
    ext
    exact (s.symm_apply_apply x).symm
  rw [castDom_apply, harg, symm_apply_apply]

theorem symm_restrict_eq {U' U : Set A} (h : U' ⊆ U) (s : PartialIso L A B U) :
    (s.restrict h).symm = s.symm.restrict (by rintro b ⟨x, rfl⟩; exact ⟨⟨x.1, h x.2⟩, rfl⟩) := by
  apply DFunLike.ext
  intro y
  obtain ⟨x, hx⟩ := y.2
  have hy1 : y = ⟨(s.restrict h) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  have hsub : Set.range (s.restrict h) ⊆ Set.range s := by
    rintro b ⟨z, rfl⟩
    exact ⟨⟨z.1, h z.2⟩, rfl⟩
  have hy2 : (⟨y.1, hsub y.2⟩ : Set.range s) =
      ⟨s ⟨x.1, h x.2⟩, ⟨⟨x.1, h x.2⟩, rfl⟩⟩ := Subtype.ext hx.symm
  rw [restrict_apply, hy2, symm_apply_apply, hy1, symm_apply_apply]

/-- Composition of partial isomorphisms `s : A ⇀ B` and `t : B ⇀ C` with `range s ⊆ V`. -/
def comp {U : Set A} {V : Set B} (t : PartialIso L B C V) (s : PartialIso L A B U)
    (h : Set.range s ⊆ V) : PartialIso L A C U where
  toPartialHom := t.toPartialHom.comp s.toPartialHom h
  inj' _ _ hxy := s.injective (congrArg Subtype.val (t.injective hxy))
  map_rel_rev' R x hx := s.map_rel_rev' R x (t.map_rel_rev' R (fun i ↦ ⟨s (x i), h ⟨x i, rfl⟩⟩) hx)

@[simp]
theorem comp_apply {U : Set A} {V : Set B} (t : PartialIso L B C V) (s : PartialIso L A B U)
    (h : Set.range s ⊆ V) (x : U) :
    (t.comp s h) x = t ⟨s x, h ⟨x, rfl⟩⟩ := by rfl

end PartialIso

/-! ### Presheaves of homomorphisms and isomorphisms (Sections 2.3 & 3.1) -/

/-- The terminal `Type`-valued presheaf `𝕀 : Cᵒᵖ ⥤ Type w` sending every object to `PUnit`. -/
@[expose]
def terminalPresheaf (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ Type w :=
  (Functor.const Cᵒᵖ).obj PUnit.{w + 1}

/-- A global section of a presheaf `ℱ : Cᵒᵖ ⥤ Type w` is a natural transformation `𝕀 ⟹ ℱ`
(Section 2.3). -/
abbrev GlobalSection {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) : Type (max u w) :=
  terminalPresheaf.{u, v, w} C ⟶ F

/-- Global sections of a presheaf `F` on a preorder `P` correspond to compatible families
`{s_U ∈ F(U)}_{U ∈ P}`. -/
def globalSectionEquiv {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ Type w) :
    GlobalSection F ≃
      { s : ∀ U : P, F.obj (op U) // ∀ {U' U : P} (h : U' ≤ U), F.map (homOfLE h).op (s U) = s U' }
    where
  toFun η :=
    ⟨fun U ↦ η.app (op U) PUnit.unit, fun {U' U} h ↦ by
      have hnat := types_congr_hom (η.naturality (homOfLE h).op).symm PUnit.unit
      exact hnat⟩
  invFun s :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦ s.1 U.unop
      naturality := fun {X Y} f ↦ by
        ext u
        change s.1 Y.unop = F.map f (s.1 X.unop)
        exact (s.2 (leOfHom f.unop)).symm }
  left_inv η := by
    ext X u
    cases u
    rfl
  right_inv s := by
    ext U
    rfl

/-- The full presheaf `ℋ(A, B) : (Set A)ᵒᵖ ⥤ Type*` of partial homomorphisms from `A` to `B`
(Section 3.1). -/
@[expose]
def homPresheaf (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : (Set A)ᵒᵖ ⥤ Type (max w w') where
  obj U := PartialHom L A B U.unop
  map f := TypeCat.ofHom fun s ↦ s.restrict (leOfHom f.unop)
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

theorem homPresheaf_obj (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (U : (Set A)ᵒᵖ) :
    (homPresheaf L A B).obj U = PartialHom L A B U.unop := rfl

@[simp]
theorem homPresheaf_map (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] {U V : (Set A)ᵒᵖ} (f : U ⟶ V) (s : PartialHom L A B U.unop) :
    (homPresheaf L A B).map f s = s.restrict (leOfHom f.unop) := by rfl

/-- The full presheaf `ℐ(A, B) : (Set A)ᵒᵖ ⥤ Type*` of partial isomorphisms from `A` to `B`
(Section 3.1). -/
@[expose]
def isoPresheaf (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : (Set A)ᵒᵖ ⥤ Type (max w w') where
  obj U := PartialIso L A B U.unop
  map f := TypeCat.ofHom fun s ↦ s.restrict (leOfHom f.unop)
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

theorem isoPresheaf_obj (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (U : (Set A)ᵒᵖ) :
    (isoPresheaf L A B).obj U = PartialIso L A B U.unop := rfl

@[simp]
theorem isoPresheaf_map (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] {U V : (Set A)ᵒᵖ} (f : U ⟶ V) (s : PartialIso L A B U.unop) :
    (isoPresheaf L A B).map f s = s.restrict (leOfHom f.unop) := by rfl

/-- The presheaf `ℋ_k(A, B) : (A^{\le k})ᵒᵖ ⥤ Type*` of `k`-local partial homomorphisms
(Section 3.1). -/
@[expose]
def localHomPresheaf (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) : (SubsetsLE A k)ᵒᵖ ⥤ Type (max w w') where
  obj U := PartialHom L A B U.unop.carrier
  map f := TypeCat.ofHom fun s ↦ s.restrict (leOfHom f.unop)
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

theorem localHomPresheaf_obj (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) (U : (SubsetsLE A k)ᵒᵖ) :
    (localHomPresheaf L A B k).obj U = PartialHom L A B U.unop.carrier := rfl

@[simp]
theorem localHomPresheaf_map (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) {U V : (SubsetsLE A k)ᵒᵖ} (f : U ⟶ V)
    (s : PartialHom L A B U.unop.carrier) :
    (localHomPresheaf L A B k).map f s = s.restrict (leOfHom f.unop) := by rfl

/-- The presheaf `ℐ_k(A, B) : (A^{\le k})ᵒᵖ ⥤ Type*` of `k`-local partial isomorphisms
(Section 3.1). -/
@[expose]
def localIsoPresheaf (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) : (SubsetsLE A k)ᵒᵖ ⥤ Type (max w w') where
  obj U := PartialIso L A B U.unop.carrier
  map f := TypeCat.ofHom fun s ↦ s.restrict (leOfHom f.unop)
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

theorem localIsoPresheaf_obj (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) (U : (SubsetsLE A k)ᵒᵖ) :
    (localIsoPresheaf L A B k).obj U = PartialIso L A B U.unop.carrier := rfl

@[simp]
theorem localIsoPresheaf_map (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) {U V : (SubsetsLE A k)ᵒᵖ} (f : U ⟶ V)
    (s : PartialIso L A B U.unop.carrier) :
    (localIsoPresheaf L A B k).map f s = s.restrict (leOfHom f.unop) := by rfl

/-! ### Subpresheaves and their complete lattice -/

/-- A subpresheaf `𝒮 ⊆ ℱ` of a presheaf `ℱ : Pᵒᵖ ⥤ Type w` over a preorder `P`. -/
@[ext]
structure Subpresheaf {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ Type w) where
  /-- The subset of local sections over each context `U`. -/
  sections : ∀ U : P, Set (F.obj (op U))
  /-- Downward closure under restriction along `U' ≤ U`. -/
  down_closed : ∀ {U' U : P} (h : U' ≤ U) {s : F.obj (op U)},
    s ∈ sections U → F.map (homOfLE h).op s ∈ sections U'

namespace Subpresheaf

variable {P : Type u} [Preorder P] {F : Pᵒᵖ ⥤ Type w}

/-- Restriction map on sections of a subpresheaf. -/
def restrictMap (S : Subpresheaf F) {U' U : P} (h : U' ≤ U) :
    S.sections U → S.sections U' :=
  fun s ↦ ⟨F.map (homOfLE h).op s.1, S.down_closed h s.2⟩

@[simp]
theorem restrictMap_coe (S : Subpresheaf F) {U' U : P} (h : U' ≤ U) (s : S.sections U) :
    (S.restrictMap h s).1 = F.map (homOfLE h).op s.1 := by rfl

/-- View a subpresheaf `S` of `F` as a presheaf `Pᵒᵖ ⥤ Type w`. -/
@[expose]
def toFunctor (S : Subpresheaf F) : Pᵒᵖ ⥤ Type w where
  obj U := S.sections U.unop
  map f := TypeCat.ofHom fun s ↦ S.restrictMap (leOfHom f.unop) s
  map_id U := by
    ext s
    change (F.map (𝟙 U)) s.1 = s.1
    simp
  map_comp f g := by
    ext s
    change (F.map (f ≫ g)) s.1 = (F.map g) ((F.map f) s.1)
    simp

theorem toFunctor_obj (S : Subpresheaf F) (U : Pᵒᵖ) :
    S.toFunctor.obj U = S.sections U.unop := rfl

@[simp]
theorem toFunctor_map_coe (S : Subpresheaf F) {U V : Pᵒᵖ} (f : U ⟶ V) (s : S.sections U.unop) :
    (S.toFunctor.map f s).1 = F.map f s.1 := by rfl

theorem toFunctor_map_val (S : Subpresheaf F) {U' U : P} (h : U' ≤ U)
    (s : S.toFunctor.obj (op U)) :
    (S.toFunctor.map (homOfLE h).op s).1 = F.map (homOfLE h).op s.1 := by rfl

/-- A subpresheaf is non-empty if it contains at least one local section. -/
def Nonempty (S : Subpresheaf F) : Prop :=
  ∃ U : P, (S.sections U).Nonempty

theorem nonempty_iff {S : Subpresheaf F} : S.Nonempty ↔ ∃ U : P, (S.sections U).Nonempty := by rfl

/-- A subpresheaf is flasque if every restriction map `S(U) → S(U')` (`U' ≤ U`) is surjective
(Section 3.3.1). -/
def IsFlasque (S : Subpresheaf F) : Prop :=
  ∀ {U' U : P} (h : U' ≤ U), Function.Surjective (S.restrictMap h)

theorem isFlasque_iff {S : Subpresheaf F} :
    S.IsFlasque ↔ ∀ {U' U : P} (h : U' ≤ U), Function.Surjective (S.restrictMap h) := by rfl

/-- A subpresheaf has a global section if `S.toFunctor` admits a global section `𝕀 ⟹ S`. -/
def HasGlobalSection (S : Subpresheaf F) : Prop :=
  _root_.Nonempty (GlobalSection S.toFunctor)

theorem hasGlobalSection_iff {S : Subpresheaf F} :
    S.HasGlobalSection ↔ _root_.Nonempty (GlobalSection S.toFunctor) := by rfl

/-- Construct a global section of a subpresheaf from a compatible family of sections. -/
def mkGlobalSection (S : Subpresheaf F) (s : ∀ U : P, S.sections U)
    (hs : ∀ {U' U : P} (h : U' ≤ U), F.map (homOfLE h).op (s U).1 = (s U').1) :
    GlobalSection S.toFunctor :=
  (globalSectionEquiv S.toFunctor).symm ⟨s, fun h ↦ Subtype.ext (hs h)⟩

instance : CompleteLattice (Subpresheaf F) where
  le S T := ∀ U, S.sections U ⊆ T.sections U
  le_refl _ _ _ hs := hs
  le_trans _ _ _ h₁ h₂ U _ hs := h₂ U (h₁ U hs)
  le_antisymm _ _ h₁ h₂ := Subpresheaf.ext (funext fun U ↦ Set.Subset.antisymm (h₁ U) (h₂ U))
  top := ⟨fun _ ↦ Set.univ, fun _ _ _ ↦ trivial⟩
  le_top _ _ _ _ := trivial
  bot := ⟨fun _ ↦ ∅, fun _ _ h ↦ h⟩
  bot_le _ _ _ h := False.elim h
  sup S T :=
    ⟨fun U ↦ S.sections U ∪ T.sections U, fun h _ hs ↦
      hs.elim (fun hS ↦ Or.inl (S.down_closed h hS)) (fun hT ↦ Or.inr (T.down_closed h hT))⟩
  le_sup_left _ _ _ _ h := Or.inl h
  le_sup_right _ _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ U _ h := h.elim (fun hS ↦ h₁ U hS) (fun hT ↦ h₂ U hT)
  inf S T :=
    ⟨fun U ↦ S.sections U ∩ T.sections U,
      fun h _ hs ↦ ⟨S.down_closed h hs.1, T.down_closed h hs.2⟩⟩
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ U _ h := ⟨h₁ U h, h₂ U h⟩
  sSup 𝒜 :=
    ⟨fun U ↦ ⋃ S ∈ 𝒜, S.sections U, fun h _ hs ↦ by
      rcases Set.mem_iUnion₂.1 hs with ⟨S, hS, hs⟩
      exact Set.mem_iUnion₂.2 ⟨S, hS, S.down_closed h hs⟩⟩
  isLUB_sSup 𝒜 := by
    refine ⟨fun S hS U _ hs ↦ Set.mem_iUnion₂.2 ⟨S, hS, hs⟩, fun T hT U _ hs ↦ ?_⟩
    rcases Set.mem_iUnion₂.1 hs with ⟨S, hS, hs⟩
    exact hT hS U hs
  sInf 𝒜 :=
    ⟨fun U ↦ ⋂ S ∈ 𝒜, S.sections U, fun h _ hs ↦
      Set.mem_iInter₂.2 fun S hS ↦ S.down_closed h (Set.mem_iInter₂.1 hs S hS)⟩
  isGLB_sInf 𝒜 := by
    refine ⟨fun S hS U _ hs ↦ Set.mem_iInter₂.1 hs S hS, fun T hT U _ hs ↦
      Set.mem_iInter₂.2 fun S hS ↦ hT hS U hs⟩

@[simp]
theorem sections_top (U : P) : (⊤ : Subpresheaf F).sections U = Set.univ := by rfl

@[simp]
theorem sections_bot (U : P) : (⊥ : Subpresheaf F).sections U = ∅ := by rfl

theorem le_iff {S T : Subpresheaf F} : S ≤ T ↔ ∀ U, S.sections U ⊆ T.sections U := by rfl

theorem nonempty_of_le {S T : Subpresheaf F} (h : S ≤ T) (hS : S.Nonempty) : T.Nonempty := by
  rcases hS with ⟨U, s, hs⟩
  exact ⟨U, s, (le_iff.1 h) U hs⟩

/-- Largest subpresheaf of `S` whose sections satisfy a pointwise predicate `Q`. -/
def filter (S : Subpresheaf F) (Q : ∀ U : P, F.obj (op U) → Prop) : Subpresheaf F where
  sections U := { s | s ∈ S.sections U ∧ ∀ {U' : P} (h : U' ≤ U), Q U' (F.map (homOfLE h).op s) }
  down_closed {U' U} h {s} hs := by
    refine ⟨S.down_closed h hs.1, fun {U''} h' ↦ ?_⟩
    have hcomp : F.map (homOfLE h').op (F.map (homOfLE h).op s) =
        F.map (homOfLE (h'.trans h)).op s := by
      have h1 := types_congr_hom (F.map_comp (homOfLE h).op (homOfLE h').op).symm s
      rw [types_comp_apply] at h1
      exact h1
    rw [hcomp]
    exact hs.2 (h'.trans h)

theorem filter_le (S : Subpresheaf F) (Q : ∀ U : P, F.obj (op U) → Prop) :
    S.filter Q ≤ S := by
  intro U s hs
  exact (hs.1 : s ∈ S.sections U)

theorem le_filter_iff {T S : Subpresheaf F} {Q : ∀ U : P, F.obj (op U) → Prop} :
    T ≤ S.filter Q ↔ T ≤ S ∧ ∀ U s, s ∈ T.sections U → Q U s := by
  constructor
  · intro h
    refine ⟨h.trans (S.filter_le Q), fun U s hs ↦ ?_⟩
    have hq := (le_iff.1 h U hs).2 (le_refl U)
    have hid : F.map (homOfLE (le_refl U)).op s = s := by simp
    rwa [hid] at hq
  · rintro ⟨hTS, hQ⟩ U s hs
    exact ⟨le_iff.1 hTS U hs, fun h ↦ hQ _ _ (T.down_closed h hs)⟩

/-- The abelian presheaf `ℤ𝒮 : Pᵒᵖ ⥤ AddCommGrpCat` of formal `ℤ`-linear combinations of
local sections of `𝒮` (Section 4.2). -/
noncomputable def freeAbelianPresheaf (S : Subpresheaf F) : Pᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (S.sections U.unop →₀ ℤ)
  map f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom (S.restrictMap (leOfHom f.unop)))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    ext s
    have hmap : S.restrictMap (leOfHom (𝟙 U).unop) = _root_.id := by
      funext x
      apply Subtype.ext
      change F.map (𝟙 U) x.1 = x.1
      simp
    simp [hmap]
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    ext s
    have hmap : S.restrictMap (leOfHom (f ≫ g).unop) =
        S.restrictMap (leOfHom g.unop) ∘ S.restrictMap (leOfHom f.unop) := by
      funext x
      apply Subtype.ext
      change F.map (f ≫ g) x.1 = F.map g (F.map f x.1)
      simp
    simp [hmap]

end Subpresheaf

/-! ### Forth, Bijective Forth, `k`-consistency, and `k`-Weisfeiler–Leman (Sections 2.2 & 3.3) -/

section ForthAndWL

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

/-- Extract a section of a subpresheaf of `ℋ_k(A, B)` as a `PartialHom`. -/
@[expose]
def Subpresheaf.homVal {S : Subpresheaf (localHomPresheaf L A B k)} {U : SubsetsLE A k}
    (s : S.sections U) : PartialHom L A B U.carrier := s.1

@[simp]
theorem Subpresheaf.homVal_mk {S : Subpresheaf (localHomPresheaf L A B k)} {U : SubsetsLE A k}
    (s : PartialHom L A B U.carrier) (hs : s ∈ S.sections U) :
    S.homVal ⟨s, hs⟩ = s := by rfl

theorem Subpresheaf.homVal_mem {S : Subpresheaf (localHomPresheaf L A B k)} {U : SubsetsLE A k}
    (s : S.sections U) : S.homVal s ∈ S.sections U := s.2

theorem Subpresheaf.homVal_restrictMap {S : Subpresheaf (localHomPresheaf L A B k)}
    {U' U : SubsetsLE A k} (h : U' ≤ U) (s : S.sections U) :
    S.homVal (S.restrictMap h s) = (S.homVal s).restrict (SubsetsLE.le_iff.1 h) := by rfl

/-- Extract a section of a subpresheaf of `ℐ_k(A, B)` as a `PartialIso`. -/
@[expose]
def Subpresheaf.isoVal {S : Subpresheaf (localIsoPresheaf L A B k)} {U : SubsetsLE A k}
    (s : S.sections U) : PartialIso L A B U.carrier := s.1

@[simp]
theorem Subpresheaf.isoVal_mk {S : Subpresheaf (localIsoPresheaf L A B k)} {U : SubsetsLE A k}
    (s : PartialIso L A B U.carrier) (hs : s ∈ S.sections U) :
    S.isoVal ⟨s, hs⟩ = s := by rfl

theorem Subpresheaf.isoVal_mem {S : Subpresheaf (localIsoPresheaf L A B k)} {U : SubsetsLE A k}
    (s : S.sections U) : S.isoVal s ∈ S.sections U := s.2

theorem Subpresheaf.isoVal_restrictMap {S : Subpresheaf (localIsoPresheaf L A B k)}
    {U' U : SubsetsLE A k} (h : U' ≤ U) (s : S.sections U) :
    S.isoVal (S.restrictMap h s) = (S.isoVal s).restrict (SubsetsLE.le_iff.1 h) := by rfl

/-- The forth property `Forth(𝒮, s)` for a local section `s ∈ 𝒮(U)` (Section 2.2): whenever
`|U| < k`, for every `a ∈ A` there is an extension of `s` to `insert a U` in `𝒮`. -/
def Forth (S : Subpresheaf (localHomPresheaf L A B k)) {U : SubsetsLE A k}
    (s : PartialHom L A B U.carrier) : Prop :=
  ∀ (hU : U.carrier.ncard < k) (a : A),
    ∃ s' : PartialHom L A B (U.insert a hU).carrier,
      s' ∈ S.sections (U.insert a hU) ∧ s'.restrict (U.le_insert a hU) = s

theorem forth_iff {S : Subpresheaf (localHomPresheaf L A B k)} {U : SubsetsLE A k}
    {s : PartialHom L A B U.carrier} :
    Forth S s ↔ ∀ (hU : U.carrier.ncard < k) (a : A),
      ∃ s' : PartialHom L A B (U.insert a hU).carrier,
        s' ∈ S.sections (U.insert a hU) ∧ s'.restrict (U.le_insert a hU) = s := by rfl

theorem Forth.mono {S T : Subpresheaf (localHomPresheaf L A B k)} (hST : S ≤ T)
    {U : SubsetsLE A k} {s : PartialHom L A B U.carrier} (h : Forth S s) : Forth T s := by
  intro hU a
  rcases h hU a with ⟨s', hs', hres⟩
  exact ⟨s', Subpresheaf.le_iff.1 hST _ hs', hres⟩

end ForthAndWL

/-- The `k`-consistency relation `A →_k B` (Section 2.2): existence of a non-empty subpresheaf
`𝒮 ⊆ ℋ_k(A, B)` whose sections satisfy the forth property. -/
def KConsistent (L : Language.{u, v}) (k : ℕ) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  ∃ S : Subpresheaf (localHomPresheaf L A B k),
    S.Nonempty ∧ ∀ U s, s ∈ S.sections U → Forth S s

/-- The monotone operator `(·)^{↑↓}` on subpresheaves of `ℋ_k(A, B)` (Section 3.3.1). -/
def forthStep (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) :
    Subpresheaf (localHomPresheaf L A B k) →o Subpresheaf (localHomPresheaf L A B k) where
  toFun S := S.filter fun _ s ↦ Forth S s
  monotone' _ _ hST :=
    Subpresheaf.le_filter_iff.2
      ⟨(Subpresheaf.filter_le _ _).trans hST,
        fun _ _ hs ↦ Forth.mono hST ((Subpresheaf.le_filter_iff.1 le_rfl).2 _ _ hs)⟩

/-- Coflasquification `overline{ℋ_k(A, B)}` as the greatest fixpoint of `(·)^{↑↓}`
(Section 3.3.1). -/
def coflasquification (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) : Subpresheaf (localHomPresheaf L A B k) :=
  (forthStep L A B k).gfp

section ForthAndWLLemmas

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

theorem kConsistent_iff :
    KConsistent L k A B ↔
      ∃ S : Subpresheaf (localHomPresheaf L A B k),
        S.Nonempty ∧ ∀ U s, s ∈ S.sections U → Forth S s := by rfl

theorem le_forthStep_iff {T S : Subpresheaf (localHomPresheaf L A B k)} :
    T ≤ forthStep L A B k S ↔ T ≤ S ∧ ∀ U s, s ∈ T.sections U → Forth S s := by
  exact Subpresheaf.le_filter_iff

theorem coflasquification_forall_forth :
    ∀ U s, s ∈ (coflasquification L A B k).sections U → Forth (coflasquification L A B k) s := by
  have hfix : coflasquification L A B k ≤ forthStep L A B k (coflasquification L A B k) :=
    (OrderHom.map_gfp (forthStep L A B k)).symm.le
  exact (le_forthStep_iff.1 hfix).2

theorem le_coflasquification {S : Subpresheaf (localHomPresheaf L A B k)}
    (hS : ∀ U s, s ∈ S.sections U → Forth S s) : S ≤ coflasquification L A B k := by
  apply OrderHom.le_gfp
  exact le_forthStep_iff.2 ⟨le_rfl, hS⟩

/-- The bijective forth property `BijForth(𝒮, s)` for a local isomorphism `s ∈ 𝒮(U)`
(Section 2.2): whenever `|U| < k`, there is a bijection `b : A ≃ B` such that for every `a ∈ A`,
`s ∪ {(a, b a)}` belongs to `𝒮(insert a U)`. -/
def BijForth (S : Subpresheaf (localIsoPresheaf L A B k)) {U : SubsetsLE A k}
    (s : PartialIso L A B U.carrier) : Prop :=
  ∀ (hU : U.carrier.ncard < k), ∃ b : A ≃ B, ∀ a : A,
    ∃ s' : PartialIso L A B (U.insert a hU).carrier,
      s' ∈ S.sections (U.insert a hU) ∧
        s'.restrict (U.le_insert a hU) = s ∧
        s' ⟨a, U.mem_insert_self a hU⟩ = b a

theorem bijForth_iff {S : Subpresheaf (localIsoPresheaf L A B k)} {U : SubsetsLE A k}
    {s : PartialIso L A B U.carrier} :
    BijForth S s ↔ ∀ (hU : U.carrier.ncard < k), ∃ b : A ≃ B, ∀ a : A,
      ∃ s' : PartialIso L A B (U.insert a hU).carrier,
        s' ∈ S.sections (U.insert a hU) ∧
          s'.restrict (U.le_insert a hU) = s ∧
          s' ⟨a, U.mem_insert_self a hU⟩ = b a := by rfl

theorem BijForth.mono {S T : Subpresheaf (localIsoPresheaf L A B k)} (hST : S ≤ T)
    {U : SubsetsLE A k} {s : PartialIso L A B U.carrier} (h : BijForth S s) : BijForth T s := by
  intro hU
  rcases h hU with ⟨b, hb⟩
  exact ⟨b, fun a ↦ let ⟨s', hs', hres, ha⟩ := hb a; ⟨s', Subpresheaf.le_iff.1 hST _ hs', hres, ha⟩⟩

end ForthAndWLLemmas

/-- The `k`-Weisfeiler–Leman equivalence relation `A ≡_k B` (Section 2.2): existence of a non-empty
subpresheaf `𝒮 ⊆ ℐ_k(A, B)` whose sections satisfy the bijective forth property. -/
def KWLEquiv (L : Language.{u, v}) (k : ℕ) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  ∃ S : Subpresheaf (localIsoPresheaf L A B k),
    S.Nonempty ∧ ∀ U s, s ∈ S.sections U → BijForth S s

/-- The monotone operator `(·)^{#↓}` on subpresheaves of `ℐ_k(A, B)` (Section 3.3.2). -/
def bijForthStep (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) :
    Subpresheaf (localIsoPresheaf L A B k) →o Subpresheaf (localIsoPresheaf L A B k) where
  toFun S := S.filter fun _ s ↦ BijForth S s
  monotone' _ _ hST :=
    Subpresheaf.le_filter_iff.2
      ⟨(Subpresheaf.filter_le _ _).trans hST,
        fun _ _ hs ↦ BijForth.mono hST ((Subpresheaf.le_filter_iff.1 le_rfl).2 _ _ hs)⟩

/-- Greatest fixpoint `overline{overline{ℐ_k(A, B)}}` of `(·)^{#↓}` (Section 3.3.2). -/
def wlFixpoint (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) : Subpresheaf (localIsoPresheaf L A B k) :=
  (bijForthStep L A B k).gfp

section WLLemmas

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

theorem kWLEquiv_iff :
    KWLEquiv L k A B ↔
      ∃ S : Subpresheaf (localIsoPresheaf L A B k),
        S.Nonempty ∧ ∀ U s, s ∈ S.sections U → BijForth S s := by rfl

theorem le_bijForthStep_iff {T S : Subpresheaf (localIsoPresheaf L A B k)} :
    T ≤ bijForthStep L A B k S ↔ T ≤ S ∧ ∀ U s, s ∈ T.sections U → BijForth S s := by
  exact Subpresheaf.le_filter_iff

theorem wlFixpoint_forall_bijForth :
    ∀ U s, s ∈ (wlFixpoint L A B k).sections U → BijForth (wlFixpoint L A B k) s := by
  have hfix : wlFixpoint L A B k ≤ bijForthStep L A B k (wlFixpoint L A B k) :=
    (OrderHom.map_gfp (bijForthStep L A B k)).symm.le
  exact (le_bijForthStep_iff.1 hfix).2

theorem le_wlFixpoint {S : Subpresheaf (localIsoPresheaf L A B k)}
    (hS : ∀ U s, s ∈ S.sections U → BijForth S s) : S ≤ wlFixpoint L A B k := by
  apply OrderHom.le_gfp
  exact le_bijForthStep_iff.2 ⟨le_rfl, hS⟩

end WLLemmas

/-! ### `ℤ`-linear global sections, `ℤ`-extendability, and cohomological algorithms (Section 4) -/

/-- A `ℤ`-linear global section `{r_U ∈ ℤ𝒮(U)}_{U ∈ P}` of a subpresheaf `𝒮` (Section 4.2). -/
@[ext]
structure ZGlobalSection {P : Type u} [Preorder P] {F : Pᵒᵖ ⥤ Type w} (S : Subpresheaf F) where
  /-- The formal `ℤ`-linear combination of local sections over each context `U`. -/
  val : ∀ U : P, S.sections U →₀ ℤ
  /-- Compatibility with restriction maps along `U' ≤ U`. -/
  compat : ∀ {U' U : P} (h : U' ≤ U), (val U).mapDomain (S.restrictMap h) = val U'

/-- A local section `s ∈ 𝒮(C)` is `ℤ`-extendable (`ℤext(𝒮, s)`) if there is a `ℤ`-linear global
section `r` of `𝒮` with `r_C = 1 · s` (Section 4.2). -/
def ZExt {P : Type u} [Preorder P] {F : Pᵒᵖ ⥤ Type w}
    (S : Subpresheaf F) {C : P} (s : F.obj (op C)) : Prop :=
  ∃ (hs : s ∈ S.sections C) (r : ZGlobalSection S), r.val C = Finsupp.single ⟨s, hs⟩ 1

theorem zExt_iff {P : Type u} [Preorder P] {F : Pᵒᵖ ⥤ Type w}
    {S : Subpresheaf F} {C : P} {s : F.obj (op C)} :
    ZExt S s ↔
      ∃ (hs : s ∈ S.sections C) (r : ZGlobalSection S), r.val C = Finsupp.single ⟨s, hs⟩ 1 := by rfl

theorem ZExt.mono {P : Type u} [Preorder P] {F : Pᵒᵖ ⥤ Type w}
    {S T : Subpresheaf F} (hST : S ≤ T) {C : P} {s : F.obj (op C)} (h : ZExt S s) :
    ZExt T s := by
  have hle : ∀ U, S.sections U ⊆ T.sections U := Subpresheaf.le_iff.1 hST
  rcases h with ⟨hs, r, hr⟩
  refine ⟨hle C hs,
    { val := fun U ↦ (r.val U).mapDomain fun x ↦ ⟨x.1, hle U x.2⟩
      compat := fun {U' U} hle' ↦ by
        rw [← Finsupp.mapDomain_comp]
        have hcomp :
            (T.restrictMap hle' ∘ fun x : S.sections U ↦ (⟨x.1, hle U x.2⟩ : T.sections U)) =
              (fun x : S.sections U' ↦ (⟨x.1, hle U' x.2⟩ : T.sections U')) ∘
                S.restrictMap hle' := rfl
        rw [hcomp, Finsupp.mapDomain_comp, r.compat hle'] }, ?_⟩
  dsimp only
  rw [hr, Finsupp.mapDomain_single]

/-- The monotone operator `(·)^{ℤ↓}` on subpresheaves of `ℋ_k(A, B)` (Section 4.3.1): the largest
subpresheaf of `𝒮` whose sections satisfy both `Forth(𝒮, s)` and `ℤext(𝒮, s)`. -/
def cohomForthStep (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) :
    Subpresheaf (localHomPresheaf L A B k) →o Subpresheaf (localHomPresheaf L A B k) where
  toFun S := S.filter fun _ s ↦ Forth S s ∧ ZExt S s
  monotone' _ _ hST :=
    Subpresheaf.le_filter_iff.2
      ⟨(Subpresheaf.filter_le _ _).trans hST, fun _ _ hs ↦
        have hq := (Subpresheaf.le_filter_iff.1 le_rfl).2 _ _ hs
        ⟨hq.1.mono hST, hq.2.mono hST⟩⟩

section CohomConsistencyDefs

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

/-- Greatest fixpoint `overline{𝒮}^{ℤ}` of `(·)^{ℤ↓}` below `𝒮` (Section 4.3.1). -/
def cohomConsistencyFixpoint (S : Subpresheaf (localHomPresheaf L A B k)) :
    Subpresheaf (localHomPresheaf L A B k) :=
  (OrderHom.const _ S ⊓ cohomForthStep L A B k).gfp

/-- `cohomConsistencyFixpoint S` is contained in `S`. -/
theorem cohomConsistencyFixpoint_le (S : Subpresheaf (localHomPresheaf L A B k)) :
    cohomConsistencyFixpoint S ≤ S :=
  OrderHom.gfp_const_inf_le (cohomForthStep L A B k) S

/-- Every section of `cohomConsistencyFixpoint S` satisfies both `Forth` and `ZExt`. -/
theorem cohomConsistencyFixpoint_props (S : Subpresheaf (localHomPresheaf L A B k)) :
    ∀ U s, s ∈ (cohomConsistencyFixpoint S).sections U →
      Forth (cohomConsistencyFixpoint S) s ∧ ZExt (cohomConsistencyFixpoint S) s := by
  have hfix : cohomConsistencyFixpoint S ≤
      cohomForthStep L A B k (cohomConsistencyFixpoint S) := by
    have hmap := (OrderHom.map_gfp (OrderHom.const _ S ⊓ cohomForthStep L A B k)).symm.le
    exact hmap.trans inf_le_right
  exact (Subpresheaf.le_filter_iff.1 hfix).2

/-- Any subpresheaf `T ≤ S` whose sections satisfy `Forth` and `ZExt` lies below
`cohomConsistencyFixpoint S`. -/
theorem le_cohomConsistencyFixpoint {S T : Subpresheaf (localHomPresheaf L A B k)}
    (hTS : T ≤ S) (hT : ∀ U s, s ∈ T.sections U → Forth T s ∧ ZExt T s) :
    T ≤ cohomConsistencyFixpoint S := by
  apply OrderHom.le_gfp
  exact le_inf hTS (Subpresheaf.le_filter_iff.2 ⟨le_rfl, hT⟩)

end CohomConsistencyDefs

/-- Definition 4: Cohomological `k`-consistency (`A →_k^ℤ B`). The instance `(A, B)` is
cohomologically `k`-consistent if `overline{ℋ_k(A, B)}^ℤ` is non-empty. -/
def CohomKConsistent (L : Language.{u, v}) (k : ℕ) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  (cohomConsistencyFixpoint (⊤ : Subpresheaf (localHomPresheaf L A B k))).Nonempty

section CohomWLDefs

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

theorem cohomKConsistent_iff :
    CohomKConsistent L k A B ↔
      (cohomConsistencyFixpoint (⊤ : Subpresheaf (localHomPresheaf L A B k))).Nonempty := by rfl

/-- View a subpresheaf `𝒮 ⊆ ℐ_k(A, B)` as a subpresheaf of `ℋ_k(A, B)`. -/
def Subpresheaf.toLocalHom (S : Subpresheaf (localIsoPresheaf L A B k)) :
    Subpresheaf (localHomPresheaf L A B k) where
  sections U := { s | ∃ t : PartialIso L A B U.carrier, t ∈ S.sections U ∧ t.toPartialHom = s }
  down_closed {U' U} h {s} hs := by
    rcases hs with ⟨t, ht, rfl⟩
    exact ⟨t.restrict h, S.down_closed h ht, rfl⟩

theorem Subpresheaf.mem_toLocalHom_iff (S : Subpresheaf (localIsoPresheaf L A B k))
    {U : SubsetsLE A k} {s : PartialHom L A B U.carrier} :
    s ∈ S.toLocalHom.sections U ↔
      ∃ t : PartialIso L A B U.carrier, t ∈ S.sections U ∧ t.toPartialHom = s := by rfl

/-- The inverse subpresheaf `𝒮⁻¹ ⊆ ℐ_k(B, A)` of a subpresheaf `𝒮 ⊆ ℐ_k(A, B)`
(Section 4.3.2). -/
def Subpresheaf.inv (S : Subpresheaf (localIsoPresheaf L A B k)) :
    Subpresheaf (localIsoPresheaf L B A k) where
  sections V := { t | t.symmOnImage ∈ S.sections t.imageSubsetsLE }
  down_closed {V' V} h {t} ht := by
    let t' : PartialIso L B A V.carrier := t
    change (t'.restrict h).symmOnImage ∈ S.sections (t'.restrict h).imageSubsetsLE
    have hle : (t'.restrict h).imageSubsetsLE ≤ t'.imageSubsetsLE :=
      t'.toPartialHom.imageSubsetsLE_restrict_le h
    have hres : t'.symmOnImage.restrict hle ∈ S.sections (t'.restrict h).imageSubsetsLE :=
      S.down_closed hle ht
    have heq : (t'.restrict h).symmOnImage = t'.symmOnImage.restrict hle := by
      apply DFunLike.ext
      intro y
      have hsymm := congrFun (congrArg DFunLike.coe (t'.symm_restrict_eq h))
        ⟨y.1, (t'.restrict h).carrier_imageSubsetsLE ▸ y.2⟩
      rw [PartialIso.symmOnImage_apply, PartialIso.restrict_apply, PartialIso.symmOnImage_apply]
      simpa only [PartialIso.restrict_apply] using hsymm
    exact heq.symm ▸ hres

theorem Subpresheaf.inv_mono {S T : Subpresheaf (localIsoPresheaf L A B k)} (hST : S ≤ T) :
    S.inv ≤ T.inv := by
  intro _ _ ht
  exact Subpresheaf.le_iff.1 hST _ ht

theorem Subpresheaf.mem_inv_iff (S : Subpresheaf (localIsoPresheaf L A B k))
    {V : SubsetsLE B k} (t : PartialIso L B A V.carrier) :
    t ∈ S.inv.sections V ↔ t.symmOnImage ∈ S.sections t.imageSubsetsLE := by rfl

theorem Subpresheaf.symmOnImage_mem_inv {S : Subpresheaf (localIsoPresheaf L A B k)}
    {U : SubsetsLE A k} {s : PartialIso L A B U.carrier} (hs : s ∈ S.sections U) :
    s.symmOnImage ∈ S.inv.sections s.imageSubsetsLE := by
  rw [Subpresheaf.mem_inv_iff]
  have hdom : s.symmOnImage.imageSubsetsLE = U := s.symmOnImage_imageSubsetsLE
  have hsub : s.symmOnImage.imageSubsetsLE ≤ U := hdom.le
  have hmem : s.restrict hsub ∈ S.sections s.symmOnImage.imageSubsetsLE := S.down_closed hsub hs
  have heq : s.symmOnImage.symmOnImage = s.restrict hsub := by
    apply DFunLike.ext
    intro x
    have hxU : x.1 ∈ U.carrier := hsub x.2
    have hmem' : s ⟨x.1, hxU⟩ ∈ Set.range s := ⟨⟨x.1, hxU⟩, rfl⟩
    have hy : s.symmOnImage ⟨s ⟨x.1, hxU⟩, s.carrier_imageSubsetsLE.symm ▸ hmem'⟩ = x.1 := by
      rw [PartialIso.symmOnImage_apply]
      exact s.symm_apply_apply ⟨x.1, hxU⟩
    have harg : (⟨x.1, s.symmOnImage.carrier_imageSubsetsLE ▸ x.2⟩ : Set.range s.symmOnImage) =
        ⟨s.symmOnImage ⟨s ⟨x.1, hxU⟩, s.carrier_imageSubsetsLE.symm ▸ hmem'⟩,
          ⟨⟨s ⟨x.1, hxU⟩, s.carrier_imageSubsetsLE.symm ▸ hmem'⟩, rfl⟩⟩ :=
      Subtype.ext hy.symm
    rw [PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply, PartialIso.restrict_apply]
  exact heq.symm ▸ hmem

/-- `ℤ`-bi-extendability `ℤbext(𝒮, s)` (Section 4.3.2): both `s` is `ℤ`-extendable in `𝒮` and
`s⁻¹` is `ℤ`-extendable in `𝒮⁻¹`. -/
def ZBext (S : Subpresheaf (localIsoPresheaf L A B k)) {U : SubsetsLE A k}
    (s : PartialIso L A B U.carrier) : Prop :=
  ZExt S s ∧ ZExt S.inv s.symmOnImage

theorem zBext_iff {S : Subpresheaf (localIsoPresheaf L A B k)} {U : SubsetsLE A k}
    {s : PartialIso L A B U.carrier} :
    ZBext S s ↔ ZExt S s ∧ ZExt S.inv s.symmOnImage := by rfl

theorem ZBext.mono {S T : Subpresheaf (localIsoPresheaf L A B k)} (hST : S ≤ T)
    {U : SubsetsLE A k} {s : PartialIso L A B U.carrier} (h : ZBext S s) : ZBext T s :=
  ⟨h.1.mono hST, h.2.mono (Subpresheaf.inv_mono hST)⟩

end CohomWLDefs

/-- The monotone operator `(·)^{ℤ#}` on subpresheaves of `ℐ_k(A, B)` (Section 4.3.2): the largest
subpresheaf of `𝒮` whose sections satisfy both `BijForth(𝒮, s)` and `ℤbext(𝒮, s)`. -/
def cohomWLStep (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (k : ℕ) :
    Subpresheaf (localIsoPresheaf L A B k) →o Subpresheaf (localIsoPresheaf L A B k) where
  toFun S := S.filter fun _ s ↦ BijForth S s ∧ ZBext S s
  monotone' _ _ hST :=
    Subpresheaf.le_filter_iff.2
      ⟨(Subpresheaf.filter_le _ _).trans hST, fun _ _ hs ↦
        have hq := (Subpresheaf.le_filter_iff.1 le_rfl).2 _ _ hs
        ⟨hq.1.mono hST, hq.2.mono hST⟩⟩

section CohomWLFixpointDefs

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {k : ℕ}

/-- Greatest fixpoint `overline{overline{𝒮}}^{ℤ}` of `(·)^{ℤ#}` below `𝒮` (Section 4.3.2). -/
def cohomWLFixpoint (S : Subpresheaf (localIsoPresheaf L A B k)) :
    Subpresheaf (localIsoPresheaf L A B k) :=
  (OrderHom.const _ S ⊓ cohomWLStep L A B k).gfp

/-- `cohomWLFixpoint S` is contained in `S`. -/
theorem cohomWLFixpoint_le (S : Subpresheaf (localIsoPresheaf L A B k)) :
    cohomWLFixpoint S ≤ S :=
  OrderHom.gfp_const_inf_le (cohomWLStep L A B k) S

/-- Every section of `cohomWLFixpoint S` satisfies both `BijForth` and `ZBext`. -/
theorem cohomWLFixpoint_props (S : Subpresheaf (localIsoPresheaf L A B k)) :
    ∀ U s, s ∈ (cohomWLFixpoint S).sections U →
      BijForth (cohomWLFixpoint S) s ∧ ZBext (cohomWLFixpoint S) s := by
  have hfix : cohomWLFixpoint S ≤ cohomWLStep L A B k (cohomWLFixpoint S) := by
    have hmap := (OrderHom.map_gfp (OrderHom.const _ S ⊓ cohomWLStep L A B k)).symm.le
    exact hmap.trans inf_le_right
  exact (Subpresheaf.le_filter_iff.1 hfix).2

/-- Any subpresheaf `T ≤ S` whose sections satisfy `BijForth` and `ZBext` lies below
`cohomWLFixpoint S`. -/
theorem le_cohomWLFixpoint {S T : Subpresheaf (localIsoPresheaf L A B k)}
    (hTS : T ≤ S) (hT : ∀ U s, s ∈ T.sections U → BijForth T s ∧ ZBext T s) :
    T ≤ cohomWLFixpoint S := by
  apply OrderHom.le_gfp
  exact le_inf hTS (Subpresheaf.le_filter_iff.2 ⟨le_rfl, hT⟩)

end CohomWLFixpointDefs

/-- Definition 6: Cohomological `k`-Weisfeiler–Leman equivalence (`A ≡_k^ℤ B`). The instance
`(A, B)` is cohomologically `k`-equivalent if `overline{overline{ℐ_k(A, B)}}^ℤ` is non-empty. -/
def CohomKWLEquiv (L : Language.{u, v}) (k : ℕ) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  (cohomWLFixpoint (⊤ : Subpresheaf (localIsoPresheaf L A B k))).Nonempty

theorem cohomKWLEquiv_iff {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {k : ℕ} :
    CohomKWLEquiv L k A B ↔
      (cohomWLFixpoint (⊤ : Subpresheaf (localIsoPresheaf L A B k))).Nonempty := by rfl

attribute [nolint defsWithUnderscore]
  BijForth CohomKConsistent CohomKWLEquiv Forth GlobalSection HasArityLE KConsistent KWLEquiv
  PartialHom.castDom PartialHom.comp PartialHom.id PartialHom.imageSubsetsLE
  PartialHom.instFunLikeElem PartialHom.ofHom PartialHom.restrict PartialHom.toFun
  PartialIso.castDom PartialIso.comp PartialIso.id PartialIso.imageSubsetsLE
  PartialIso.instFunLikeElem PartialIso.ofEquiv PartialIso.restrict PartialIso.symm
  PartialIso.symmOnImage Subpresheaf.HasGlobalSection Subpresheaf.IsFlasque Subpresheaf.Nonempty
  Subpresheaf.filter Subpresheaf.freeAbelianPresheaf Subpresheaf.homVal
  Subpresheaf.instCompleteLattice Subpresheaf.inv Subpresheaf.isoVal Subpresheaf.mkGlobalSection
  Subpresheaf.restrictMap Subpresheaf.sections Subpresheaf.toFunctor Subpresheaf.toLocalHom
  SubsetsLE.carrier SubsetsLE.castLE SubsetsLE.empty SubsetsLE.insert SubsetsLE.instOrderBot
  SubsetsLE.instPartialOrder SubsetsLE.inter SubsetsLE.ofTuple SubsetsLE.pair SubsetsLE.singleton
  ZBext ZExt ZGlobalSection.val bijForthStep coflasquification cohomConsistencyFixpoint
  cohomForthStep cohomWLFixpoint cohomWLStep forthStep globalSectionEquiv homPresheaf isoPresheaf
  localHomPresheaf localIsoPresheaf wlFixpoint

end Papers.lipics_mfcs_2022_75
