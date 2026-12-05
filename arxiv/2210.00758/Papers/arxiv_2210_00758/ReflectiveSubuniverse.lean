module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Reflective Subuniverses, Existential Types, and Universal Types

This module formalizes the type-theoretic metalanguage and reflective-subuniverse theory of
Sections 2 and 3.1 of Jonathan Sterling's *"Reflections on existential types"* (`arXiv:2210.00758`):

- Propositions, sets, contractibility, fibers, embeddings, and equivalences
  (`def:propositions-and-sets`, `def:contractibility`, `def:emb+equiv`, `main.tex:1205-1235`).
- Tarski-style universes, closure under types, reflections of types, replete subuniverses, and
  reflective subuniverses (`def:universe`, `def:closure-under-types`, `def:reflection`,
  `def:subuniverse`, `def:reflective-subuniverse`, `main.tex:1244-1334`).
- Uniqueness of reflections, reflection of closed types, and closure of reflective subuniverses
  under limit constructors (products, dependent products, identification types;
  `main.tex:1300-1345`).
- Idempotent monad structure (`μ : ◯ (◯ A) ≃ ◯ A`) and closure of essentially modal types under
  modal types, products, function spaces, dependent products, and retracts
  (Section 2.1, `main.tex:407-462`).
- Modal derivation of existential types (`∃ x : A, B x := ◯ (Σ x : A, B x)`) and universal types
  (`∀ x : A, B x := ◯ (Π x : A, B x)`) with formation, introduction, elimination, computation
  (`β`), and extensionality (`η`) rules (Sections 2.2, 2.3, and 2.4.1, `main.tex:487-975`).
-/

public section

namespace Papers.arxiv_2210_00758

universe u v w

/-! ## Section 3.1: Propositions, Sets, Contractibility, Fibers, Embeddings, Equivalences -/

/-- A type `A` is a *proposition* when any two elements can be identified
(`def:propositions-and-sets`, `main.tex:1205-1211`). -/
public def IsProp (A : Type u) : Prop :=
  ∀ x y : A, x = y

/-- A type `A` is a *set* when every identification type `x = y` is a proposition
(`def:propositions-and-sets`, `main.tex:1205-1211`). -/
public def IsSet (A : Type u) : Prop :=
  ∀ (x y : A) (p q : x = y), p = q

/-- Every Lean type is a set since `Eq` lives in `Prop`. -/
public theorem isSet_all (A : Type u) : IsSet A :=
  fun _ _ _ _ ↦ rfl

/-- `IsProp A` coincides with `Subsingleton A`. -/
public theorem isProp_iff_subsingleton (A : Type u) : IsProp A ↔ Subsingleton A :=
  ⟨fun h ↦ ⟨h⟩, fun h x y ↦ h.elim x y⟩

/-- Characterization of `IsProp A` as pairwise equality of all elements. -/
public theorem isProp_iff {A : Type u} : IsProp A ↔ ∀ x y : A, x = y :=
  Iff.rfl

/-- Applying an `IsProp` witness to two elements yields their equality. -/
public theorem IsProp.elim {A : Type u} (h : IsProp A) (x y : A) : x = y :=
  h x y

/-- A type `A` is *contractible* when it has a center `a : A` with every `x : A` identified
with `a` (`def:contractibility`, `main.tex:1213-1219`). -/
public structure IsContr (A : Type u) : Type u where
  /-- The center of contraction. -/
  center : A
  /-- Every element is equal to the center. -/
  contr : ∀ x : A, center = x

/-- Equivalence between `IsContr A` and Mathlib's `Unique A`. -/
public def isContrEquivUnique (A : Type u) : IsContr A ≃ Unique A where
  toFun h := ⟨⟨h.center⟩, fun x ↦ (h.contr x).symm⟩
  invFun h := ⟨h.default, fun x ↦ (h.uniq x).symm⟩
  left_inv h := by cases h; rfl
  right_inv h := by
    cases h with
    | mk inst uniq =>
      cases inst
      rfl

/-- Any contractible type is a proposition. -/
public theorem IsContr.isProp {A : Type u} (h : IsContr A) : IsProp A :=
  fun x y ↦ (h.contr x).symm.trans (h.contr y)

/-- `IsContr A` is itself a proposition (any two contractibility witnesses agree). -/
public theorem isProp_isContr (A : Type u) : IsProp (IsContr A) := by
  intro h₁ h₂
  cases h₁ with
  | mk c₁ p₁ =>
    cases h₂ with
    | mk c₂ p₂ =>
      have hc : c₁ = c₂ := p₁ c₂
      subst hc
      rfl

/-- The *fiber* of a function `f : A → B` at `b : B` (`main.tex:1221-1227`). -/
@[ext]
public structure Fiber {A : Type u} {B : Type v} (f : A → B) (b : B) : Type u where
  /-- The domain element in the fiber. -/
  point : A
  /-- Witness that `f point = b`. -/
  eq : f point = b

/-- A function `f : A → B` is an *embedding* when each of its fibers is a proposition
(`def:emb+equiv`, `main.tex:1229-1235`). -/
public def IsEmbedding {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ b : B, IsProp (Fiber f b)

/-- A function `f : A → B` is an *equivalence* when each of its fibers is contractible
(`def:emb+equiv`, `main.tex:1229-1235`). -/
@[expose]
public def IsEquiv {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  ∀ b : B, IsContr (Fiber f b)

/-- `IsEmbedding f` is equivalent to `Function.Injective f`. -/
public theorem isEmbedding_iff_injective {A : Type u} {B : Type v} (f : A → B) :
    IsEmbedding f ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    have := h (f y) ⟨x, hxy⟩ ⟨y, rfl⟩
    exact congrArg Fiber.point this
  · intro hinj b x y
    ext
    exact hinj (x.eq.trans y.eq.symm)

/-- Extract a two-sided `Equiv` from an `IsEquiv` witness. -/
public def IsEquiv.toEquiv {A : Type u} {B : Type v} {f : A → B} (hf : IsEquiv f) : A ≃ B where
  toFun := f
  invFun b := (hf b).center.point
  left_inv a := congrArg Fiber.point ((hf (f a)).contr ⟨a, rfl⟩)
  right_inv b := (hf b).center.eq

/-- Construct an `IsEquiv` witness from a Mathlib `Equiv`. -/
public def isEquivOfEquiv {A : Type u} {B : Type v} (e : A ≃ B) : IsEquiv e :=
  fun b ↦
    { center := ⟨e.symm b, e.apply_symm_apply b⟩
      contr := fun ⟨a, ha⟩ ↦ by
        ext
        exact e.injective ((e.apply_symm_apply b).trans ha.symm) }

/-- Construct an `IsEquiv` witness from a function with a left and right inverse. -/
public def isEquiv_of_inverse {A : Type u} {B : Type v} {f : A → B} (g : B → A)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ b, f (g b) = b) : IsEquiv f :=
  isEquivOfEquiv (Equiv.mk f g hleft hright)

/-- Every equivalence is an embedding. -/
public theorem IsEquiv.isEmbedding {A : Type u} {B : Type v} {f : A → B} (hf : IsEquiv f) :
    IsEmbedding f :=
  fun b ↦ (hf b).isProp

/-- `IsEquiv f` is a proposition (contractibility of fibers is unique). -/
public theorem isProp_isEquiv {A : Type u} {B : Type v} (f : A → B) : IsProp (IsEquiv f) := by
  intro h₁ h₂
  funext b
  exact isProp_isContr (Fiber f b) (h₁ b) (h₂ b)

/-- `Nonempty (IsEquiv f)` holds iff `Function.Bijective f`. -/
public theorem nonempty_isEquiv_iff_bijective {A : Type u} {B : Type v} (f : A → B) :
    Nonempty (IsEquiv f) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨hf⟩
    exact hf.toEquiv.bijective
  · intro hbij
    exact ⟨isEquivOfEquiv (Equiv.ofBijective f hbij)⟩

/-! ## Section 3.1: Universes, Closure, Reflections, and Reflective Subuniverses -/

/-- A Tarski-style *universe* consists of a type of codes `Carrier` equipped with a decoding
family `El` (`def:universe`, `main.tex:1244-1250`). -/
public structure Universe : Type (max (u + 1) (v + 1)) where
  /-- The type of codes of the universe. -/
  Carrier : Type v
  /-- The decoding family sending each code `A : Carrier` to its type `El A`. -/
  El : Carrier → Type u

/-- A universe `U` is *closed under* a type `A` (`A ∈ U`) when there is a code `code : U.Carrier`
and an equivalence `U.El code ≃ A` (`def:closure-under-types`, `main.tex:1257-1266`). -/
public structure ClosedUnder (U : Universe.{u, v}) (A : Type w) : Type (max u v w) where
  /-- The code `⌊A⌋ : U` representing `A`. -/
  code : U.Carrier
  /-- The equivalence `El_U ⌊A⌋ ≃ A`. -/
  equiv : U.El code ≃ A

/-- Closure under types is preserved by equivalences. -/
public def ClosedUnder.ofEquiv {U : Universe.{u, v}} {A : Type w} {B : Type*}
    (h : ClosedUnder U A) (e : A ≃ B) : ClosedUnder U B where
  code := h.code
  equiv := h.equiv.trans e

/-- Every decoded element `U.El c` is closed in `U`. -/
public def Universe.closedUnder_el (U : Universe.{u, v}) (c : U.Carrier) :
    ClosedUnder U (U.El c) where
  code := c
  equiv := Equiv.refl _

/-- Precomposition with `η : A → R` into a target type `B` (`eqn:reflection-precmp`,
`main.tex:1277-1280`). -/
public def precomp {A : Type w} {R : Type u} (η : A → R) (B : Type u) : (R → B) → (A → B) :=
  fun f ↦ f ∘ η

/-- Evaluation of `precomp η B f` at `a`. -/
@[simp]
public theorem precomp_apply {A : Type w} {R : Type u} (η : A → R) (B : Type u)
    (f : R → B) (a : A) : precomp η B f a = f (η a) := by
  rfl

/-- Equality of `precomp η B f` with `f ∘ η`. -/
public theorem precomp_eq_comp {A : Type w} {R : Type u} (η : A → R) (B : Type u)
    (f : R → B) : precomp η B f = f ∘ η := by
  rfl

/-- A *reflection* of a type `A` in a universe `U` consists of a code `code : U.Carrier`
(`A|_U`), a unit map `η : A → U.El code`, and a witness that precomposition `B^{η}` is an
equivalence for every `B : U.Carrier` (`def:reflection`, `main.tex:1271-1287`). -/
public structure Reflection (U : Universe.{u, v}) (A : Type w) : Type (max u v w) where
  /-- The reflection code `A|_U : U`. -/
  code : U.Carrier
  /-- The unit map `η_A : A → El_U (A|_U)`. -/
  unit : A → U.El code
  /-- Universal property: precomposition along `unit` into any `B : U` is an equivalence. -/
  isEquiv_precomp : ∀ B : U.Carrier, IsEquiv (precomp unit (U.El B))

/-- The recursion principle `rec_{A|_U}^B : (A → B) → (A|_U → B)` inverse to precomposition
(`def:reflection`, `main.tex:1282-1285`). -/
public def Reflection.elim {U : Universe.{u, v}} {A : Type w} (r : Reflection U A)
    (B : U.Carrier) : (A → U.El B) → (U.El r.code → U.El B) :=
  (r.isEquiv_precomp B).toEquiv.symm

/-- Computation law (`β`): `elim B f (unit a) = f a`. -/
@[simp]
public theorem Reflection.elim_unit {U : Universe.{u, v}} {A : Type w} (r : Reflection U A)
    (B : U.Carrier) (f : A → U.El B) (a : A) :
    r.elim B f (r.unit a) = f a :=
  congrFun ((r.isEquiv_precomp B).toEquiv.apply_symm_apply f) a

/-- Extensionality law (`η`): two maps `u, v : A|_U → B` into `B : U` agreeing after `unit`
are equal. -/
public theorem Reflection.ext {U : Universe.{u, v}} {A : Type w} (r : Reflection U A)
    (B : U.Carrier) {u v : U.El r.code → U.El B}
    (h : ∀ a : A, u (r.unit a) = v (r.unit a)) : u = v :=
  (r.isEquiv_precomp B).toEquiv.injective (funext h)

/-- Uniqueness of the recursion principle: any `g : A|_U → B` extending `f` along `unit`
equals `r.elim B f`. -/
public theorem Reflection.elim_unique {U : Universe.{u, v}} {A : Type w} (r : Reflection U A)
    (B : U.Carrier) (f : A → U.El B) {g : U.El r.code → U.El B}
    (hg : ∀ a : A, g (r.unit a) = f a) : g = r.elim B f :=
  r.ext B fun a ↦ (hg a).trans (r.elim_unit B f a).symm

/-- A universe `U` reflects a type `A` when `Reflection U A` is inhabited
(`def:reflection`, `main.tex:1271-1287`). -/
public def Reflects (U : Universe.{u, v}) (A : Type w) : Prop :=
  Nonempty (Reflection U A)

/-- Construct `Reflects U A` from an explicit `Reflection U A`. -/
public theorem Reflection.reflects {U : Universe.{u, v}} {A : Type w}
    (r : Reflection U A) : Reflects U A :=
  ⟨r⟩

/-- Characterization of `Reflects U A` as `Nonempty (Reflection U A)`. -/
public theorem reflects_iff {U : Universe.{u, v}} {A : Type w} :
    Reflects U A ↔ Nonempty (Reflection U A) :=
  Iff.rfl

/-- Any two reflections of the same type `A` in `U` are uniquely isomorphic compatible with their
units (`main.tex:1300-1301`). -/
public theorem reflection_unique_iso {U : Universe.{u, v}} {A : Type w}
    (r₁ r₂ : Reflection U A) :
    ∃! e : U.El r₁.code ≃ U.El r₂.code, ∀ a : A, e (r₁.unit a) = r₂.unit a := by
  let toF : U.El r₁.code → U.El r₂.code := r₁.elim r₂.code r₂.unit
  let invF : U.El r₂.code → U.El r₁.code := r₂.elim r₁.code r₁.unit
  have hleft : ∀ x, invF (toF x) = x := by
    have hcomp : invF ∘ toF = id := r₁.ext r₁.code fun a ↦ by
      simp only [Function.comp_apply, id_eq, toF, invF, Reflection.elim_unit]
    exact fun x ↦ congrFun hcomp x
  have hright : ∀ y, toF (invF y) = y := by
    have hcomp : toF ∘ invF = id := r₂.ext r₂.code fun a ↦ by
      simp only [Function.comp_apply, id_eq, toF, invF, Reflection.elim_unit]
    exact fun y ↦ congrFun hcomp y
  refine ⟨Equiv.mk toF invF hleft hright, fun a ↦ r₁.elim_unit r₂.code r₂.unit a, ?_⟩
  intro e he
  ext x
  have : (e : U.El r₁.code → U.El r₂.code) = toF :=
    r₁.ext r₂.code fun a ↦ (he a).trans (r₁.elim_unit r₂.code r₂.unit a).symm
  exact congrFun this x

/-- A universe reflects any type `A` that it is closed under (`main.tex:1301-1303`). -/
public def ClosedUnder.reflection {U : Universe.{u, v}} {A : Type w}
    (h : ClosedUnder U A) : Reflection U A where
  code := h.code
  unit := h.equiv.symm
  isEquiv_precomp B :=
    isEquiv_of_inverse (fun g ↦ g ∘ h.equiv)
      (fun f ↦ funext fun x ↦ by simp [precomp])
      (fun g ↦ funext fun a ↦ by simp [precomp])

/-- A *subuniverse* `U ⊆ V` is a replete predicate on the codes of `V`
(`def:subuniverse`, `main.tex:1306-1313`). -/
public structure Subuniverse (V : Universe.{u, v}) : Type (max u v) where
  /-- Predicate picking out the modal codes in `V`. -/
  Mem : V.Carrier → Prop
  /-- Repleteness: equivalence with a member implies membership. -/
  replete : ∀ {A B : V.Carrier}, (V.El A ≃ V.El B) → Mem B → Mem A

/-- View a subuniverse `U ⊆ V` as a `Universe` whose codes are `{ A : V.Carrier // U.Mem A }`. -/
@[expose]
public def Subuniverse.toUniverse {V : Universe.{u, v}} (U : Subuniverse V) :
    Universe.{u, v} where
  Carrier := Subtype U.Mem
  El A := V.El A.1

/-- Membership in a subuniverse `U ⊆ V` is equivalent to `U.toUniverse` being closed under
`V.El A`. -/
public theorem Subuniverse.mem_iff_closedUnder {V : Universe.{u, v}} (U : Subuniverse V)
    (A : V.Carrier) : U.Mem A ↔ Nonempty (ClosedUnder U.toUniverse (V.El A)) := by
  constructor
  · intro hA
    exact ⟨⟨⟨A, hA⟩, Equiv.refl _⟩⟩
  · rintro ⟨⟨⟨B, hB⟩, e⟩⟩
    exact U.replete e.symm hB

/-- A subuniverse `U ⊆ V` is *reflective* in `V` when every `A : V` is reflected in `U`
(`def:reflective-subuniverse`, `main.tex:1318-1323`). -/
public def Subuniverse.IsReflective {V : Universe.{u, v}} (U : Subuniverse V) : Prop :=
  ∀ A : V.Carrier, Reflects U.toUniverse (V.El A)

/-- Characterization of `U.IsReflective`. -/
public theorem Subuniverse.isReflective_iff {V : Universe.{u, v}} (U : Subuniverse V) :
    U.IsReflective ↔ ∀ A : V.Carrier, Reflects U.toUniverse (V.El A) :=
  Iff.rfl

/-- Data-carrying *reflective subuniverse* `V_◯ ⊆ V` equipping each `A : V` with a chosen
reflection `◯ A : U` (`main.tex:1325-1334`). -/
public structure ReflectiveSubuniverse (V : Universe.{u, v}) : Type (max u v) where
  /-- The underlying replete subuniverse. -/
  sub : Subuniverse V
  /-- The reflector assigning to each `A : V` its reflection `◯ A` in `sub`. -/
  reflect : ∀ A : V.Carrier, Reflection sub.toUniverse (V.El A)

/-- From `U.IsReflective`, choose a `ReflectiveSubuniverse` structure. -/
public noncomputable def Subuniverse.IsReflective.toReflectiveSubuniverse {V : Universe.{u, v}}
    {U : Subuniverse V} (h : U.IsReflective) : ReflectiveSubuniverse V where
  sub := U
  reflect A := Classical.choice (h A)

/-- The underlying subuniverse of `h.toReflectiveSubuniverse` is `U`. -/
@[simp]
public theorem Subuniverse.IsReflective.toReflectiveSubuniverse_sub {V : Universe.{u, v}}
    {U : Subuniverse V} (h : U.IsReflective) :
    h.toReflectiveSubuniverse.sub = U := by
  rfl

namespace ReflectiveSubuniverse

variable {V : Universe.{u, v}} (R : ReflectiveSubuniverse V)

/-- The reflector operator `◯ : V → U` sending `A : V` to `◯ A : U` (`main.tex:1325-1334`). -/
public def mod (A : V.Carrier) : Subtype R.sub.Mem :=
  (R.reflect A).code

/-- The unit `η_A : A → ◯ A` of the reflector. -/
public def eta (A : V.Carrier) : V.El A → V.El (R.mod A).1 :=
  (R.reflect A).unit

/-- The modal elimination operator `bind` into any modal target `C : U` (`main.tex:366-375`). -/
public def bind {A : V.Carrier} {C : Subtype R.sub.Mem}
    (u : V.El (R.mod A).1) (f : V.El A → V.El C.1) : V.El C.1 :=
  (R.reflect A).elim C f u

/-- Computation rule `◯-comp`: `bind (η_A a) f = f a` (`main.tex:381-389`). -/
@[simp]
public theorem bind_eta {A : V.Carrier} {C : Subtype R.sub.Mem}
    (a : V.El A) (f : V.El A → V.El C.1) :
    R.bind (R.eta A a) f = f a :=
  (R.reflect A).elim_unit C f a

/-- Extensionality rule `◯-ext`: functions `u, v : ◯ A → C` agreeing on `η_A` are equal
(`main.tex:391-400`). -/
public theorem mod_ext {A : V.Carrier} {C : Subtype R.sub.Mem}
    {u v : V.El (R.mod A).1 → V.El C.1}
    (h : ∀ a : V.El A, u (R.eta A a) = v (R.eta A a)) : u = v :=
  (R.reflect A).ext C h

/-- Functorial action `◯ f : ◯ A → ◯ B` of the reflector on `f : A → B`. -/
public def map {A B : V.Carrier} (f : V.El A → V.El B) :
    V.El (R.mod A).1 → V.El (R.mod B).1 :=
  fun u ↦ R.bind u (fun a ↦ R.eta B (f a))

/-- `map f (eta A a) = eta B (f a)`. -/
@[simp]
public theorem map_eta {A B : V.Carrier} (f : V.El A → V.El B) (a : V.El A) :
    R.map f (R.eta A a) = R.eta B (f a) :=
  R.bind_eta a (fun x ↦ R.eta B (f x))

/-- `map id = id`. -/
public theorem map_id (A : V.Carrier) : R.map (id : V.El A → V.El A) = id :=
  R.mod_ext fun a ↦ R.map_eta id a

/-- `map (g ∘ f) = map g ∘ map f`. -/
public theorem map_comp {A B C : V.Carrier} (f : V.El A → V.El B) (g : V.El B → V.El C) :
    R.map (g ∘ f) = R.map g ∘ R.map f :=
  R.mod_ext fun a ↦ by simp only [Function.comp_apply, map_eta]

/-- Multiplication `μ_A : ◯ (◯ A) → ◯ A` of the reflection monad (`main.tex:407-417`). -/
public def mu (A : V.Carrier) : V.El (R.mod (R.mod A).1).1 → V.El (R.mod A).1 :=
  fun u ↦ R.bind u id

/-- Left unit law: `μ_A (η_{◯ A} x) = x`. -/
@[simp]
public theorem mu_eta (A : V.Carrier) (x : V.El (R.mod A).1) :
    R.mu A (R.eta (R.mod A).1 x) = x :=
  R.bind_eta x id

/-- Right unit law: `μ_A (map η_A x) = x`. -/
public theorem mu_map_eta (A : V.Carrier) (x : V.El (R.mod A).1) :
    R.mu A (R.map (R.eta A) x) = x := by
  have h : R.mu A ∘ R.map (R.eta A) = id :=
    R.mod_ext fun a ↦ by simp only [Function.comp_apply, id_eq, map_eta, mu_eta]
  exact congrFun h x

/-- Associativity of the reflection monad: `μ_A ∘ μ_{◯ A} = μ_A ∘ map μ_A`. -/
public theorem mu_assoc (A : V.Carrier) :
    R.mu A ∘ R.mu (R.mod A).1 = R.mu A ∘ R.map (R.mu A) :=
  R.mod_ext fun x ↦ by simp only [Function.comp_apply, mu_eta, map_eta]

/-- Idempotence of the reflection monad: `μ_A : ◯ (◯ A) ≃ ◯ A` is an equivalence with inverse
`η_{◯ A}` (`main.tex:413-415`). -/
public def muEquiv (A : V.Carrier) : V.El (R.mod (R.mod A).1).1 ≃ V.El (R.mod A).1 where
  toFun := R.mu A
  invFun := R.eta (R.mod A).1
  left_inv u := by
    have h : R.eta (R.mod A).1 ∘ R.mu A = id :=
      R.mod_ext fun x ↦ by simp only [Function.comp_apply, id_eq, mu_eta]
    exact congrFun h u
  right_inv := R.mu_eta A

/-- Naturality of `μ : ◯ ◯ → ◯` (`main.tex:414-415`). -/
public theorem mu_natural {A B : V.Carrier} (f : V.El A → V.El B) :
    R.map f ∘ R.mu A = R.mu B ∘ R.map (R.map f) :=
  R.mod_ext fun x ↦ by simp only [Function.comp_apply, mu_eta, map_eta]

/-! ### Section 2.1: Essentially modal types (`main.tex:444-462`) -/

/-- A type `A : V` is *essentially modal* when `η_A : A → ◯ A` has a two-sided inverse
(`main.tex:444-446`). -/
public def IsEssentiallyModal (A : V.Carrier) : Prop :=
  Nonempty (IsEquiv (R.eta A))

/-- Every modal type is essentially modal (`main.tex:446-447`). -/
public theorem isEssentiallyModal_of_mem {A : V.Carrier} (hA : R.sub.Mem A) :
    R.IsEssentiallyModal A := by
  let inv : V.El (R.mod A).1 → V.El A := fun u ↦ R.bind (C := ⟨A, hA⟩) u id
  refine ⟨isEquiv_of_inverse inv (fun a ↦ R.bind_eta (C := ⟨A, hA⟩) a id) ?_⟩
  have h : R.eta A ∘ inv = id :=
    R.mod_ext fun a ↦ by simp only [Function.comp_apply, id_eq, inv, bind_eta]
  exact congrFun h

/-- Conversely, every essentially modal type belongs to the replete subuniverse `U`. -/
public theorem mem_of_isEssentiallyModal {A : V.Carrier} (hA : R.IsEssentiallyModal A) :
    R.sub.Mem A := by
  obtain ⟨e⟩ := hA
  exact R.sub.replete e.toEquiv (R.mod A).2

/-- Characterization: `A : V` is essentially modal iff `A ∈ U`. -/
public theorem isEssentiallyModal_iff_mem (A : V.Carrier) :
    R.IsEssentiallyModal A ↔ R.sub.Mem A :=
  ⟨R.mem_of_isEssentiallyModal, R.isEssentiallyModal_of_mem⟩

/-- Closure of essentially modal types under dependent products (and hence products and function
types; `main.tex:452-456`, `main.tex:1339-1342`). -/
public theorem isEssentiallyModal_pi {A : V.Carrier} {B : V.El A → V.Carrier}
    (hB : ∀ x : V.El A, R.IsEssentiallyModal (B x))
    {P : V.Carrier} (eP : V.El P ≃ ∀ x : V.El A, V.El (B x)) :
    R.IsEssentiallyModal P := by
  have hBm : ∀ x, R.sub.Mem (B x) := fun x ↦ R.mem_of_isEssentiallyModal (hB x)
  let evalAt (x : V.El A) : V.El (R.mod P).1 → V.El (B x) :=
    fun u ↦ R.bind (C := ⟨B x, hBm x⟩) u (fun p ↦ eP p x)
  let inv : V.El (R.mod P).1 → V.El P := fun u ↦ eP.symm (fun x ↦ evalAt x u)
  have hleft : ∀ p : V.El P, inv (R.eta P p) = p := by
    intro p
    change eP.symm (fun x ↦ R.bind (C := ⟨B x, hBm x⟩) (R.eta P p) (fun q ↦ eP q x)) = p
    simp only [bind_eta]
    exact eP.symm_apply_apply p
  have hright : ∀ u : V.El (R.mod P).1, R.eta P (inv u) = u := by
    have hcomp : R.eta P ∘ inv = id :=
      R.mod_ext fun p ↦ by simp only [Function.comp_apply, id_eq, hleft]
    exact congrFun hcomp
  exact ⟨isEquiv_of_inverse inv hleft hright⟩

/-- Closure of essentially modal types under binary products (`main.tex:452-453`,
`main.tex:1337-1339`). -/
public theorem isEssentiallyModal_prod {A B P : V.Carrier}
    (hA : R.IsEssentiallyModal A) (hB : R.IsEssentiallyModal B)
    (eP : V.El P ≃ V.El A × V.El B) : R.IsEssentiallyModal P := by
  have hAm := R.mem_of_isEssentiallyModal hA
  have hBm := R.mem_of_isEssentiallyModal hB
  let inv : V.El (R.mod P).1 → V.El P := fun u ↦
    eP.symm (R.bind (C := ⟨A, hAm⟩) u (fun p ↦ (eP p).1),
      R.bind (C := ⟨B, hBm⟩) u (fun p ↦ (eP p).2))
  have hleft : ∀ p, inv (R.eta P p) = p := fun p ↦ by
    simp only [inv, bind_eta, Prod.eta, Equiv.symm_apply_apply]
  have hright : ∀ u, R.eta P (inv u) = u := by
    have hcomp : R.eta P ∘ inv = id :=
      R.mod_ext fun p ↦ by simp only [Function.comp_apply, id_eq, hleft]
    exact congrFun hcomp
  exact ⟨isEquiv_of_inverse inv hleft hright⟩

/-- Closure of essentially modal types under function types (`main.tex:455-456`). -/
public theorem isEssentiallyModal_arrow {A B P : V.Carrier}
    (hB : R.IsEssentiallyModal B) (eP : V.El P ≃ (V.El A → V.El B)) :
    R.IsEssentiallyModal P :=
  R.isEssentiallyModal_pi (B := fun _ ↦ B) (fun _ ↦ hB) eP

/-- Closure of essentially modal types under retracts (`main.tex:457-460`). -/
public theorem isEssentiallyModal_of_retract {A B : V.Carrier}
    (hB : R.IsEssentiallyModal B)
    (s : V.El A → V.El B) (r : V.El B → V.El A) (hrs : ∀ a, r (s a) = a) :
    R.IsEssentiallyModal A := by
  have hBm := R.mem_of_isEssentiallyModal hB
  let inv : V.El (R.mod A).1 → V.El A := fun u ↦ r (R.bind (C := ⟨B, hBm⟩) u s)
  have hleft : ∀ a, inv (R.eta A a) = a := fun a ↦ by
    simp only [inv, bind_eta, hrs]
  have hright : ∀ u, R.eta A (inv u) = u := by
    have hcomp : R.eta A ∘ inv = id :=
      R.mod_ext fun a ↦ by simp only [Function.comp_apply, id_eq, hleft]
    exact congrFun hcomp
  exact ⟨isEquiv_of_inverse inv hleft hright⟩

/-- Limit closure under identification types: if `A ∈ U` and `(a = b) ∈ V`, then `(a = b) ∈ U`
(`main.tex:1342-1344`). -/
public theorem mem_eq_of_mem {A E : V.Carrier} (hA : R.sub.Mem A) {a b : V.El A}
    (eE : V.El E ≃ PLift (a = b)) : R.sub.Mem E := by
  by_cases hab : a = b
  · let inv : V.El (R.mod E).1 → V.El E := fun _ ↦ eE.symm ⟨hab⟩
    have hleft : ∀ x : V.El E, inv (R.eta E x) = x := fun x ↦ by
      apply eE.injective
      simp only [inv, Equiv.apply_symm_apply]
    have hright : ∀ u, R.eta E (inv u) = u := by
      have hcomp : R.eta E ∘ inv = id :=
        R.mod_ext fun x ↦ by simp only [Function.comp_apply, id_eq, hleft]
      exact congrFun hcomp
    exact R.mem_of_isEssentiallyModal ⟨isEquiv_of_inverse inv hleft hright⟩
  · -- If `a ≠ b`, then `E` is empty, and `◯ E` must also be empty since `a ≠ b` is witnessed
    -- by mapping `E → A` via two constant maps `a` and `b` into the modal type `A`.
    have hEmpty : IsEmpty (V.El (R.mod E).1) := by
      refine ⟨fun u ↦ ?_⟩
      let ca : V.El (R.mod E).1 → V.El A := fun _ ↦ a
      let cb : V.El (R.mod E).1 → V.El A := fun _ ↦ b
      have hEq : ca = cb := R.mod_ext (C := ⟨A, hA⟩) fun x ↦ (eE x).down
      exact hab (congrFun hEq u)
    have hEmptyE : IsEmpty (V.El E) := ⟨fun x ↦ hab (eE x).down⟩
    exact R.sub.replete (Equiv.equivOfIsEmpty (V.El E) (V.El (R.mod E).1)) (R.mod E).2

/-! ## Sections 2.2, 2.3, and 2.4.1: Derived Existential and Universal Types -/

section ModalConnectives

/-- The existential type `∃ x : A, B x := ◯ (Σ x : A, B x)` derived from a reflective
subuniverse and a dependent sum `S ≃ Σ x : A, B x` in `V` (`main.tex:608-613`, `943-954`). -/
public def exType {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (S : ClosedUnder V (Σ x : V.El A, V.El (B x).1)) : Subtype R.sub.Mem :=
  R.mod S.code

/-- Existential introduction `pack ⟨u, v⟩ := η (u, v)` (`main.tex:610`, `633-646`). -/
public def pack {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (S : ClosedUnder V (Σ x : V.El A, V.El (B x).1))
    (u : V.El A) (v : V.El (B u).1) : V.El (R.exType S).1 :=
  R.eta S.code (S.equiv.symm ⟨u, v⟩)

/-- Existential elimination `unpack u as ⟨x, y⟩ in v x y` into any modal type `C : U`
(`main.tex:611-612`, `648-666`). -/
public def unpack {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (S : ClosedUnder V (Σ x : V.El A, V.El (B x).1))
    {C : Subtype R.sub.Mem}
    (u : V.El (R.exType S).1) (v : (x : V.El A) → V.El (B x).1 → V.El C.1) : V.El C.1 :=
  R.bind u (fun z ↦ v (S.equiv z).1 (S.equiv z).2)

/-- Existential computation rule (`∃-comp`, `main.tex:672-683`):
`unpack (pack ⟨u, v⟩) as ⟨x, y⟩ in w x y = w u v`. -/
@[simp]
public theorem unpack_pack {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (S : ClosedUnder V (Σ x : V.El A, V.El (B x).1))
    {C : Subtype R.sub.Mem}
    (u : V.El A) (v : V.El (B u).1)
    (w : (x : V.El A) → V.El (B x).1 → V.El C.1) :
    R.unpack S (R.pack S u v) w = w u v := by
  simp only [unpack, pack, bind_eta]
  have h : S.equiv (S.equiv.symm ⟨u, v⟩) = ⟨u, v⟩ := S.equiv.apply_symm_apply ⟨u, v⟩
  rw [h]

/-- Existential extensionality rule (`∃-ext`, `main.tex:685-690`): two maps `u, v : (∃ x, B x) → C`
into a modal type `C` agreeing on all `pack ⟨x, y⟩` are equal. -/
public theorem ex_ext {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (S : ClosedUnder V (Σ x : V.El A, V.El (B x).1))
    {C : Subtype R.sub.Mem}
    {u v : V.El (R.exType S).1 → V.El C.1}
    (h : ∀ (x : V.El A) (y : V.El (B x).1), u (R.pack S x y) = v (R.pack S x y)) :
    u = v :=
  R.mod_ext fun z ↦ by
    have hz := h (S.equiv z).1 (S.equiv z).2
    simpa only [pack, Sigma.eta, Equiv.symm_apply_apply] using hz

/-- The universal type `∀ x : A, B x := ◯ (Π x : A, B x)` derived from a reflective
subuniverse and a dependent product `P ≃ Π x : A, B x` in `V` (`main.tex:784`, `956-967`). -/
public def allType {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (P : ClosedUnder V ((x : V.El A) → V.El (B x).1)) : Subtype R.sub.Mem :=
  R.mod P.code

/-- Universal introduction `Λ x. u x := η (λ x. u x)` (`main.tex:785`, `800-811`). -/
public def tlam {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (P : ClosedUnder V ((x : V.El A) → V.El (B x).1))
    (u : (x : V.El A) → V.El (B x).1) : V.El (R.allType P).1 :=
  R.eta P.code (P.equiv.symm u)

/-- Universal elimination `u [v] := bind z = u in z · v` (`main.tex:786`, `813-831`). -/
public def tapp {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (P : ClosedUnder V ((x : V.El A) → V.El (B x).1))
    (u : V.El (R.allType P).1) (v : V.El A) : V.El (B v).1 :=
  R.bind (C := B v) u (fun z ↦ P.equiv z v)

/-- Universal computation rule (`∀-comp`, `main.tex:834-845`): `(Λ x. u x) [v] = u v`. -/
@[simp]
public theorem tapp_tlam {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (P : ClosedUnder V ((x : V.El A) → V.El (B x).1))
    (u : (x : V.El A) → V.El (B x).1) (v : V.El A) :
    R.tapp P (R.tlam P u) v = u v := by
  simp only [tapp, tlam, bind_eta, Equiv.apply_symm_apply]

/-- Universal extensionality rule (`∀-ext`, `main.tex:847-869`): `u = Λ x. u [x]`. -/
public theorem all_ext {A : V.Carrier} {B : V.El A → Subtype R.sub.Mem}
    (P : ClosedUnder V ((x : V.El A) → V.El (B x).1))
    (u : V.El (R.allType P).1) :
    u = R.tlam P (fun x ↦ R.tapp P u x) := by
  have h : id = (fun w ↦ R.tlam P (fun x ↦ R.tapp P w x)) :=
    R.mod_ext fun z ↦ by
      simp only [tlam, tapp, bind_eta, Equiv.symm_apply_apply]
      rfl
  exact congrFun h u

end ModalConnectives

end ReflectiveSubuniverse

/-- Direct helper: if `U` is reflective in `V` and `P` encodes `∀ x : A, B x` with each `B x`
in `U`, then `P` lies in `U`. -/
public theorem Subuniverse.IsReflective.mem_pi {V : Universe.{u, v}} {U : Subuniverse V}
    (h : U.IsReflective) {A : V.Carrier} {B : V.El A → V.Carrier}
    (hB : ∀ x : V.El A, U.Mem (B x))
    {P : V.Carrier} (eP : V.El P ≃ ∀ x : V.El A, V.El (B x)) : U.Mem P := by
  let R : ReflectiveSubuniverse V := h.toReflectiveSubuniverse
  have hMod : R.IsEssentiallyModal P :=
    R.isEssentiallyModal_pi (fun x ↦ R.isEssentiallyModal_of_mem (hB x)) eP
  exact R.mem_of_isEssentiallyModal hMod

end Papers.arxiv_2210_00758
