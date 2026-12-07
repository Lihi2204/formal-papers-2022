module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Set

/-!
# Event Structures with Polarity, Morphisms, and Automorphisms

This module formalizes event structures with polarity, their configurations, morphisms,
automorphisms, positive and negative symmetries, and core constructions (`dual`, `empty`, `par`,
`bang`) from Hugo Paquet, "Bi-invariance for Uniform Strategies on Event Structures"
(`arXiv:2212.07976v4`).

## Main declarations

- `Polarity`, `Polarity.dual`: Player (`pos`) and Opponent (`neg`) move polarities.
- `EventStructure`: Event structures with polarity, causal partial order with finite down-sets,
  and irreflexive, symmetric, hereditary conflict.
- `IsDownClosed`, `IsConflictFree`, `IsConfig`, `Config`, `EventStructure.downClosure`,
  `EventStructure.puncturedDownClosure`: Finite configurations and principal down-sets.
- `PosExt` (`⊆⁺`), `NegExt` (`⊆⁻`): Positive and negative extensions of configurations.
- `EventStructure.Hom`, `EventStructure.instCategory`: Maps of event structures and their
  category structure, together with `Hom.mapConfig` and `Hom.localEquiv`.
- `EventStructure.Aut`, `FixesConfig`, `IsNegAut`, `IsPosAut`, `IsNegAction`, `IsPosAction`:
  Automorphisms, pointwise configuration fixation, and negative/positive automorphisms and actions.
- `EventStructure.dual`, `EventStructure.empty`, `EventStructure.par`, `EventStructure.bang`,
  `IsNegativeES`: Dual, empty, parallel composition, and exponential replication constructions.
- `swapES`, `swapAut`: The two-copy game example with a negative non-positive swap automorphism.
- `not_isNegAut_mul`: Explicit finite witness showing `IsNegAut` is not closed under composition.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§1.2` (concurrent games): `Polarity`, `EventStructure`, `Config`, `EventStructure.Hom`.
- `§2.1` (positive and negative automorphisms, two-copy swap game): `FixesConfig`, `IsNegAut`,
  `IsPosAut`, `IsNegAction`, `IsPosAction`, `swapES`, `swapAut`, `isNegAut_swapAut`,
  `not_isPosAut_swapAut`.
- `§2.2` (dual games, parallel composition, resource modality): `EventStructure.dual`,
  `EventStructure.par`, `parConfigEquiv`, `EventStructure.bang`, `IsNegativeES`, `bangAut`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Polarities -/

/-- Move polarity in a two-player concurrent game (`neg` for Opponent, `pos` for Player). -/
inductive Polarity : Type
  | neg
  | pos
  deriving DecidableEq, Repr

namespace Polarity

/-- Reverse polarity (`neg` ↔ `pos`). -/
def dual : Polarity → Polarity
  | .neg => .pos
  | .pos => .neg

@[simp] theorem dual_neg : Polarity.neg.dual = .pos := rfl
@[simp] theorem dual_pos : Polarity.pos.dual = .neg := rfl
@[simp] theorem dual_dual (p : Polarity) : p.dual.dual = p := by cases p <;> rfl

/-- Polarity reversal is injective. -/
theorem dual_inj : Function.Injective Polarity.dual := by
  intro p q h; cases p <;> cases q <;> simp_all [dual]

@[simp] theorem dual_eq_dual_iff {p q : Polarity} : p.dual = q.dual ↔ p = q := dual_inj.eq_iff
@[simp] theorem dual_eq_pos_iff {p : Polarity} : p.dual = .pos ↔ p = .neg := by cases p <;> simp
@[simp] theorem dual_eq_neg_iff {p : Polarity} : p.dual = .neg ↔ p = .pos := by cases p <;> simp

end Polarity

/-! ## Event structures and configurations -/

/-- An event structure with polarity: a causal partial order with finite down-sets, a polarity
assignment, and an irreflexive, symmetric, hereditary conflict relation. -/
structure EventStructure : Type (u + 1) where
  /-- The underlying type of events (moves). -/
  Event : Type u
  /-- The causal partial order on events. -/
  partialOrder : PartialOrder Event
  /-- Every event has finitely many causal predecessors. -/
  finite_causes :
    ∀ a : Event, {b : Event | @LE.le Event partialOrder.toPreorder.toLE b a}.Finite
  /-- The polarity function distinguishing Player (`pos`) and Opponent (`neg`) events. -/
  pol : Event → Polarity
  /-- The conflict relation between incompatible events. -/
  conflict : Event → Event → Prop
  /-- Conflict is irreflexive. -/
  conflict_irrefl : ∀ a, ¬ conflict a a
  /-- Conflict is symmetric. -/
  conflict_symm : ∀ {a b}, conflict a b → conflict b a
  /-- Conflict is hereditary with respect to causal dependency. -/
  conflict_hereditary :
    ∀ {a a' b}, @LE.le Event partialOrder.toPreorder.toLE a a' → conflict a b → conflict a' b

/-- Canonical causal partial order on the events of an event structure. -/
instance instPartialOrderEvent (E : EventStructure.{u}) : PartialOrder E.Event :=
  E.partialOrder

/-- Right-hand hereditary closure of conflict follows from symmetry and left heredity. -/
theorem EventStructure.conflict_hereditary_right {E : EventStructure.{u}} {a b b' : E.Event}
    (hb : b ≤ b') (h : E.conflict a b) : E.conflict a b' :=
  E.conflict_symm (E.conflict_hereditary hb (E.conflict_symm h))

/-- A set of events is down-closed if every causal predecessor of an element belongs to it. -/
def IsDownClosed (E : EventStructure.{u}) (x : Set E.Event) : Prop :=
  ∀ ⦃a b⦄, a ∈ x → b ≤ a → b ∈ x

theorem isDownClosed_def (E : EventStructure.{u}) (x : Set E.Event) :
    IsDownClosed E x ↔ ∀ ⦃a b⦄, a ∈ x → b ≤ a → b ∈ x := Iff.rfl

/-- A set of events is conflict-free if no two of its elements are in conflict. -/
def IsConflictFree (E : EventStructure.{u}) (x : Set E.Event) : Prop :=
  ∀ ⦃a b⦄, a ∈ x → b ∈ x → ¬ E.conflict a b

theorem isConflictFree_def (E : EventStructure.{u}) (x : Set E.Event) :
    IsConflictFree E x ↔ ∀ ⦃a b⦄, a ∈ x → b ∈ x → ¬ E.conflict a b := Iff.rfl

/-- A finite configuration of `E` is a finite, down-closed, conflict-free set of events. -/
def IsConfig (E : EventStructure.{u}) (x : Set E.Event) : Prop :=
  x.Finite ∧ IsDownClosed E x ∧ IsConflictFree E x

theorem isConfig_def (E : EventStructure.{u}) (x : Set E.Event) :
    IsConfig E x ↔ x.Finite ∧ IsDownClosed E x ∧ IsConflictFree E x := Iff.rfl

/-- The type of finite configurations of an event structure `E`. -/
def Config (E : EventStructure.{u}) : Type u :=
  {x : Set E.Event // IsConfig E x}

namespace Config

@[ext] theorem ext {E : EventStructure.{u}} {x y : Config E} (h : x.1 = y.1) : x = y :=
  Subtype.ext h
instance instPartialOrder (E : EventStructure.{u}) : PartialOrder (Config E) :=
  Subtype.partialOrder _
theorem le_iff_subset {E : EventStructure.{u}} {x y : Config E} : x ≤ y ↔ x.1 ⊆ y.1 := Iff.rfl
theorem finite {E : EventStructure.{u}} (x : Config E) : x.1.Finite := x.2.1
theorem downClosed {E : EventStructure.{u}} {x : Config E} {a b : E.Event}
    (ha : a ∈ x.1) (hba : b ≤ a) : b ∈ x.1 := x.2.2.1 ha hba
theorem conflictFree {E : EventStructure.{u}} {x : Config E} {a b : E.Event}
    (ha : a ∈ x.1) (hb : b ∈ x.1) : ¬ E.conflict a b := x.2.2.2 ha hb

/-- The empty configuration of `E`. -/
def empty (E : EventStructure.{u}) : Config E :=
  ⟨∅, Set.finite_empty, fun _ _ ha ↦ False.elim ha, fun _ _ ha ↦ False.elim ha⟩

instance instOrderBot (E : EventStructure.{u}) : OrderBot (Config E) where
  bot := empty E
  bot_le x := Set.empty_subset x.1

@[simp] theorem coe_empty (E : EventStructure.{u}) : (empty E).1 = ∅ := rfl
@[simp] theorem bot_eq_empty (E : EventStructure.{u}) : (⊥ : Config E) = empty E := rfl

/-- Intersection of two configurations is again a configuration. -/
def inter {E : EventStructure.{u}} (x y : Config E) : Config E :=
  ⟨x.1 ∩ y.1, x.finite.subset Set.inter_subset_left,
    fun _ _ ⟨ha₁, ha₂⟩ hba ↦ ⟨x.downClosed ha₁ hba, y.downClosed ha₂ hba⟩,
    fun _ _ ⟨ha₁, _⟩ ⟨hb₁, _⟩ ↦ x.conflictFree ha₁ hb₁⟩

@[simp] theorem coe_inter {E : EventStructure.{u}} (x y : Config E) :
    (inter x y).1 = x.1 ∩ y.1 := rfl

end Config

namespace EventStructure

/-- Principal down-closure `{b | b ≤ a}` of an event `a` as a finite configuration. -/
def downClosure (E : EventStructure.{u}) (a : E.Event) : Config E :=
  ⟨{b : E.Event | b ≤ a}, E.finite_causes a, fun _ _ h₁ h₂ ↦ le_trans h₂ h₁,
    fun _ _ h₁ h₂ hc ↦
      E.conflict_irrefl a (E.conflict_hereditary_right h₂ (E.conflict_hereditary h₁ hc))⟩

@[simp] theorem mem_downClosure_iff {E : EventStructure.{u}} {a b : E.Event} :
    b ∈ (E.downClosure a).1 ↔ b ≤ a := Iff.rfl

/-- An event belongs to a configuration `x` iff its principal down-closure is below `x`. -/
theorem downClosure_le_iff {E : EventStructure.{u}} {a : E.Event} {x : Config E} :
    E.downClosure a ≤ x ↔ a ∈ x.1 :=
  ⟨fun h ↦ h le_rfl, fun ha _ hba ↦ x.downClosed ha hba⟩

/-- Punctured principal down-closure `{b | b < a}` of an event `a` as a finite configuration. -/
def puncturedDownClosure (E : EventStructure.{u}) (a : E.Event) : Config E :=
  ⟨{b : E.Event | b < a}, (E.finite_causes a).subset (fun _ h ↦ le_of_lt h),
    fun _ _ h₁ h₂ ↦ lt_of_le_of_lt h₂ h₁,
    fun _ _ h₁ h₂ hc ↦ E.conflict_irrefl a
      (E.conflict_hereditary_right (le_of_lt h₂) (E.conflict_hereditary (le_of_lt h₁) hc))⟩

@[simp] theorem mem_puncturedDownClosure_iff {E : EventStructure.{u}} {a b : E.Event} :
    b ∈ (E.puncturedDownClosure a).1 ↔ b < a := Iff.rfl

/-- Punctured down-closure sits inside the principal down-closure. -/
theorem puncturedDownClosure_le_downClosure (E : EventStructure.{u}) (a : E.Event) :
    E.puncturedDownClosure a ≤ E.downClosure a := fun _ h ↦ le_of_lt h

/-- Strict causality `<` on any event structure is well-founded, because every event has
finitely many causal predecessors. -/
theorem lt_wf (E : EventStructure.{u}) : WellFounded (fun a b : E.Event ↦ a < b) := by
  classical
  refine Subrelation.wf (r := InvImage (· < ·) fun a : E.Event ↦ (E.finite_causes a).toFinset.card)
    ?_ (measure _).wf
  intro a b hab
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro c hc
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hc ⊢
    exact le_trans hc (le_of_lt hab)
  · intro heq
    have hb_in : b ∈ (E.finite_causes b).toFinset := by simp
    rw [← heq] at hb_in
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb_in
    exact hab.not_ge hb_in

end EventStructure

/-- Any proper inclusion `x < y` of configurations admits a causally minimal element in `y \ x`,
all of whose strict predecessors already lie in `x`. -/
theorem Config.exists_minimal_sdiff {E : EventStructure.{u}} {x y : Config E} (h : x < y) :
    ∃ a ∈ y.1, a ∉ x.1 ∧ ∀ b, b < a → b ∈ x.1 := by
  have hne : (y.1 \ x.1).Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    exact h.not_ge h_empty
  obtain ⟨a, ha_mem, ha_min⟩ := E.lt_wf.has_min (y.1 \ x.1) hne
  exact ⟨a, ha_mem.1, ha_mem.2, fun b hba ↦ by_contra fun hbx ↦
    ha_min b ⟨y.downClosed ha_mem.1 (le_of_lt hba), hbx⟩ hba⟩

/-! ## Positive and negative extensions -/

/-- `PosExt x y` (`x ⊆⁺ y`) holds when `x ≤ y` and every event in `y \ x` is positive. -/
def PosExt {E : EventStructure.{u}} (x y : Config E) : Prop :=
  x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → E.pol a = .pos

/-- `NegExt x y` (`x ⊆⁻ y`) holds when `x ≤ y` and every event in `y \ x` is negative. -/
def NegExt {E : EventStructure.{u}} (x y : Config E) : Prop :=
  x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → E.pol a = .neg

/-- Scoped notation `x ⊆⁺ y` for positive configuration extension `PosExt x y`. -/
scoped infix:50 " ⊆⁺ " => PosExt
/-- Scoped notation `x ⊆⁻ y` for negative configuration extension `NegExt x y`. -/
scoped infix:50 " ⊆⁻ " => NegExt

theorem posExt_def {E : EventStructure.{u}} (x y : Config E) :
    x ⊆⁺ y ↔ x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → E.pol a = .pos := Iff.rfl
theorem negExt_def {E : EventStructure.{u}} (x y : Config E) :
    x ⊆⁻ y ↔ x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → E.pol a = .neg := Iff.rfl

namespace PosExt

theorem le {E : EventStructure.{u}} {x y : Config E} (h : x ⊆⁺ y) : x ≤ y := h.1
/-- Reflexivity of positive extension. -/
theorem refl {E : EventStructure.{u}} (x : Config E) : x ⊆⁺ x :=
  ⟨le_rfl, fun _ ha hna ↦ False.elim (hna ha)⟩
/-- Transitivity of positive extension. -/
theorem trans {E : EventStructure.{u}} {x y z : Config E} (h₁ : x ⊆⁺ y) (h₂ : y ⊆⁺ z) :
    x ⊆⁺ z := ⟨h₁.1.trans h₂.1, fun a haz hax ↦ by
  by_cases hay : a ∈ y.1
  · exact h₁.2 a hay hax
  · exact h₂.2 a haz hay⟩
/-- A simultaneously positive and negative extension is an equality. -/
theorem eq_of_negExt {E : EventStructure.{u}} {x y : Config E}
    (hp : x ⊆⁺ y) (hn : x ⊆⁻ y) : x = y := by
  refine le_antisymm hp.1 fun a hay ↦ by_contra fun hax ↦ ?_
  have h1 := hp.2 a hay hax; have h2 := hn.2 a hay hax; rw [h1] at h2; cases h2

end PosExt

namespace NegExt

theorem le {E : EventStructure.{u}} {x y : Config E} (h : x ⊆⁻ y) : x ≤ y := h.1
/-- Reflexivity of negative extension. -/
theorem refl {E : EventStructure.{u}} (x : Config E) : x ⊆⁻ x :=
  ⟨le_rfl, fun _ ha hna ↦ False.elim (hna ha)⟩
/-- Transitivity of negative extension. -/
theorem trans {E : EventStructure.{u}} {x y z : Config E} (h₁ : x ⊆⁻ y) (h₂ : y ⊆⁻ z) :
    x ⊆⁻ z := ⟨h₁.1.trans h₂.1, fun a haz hax ↦ by
  by_cases hay : a ∈ y.1
  · exact h₁.2 a hay hax
  · exact h₂.2 a haz hay⟩

end NegExt

/-! ## Maps of event structures and categorical structure -/

namespace EventStructure

/-- A map of event structures `A → B` is a polarity-preserving function sending finite
configurations to finite configurations injectively. -/
structure Hom (A B : EventStructure.{u}) : Type u where
  /-- Underlying function on events. -/
  toFun : A.Event → B.Event
  /-- Polarities are preserved. -/
  map_pol : ∀ a, B.pol (toFun a) = A.pol a
  /-- Forward images of configurations are configurations. -/
  map_config : ∀ x : Config A, IsConfig B (toFun '' x.1)
  /-- Maps are locally injective on every configuration. -/
  injOn_config : ∀ x : Config A, Set.InjOn toFun x.1

instance instDFunLikeHom {A B : EventStructure.{u}} :
    DFunLike (Hom A B) A.Event (fun _ ↦ B.Event) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace Hom

/-- Extensionality for maps of event structures. -/
@[ext] theorem ext {A B : EventStructure.{u}} {f g : Hom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem toFun_eq_coe {A B : EventStructure.{u}} (f : Hom A B) : f.toFun = f := rfl

/-- Image of a configuration under a map of event structures. -/
def mapConfig {A B : EventStructure.{u}} (f : Hom A B) (x : Config A) : Config B :=
  ⟨f '' x.1, f.map_config x⟩

@[simp] theorem coe_mapConfig {A B : EventStructure.{u}} (f : Hom A B) (x : Config A) :
    (f.mapConfig x).1 = f '' x.1 := rfl

theorem mem_mapConfig_iff {A B : EventStructure.{u}} {f : Hom A B} {x : Config A}
    {b : B.Event} : b ∈ (f.mapConfig x).1 ↔ ∃ a ∈ x.1, f a = b := Iff.rfl

/-- Mapping configurations is monotone with respect to inclusion. -/
theorem mapConfig_mono {A B : EventStructure.{u}} (f : Hom A B) {x y : Config A}
    (h : x ≤ y) : f.mapConfig x ≤ f.mapConfig y := Set.image_mono h

@[simp] theorem mapConfig_empty {A B : EventStructure.{u}} (f : Hom A B) :
    f.mapConfig (Config.empty A) = Config.empty B := by ext; simp

/-- Local restriction of a map of event structures to a configuration `x` is a bijection
onto `f.mapConfig x`. -/
noncomputable def localEquiv {A B : EventStructure.{u}} (f : Hom A B) (x : Config A) :
    x.1 ≃ (f.mapConfig x).1 :=
  Equiv.Set.imageOfInjOn f x.1 (f.injOn_config x)

theorem localEquiv_apply {A B : EventStructure.{u}} (f : Hom A B) (x : Config A)
    (a : x.1) : (f.localEquiv x a).1 = f a.1 := rfl
theorem apply_localEquiv_symm {A B : EventStructure.{u}} (f : Hom A B) (x : Config A)
    (b : (f.mapConfig x).1) : f ((f.localEquiv x).symm b).1 = b.1 :=
  Subtype.ext_iff.mp ((f.localEquiv x).apply_symm_apply b)
theorem localEquiv_symm_apply {A B : EventStructure.{u}} (f : Hom A B) (x : Config A)
    (a : x.1) : (f.localEquiv x).symm ⟨f a.1, Set.mem_image_of_mem f a.2⟩ = a :=
  (f.localEquiv x).symm_apply_apply a

/-- Maps of event structures preserve positive extensions of configurations. -/
theorem map_posExt {A B : EventStructure.{u}} (f : Hom A B) {x y : Config A}
    (h : x ⊆⁺ y) : f.mapConfig x ⊆⁺ f.mapConfig y := by
  refine ⟨f.mapConfig_mono h.1, fun b hby hbx ↦ ?_⟩
  rcases hby with ⟨a, hay, rfl⟩
  exact (f.map_pol a).trans (h.2 a hay (fun ha ↦ hbx ⟨a, ha, rfl⟩))

/-- Maps of event structures preserve negative extensions of configurations. -/
theorem map_negExt {A B : EventStructure.{u}} (f : Hom A B) {x y : Config A}
    (h : x ⊆⁻ y) : f.mapConfig x ⊆⁻ f.mapConfig y := by
  refine ⟨f.mapConfig_mono h.1, fun b hby hbx ↦ ?_⟩
  rcases hby with ⟨a, hay, rfl⟩
  exact (f.map_pol a).trans (h.2 a hay (fun ha ↦ hbx ⟨a, ha, rfl⟩))

/-- The identity map on an event structure. -/
protected def id (A : EventStructure.{u}) : Hom A A where
  toFun := _root_.id
  map_pol _ := rfl
  map_config x := by simpa only [Set.image_id] using x.2
  injOn_config _ := Set.injOn_id _

/-- Composition of maps of event structures (`g ∘ f`). -/
protected def comp {A B C : EventStructure.{u}} (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := g ∘ f
  map_pol a := (g.map_pol (f a)).trans (f.map_pol a)
  map_config x := by
    rw [Set.image_comp]
    exact g.map_config (f.mapConfig x)
  injOn_config x :=
    (g.injOn_config (f.mapConfig x)).comp (f.injOn_config x) (Set.mapsTo_image f x.1)

end Hom

/-- Event structures and maps of event structures form a category. -/
instance instCategory : CategoryTheory.Category.{u} EventStructure.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Event structures form a concrete category via their underlying event sets and `Hom`. -/
instance instConcreteCategory :
    CategoryTheory.ConcreteCategory.{u} EventStructure.{u} Hom where
  hom f := f
  ofHom f := f

section CategoryLemmas

open CategoryTheory

@[simp] theorem Hom.id_apply (A : EventStructure.{u}) (a : A.Event) : Hom.id A a = a := rfl
@[simp] theorem Hom.comp_apply {A B C : EventStructure.{u}} (g : Hom B C) (f : Hom A B)
    (a : A.Event) : Hom.comp g f a = g (f a) := rfl

@[simp] theorem Hom.mapConfig_id (A : EventStructure.{u}) (x : Config A) :
    (Hom.id A).mapConfig x = x := by ext; simp

@[simp] theorem Hom.mapConfig_comp {A B C : EventStructure.{u}} (f : Hom A B) (g : Hom B C)
    (x : Config A) : (Hom.comp g f).mapConfig x = g.mapConfig (f.mapConfig x) := by
  ext; simp

/-- Underlying bijection of events induced by an isomorphism of event structures. -/
def isoToEquiv {A B : EventStructure.{u}} (e : A ≅ B) : A.Event ≃ B.Event where
  toFun := e.hom
  invFun := e.inv
  left_inv a := by
    have h := ConcreteCategory.congr_hom e.hom_inv_id a
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    exact h
  right_inv b := by
    have h := ConcreteCategory.congr_hom e.inv_hom_id b
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    exact h

@[simp] theorem isoToEquiv_apply {A B : EventStructure.{u}} (e : A ≅ B) (a : A.Event) :
    isoToEquiv e a = e.hom a := rfl
@[simp] theorem isoToEquiv_symm_apply {A B : EventStructure.{u}} (e : A ≅ B) (b : B.Event) :
    (isoToEquiv e).symm b = e.inv b := rfl
theorem iso_inv_hom_apply {A B : EventStructure.{u}} (e : A ≅ B) (a : A.Event) :
    e.inv (e.hom a) = a := (isoToEquiv e).left_inv a
theorem iso_hom_inv_apply {A B : EventStructure.{u}} (e : A ≅ B) (b : B.Event) :
    e.hom (e.inv b) = b := (isoToEquiv e).right_inv b

private theorem iso_map_le {A B : EventStructure.{u}} (e : A ≅ B) {a₁ a₂ : A.Event}
    (h : a₁ ≤ a₂) : e.hom a₁ ≤ e.hom a₂ := by
  let invH : Hom B A := ConcreteCategory.hom e.inv
  have ha₂ : a₂ ∈ (invH.mapConfig (B.downClosure (e.hom a₂))).1 :=
    ⟨e.hom a₂, le_rfl, iso_inv_hom_apply e a₂⟩
  rcases Config.downClosed ha₂ h with ⟨b, hb, hba⟩
  have heq : b = e.hom a₁ := by rw [← hba]; exact (iso_hom_inv_apply e b).symm
  exact heq ▸ hb

/-- Isomorphisms of event structures preserve and reflect the causal order. -/
theorem iso_map_le_iff {A B : EventStructure.{u}} (e : A ≅ B) {a₁ a₂ : A.Event} :
    e.hom a₁ ≤ e.hom a₂ ↔ a₁ ≤ a₂ :=
  ⟨fun h ↦ by simpa only [Iso.symm_hom, iso_inv_hom_apply] using iso_map_le e.symm h,
    iso_map_le e⟩

/-- Isomorphisms of event structures preserve and reflect strict causality. -/
theorem iso_map_lt_iff {A B : EventStructure.{u}} (e : A ≅ B) {a₁ a₂ : A.Event} :
    e.hom a₁ < e.hom a₂ ↔ a₁ < a₂ := by
  simp only [lt_iff_le_not_ge, iso_map_le_iff]

private theorem iso_not_conflict {A B : EventStructure.{u}} (e : A ≅ B) {a₁ a₂ : A.Event}
    (h : ¬ B.conflict (e.hom a₁) (e.hom a₂)) : ¬ A.conflict a₁ a₂ := by
  let b₁ := e.hom a₁
  let b₂ := e.hom a₂
  let y : Config B :=
    ⟨(B.downClosure b₁).1 ∪ (B.downClosure b₂).1,
      (B.downClosure b₁).finite.union (B.downClosure b₂).finite,
      by rintro c d (hc | hc) hdc
         · exact Or.inl ((B.downClosure b₁).downClosed hc hdc)
         · exact Or.inr ((B.downClosure b₂).downClosed hc hdc),
      by rintro c₁ c₂ (hc₁ | hc₁) (hc₂ | hc₂) hcc
         · exact (B.downClosure b₁).conflictFree hc₁ hc₂ hcc
         · exact h (B.conflict_hereditary_right hc₂ (B.conflict_hereditary hc₁ hcc))
         · exact h (B.conflict_symm
             (B.conflict_hereditary_right hc₂ (B.conflict_hereditary hc₁ hcc)))
         · exact (B.downClosure b₂).conflictFree hc₁ hc₂ hcc⟩
  let invH : Hom B A := ConcreteCategory.hom e.inv
  exact (invH.mapConfig y).conflictFree ⟨b₁, Or.inl le_rfl, iso_inv_hom_apply e a₁⟩
    ⟨b₂, Or.inr le_rfl, iso_inv_hom_apply e a₂⟩

/-- Isomorphisms of event structures preserve and reflect conflict. -/
theorem iso_map_conflict_iff {A B : EventStructure.{u}} (e : A ≅ B) {a₁ a₂ : A.Event} :
    B.conflict (e.hom a₁) (e.hom a₂) ↔ A.conflict a₁ a₂ := by
  constructor
  · intro h; by_contra hna
    have hs := iso_not_conflict e.symm (a₁ := e.hom a₁) (a₂ := e.hom a₂)
    simp only [Iso.symm_hom, iso_inv_hom_apply] at hs
    exact hs hna h
  · intro h; by_contra hnb; exact iso_not_conflict e hnb h

/-- Construct a map of event structures from a bijection preserving polarity, order, and
conflict. -/
def Hom.ofOrderConflictEquiv {A B : EventStructure.{u}} (f : A.Event ≃ B.Event)
    (hpol : ∀ a, B.pol (f a) = A.pol a) (hle : ∀ {a₁ a₂}, f a₁ ≤ f a₂ ↔ a₁ ≤ a₂)
    (hconf : ∀ {a₁ a₂}, B.conflict (f a₁) (f a₂) ↔ A.conflict a₁ a₂) : Hom A B where
  toFun := f
  map_pol := hpol
  map_config x := by
    refine ⟨x.finite.image f, ?_, ?_⟩
    · rintro b c ⟨a, ha, rfl⟩ hcb
      refine ⟨f.symm c, x.downClosed ha ?_, f.apply_symm_apply c⟩
      rw [← hle, f.apply_symm_apply]; exact hcb
    · rintro b₁ b₂ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩ hc
      exact x.conflictFree ha₁ ha₂ (hconf.mp hc)
  injOn_config _ := f.injective.injOn

@[simp] theorem Hom.ofOrderConflictEquiv_apply {A B : EventStructure.{u}} (f : A.Event ≃ B.Event)
    (hpol : ∀ a, B.pol (f a) = A.pol a) (hle : ∀ {a₁ a₂}, f a₁ ≤ f a₂ ↔ a₁ ≤ a₂)
    (hconf : ∀ {a₁ a₂}, B.conflict (f a₁) (f a₂) ↔ A.conflict a₁ a₂) (a : A.Event) :
    Hom.ofOrderConflictEquiv f hpol hle hconf a = f a := rfl

/-- Construct an isomorphism of event structures from a bijection preserving and reflecting
polarity, causal order, and conflict. -/
def isoOfOrderConflictEquiv {A B : EventStructure.{u}} (f : A.Event ≃ B.Event)
    (hpol : ∀ a, B.pol (f a) = A.pol a) (hle : ∀ {a₁ a₂}, f a₁ ≤ f a₂ ↔ a₁ ≤ a₂)
    (hconf : ∀ {a₁ a₂}, B.conflict (f a₁) (f a₂) ↔ A.conflict a₁ a₂) : A ≅ B where
  hom := Hom.ofOrderConflictEquiv f hpol hle hconf
  inv := Hom.ofOrderConflictEquiv f.symm
    (fun b ↦ by simpa only [f.apply_symm_apply] using (hpol (f.symm b)).symm)
    (fun {b₁ b₂} ↦ by
      simpa only [f.apply_symm_apply] using (hle (a₁ := f.symm b₁) (a₂ := f.symm b₂)).symm)
    (fun {b₁ b₂} ↦ by
      simpa only [f.apply_symm_apply] using (hconf (a₁ := f.symm b₁) (a₂ := f.symm b₂)).symm)
  hom_inv_id := Hom.ext fun a ↦ f.left_inv a
  inv_hom_id := Hom.ext fun b ↦ f.right_inv b

end CategoryLemmas

/-! ## Automorphisms -/

/-- Automorphisms of an event structure `E`, bundled from categorical isomorphisms `E ≅ E`. -/
structure Aut (E : EventStructure.{u}) : Type u where of ::
  /-- Underlying isomorphism `E ≅ E`. -/
  asIso : E ≅ E

namespace Aut

open CategoryTheory

/-- Extensionality via the underlying isomorphism. -/
theorem ext_iso {E : EventStructure.{u}} {α β : Aut E} (h : α.asIso = β.asIso) : α = β := by
  cases α; cases β; congr

/-- Forward endomorphism underlying an automorphism. -/
def hom {E : EventStructure.{u}} (α : Aut E) : Hom E E := α.asIso.hom

/-- Inverse endomorphism underlying an automorphism (set-theoretic inverse of `α`). -/
def inv {E : EventStructure.{u}} (α : Aut E) : Hom E E := α.asIso.inv

instance instCoeFun {E : EventStructure.{u}} : CoeFun (Aut E) (fun _ ↦ E.Event → E.Event) where
  coe α := α.asIso.hom

/-- Extensionality for automorphisms via evaluation on events. -/
@[ext] theorem ext {E : EventStructure.{u}} {α β : Aut E} (h : ∀ a, α a = β a) : α = β :=
  ext_iso (CategoryTheory.Iso.ext (Hom.ext h))

instance instOne {E : EventStructure.{u}} : One (Aut E) where one := ⟨Iso.refl E⟩
instance instInv {E : EventStructure.{u}} : Inv (Aut E) where inv α := ⟨α.asIso.symm⟩
instance instMul {E : EventStructure.{u}} : Mul (Aut E) where mul α β := ⟨β.asIso.trans α.asIso⟩

/-- Automorphisms of an event structure form a group under composition. -/
instance instGroup {E : EventStructure.{u}} : Group (Aut E) where
  mul_assoc _ _ _ := ext_iso (Iso.ext rfl)
  one_mul _ := ext_iso (Iso.ext rfl)
  mul_one _ := ext_iso (Iso.ext rfl)
  inv_mul_cancel α := ext_iso (Iso.ext α.asIso.hom_inv_id)

@[simp] theorem coe_hom {E : EventStructure.{u}} (α : Aut E) :
    (α.hom : E.Event → E.Event) = α := rfl
@[simp] theorem inv_hom {E : EventStructure.{u}} (α : Aut E) : (α⁻¹).hom = α.inv := rfl
@[simp] theorem coe_inv {E : EventStructure.{u}} (α : Aut E) :
    (α.inv : E.Event → E.Event) = (α⁻¹ : Aut E) := rfl
@[simp] theorem one_apply {E : EventStructure.{u}} (a : E.Event) : (1 : Aut E) a = a := rfl
@[simp] theorem mul_apply {E : EventStructure.{u}} (α β : Aut E) (a : E.Event) :
    (α * β) a = α (β a) := rfl
@[simp] theorem inv_apply_self {E : EventStructure.{u}} (α : Aut E) (a : E.Event) :
    α⁻¹ (α a) = a := iso_inv_hom_apply α.asIso a
@[simp] theorem apply_inv_self {E : EventStructure.{u}} (α : Aut E) (a : E.Event) :
    α (α⁻¹ a) = a := iso_hom_inv_apply α.asIso a

/-- Left action of `Aut E` on the events of `E`. -/
instance instMulActionEvent {E : EventStructure.{u}} : MulAction (Aut E) E.Event where
  smul α a := α a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_def {E : EventStructure.{u}} (α : Aut E) (a : E.Event) : α • a = α a := rfl

/-- Left action of `Aut E` on the finite configurations of `E`. -/
instance instMulActionConfig {E : EventStructure.{u}} : MulAction (Aut E) (Config E) where
  smul α x := α.hom.mapConfig x
  one_smul x := by change (Hom.id E).mapConfig x = x; simp
  mul_smul α β x := by
    change (Hom.comp α.hom β.hom).mapConfig x = α.hom.mapConfig (β.hom.mapConfig x); simp

@[simp] theorem smul_config_def {E : EventStructure.{u}} (α : Aut E) (x : Config E) :
    α • x = α.hom.mapConfig x := rfl

theorem mem_smul_config_iff {E : EventStructure.{u}} (α : Aut E) (x : Config E)
    (a : E.Event) : a ∈ (α • x).1 ↔ α⁻¹ a ∈ x.1 := by
  simp only [smul_config_def, Hom.mem_mapConfig_iff, coe_hom]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ by simpa [← hba] using hb, fun ha ↦ ⟨α⁻¹ a, ha, apply_inv_self α a⟩⟩

/-- Underlying equivalence on `E.Event` associated with an automorphism. -/
def toEquiv {E : EventStructure.{u}} (α : Aut E) : E.Event ≃ E.Event := isoToEquiv α.asIso

@[simp] theorem toEquiv_apply {E : EventStructure.{u}} (α : Aut E) (a : E.Event) :
    α.toEquiv a = α a := rfl
@[simp] theorem toEquiv_symm_apply {E : EventStructure.{u}} (α : Aut E) (a : E.Event) :
    α.toEquiv.symm a = α⁻¹ a := rfl

theorem injective {E : EventStructure.{u}} (α : Aut E) : Function.Injective α :=
  α.toEquiv.injective
theorem surjective {E : EventStructure.{u}} (α : Aut E) : Function.Surjective α :=
  α.toEquiv.surjective
theorem bijective {E : EventStructure.{u}} (α : Aut E) : Function.Bijective α :=
  α.toEquiv.bijective
theorem map_pol {E : EventStructure.{u}} (α : Aut E) (a : E.Event) : E.pol (α a) = E.pol a :=
  α.asIso.hom.map_pol a
theorem map_le_iff {E : EventStructure.{u}} (α : Aut E) {a b : E.Event} : α a ≤ α b ↔ a ≤ b :=
  iso_map_le_iff α.asIso
theorem map_lt_iff {E : EventStructure.{u}} (α : Aut E) {a b : E.Event} : α a < α b ↔ a < b :=
  iso_map_lt_iff α.asIso
theorem map_conflict_iff {E : EventStructure.{u}} (α : Aut E) {a b : E.Event} :
    E.conflict (α a) (α b) ↔ E.conflict a b := iso_map_conflict_iff α.asIso
theorem map_posExt {E : EventStructure.{u}} (α : Aut E) {x y : Config E} (h : x ⊆⁺ y) :
    α • x ⊆⁺ α • y := α.hom.map_posExt h
theorem map_negExt {E : EventStructure.{u}} (α : Aut E) {x y : Config E} (h : x ⊆⁻ y) :
    α • x ⊆⁻ α • y := α.hom.map_negExt h

/-- Construct an automorphism of `E` from a bijection preserving and reflecting polarity,
causal order, and conflict. -/
def ofOrderConflictEquiv {E : EventStructure.{u}} (f : E.Event ≃ E.Event)
    (hpol : ∀ a, E.pol (f a) = E.pol a) (hle : ∀ {a₁ a₂}, f a₁ ≤ f a₂ ↔ a₁ ≤ a₂)
    (hconf : ∀ {a₁ a₂}, E.conflict (f a₁) (f a₂) ↔ E.conflict a₁ a₂) : Aut E :=
  ⟨isoOfOrderConflictEquiv f hpol hle hconf⟩

@[simp] theorem ofOrderConflictEquiv_apply {E : EventStructure.{u}} (f : E.Event ≃ E.Event)
    (hpol : ∀ a, E.pol (f a) = E.pol a) (hle : ∀ {a₁ a₂}, f a₁ ≤ f a₂ ↔ a₁ ≤ a₂)
    (hconf : ∀ {a₁ a₂}, E.conflict (f a₁) (f a₂) ↔ E.conflict a₁ a₂) (a : E.Event) :
    ofOrderConflictEquiv f hpol hle hconf a = f a := rfl

/-- Every group homomorphism `ρ : G →* Aut E` induces a `MulAction G E.Event`. -/
@[instance_reducible]
def actionToMulAction {E : EventStructure.{u}} {G : Type*} [Group G] (ρ : G →* Aut E) :
    MulAction G E.Event where
  smul g a := ρ g a
  one_smul a := by change ρ 1 a = a; rw [map_one, one_apply]
  mul_smul g h a := by change ρ (g * h) a = ρ g (ρ h a); rw [map_mul, mul_apply]

end Aut

end EventStructure

/-! ## Negative and positive automorphisms and group actions -/

/-- `FixesConfig α x` holds when `α` fixes every event of configuration `x` pointwise. -/
def FixesConfig {E : EventStructure.{u}} (α : EventStructure.Aut E) (x : Config E) : Prop :=
  ∀ a ∈ x.1, α a = a

theorem fixesConfig_def {E : EventStructure.{u}} (α : EventStructure.Aut E) (x : Config E) :
    FixesConfig α x ↔ ∀ a ∈ x.1, α a = a := Iff.rfl

namespace FixesConfig

theorem empty {E : EventStructure.{u}} (α : EventStructure.Aut E) :
    FixesConfig α (Config.empty E) := fun _ ha ↦ False.elim ha
theorem one {E : EventStructure.{u}} (x : Config E) :
    FixesConfig (1 : EventStructure.Aut E) x := fun _ _ ↦ rfl
theorem mono {E : EventStructure.{u}} {α : EventStructure.Aut E} {x y : Config E}
    (hxy : x ≤ y) (hy : FixesConfig α y) : FixesConfig α x := fun a ha ↦ hy a (hxy ha)

/-- Pointwise fixation implies setwise invariance under `Aut E`. -/
theorem smul_eq {E : EventStructure.{u}} {α : EventStructure.Aut E} {x : Config E}
    (h : FixesConfig α x) : α • x = x := by
  ext a
  simp only [EventStructure.Aut.mem_smul_config_iff]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hfix := h (α⁻¹ a) ha
    simp only [EventStructure.Aut.apply_inv_self] at hfix
    exact hfix ▸ ha
  · have hfix := h a ha
    nth_rw 1 [← hfix]
    simpa only [EventStructure.Aut.inv_apply_self] using ha

end FixesConfig

@[simp] theorem fixesConfig_inv_iff {E : EventStructure.{u}} {α : EventStructure.Aut E}
    {x : Config E} : FixesConfig α⁻¹ x ↔ FixesConfig α x := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have h1 := congrArg (fun b ↦ α b) (h a ha)
    simpa only [EventStructure.Aut.apply_inv_self] using h1.symm
  · have h1 := congrArg (fun b ↦ α⁻¹ b) (h a ha)
    simpa only [EventStructure.Aut.inv_apply_self] using h1.symm

/-- An automorphism `α` is negative if fixing `x` pointwise implies fixing every positive
extension `x ⊆⁺ y` pointwise. -/
def IsNegAut {E : EventStructure.{u}} (α : EventStructure.Aut E) : Prop :=
  ∀ ⦃x y : Config E⦄, FixesConfig α x → x ⊆⁺ y → FixesConfig α y

theorem isNegAut_def {E : EventStructure.{u}} (α : EventStructure.Aut E) :
    IsNegAut α ↔ ∀ ⦃x y : Config E⦄, FixesConfig α x → x ⊆⁺ y → FixesConfig α y := Iff.rfl

/-- An automorphism `α` is positive if fixing `x` pointwise implies fixing every negative
extension `x ⊆⁻ y` pointwise. -/
def IsPosAut {E : EventStructure.{u}} (α : EventStructure.Aut E) : Prop :=
  ∀ ⦃x y : Config E⦄, FixesConfig α x → x ⊆⁻ y → FixesConfig α y

theorem isPosAut_def {E : EventStructure.{u}} (α : EventStructure.Aut E) :
    IsPosAut α ↔ ∀ ⦃x y : Config E⦄, FixesConfig α x → x ⊆⁻ y → FixesConfig α y := Iff.rfl

theorem isNegAut_one (E : EventStructure.{u}) : IsNegAut (1 : EventStructure.Aut E) :=
  fun _ y _ _ ↦ FixesConfig.one y
theorem isPosAut_one (E : EventStructure.{u}) : IsPosAut (1 : EventStructure.Aut E) :=
  fun _ y _ _ ↦ FixesConfig.one y
theorem IsNegAut.inv {E : EventStructure.{u}} {α : EventStructure.Aut E} (h : IsNegAut α) :
    IsNegAut α⁻¹ := fun _ _ hx hxy ↦ fixesConfig_inv_iff.mpr (h (fixesConfig_inv_iff.mp hx) hxy)
theorem IsPosAut.inv {E : EventStructure.{u}} {α : EventStructure.Aut E} (h : IsPosAut α) :
    IsPosAut α⁻¹ := fun _ _ hx hxy ↦ fixesConfig_inv_iff.mpr (h (fixesConfig_inv_iff.mp hx) hxy)
@[simp] theorem isNegAut_inv_iff {E : EventStructure.{u}} {α : EventStructure.Aut E} :
    IsNegAut α⁻¹ ↔ IsNegAut α := ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsNegAut.inv⟩
@[simp] theorem isPosAut_inv_iff {E : EventStructure.{u}} {α : EventStructure.Aut E} :
    IsPosAut α⁻¹ ↔ IsPosAut α := ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsPosAut.inv⟩

/-- Any automorphism that is both negative and positive is the identity. -/
theorem eq_one_of_isNegAut_of_isPosAut {E : EventStructure.{u}} {α : EventStructure.Aut E}
    (hn : IsNegAut α) (hp : IsPosAut α) : α = 1 := by
  refine EventStructure.Aut.ext fun a ↦ ?_
  induction a using E.lt_wf.induction with
  | h a ih =>
    have hfix : FixesConfig α (E.puncturedDownClosure a) := fun b hb ↦ ih b hb
    have hle := E.puncturedDownClosure_le_downClosure a
    have hpol_eq : ∀ {b}, b ∈ (E.downClosure a).1 → b ∉ (E.puncturedDownClosure a).1 → b = a :=
      fun hb hnb ↦ by
        rcases lt_or_eq_of_le hb with hlt | rfl
        · exact False.elim (hnb hlt)
        · rfl
    cases hpol : E.pol a with
    | pos => exact hn hfix ⟨hle, fun _ hb hnb ↦ (hpol_eq hb hnb) ▸ hpol⟩ a le_rfl
    | neg => exact hp hfix ⟨hle, fun _ hb hnb ↦ (hpol_eq hb hnb) ▸ hpol⟩ a le_rfl

/-- A group action `ρ : G →* Aut E` is negative if every element of `G` induces a negative
automorphism of `E`. -/
def IsNegAction {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) : Prop := ∀ g : G, IsNegAut (ρ g)
theorem isNegAction_def {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) : IsNegAction ρ ↔ ∀ g : G, IsNegAut (ρ g) := Iff.rfl

/-- A group action `ρ : G →* Aut E` is positive if every element of `G` induces a positive
automorphism of `E`. -/
def IsPosAction {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) : Prop := ∀ g : G, IsPosAut (ρ g)
theorem isPosAction_def {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) : IsPosAction ρ ↔ ∀ g : G, IsPosAut (ρ g) := Iff.rfl

/-! ## Constructions on event structures -/

namespace EventStructure

/-- The dual event structure `A⊥` obtained by reversing all polarities while preserving events,
causality, and conflict. -/
def dual (A : EventStructure.{u}) : EventStructure.{u} :=
  { Event := A.Event, partialOrder := A.partialOrder, finite_causes := A.finite_causes,
    pol := fun a ↦ (A.pol a).dual, conflict := A.conflict, conflict_irrefl := A.conflict_irrefl,
    conflict_symm := A.conflict_symm, conflict_hereditary := A.conflict_hereditary }

@[simp] theorem dual_pol (A : EventStructure.{u}) (a : A.dual.Event) :
    A.dual.pol a = (A.pol a).dual := rfl
/-- Double duality is strictly the identity on event structures. -/
@[simp] theorem dual_dual (A : EventStructure.{u}) : A.dual.dual = A := by cases A; simp [dual]

end EventStructure

namespace Config

/-- Bijection between configurations of `A` and configurations of `A.dual`. -/
def toDual (A : EventStructure.{u}) : Config A ≃ Config A.dual :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp] theorem coe_toDual {A : EventStructure.{u}} (x : Config A) : (toDual A x).1 = x.1 := rfl
@[simp] theorem coe_toDual_symm {A : EventStructure.{u}} (x : Config A.dual) :
    ((toDual A).symm x).1 = x.1 := rfl
@[simp] theorem toDual_le_iff {A : EventStructure.{u}} {x y : Config A} :
    toDual A x ≤ toDual A y ↔ x ≤ y := Iff.rfl

end Config

@[simp] theorem posExt_dual_iff {A : EventStructure.{u}} {x y : Config A} :
    Config.toDual A x ⊆⁺ Config.toDual A y ↔ x ⊆⁻ y := by
  simp only [PosExt, NegExt, Config.toDual_le_iff, Config.coe_toDual]
  change (x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → (A.pol a).dual = .pos) ↔ _
  simp only [Polarity.dual_eq_pos_iff]

@[simp] theorem negExt_dual_iff {A : EventStructure.{u}} {x y : Config A} :
    Config.toDual A x ⊆⁻ Config.toDual A y ↔ x ⊆⁺ y := by
  simp only [PosExt, NegExt, Config.toDual_le_iff, Config.coe_toDual]
  change (x ≤ y ∧ ∀ a ∈ y.1, a ∉ x.1 → (A.pol a).dual = .neg) ↔ _
  simp only [Polarity.dual_eq_neg_iff]

theorem PosExt.of_dual {A : EventStructure.{u}} {x y : Config A} (h : x ⊆⁻ y) :
    Config.toDual A x ⊆⁺ Config.toDual A y := posExt_dual_iff.mpr h

theorem NegExt.of_dual {A : EventStructure.{u}} {x y : Config A} (h : x ⊆⁺ y) :
    Config.toDual A x ⊆⁻ Config.toDual A y := negExt_dual_iff.mpr h

namespace EventStructure

open CategoryTheory

/-- Functorial action of duality on maps of event structures. -/
def Hom.dual {A B : EventStructure.{u}} (f : Hom A B) : Hom A.dual B.dual where
  toFun := f
  map_pol a := congrArg Polarity.dual (f.map_pol a)
  map_config x := f.map_config ((Config.toDual A).symm x)
  injOn_config x := f.injOn_config ((Config.toDual A).symm x)

/-- Inverse functorial action of duality from maps `A.dual → B.dual` to maps `A → B`. -/
def Hom.unDual {A B : EventStructure.{u}} (f : Hom A.dual B.dual) : Hom A B where
  toFun := f
  map_pol a := Polarity.dual_inj (f.map_pol a)
  map_config x := f.map_config (Config.toDual A x)
  injOn_config x := f.injOn_config (Config.toDual A x)

@[simp] theorem Hom.dual_apply {A B : EventStructure.{u}} (f : Hom A B) (a : A.Event) :
    f.dual a = f a := rfl
@[simp] theorem Hom.dual_id (A : EventStructure.{u}) :
    Hom.dual (Hom.id A) = Hom.id A.dual := rfl
@[simp] theorem Hom.dual_comp {A B C : EventStructure.{u}} (f : Hom A B) (g : Hom B C) :
    Hom.dual (Hom.comp g f) = Hom.comp g.dual f.dual := rfl

/-- Functorial action of duality on isomorphisms of event structures. -/
def Iso.dual {A B : EventStructure.{u}} (e : A ≅ B) : A.dual ≅ B.dual where
  hom := Hom.dual (ConcreteCategory.hom e.hom)
  inv := Hom.dual (ConcreteCategory.hom e.inv)
  hom_inv_id := Hom.ext fun a ↦ iso_inv_hom_apply e a
  inv_hom_id := Hom.ext fun b ↦ iso_hom_inv_apply e b

/-- Group isomorphism between automorphisms of `A` and automorphisms of `A.dual`. -/
def Aut.dual (A : EventStructure.{u}) : Aut A ≃* Aut A.dual where
  toFun α := ⟨Iso.dual α.asIso⟩
  invFun α := ⟨⟨Hom.unDual (ConcreteCategory.hom α.asIso.hom),
    Hom.unDual (ConcreteCategory.hom α.asIso.inv),
    Hom.ext fun a ↦ iso_inv_hom_apply α.asIso a,
    Hom.ext fun b ↦ iso_hom_inv_apply α.asIso b⟩⟩
  left_inv _ := Aut.ext fun _ ↦ rfl
  right_inv _ := Aut.ext fun _ ↦ rfl
  map_mul' _ _ := Aut.ext fun _ ↦ rfl

@[simp] theorem Aut.dual_apply (A : EventStructure.{u}) (α : Aut A) (a : A.Event) :
    Aut.dual A α a = α a := rfl

end EventStructure

@[simp] theorem fixesConfig_dual_iff {A : EventStructure.{u}} {α : EventStructure.Aut A}
    {x : Config A} : FixesConfig (EventStructure.Aut.dual A α) (Config.toDual A x) ↔
      FixesConfig α x := Iff.rfl

@[simp] theorem isNegAut_dual_iff {A : EventStructure.{u}} (α : EventStructure.Aut A) :
    IsNegAut (EventStructure.Aut.dual A α) ↔ IsPosAut α := by
  refine ⟨fun h x y hx hxy ↦ fixesConfig_dual_iff.mp
    (h (fixesConfig_dual_iff.mpr hx) (posExt_dual_iff.mpr hxy)), fun h x y hx hxy ↦ ?_⟩
  have h' := h (x := (Config.toDual A).symm x) (y := (Config.toDual A).symm y)
    (fixesConfig_dual_iff.mp (by simpa using hx)) (posExt_dual_iff.mp (by simpa using hxy))
  rw [← (Config.toDual A).apply_symm_apply y, fixesConfig_dual_iff]
  exact h'

@[simp] theorem isPosAut_dual_iff {A : EventStructure.{u}} (α : EventStructure.Aut A) :
    IsPosAut (EventStructure.Aut.dual A α) ↔ IsNegAut α := by
  refine ⟨fun h x y hx hxy ↦ fixesConfig_dual_iff.mp
    (h (fixesConfig_dual_iff.mpr hx) (negExt_dual_iff.mpr hxy)), fun h x y hx hxy ↦ ?_⟩
  have h' := h (x := (Config.toDual A).symm x) (y := (Config.toDual A).symm y)
    (fixesConfig_dual_iff.mp (by simpa using hx)) (negExt_dual_iff.mp (by simpa using hxy))
  rw [← (Config.toDual A).apply_symm_apply y, fixesConfig_dual_iff]
  exact h'

theorem isNegAction_dual_iff {A : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut A) :
    IsNegAction ((EventStructure.Aut.dual A).toMonoidHom.comp ρ) ↔ IsPosAction ρ := by
  simp [IsNegAction, IsPosAction]

theorem isPosAction_dual_iff {A : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut A) :
    IsPosAction ((EventStructure.Aut.dual A).toMonoidHom.comp ρ) ↔ IsNegAction ρ := by
  simp [IsNegAction, IsPosAction]

/-! ### Empty event structure -/

namespace EventStructure

/-- The empty event structure with no events. -/
def empty : EventStructure.{u} where
  Event := PEmpty.{u + 1}
  partialOrder :=
    { le := fun a _ ↦ PEmpty.elim a, lt := fun _ _ ↦ False,
      le_refl := fun a ↦ PEmpty.elim a, le_trans := fun a _ _ _ _ ↦ PEmpty.elim a,
      lt_iff_le_not_ge := fun a _ ↦ PEmpty.elim a, le_antisymm := fun a _ _ _ ↦ PEmpty.elim a }
  finite_causes a := PEmpty.elim a
  pol a := PEmpty.elim a
  conflict _ _ := False
  conflict_irrefl a := PEmpty.elim a
  conflict_symm {a} _ _ := PEmpty.elim a
  conflict_hereditary {a} _ _ _ _ := PEmpty.elim a

instance instUniqueConfigEmpty : Unique (Config EventStructure.empty.{u}) where
  default := Config.empty _
  uniq _ := Config.ext (Set.ext fun a ↦ PEmpty.elim a)

/-- Canonical map from the empty event structure to any event structure. -/
def Hom.emptyElim (A : EventStructure.{u}) : Hom EventStructure.empty.{u} A where
  toFun a := PEmpty.elim a
  map_pol a := PEmpty.elim a
  map_config x := by
    have hx : x = Config.empty _ := Subsingleton.elim x _
    subst hx; simpa only [Config.coe_empty, Set.image_empty] using (Config.empty A).2
  injOn_config _ a _ := PEmpty.elim a

instance instUniqueHomEmpty (A : EventStructure.{u}) :
    Unique (Hom EventStructure.empty.{u} A) where
  default := Hom.emptyElim A
  uniq _ := Hom.ext fun a ↦ PEmpty.elim a

/-! ### Parallel composition -/

/-- Parallel composition `A ∥ B` of two event structures: disjoint union of events with
componentwise causality, polarity, and conflict (and no cross-component conflict or causality). -/
def par (A B : EventStructure.{u}) : EventStructure.{u} where
  Event := A.Event ⊕ B.Event
  partialOrder :=
    { le := fun x y ↦ match x, y with
        | .inl a₁, .inl a₂ => a₁ ≤ a₂ | .inr b₁, .inr b₂ => b₁ ≤ b₂ | _, _ => False
      lt := fun x y ↦ match x, y with
        | .inl a₁, .inl a₂ => a₁ < a₂ | .inr b₁, .inr b₂ => b₁ < b₂ | _, _ => False
      le_refl := fun x ↦ by cases x <;> exact le_rfl
      le_trans := fun x y z h₁ h₂ ↦ by
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃ <;>
          first | exact le_trans h₁ h₂ | exact False.elim h₁ | exact False.elim h₂
      lt_iff_le_not_ge := fun x y ↦ by cases x <;> cases y <;> simp [lt_iff_le_not_ge]
      le_antisymm := fun x y h₁ h₂ ↦ by
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
          first | exact congrArg Sum.inl (le_antisymm h₁ h₂) |
                  exact congrArg Sum.inr (le_antisymm h₁ h₂) | exact False.elim h₁ }
  finite_causes x := by
    cases x with
    | inl a =>
      refine ((A.finite_causes a).image Sum.inl).subset ?_
      rintro (a' | b') ha'
      · exact ⟨a', ha', rfl⟩
      · exact False.elim ha'
    | inr b =>
      refine ((B.finite_causes b).image Sum.inr).subset ?_
      rintro (a' | b') ha'
      · exact False.elim ha'
      · exact ⟨b', ha', rfl⟩
  pol := Sum.elim A.pol B.pol
  conflict x y := match x, y with
    | .inl a₁, .inl a₂ => A.conflict a₁ a₂ | .inr b₁, .inr b₂ => B.conflict b₁ b₂ | _, _ => False
  conflict_irrefl x := by cases x <;> [exact A.conflict_irrefl _; exact B.conflict_irrefl _]
  conflict_symm {x y} h := by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
      first | exact A.conflict_symm h | exact B.conflict_symm h | exact False.elim h
  conflict_hereditary {x x' y} hle hc := by
    rcases x with a₁ | b₁ <;> rcases x' with a₂ | b₂ <;> rcases y with a₃ | b₃ <;>
      first | exact A.conflict_hereditary hle hc | exact B.conflict_hereditary hle hc |
              exact False.elim hle | exact False.elim hc

@[simp] theorem par_inl_le_inl_iff {A B : EventStructure.{u}} {a₁ a₂ : A.Event} :
    @LE.le (A.par B).Event _ (Sum.inl a₁) (Sum.inl a₂) ↔ a₁ ≤ a₂ := Iff.rfl
@[simp] theorem par_inr_le_inr_iff {A B : EventStructure.{u}} {b₁ b₂ : B.Event} :
    @LE.le (A.par B).Event _ (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≤ b₂ := Iff.rfl
@[simp] theorem not_par_inl_le_inr {A B : EventStructure.{u}} (a : A.Event) (b : B.Event) :
    ¬ @LE.le (A.par B).Event _ (Sum.inl a) (Sum.inr b) := False.elim
@[simp] theorem not_par_inr_le_inl {A B : EventStructure.{u}} (b : B.Event) (a : A.Event) :
    ¬ @LE.le (A.par B).Event _ (Sum.inr b) (Sum.inl a) := False.elim
@[simp] theorem par_pol_inl {A B : EventStructure.{u}} (a : A.Event) :
    (A.par B).pol (Sum.inl a) = A.pol a := rfl
@[simp] theorem par_pol_inr {A B : EventStructure.{u}} (b : B.Event) :
    (A.par B).pol (Sum.inr b) = B.pol b := rfl
@[simp] theorem par_conflict_inl_inl_iff {A B : EventStructure.{u}} {a₁ a₂ : A.Event} :
    (A.par B).conflict (Sum.inl a₁) (Sum.inl a₂) ↔ A.conflict a₁ a₂ := Iff.rfl
@[simp] theorem par_conflict_inr_inr_iff {A B : EventStructure.{u}} {b₁ b₂ : B.Event} :
    (A.par B).conflict (Sum.inr b₁) (Sum.inr b₂) ↔ B.conflict b₁ b₂ := Iff.rfl
@[simp] theorem not_par_conflict_inl_inr {A B : EventStructure.{u}} (a : A.Event) (b : B.Event) :
    ¬ (A.par B).conflict (Sum.inl a) (Sum.inr b) := False.elim
@[simp] theorem not_par_conflict_inr_inl {A B : EventStructure.{u}} (b : B.Event) (a : A.Event) :
    ¬ (A.par B).conflict (Sum.inr b) (Sum.inl a) := False.elim

end EventStructure

/-- Canonical bijection `Config (A.par B) ≃ Config A × Config B`. -/
def parConfigEquiv (A B : EventStructure.{u}) : Config (A.par B) ≃ Config A × Config B where
  toFun z :=
    let z' : Set (A.Event ⊕ B.Event) := z.1
    (⟨Sum.inl ⁻¹' z', z.finite.preimage Sum.inl_injective.injOn,
      fun _ _ ha hba ↦ z.downClosed ha (EventStructure.par_inl_le_inl_iff.mpr hba),
      fun _ _ ha hb hc ↦ z.conflictFree ha hb hc⟩,
     ⟨Sum.inr ⁻¹' z', z.finite.preimage Sum.inr_injective.injOn,
      fun _ _ hb hbb ↦ z.downClosed hb (EventStructure.par_inr_le_inr_iff.mpr hbb),
      fun _ _ ha hb hc ↦ z.conflictFree ha hb hc⟩)
  invFun p :=
    ⟨((Sum.inl '' p.1.1 ∪ Sum.inr '' p.2.1 : Set (A.Event ⊕ B.Event)) : Set (A.par B).Event),
      (p.1.finite.image Sum.inl).union (p.2.finite.image Sum.inr),
      by rintro _ (a' | b') (⟨_, ha, rfl⟩ | ⟨_, hb, rfl⟩) hyx
         · exact Or.inl ⟨a', p.1.downClosed ha hyx, rfl⟩
         · exact False.elim hyx
         · exact False.elim hyx
         · exact Or.inr ⟨b', p.2.downClosed hb hyx, rfl⟩,
      by rintro _ _ (⟨_, ha₁, rfl⟩ | ⟨_, hb₁, rfl⟩) (⟨_, ha₂, rfl⟩ | ⟨_, hb₂, rfl⟩) hc
         · exact p.1.conflictFree ha₁ ha₂ hc
         · exact False.elim hc
         · exact False.elim hc
         · exact p.2.conflictFree hb₁ hb₂ hc⟩
  left_inv z := Config.ext (Set.ext fun (x : A.Event ⊕ B.Event) ↦ by
    rcases x with a | b
    · exact ⟨fun h ↦ by rcases h with ⟨_, h, h'⟩ | ⟨_, _, h'⟩ <;> cases h'; exact h,
        fun h ↦ Or.inl ⟨a, h, rfl⟩⟩
    · exact ⟨fun h ↦ by rcases h with ⟨_, _, h'⟩ | ⟨_, h, h'⟩ <;> cases h'; exact h,
        fun h ↦ Or.inr ⟨b, h, rfl⟩⟩)
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext (Config.ext (Set.ext fun a ↦ ?_)) (Config.ext (Set.ext fun b ↦ ?_))
    · change Sum.inl a ∈ (Sum.inl '' x.1 ∪ Sum.inr '' y.1 : Set (A.Event ⊕ B.Event)) ↔ a ∈ x.1
      simp
    · change Sum.inr b ∈ (Sum.inl '' x.1 ∪ Sum.inr '' y.1 : Set (A.Event ⊕ B.Event)) ↔ b ∈ y.1
      simp

@[simp] theorem parConfigEquiv_apply_fst_coe {A B : EventStructure.{u}} (z : Config (A.par B)) :
    (parConfigEquiv A B z).1.1 = Sum.inl ⁻¹' (z.1 : Set (A.Event ⊕ B.Event)) := rfl
@[simp] theorem parConfigEquiv_apply_snd_coe {A B : EventStructure.{u}} (z : Config (A.par B)) :
    (parConfigEquiv A B z).2.1 = Sum.inr ⁻¹' (z.1 : Set (A.Event ⊕ B.Event)) := rfl
@[simp] theorem parConfigEquiv_symm_apply_coe {A B : EventStructure.{u}}
    (p : Config A × Config B) :
    ((parConfigEquiv A B).symm p).1 = Sum.inl '' p.1.1 ∪ Sum.inr '' p.2.1 := rfl

theorem parConfigEquiv_le_iff {A B : EventStructure.{u}} {z₁ z₂ : Config (A.par B)} :
    z₁ ≤ z₂ ↔ parConfigEquiv A B z₁ ≤ parConfigEquiv A B z₂ :=
  ⟨fun h ↦ ⟨fun _ ha ↦ h ha, fun _ hb ↦ h hb⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ match x with | .inl _ => h₁ hx | .inr _ => h₂ hx⟩

private theorem parConfigEquiv_polExt_iff {A B : EventStructure.{u}} {z₁ z₂ : Config (A.par B)}
    (pol : Polarity) :
    (z₁ ≤ z₂ ∧ ∀ x ∈ z₂.1, x ∉ z₁.1 → (A.par B).pol x = pol) ↔
      ((parConfigEquiv A B z₁).1 ≤ (parConfigEquiv A B z₂).1 ∧
        ∀ a ∈ (parConfigEquiv A B z₂).1.1, a ∉ (parConfigEquiv A B z₁).1.1 → A.pol a = pol) ∧
      ((parConfigEquiv A B z₁).2 ≤ (parConfigEquiv A B z₂).2 ∧
        ∀ b ∈ (parConfigEquiv A B z₂).2.1, b ∉ (parConfigEquiv A B z₁).2.1 → B.pol b = pol) := by
  refine ⟨fun ⟨hle, hp⟩ ↦ ?_, fun ⟨⟨h₁, p₁⟩, ⟨h₂, p₂⟩⟩ ↦
    ⟨parConfigEquiv_le_iff.mpr ⟨h₁, h₂⟩, fun x hx hnx ↦
      match x with | .inl a => p₁ a hx hnx | .inr b => p₂ b hx hnx⟩⟩
  rw [parConfigEquiv_le_iff] at hle
  exact ⟨⟨hle.1, fun a ha hna ↦ hp (.inl a) ha hna⟩, ⟨hle.2, fun b hb hnb ↦ hp (.inr b) hb hnb⟩⟩

theorem parConfigEquiv_posExt_iff {A B : EventStructure.{u}} {z₁ z₂ : Config (A.par B)} :
    z₁ ⊆⁺ z₂ ↔ (parConfigEquiv A B z₁).1 ⊆⁺ (parConfigEquiv A B z₂).1 ∧
      (parConfigEquiv A B z₁).2 ⊆⁺ (parConfigEquiv A B z₂).2 :=
  parConfigEquiv_polExt_iff .pos

theorem parConfigEquiv_negExt_iff {A B : EventStructure.{u}} {z₁ z₂ : Config (A.par B)} :
    z₁ ⊆⁻ z₂ ↔ (parConfigEquiv A B z₁).1 ⊆⁻ (parConfigEquiv A B z₂).1 ∧
      (parConfigEquiv A B z₁).2 ⊆⁻ (parConfigEquiv A B z₂).2 :=
  parConfigEquiv_polExt_iff .neg

namespace EventStructure

open CategoryTheory

/-- Parallel composition of maps of event structures. -/
def Hom.par {A₁ A₂ B₁ B₂ : EventStructure.{u}} (f : Hom A₁ A₂) (g : Hom B₁ B₂) :
    Hom (A₁.par B₁) (A₂.par B₂) where
  toFun := Sum.map f g
  map_pol x := by cases x <;> [exact f.map_pol _; exact g.map_pol _]
  map_config z := by
    let p := (parConfigEquiv A₂ B₂).symm
      (f.mapConfig (parConfigEquiv A₁ B₁ z).1, g.mapConfig (parConfigEquiv A₁ B₁ z).2)
    let fn : (A₁.par B₁).Event → (A₂.par B₂).Event := Sum.map f g
    have himg : fn '' z.1 = p.1 := by
      refine Set.ext fun (x₂ : A₂.Event ⊕ B₂.Event) ↦ ?_
      rcases x₂ with a₂ | b₂
      · refine ⟨fun ⟨x₁, hx, heq⟩ ↦ ?_, fun h ↦ ?_⟩
        · cases x₁ with
          | inl a₁ => exact Or.inl ⟨f a₁, ⟨a₁, hx, rfl⟩, heq⟩
          | inr _ => cases heq
        · rcases h with ⟨_, ⟨a₁, ha₁, rfl⟩, heq⟩ | ⟨_, _, heq⟩
          · exact ⟨Sum.inl a₁, ha₁, heq⟩
          · cases heq
      · refine ⟨fun ⟨x₁, hx, heq⟩ ↦ ?_, fun h ↦ ?_⟩
        · cases x₁ with
          | inl _ => cases heq
          | inr b₁ => exact Or.inr ⟨g b₁, ⟨b₁, hx, rfl⟩, heq⟩
        · rcases h with ⟨_, _, heq⟩ | ⟨_, ⟨b₁, hb₁, rfl⟩, heq⟩
          · cases heq
          · exact ⟨Sum.inr b₁, hb₁, heq⟩
    exact (congrArg (IsConfig (A₂.par B₂)) himg).mpr p.2
  injOn_config z x₁ hx₁ x₂ hx₂ heq := by
    rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
    · exact congrArg Sum.inl (f.injOn_config (parConfigEquiv A₁ B₁ z).1 hx₁ hx₂ (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · exact congrArg Sum.inr (g.injOn_config (parConfigEquiv A₁ B₁ z).2 hx₁ hx₂ (Sum.inr.inj heq))

@[simp] theorem Hom.par_inl {A₁ A₂ B₁ B₂ : EventStructure.{u}} (f : Hom A₁ A₂) (g : Hom B₁ B₂)
    (a : A₁.Event) : Hom.par f g (Sum.inl a) = Sum.inl (f a) := rfl
@[simp] theorem Hom.par_inr {A₁ A₂ B₁ B₂ : EventStructure.{u}} (f : Hom A₁ A₂) (g : Hom B₁ B₂)
    (b : B₁.Event) : Hom.par f g (Sum.inr b) = Sum.inr (g b) := rfl

/-- Parallel composition of isomorphisms of event structures. -/
def Iso.par {A₁ A₂ B₁ B₂ : EventStructure.{u}} (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) :
    A₁.par B₁ ≅ A₂.par B₂ where
  hom := Hom.par (ConcreteCategory.hom e₁.hom) (ConcreteCategory.hom e₂.hom)
  inv := Hom.par (ConcreteCategory.hom e₁.inv) (ConcreteCategory.hom e₂.inv)
  hom_inv_id := Hom.ext fun x ↦ by
    rcases (x : A₁.Event ⊕ B₁.Event) with a | b
    · exact congrArg Sum.inl (iso_inv_hom_apply e₁ a)
    · exact congrArg Sum.inr (iso_inv_hom_apply e₂ b)
  inv_hom_id := Hom.ext fun x ↦ by
    rcases (x : A₂.Event ⊕ B₂.Event) with a | b
    · exact congrArg Sum.inl (iso_hom_inv_apply e₁ a)
    · exact congrArg Sum.inr (iso_hom_inv_apply e₂ b)

/-- Group homomorphism embedding `Aut A × Aut B` into `Aut (A.par B)`. -/
def Aut.par (A B : EventStructure.{u}) : Aut A × Aut B →* Aut (A.par B) where
  toFun p := ⟨Iso.par p.1.asIso p.2.asIso⟩
  map_one' := Aut.ext fun x ↦ by cases x <;> rfl
  map_mul' _ _ := Aut.ext fun x ↦ by cases x <;> rfl

@[simp] theorem Aut.par_inl {A B : EventStructure.{u}} (α : Aut A) (β : Aut B) (a : A.Event) :
    Aut.par A B (α, β) (Sum.inl a) = Sum.inl (α a) := rfl
@[simp] theorem Aut.par_inr {A B : EventStructure.{u}} (α : Aut A) (β : Aut B) (b : B.Event) :
    Aut.par A B (α, β) (Sum.inr b) = Sum.inr (β b) := rfl

/-- `Aut.par A B` is injective. -/
theorem Aut.par_injective (A B : EventStructure.{u}) : Function.Injective (Aut.par A B) := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h; ext a
  · exact Sum.inl.inj (congrArg (fun γ : Aut (A.par B) ↦ γ (Sum.inl a)) h)
  · exact Sum.inr.inj (congrArg (fun γ : Aut (A.par B) ↦ γ (Sum.inr a)) h)

end EventStructure

theorem fixesConfig_par_iff {A B : EventStructure.{u}} {α : EventStructure.Aut A}
    {β : EventStructure.Aut B} {z : Config (A.par B)} :
    FixesConfig (EventStructure.Aut.par A B (α, β)) z ↔
      FixesConfig α (parConfigEquiv A B z).1 ∧ FixesConfig β (parConfigEquiv A B z).2 :=
  ⟨fun h ↦ ⟨fun a ha ↦ Sum.inl.inj (h (.inl a) ha), fun b hb ↦ Sum.inr.inj (h (.inr b) hb)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ match x with
      | .inl a => congrArg Sum.inl (h₁ a hx)
      | .inr b => congrArg Sum.inr (h₂ b hx)⟩

private theorem par_fixes_symm_fst {A B : EventStructure.{u}} {α : EventStructure.Aut A}
    {β : EventStructure.Aut B} {x : Config A} (hx : FixesConfig α x) :
    FixesConfig (EventStructure.Aut.par A B (α, β))
      ((parConfigEquiv A B).symm (x, Config.empty B)) := by
  rw [fixesConfig_par_iff, Equiv.apply_symm_apply]; exact ⟨hx, FixesConfig.empty β⟩

private theorem par_fixes_symm_snd {A B : EventStructure.{u}} {α : EventStructure.Aut A}
    {β : EventStructure.Aut B} {x : Config B} (hx : FixesConfig β x) :
    FixesConfig (EventStructure.Aut.par A B (α, β))
      ((parConfigEquiv A B).symm (Config.empty A, x)) := by
  rw [fixesConfig_par_iff, Equiv.apply_symm_apply]; exact ⟨FixesConfig.empty α, hx⟩

@[simp] theorem isNegAut_par_iff {A B : EventStructure.{u}} {α : EventStructure.Aut A}
    {β : EventStructure.Aut B} :
    IsNegAut (EventStructure.Aut.par A B (α, β)) ↔ IsNegAut α ∧ IsNegAut β := by
  refine ⟨fun h ↦ ⟨fun x y hx hxy ↦ ?_, fun x y hx hxy ↦ ?_⟩, fun ⟨hα, hβ⟩ z₁ z₂ hz₁ hz₁₂ ↦ ?_⟩
  · have hz := h (par_fixes_symm_fst hx)
      ((parConfigEquiv_posExt_iff (z₂ := (parConfigEquiv A B).symm (y, Config.empty B))).mpr
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨hxy, PosExt.refl _⟩))
    rw [fixesConfig_par_iff, Equiv.apply_symm_apply] at hz; exact hz.1
  · have hz := h (par_fixes_symm_snd hx)
      ((parConfigEquiv_posExt_iff (z₂ := (parConfigEquiv A B).symm (Config.empty A, y))).mpr
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨PosExt.refl _, hxy⟩))
    rw [fixesConfig_par_iff, Equiv.apply_symm_apply] at hz; exact hz.2
  · rw [fixesConfig_par_iff] at hz₁ ⊢; rw [parConfigEquiv_posExt_iff] at hz₁₂
    exact ⟨hα hz₁.1 hz₁₂.1, hβ hz₁.2 hz₁₂.2⟩

@[simp] theorem isPosAut_par_iff {A B : EventStructure.{u}} {α : EventStructure.Aut A}
    {β : EventStructure.Aut B} :
    IsPosAut (EventStructure.Aut.par A B (α, β)) ↔ IsPosAut α ∧ IsPosAut β := by
  refine ⟨fun h ↦ ⟨fun x y hx hxy ↦ ?_, fun x y hx hxy ↦ ?_⟩, fun ⟨hα, hβ⟩ z₁ z₂ hz₁ hz₁₂ ↦ ?_⟩
  · have hz := h (par_fixes_symm_fst hx)
      ((parConfigEquiv_negExt_iff (z₂ := (parConfigEquiv A B).symm (y, Config.empty B))).mpr
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨hxy, NegExt.refl _⟩))
    rw [fixesConfig_par_iff, Equiv.apply_symm_apply] at hz; exact hz.1
  · have hz := h (par_fixes_symm_snd hx)
      ((parConfigEquiv_negExt_iff (z₂ := (parConfigEquiv A B).symm (Config.empty A, y))).mpr
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨NegExt.refl _, hxy⟩))
    rw [fixesConfig_par_iff, Equiv.apply_symm_apply] at hz; exact hz.2
  · rw [fixesConfig_par_iff] at hz₁ ⊢; rw [parConfigEquiv_negExt_iff] at hz₁₂
    exact ⟨hα hz₁.1 hz₁₂.1, hβ hz₁.2 hz₁₂.2⟩

/-! ### Resource modality (`bang`) and negative event structures -/

/-- An event structure is negative when every causally minimal event has negative polarity. -/
def IsNegativeES (A : EventStructure.{u}) : Prop :=
  ∀ a : A.Event, (∀ b, b ≤ a → b = a) → A.pol a = .neg

theorem isNegativeES_def (A : EventStructure.{u}) :
    IsNegativeES A ↔ ∀ a : A.Event, (∀ b, b ≤ a → b = a) → A.pol a = .neg := Iff.rfl

namespace EventStructure

/-- Countable parallel replication `\oc A` of an event structure `A`, with events `ℕ × A.Event`
and copywise causal order, polarity, and conflict. -/
def bang (A : EventStructure.{u}) : EventStructure.{u} where
  Event := ℕ × A.Event
  partialOrder :=
    { le := fun x y ↦ x.1 = y.1 ∧ x.2 ≤ y.2
      lt := fun x y ↦ x.1 = y.1 ∧ x.2 < y.2
      le_refl := fun _ ↦ ⟨rfl, le_rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
      lt_iff_le_not_ge := fun _ _ ↦
        ⟨fun ⟨hi, hlt⟩ ↦ ⟨⟨hi, hlt.le⟩, fun h ↦ hlt.not_ge h.2⟩,
         fun ⟨⟨hi, hle⟩, hnge⟩ ↦ ⟨hi, lt_of_le_not_ge hle (fun hge ↦ hnge ⟨hi.symm, hge⟩)⟩⟩
      le_antisymm := fun _ _ h₁ h₂ ↦ Prod.ext h₁.1 (le_antisymm h₁.2 h₂.2) }
  finite_causes x := by
    refine ((A.finite_causes x.2).image (fun a ↦ (x.1, a))).subset ?_
    rintro ⟨i, a⟩ ⟨hi, ha⟩
    exact ⟨a, ha, Prod.ext hi.symm rfl⟩
  pol x := A.pol x.2
  conflict x y := x.1 = y.1 ∧ A.conflict x.2 y.2
  conflict_irrefl x h := by exact A.conflict_irrefl x.2 h.2
  conflict_symm h := by exact ⟨h.1.symm, A.conflict_symm h.2⟩
  conflict_hereditary {x x' y} hle hc := by
    exact ⟨hle.1.symm.trans hc.1, A.conflict_hereditary hle.2 hc.2⟩

@[simp] theorem bang_le_iff {A : EventStructure.{u}} {x y : A.bang.Event} :
    x ≤ y ↔ x.1 = y.1 ∧ x.2 ≤ y.2 := Iff.rfl
@[simp] theorem bang_lt_iff {A : EventStructure.{u}} {x y : A.bang.Event} :
    x < y ↔ x.1 = y.1 ∧ x.2 < y.2 := Iff.rfl
@[simp] theorem bang_pol {A : EventStructure.{u}} (x : A.bang.Event) :
    A.bang.pol x = A.pol x.2 := rfl
@[simp] theorem bang_conflict_iff {A : EventStructure.{u}} {x y : A.bang.Event} :
    A.bang.conflict x y ↔ x.1 = y.1 ∧ A.conflict x.2 y.2 := Iff.rfl

/-- Restrict a configuration of `A.bang` to its `i`-th copy. -/
def bangSlice {A : EventStructure.{u}} (x : Config A.bang) (i : ℕ) : Config A where
  val := ((fun a ↦ (i, a)) : A.Event → A.bang.Event) ⁻¹' x.1
  property := ⟨x.finite.preimage (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2),
    fun _ _ ha hba ↦ x.downClosed ha (bang_le_iff.mpr ⟨rfl, hba⟩),
    fun _ _ ha hb hc ↦ x.conflictFree ha hb (bang_conflict_iff.mpr ⟨rfl, hc⟩)⟩

@[simp] theorem mem_bangSlice_iff {A : EventStructure.{u}} (x : Config A.bang) (i : ℕ)
    (a : A.Event) : a ∈ (bangSlice x i).1 ↔ ((i, a) : A.bang.Event) ∈ x.1 := Iff.rfl

theorem bangSlice_posExt {A : EventStructure.{u}} {x y : Config A.bang} (h : x ⊆⁺ y) (i : ℕ) :
    bangSlice x i ⊆⁺ bangSlice y i := ⟨fun _ ha ↦ h.1 ha, fun a ha hna ↦ h.2 (i, a) ha hna⟩
theorem bangSlice_negExt {A : EventStructure.{u}} {x y : Config A.bang} (h : x ⊆⁻ y) (i : ℕ) :
    bangSlice x i ⊆⁻ bangSlice y i := ⟨fun _ ha ↦ h.1 ha, fun a ha hna ↦ h.2 (i, a) ha hna⟩

/-- Automorphism of `A.bang` induced by a permutation `π` of `ℕ` and fiberwise automorphisms
`α : ℕ → Aut A`, acting by `(i, a) ↦ (π i, α i a)`. -/
def bangAut (A : EventStructure.{u}) (π : Equiv.Perm ℕ) (α : ℕ → Aut A) : Aut A.bang :=
  let f : A.bang.Event ≃ A.bang.Event :=
    { toFun := fun (p : ℕ × A.Event) ↦ ((π p.1, α p.1 p.2) : ℕ × A.Event)
      invFun := fun (p : ℕ × A.Event) ↦ ((π⁻¹ p.1, (α (π⁻¹ p.1))⁻¹ p.2) : ℕ × A.Event)
      left_inv := fun ⟨i, a⟩ ↦ by
        change (π⁻¹ (π i), (α (π⁻¹ (π i)))⁻¹ (α i a)) = (i, a); simp
      right_inv := fun ⟨i, a⟩ ↦ by
        change (π (π⁻¹ i), α (π⁻¹ i) ((α (π⁻¹ i))⁻¹ a)) = (i, a); simp }
  Aut.ofOrderConflictEquiv f (fun (p : ℕ × A.Event) ↦ (α p.1).map_pol p.2)
    (fun {p₁ p₂} ↦ by
      rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
      change (π i₁ = π i₂ ∧ α i₁ a₁ ≤ α i₂ a₂) ↔ (i₁ = i₂ ∧ a₁ ≤ a₂)
      simp only [EmbeddingLike.apply_eq_iff_eq]
      exact ⟨fun ⟨hi, h⟩ ↦ by subst hi; exact ⟨rfl, (α i₁).map_le_iff.mp h⟩,
        fun ⟨hi, h⟩ ↦ by subst hi; exact ⟨rfl, (α i₁).map_le_iff.mpr h⟩⟩)
    (fun {p₁ p₂} ↦ by
      rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
      change (π i₁ = π i₂ ∧ A.conflict (α i₁ a₁) (α i₂ a₂)) ↔ (i₁ = i₂ ∧ A.conflict a₁ a₂)
      simp only [EmbeddingLike.apply_eq_iff_eq]
      exact ⟨fun ⟨hi, h⟩ ↦ by subst hi; exact ⟨rfl, (α i₁).map_conflict_iff.mp h⟩,
        fun ⟨hi, h⟩ ↦ by subst hi; exact ⟨rfl, (α i₁).map_conflict_iff.mpr h⟩⟩)

@[simp] theorem bangAut_apply {A : EventStructure.{u}} (π : Equiv.Perm ℕ) (α : ℕ → Aut A)
    (p : A.bang.Event) : bangAut A π α p = (π p.1, α p.1 p.2) := rfl
theorem bangAut_one (A : EventStructure.{u}) : bangAut A 1 (fun _ ↦ 1) = 1 := by
  ext ⟨i, a⟩; rfl
/-- Composition of `bangAut` satisfies the wreath-product multiplication law. -/
theorem bangAut_mul {A : EventStructure.{u}} (π₁ π₂ : Equiv.Perm ℕ) (α₁ α₂ : ℕ → Aut A) :
    bangAut A π₁ α₁ * bangAut A π₂ α₂ =
      bangAut A (π₁ * π₂) (fun i ↦ α₁ (π₂ i) * α₂ i) := by
  ext ⟨i, a⟩; rfl
theorem bangAut_inv {A : EventStructure.{u}} (π : Equiv.Perm ℕ) (α : ℕ → Aut A) :
    (bangAut A π α)⁻¹ = bangAut A π⁻¹ (fun i ↦ (α (π⁻¹ i))⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, bangAut_mul]; simp [bangAut_one]

end EventStructure

/-- When `A` is a negative event structure, permuting copies and applying negative fiberwise
automorphisms yields a negative automorphism of `A.bang`. -/
theorem isNegAut_bangAut {A : EventStructure.{u}} (hA : IsNegativeES A)
    (π : Equiv.Perm ℕ) {α : ℕ → EventStructure.Aut A} (hα : ∀ i, IsNegAut (α i)) :
    IsNegAut (EventStructure.bangAut A π α) := by
  intro x y hx hxy ⟨i, a⟩ hp
  by_cases hpx : ((i, a) : A.bang.Event) ∈ x.1
  · exact hx (i, a) hpx
  · have hslice_y : ((EventStructure.bangSlice y i).1).Nonempty := ⟨a, hp⟩
    by_cases hslice_x : ((EventStructure.bangSlice x i).1).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hslice_x
      have hpi : π i = i := (Prod.ext_iff.mp (hx (i, b₀) hb₀)).1
      have hfix_y : FixesConfig (α i) (EventStructure.bangSlice y i) :=
        hα i (fun b hb ↦ (Prod.ext_iff.mp (hx (i, b) hb)).2)
          (EventStructure.bangSlice_posExt hxy i)
      exact Prod.ext hpi (hfix_y a hp)
    · rw [Set.not_nonempty_iff_eq_empty] at hslice_x
      obtain ⟨m, hm_mem, hm_min⟩ := A.lt_wf.has_min (EventStructure.bangSlice y i).1 hslice_y
      have hneg : A.pol m = .neg := hA m fun b hbm ↦ by
        rcases lt_or_eq_of_le hbm with hlt | rfl
        · exact False.elim (hm_min b ((EventStructure.bangSlice y i).downClosed hm_mem hbm) hlt)
        · rfl
      have hm_notin : ((i, m) : A.bang.Event) ∉ x.1 := fun hmx ↦ by
        have hne : m ∈ (EventStructure.bangSlice x i).1 := hmx; rw [hslice_x] at hne; exact hne
      have hpos : A.pol m = .pos := hxy.2 (i, m) hm_mem hm_notin
      rw [hneg] at hpos; cases hpos

/-- Applying positive fiberwise automorphisms on each copy yields a positive automorphism of
`A.bang`. -/
theorem isPosAut_bangAut {A : EventStructure.{u}} {β : ℕ → EventStructure.Aut A}
    (hβ : ∀ i, IsPosAut (β i)) : IsPosAut (EventStructure.bangAut A 1 β) := by
  intro x y hx hxy ⟨i, a⟩ ha
  have hfix_y : FixesConfig (β i) (EventStructure.bangSlice y i) :=
    hβ i (fun b hb ↦ (Prod.ext_iff.mp (hx (i, b) hb)).2) (EventStructure.bangSlice_negExt hxy i)
  exact Prod.ext rfl (hfix_y a ha)

/-! ## Benchmark examples -/

/-- Events of the two-copy game `a₀⁻ ≤ b₀⁺`, `a₁⁻ ≤ b₁⁺`. -/
structure SwapEvent : Type where
  /-- Which copy (`false` = left, `true` = right) the event belongs to. -/
  side : Bool
  /-- Polarity (`neg` for initial moves, `pos` for causal successors). -/
  kind : Polarity
  deriving DecidableEq, Repr

instance instFiniteSwapEvent : Finite SwapEvent :=
  let e : SwapEvent ≃ Fin 4 :=
    { toFun := fun | ⟨false, .neg⟩ => 0 | ⟨false, .pos⟩ => 1
                   | ⟨true, .neg⟩ => 2  | ⟨true, .pos⟩ => 3
      invFun := fun | 0 => ⟨false, .neg⟩ | 1 => ⟨false, .pos⟩
                    | 2 => ⟨true, .neg⟩  | 3 => ⟨true, .pos⟩
      left_inv := fun ⟨s, k⟩ ↦ by cases s <;> cases k <;> rfl
      right_inv := fun ⟨n, hn⟩ ↦ by
        match n, hn with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl }
  Finite.of_equiv (Fin 4) e.symm

/-- Two-copy benchmark game `a₀⁻ ≤ b₀⁺`, `a₁⁻ ≤ b₁⁺` with no conflict. -/
def swapES : EventStructure.{0} :=
  { Event := SwapEvent,
    partialOrder :=
      { le := fun e₁ e₂ ↦ e₁.side = e₂.side ∧ (e₁.kind = e₂.kind ∨ e₁.kind = .neg),
        lt := fun e₁ e₂ ↦ e₁.side = e₂.side ∧ e₁.kind = .neg ∧ e₂.kind = .pos,
        le_refl := fun _ ↦ ⟨rfl, Or.inl rfl⟩,
        le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, by rcases h₁.2 with h | h <;> simp_all⟩,
        lt_iff_le_not_ge := fun ⟨_, k₁⟩ ⟨_, k₂⟩ ↦ by cases k₁ <;> cases k₂ <;> simp [eq_comm],
        le_antisymm := fun ⟨_, k₁⟩ ⟨_, k₂⟩ h₁ h₂ ↦ by cases k₁ <;> cases k₂ <;> simp_all },
    finite_causes := fun _ ↦ by exact Set.finite_univ.subset (Set.subset_univ _),
    pol := fun e ↦ e.kind, conflict := fun _ _ ↦ False,
    conflict_irrefl := fun _ h ↦ by exact h,
    conflict_symm := fun h ↦ by exact h, conflict_hereditary := fun _ h ↦ by exact h }

/-- `swapES` is a negative event structure (both minimal moves have negative polarity). -/
theorem isNegativeES_swapES : IsNegativeES swapES := by
  intro e hmin; let b : swapES.Event := ⟨e.side, .neg⟩
  exact (congrArg SwapEvent.kind (hmin b ⟨rfl, Or.inr rfl⟩)).symm

/-- Automorphism of `swapES` swapping the two copies (`false ↔ true`). -/
def swapAut : EventStructure.Aut swapES :=
  EventStructure.Aut.ofOrderConflictEquiv
    { toFun := fun e ↦ ⟨!e.side, e.kind⟩, invFun := fun e ↦ ⟨!e.side, e.kind⟩,
      left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl, right_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl }
    (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change (((!e₁.side) = (!e₂.side)) ∧ (e₁.kind = e₂.kind ∨ e₁.kind = .neg)) ↔
        (e₁.side = e₂.side ∧ (e₁.kind = e₂.kind ∨ e₁.kind = .neg)); simp)
    (fun {_ _} ↦ Iff.rfl)

@[simp] theorem swapAut_apply (e : swapES.Event) : swapAut e = ⟨!e.side, e.kind⟩ := rfl

/-- The swapping automorphism on `swapES` is negative. -/
theorem isNegAut_swapAut : IsNegAut swapAut := by
  intro x y hx hxy e he
  have hnotx : ∀ e' ∈ x.1, False := fun e' he' ↦ by
    have hne := congrArg SwapEvent.side (hx e' he')
    rw [swapAut_apply] at hne; exact Bool.not_ne_self e'.side hne
  let b : swapES.Event := ⟨e.side, .neg⟩
  cases hxy.2 b (y.downClosed he ⟨rfl, Or.inr rfl⟩) (fun h ↦ hnotx _ h)

/-- The swapping automorphism on `swapES` is not positive, since it fixes `∅` but moves
`{a₀⁻}` across `∅ ⊆⁻ {a₀⁻}`. -/
theorem not_isPosAut_swapAut : ¬ IsPosAut swapAut := by
  intro hpos
  let e0 : swapES.Event := ⟨false, .neg⟩
  let y := swapES.downClosure e0
  have hneg : Config.empty swapES ⊆⁻ y :=
    ⟨bot_le, fun e he _ ↦ by rcases (he : e ≤ e0).2 with hk | hk <;> exact hk⟩
  have hfix :=
    hpos (FixesConfig.empty swapAut) hneg e0 (EventStructure.mem_downClosure_iff.mpr le_rfl)
  have hne := congrArg SwapEvent.side hfix; cases hne

/-! ### Non-closure of negative automorphisms under composition -/

/-- Negative automorphisms are not closed under composition in general: there exist an event
structure and two negative automorphisms `α, β` whose product `α * β` fails to be negative. -/
theorem not_isNegAut_mul :
    ∃ (E : EventStructure.{0}) (α β : EventStructure.Aut E),
      IsNegAut α ∧ IsNegAut β ∧ ¬ IsNegAut (α * β) := by
  let po : PartialOrder SwapEvent :=
    { le := fun e₁ e₂ ↦ e₁ = e₂ ∨ (e₁.kind = .neg ∧ e₂.kind = .pos),
      lt := fun e₁ e₂ ↦ e₁.kind = .neg ∧ e₂.kind = .pos,
      le_refl := fun _ ↦ Or.inl rfl,
      le_trans := fun _ _ _ h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨hk₁, _⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hk₃⟩
          · exact Or.inr ⟨hk₁, ‹_›⟩
          · exact Or.inr ⟨hk₁, hk₃⟩
      lt_iff_le_not_ge := fun ⟨_, k₁⟩ ⟨_, k₂⟩ ↦ by cases k₁ <;> cases k₂ <;> simp [eq_comm],
      le_antisymm := fun _ _ h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨_, hk₂⟩
        · rfl
        · rcases h₂ with rfl | ⟨hk₂', _⟩
          · rfl
          · rw [hk₂] at hk₂'; cases hk₂' }
  let crossES : EventStructure.{0} :=
    { Event := SwapEvent, partialOrder := po,
      finite_causes := fun _ ↦ Set.finite_univ.subset (Set.subset_univ _),
      pol := fun e ↦ e.kind, conflict := fun _ _ ↦ False,
      conflict_irrefl := fun _ h ↦ h, conflict_symm := fun h ↦ h,
      conflict_hereditary := fun _ h ↦ h }
  let f₁ : SwapEvent ≃ SwapEvent :=
    { toFun := fun e ↦ ⟨if e.kind = .neg then !e.side else e.side, e.kind⟩,
      invFun := fun e ↦ ⟨if e.kind = .neg then !e.side else e.side, e.kind⟩,
      left_inv := fun ⟨s, k⟩ ↦ by cases k <;> cases s <;> rfl,
      right_inv := fun ⟨s, k⟩ ↦ by cases k <;> cases s <;> rfl }
  let f₂ : SwapEvent ≃ SwapEvent :=
    { toFun := fun e ↦ ⟨!e.side, e.kind⟩, invFun := fun e ↦ ⟨!e.side, e.kind⟩,
      left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl, right_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl }
  let α : EventStructure.Aut crossES := EventStructure.Aut.ofOrderConflictEquiv f₁ (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change (f₁ e₁ = f₁ e₂ ∨ ((f₁ e₁).kind = .neg ∧ (f₁ e₂).kind = .pos)) ↔
        (e₁ = e₂ ∨ (e₁.kind = .neg ∧ e₂.kind = .pos))
      simp only [f₁.apply_eq_iff_eq]; rfl) (fun {_ _} ↦ Iff.rfl)
  let β : EventStructure.Aut crossES := EventStructure.Aut.ofOrderConflictEquiv f₂ (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change (f₂ e₁ = f₂ e₂ ∨ ((f₂ e₁).kind = .neg ∧ (f₂ e₂).kind = .pos)) ↔
        (e₁ = e₂ ∨ (e₁.kind = .neg ∧ e₂.kind = .pos))
      simp only [f₂.apply_eq_iff_eq]; rfl) (fun {_ _} ↦ Iff.rfl)
  refine ⟨crossES, α, β, ?_, ?_, ?_⟩
  · intro x y hx hxy ⟨s, k⟩ he
    have hnot : ∀ s', (⟨s', .neg⟩ : crossES.Event) ∉ x.1 := fun s' hs ↦ by
      have hfix := hx ⟨s', .neg⟩ hs; have hne : (α ⟨s', .neg⟩).side = !s' := rfl
      rw [hfix] at hne; exact Bool.not_ne_self s' hne.symm
    cases k with
    | neg => exact False.elim (hnot s (by by_contra hnx; cases hxy.2 ⟨s, .neg⟩ he hnx))
    | pos => cases hxy.2 ⟨false, .neg⟩ (y.downClosed he (Or.inr ⟨rfl, rfl⟩)) (hnot false)
  · intro x y hx hxy ⟨s, k⟩ he
    have hnot : ∀ e' ∈ x.1, False := fun e' he' ↦ by
      have hfix := hx e' he'; have hne : (β e').side = !e'.side := rfl
      rw [hfix] at hne; exact Bool.not_ne_self e'.side hne.symm
    cases k with
    | neg => cases hxy.2 ⟨s, .neg⟩ he (fun h ↦ hnot _ h)
    | pos => cases hxy.2 ⟨false, .neg⟩ (y.downClosed he (Or.inr ⟨rfl, rfl⟩)) (fun h ↦ hnot _ h)
  · intro hmul
    let x : Config crossES := ⟨{e : SwapEvent | e.kind = .neg},
      Set.finite_univ.subset (Set.subset_univ _),
      fun _ _ ha hle ↦ by rcases hle with rfl | ⟨hb, _⟩; · { exact ha }; · exact hb,
      fun _ _ _ _ h ↦ h⟩
    let y : Config crossES :=
      ⟨{e : SwapEvent | e.kind = .neg ∨ e = ⟨false, .pos⟩},
        Set.finite_univ.subset (Set.subset_univ _),
        fun _ _ ha hle ↦ by rcases hle with rfl | ⟨hb, _⟩; · { exact ha }; · exact Or.inl hb,
        fun _ _ _ _ h ↦ h⟩
    have hfix_x : FixesConfig (α * β) x := by
      rintro ⟨s, k⟩ hk; have : k = .neg := hk; subst this; cases s <;> rfl
    have hpos_xy : x ⊆⁺ y := ⟨fun _ he ↦ Or.inl he,
      fun _ he hne ↦ by rcases he with h | rfl; · { exact False.elim (hne h) }; · rfl⟩
    have hfix_y := hmul hfix_x hpos_xy ⟨false, .pos⟩ (Or.inr rfl)
    have hne : ((α * β) ⟨false, .pos⟩).side = true := rfl
    rw [hfix_y] at hne; cases hne

end Papers.arxiv_2212_07976
