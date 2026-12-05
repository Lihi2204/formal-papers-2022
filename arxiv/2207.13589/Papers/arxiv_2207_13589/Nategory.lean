module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Nategories and Thin-Category Refutation Rules

This module formalizes the core definition of a *nategory* (a category equipped with sets of
norphisms, an incompatibility relation, and left/right catalyst composition operations),
exactness, the action-compatibility axioms induced by enrichment, the equivalent set-theoretic
formulation via pre- and post-composition preimages, and the motivating thin-category refutation
rules.

## Main declarations

- `Papers.arxiv_2207_13589.Nategory`: a nategory structure over a category `C`.
- `Papers.arxiv_2207_13589.Nategory.ofProp`: constructs a nategory from a `Prop`-valued
  incompatibility relation.
- `Papers.arxiv_2207_13589.Nategory.IsExact`: exactness of a nategory (both equivariance
  implications are equivalences).
- `Papers.arxiv_2207_13589.Nategory.IsActionCompatible`: the five action-compatibility properties
  (neutrality of identities, covariance/contravariance with composition, and commutativity of left
  and right actions).
- `Papers.arxiv_2207_13589.Nategory.incompatSet`,
  `Papers.arxiv_2207_13589.Nategory.precomp`, `Papers.arxiv_2207_13589.Nategory.postcomp`:
  set-theoretic incompatibility map and pre- and post-composition maps, together with
  `incompatSet_ncompLeft_subset`, `incompatSet_ncompRight_subset`,
  `incompat_ncompLeft_iff_incompatSet_subset`, `incompat_ncompRight_iff_incompatSet_subset`, and
  `isExact_iff_incompatSet_eq`.
- `Papers.arxiv_2207_13589.Nategory.nonempty_hom_self`,
  `Papers.arxiv_2207_13589.Nategory.not_isEmpty_hom_self`,
  `Papers.arxiv_2207_13589.Nategory.isEmpty_hom_or_of_isEmpty_comp`,
  `Papers.arxiv_2207_13589.Nategory.isEmpty_hom_of_hom_of_isEmpty`,
  `Papers.arxiv_2207_13589.Nategory.isEmpty_hom_of_isEmpty_of_hom`,
  `Papers.arxiv_2207_13589.Nategory.not_isEmpty_hom_trans_general`: thin-category duality,
  decomposition, catalyst rules, and failure of direct norphism transitivity.
- `Papers.arxiv_2207_13589.Nategory.thinRefutation`: the thin-category refutation nategory, with
  `isExact_thinRefutation` and `isActionCompatible_thinRefutation`.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `30-case-thin-cats.tex`: , ,
  , , .
- `40-guarded-cats.tex`: , ,
  , , ,
  , , ,
  , .
- `90-enrichment-gc.tex`:  (,
  , , , and `comm`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589

open CategoryTheory

universe u v

/-- A *nategory* over a category `C` equips every pair of objects `a, b : C` with a type of
norphisms `Nom a b`, a Boolean incompatibility relation `incompat : Nom a b → (a ⟶ b) → Bool`,
and left/right catalyst composition operations `ncompLeft` and `ncompRight` satisfying the two
equivariance conditions. -/
structure Nategory (C : Type u) [Category.{v} C] where
  /-- The type of norphisms from `a` to `b`. -/
  Nom : C → C → Type v
  /-- The incompatibility relation between a norphism and a morphism with the same endpoints. -/
  incompat : {a b : C} → Nom a b → (a ⟶ b) → Bool
  /-- Same-source catalyst composition: a morphism `a ⟶ b` and a norphism `a ↛ c` yield a
  norphism `b ↛ c`. -/
  ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c
  /-- Same-target catalyst composition: a norphism `a ↛ c` and a morphism `b ⟶ c` yield a
  norphism `a ↛ b`. -/
  ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b
  /-- Left equivariance: if `ncompLeft f n` excludes `g`, then `n` excludes `f ≫ g`. -/
  incompat_ncompLeft : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
    incompat (ncompLeft f n) g = true → incompat n (f ≫ g) = true
  /-- Right equivariance: if `ncompRight n g` excludes `f`, then `n` excludes `f ≫ g`. -/
  incompat_ncompRight : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
    incompat (ncompRight n g) f = true → incompat n (f ≫ g) = true

namespace Nategory

section Basic

variable {C : Type u} [Category.{v} C]

/-- Boolean order form of left equivariance:
`N.incompat (N.ncompLeft f n) g ≤ N.incompat n (f ≫ g)`. -/
theorem incompat_ncompLeft_le (N : Nategory C) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (n : N.Nom a c) :
    N.incompat (N.ncompLeft f n) g ≤ N.incompat n (f ≫ g) := by
  cases h : N.incompat (N.ncompLeft f n) g
  · simp
  · rw [N.incompat_ncompLeft f g n h]

/-- Boolean order form of right equivariance:
`N.incompat (N.ncompRight n g) f ≤ N.incompat n (f ≫ g)`. -/
theorem incompat_ncompRight_le (N : Nategory C) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (n : N.Nom a c) :
    N.incompat (N.ncompRight n g) f ≤ N.incompat n (f ≫ g) := by
  cases h : N.incompat (N.ncompRight n g) f
  · simp
  · rw [N.incompat_ncompRight f g n h]

/-- Constructs a `Nategory C` from a `Prop`-valued incompatibility relation via classical
decidability. -/
noncomputable def ofProp
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Prop)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b)
    (incompat_ncompLeft : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g → incompat n (f ≫ g))
    (incompat_ncompRight : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f → incompat n (f ≫ g)) : Nategory C where
  Nom := Nom
  incompat n f := @decide (incompat n f) (Classical.propDecidable (incompat n f))
  ncompLeft := ncompLeft
  ncompRight := ncompRight
  incompat_ncompLeft f g n h := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at h ⊢
    exact incompat_ncompLeft f g n h
  incompat_ncompRight f g n h := by
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at h ⊢
    exact incompat_ncompRight f g n h

@[simp]
theorem ofProp_Nom
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Prop)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b)
    (hL : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g → incompat n (f ≫ g))
    (hR : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f → incompat n (f ≫ g)) :
    (ofProp Nom incompat ncompLeft ncompRight hL hR).Nom = Nom := rfl

@[simp]
theorem ofProp_incompat_eq_true
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Prop)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b)
    (hL : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g → incompat n (f ≫ g))
    (hR : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f → incompat n (f ≫ g))
    {a b : C} (n : Nom a b) (f : a ⟶ b) :
    (ofProp Nom incompat ncompLeft ncompRight hL hR).incompat n f = true ↔ incompat n f :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp]
theorem ofProp_ncompLeft
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Prop)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b)
    (hL : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g → incompat n (f ≫ g))
    (hR : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f → incompat n (f ≫ g))
    {a b c : C} (f : a ⟶ b) (n : Nom a c) :
    (ofProp Nom incompat ncompLeft ncompRight hL hR).ncompLeft f n = ncompLeft f n := rfl

@[simp]
theorem ofProp_ncompRight
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Prop)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b)
    (hL : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g → incompat n (f ≫ g))
    (hR : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f → incompat n (f ≫ g))
    {a b c : C} (n : Nom a c) (g : b ⟶ c) :
    (ofProp Nom incompat ncompLeft ncompRight hL hR).ncompRight n g = ncompRight n g := rfl

/-- A nategory is *exact* when both equivariance implications are equivalences. -/
structure IsExact (N : Nategory C) : Prop where
  /-- Left equivariance holds as an equivalence. -/
  incompat_ncompLeft_iff : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c),
    N.incompat (N.ncompLeft f n) g = true ↔ N.incompat n (f ≫ g) = true
  /-- Right equivariance holds as an equivalence. -/
  incompat_ncompRight_iff : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c),
    N.incompat (N.ncompRight n g) f = true ↔ N.incompat n (f ≫ g) = true

/-- A nategory is exact if and only if the converse implications of left and right equivariance
hold. -/
theorem isExact_iff (N : Nategory C) :
    N.IsExact ↔
      (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c),
        N.incompat n (f ≫ g) = true → N.incompat (N.ncompLeft f n) g = true) ∧
      (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c),
        N.incompat n (f ≫ g) = true → N.incompat (N.ncompRight n g) f = true) := by
  constructor
  · intro h
    exact ⟨fun f g n hn ↦ (h.incompat_ncompLeft_iff f g n).mpr hn,
      fun f g n hn ↦ (h.incompat_ncompRight_iff f g n).mpr hn⟩
  · rintro ⟨hL, hR⟩
    exact ⟨fun f g n ↦ ⟨N.incompat_ncompLeft f g n, hL f g n⟩,
      fun f g n ↦ ⟨N.incompat_ncompRight f g n, hR f g n⟩⟩

/-- Boolean equality form of left exactness. -/
theorem IsExact.incompat_ncompLeft_eq {N : Nategory C} (hN : N.IsExact)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c) :
    N.incompat (N.ncompLeft f n) g = N.incompat n (f ≫ g) := by
  apply Bool.eq_iff_iff.mpr
  exact hN.incompat_ncompLeft_iff f g n

/-- Boolean equality form of right exactness. -/
theorem IsExact.incompat_ncompRight_eq {N : Nategory C} (hN : N.IsExact)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a c) :
    N.incompat (N.ncompRight n g) f = N.incompat n (f ≫ g) := by
  apply Bool.eq_iff_iff.mpr
  exact hN.incompat_ncompRight_iff f g n

/-- The five action-compatibility properties satisfied by nategories arising from enrichment:
neutrality of identity morphisms, covariance of `ncompLeft`, contravariance of `ncompRight`, and
commutativity of the left and right actions. -/
structure IsActionCompatible (N : Nategory C) : Prop where
  /-- Left action of the identity morphism is trivial. -/
  ncompLeft_id : ∀ {a b : C} (n : N.Nom a b), N.ncompLeft (𝟙 a) n = n
  /-- Right action of the identity morphism is trivial. -/
  ncompRight_id : ∀ {a b : C} (n : N.Nom a b), N.ncompRight n (𝟙 b) = n
  /-- Left catalyst composition is covariant with respect to morphism composition. -/
  ncompLeft_comp : ∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (n : N.Nom a d),
    N.ncompLeft (f ≫ g) n = N.ncompLeft g (N.ncompLeft f n)
  /-- Right catalyst composition is contravariant with respect to morphism composition. -/
  ncompRight_comp : ∀ {a b c d : C} (g : b ⟶ c) (h : c ⟶ d) (n : N.Nom a d),
    N.ncompRight n (g ≫ h) = N.ncompRight (N.ncompRight n h) g
  /-- Left and right catalyst compositions commute. -/
  ncompLeft_ncompRight_comm : ∀ {a b c d : C} (f : a ⟶ b) (h : c ⟶ d) (n : N.Nom a d),
    N.ncompLeft f (N.ncompRight n h) = N.ncompRight (N.ncompLeft f n) h

end Basic

section SetReformulation

variable {C : Type u} [Category.{v} C]

/-- The set of morphisms `a ⟶ b` incompatible with a norphism `n : N.Nom a b`. -/
def incompatSet (N : Nategory C) {a b : C} (n : N.Nom a b) : Set (a ⟶ b) :=
  {f | N.incompat n f = true}

/-- Pre-composition with `f : a ⟶ b`, mapping `(b ⟶ c)` to `(a ⟶ c)`. -/
def precomp {a b c : C} (f : a ⟶ b) : (b ⟶ c) → (a ⟶ c) :=
  fun g ↦ f ≫ g

/-- Post-composition with `g : b ⟶ c`, mapping `(a ⟶ b)` to `(a ⟶ c)`. -/
def postcomp {a b c : C} (g : b ⟶ c) : (a ⟶ b) → (a ⟶ c) :=
  fun f ↦ f ≫ g

theorem incompatSet_def (N : Nategory C) {a b : C} (n : N.Nom a b) :
    N.incompatSet n = {f | N.incompat n f = true} := rfl

@[simp]
theorem mem_incompatSet_iff (N : Nategory C) {a b : C} (n : N.Nom a b) (f : a ⟶ b) :
    f ∈ N.incompatSet n ↔ N.incompat n f = true := Iff.rfl

theorem precomp_def {a b c : C} (f : a ⟶ b) :
    precomp (c := c) f = fun g ↦ f ≫ g := rfl

@[simp]
theorem precomp_apply {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    precomp f g = f ≫ g := rfl

theorem postcomp_def {a b c : C} (g : b ⟶ c) :
    postcomp (a := a) g = fun f ↦ f ≫ g := rfl

@[simp]
theorem postcomp_apply {a b c : C} (g : b ⟶ c) (f : a ⟶ b) :
    postcomp g f = f ≫ g := rfl

/-- Left equivariance expressed as a set inclusion via the preimage under `precomp f`. -/
theorem incompatSet_ncompLeft_subset (N : Nategory C) {a b c : C} (f : a ⟶ b) (n : N.Nom a c) :
    N.incompatSet (N.ncompLeft f n) ⊆ precomp f ⁻¹' N.incompatSet n :=
  fun g hg ↦ N.incompat_ncompLeft f g n hg

/-- Right equivariance expressed as a set inclusion via the preimage under `postcomp g`. -/
theorem incompatSet_ncompRight_subset (N : Nategory C) {a b c : C} (n : N.Nom a c) (g : b ⟶ c) :
    N.incompatSet (N.ncompRight n g) ⊆ postcomp g ⁻¹' N.incompatSet n :=
  fun f hf ↦ N.incompat_ncompRight f g n hf

/-- Equivalence between pointwise left equivariance and the preimage set inclusion under `precomp`,
stated for arbitrary norphism families, incompatibility relations, and left composition maps. -/
theorem incompat_ncompLeft_iff_incompatSet_subset
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Bool)
    (ncompLeft : {a b c : C} → (a ⟶ b) → Nom a c → Nom b c) :
    (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompLeft f n) g = true → incompat n (f ≫ g) = true) ↔
    (∀ {a b c : C} (f : a ⟶ b) (n : Nom a c),
      {g : b ⟶ c | incompat (ncompLeft f n) g = true} ⊆
        precomp f ⁻¹' {h : a ⟶ c | incompat n h = true}) := by
  constructor
  · intro h a b c f n g hg
    exact h f g n hg
  · intro h a b c f g n hg
    exact h f n hg

/-- Equivalence between pointwise right equivariance and the preimage set inclusion under
`postcomp`, stated for arbitrary norphism families, incompatibility relations, and right composition
maps. -/
theorem incompat_ncompRight_iff_incompatSet_subset
    (Nom : C → C → Type v)
    (incompat : {a b : C} → Nom a b → (a ⟶ b) → Bool)
    (ncompRight : {a b c : C} → Nom a c → (b ⟶ c) → Nom a b) :
    (∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (n : Nom a c),
      incompat (ncompRight n g) f = true → incompat n (f ≫ g) = true) ↔
    (∀ {a b c : C} (n : Nom a c) (g : b ⟶ c),
      {f : a ⟶ b | incompat (ncompRight n g) f = true} ⊆
        postcomp g ⁻¹' {h : a ⟶ c | incompat n h = true}) := by
  constructor
  · intro h a b c n g f hf
    exact h f g n hf
  · intro h a b c f g n hf
    exact h n g hf

/-- A nategory is exact if and only if both set-theoretic equivariance inclusions are equalities. -/
theorem isExact_iff_incompatSet_eq (N : Nategory C) :
    N.IsExact ↔
      (∀ {a b c : C} (f : a ⟶ b) (n : N.Nom a c),
        N.incompatSet (N.ncompLeft f n) = precomp f ⁻¹' N.incompatSet n) ∧
      (∀ {a b c : C} (n : N.Nom a c) (g : b ⟶ c),
        N.incompatSet (N.ncompRight n g) = postcomp g ⁻¹' N.incompatSet n) := by
  constructor
  · intro h
    refine ⟨fun f n ↦ Set.ext fun g ↦ ?_, fun n g ↦ Set.ext fun f ↦ ?_⟩
    · exact h.incompat_ncompLeft_iff f g n
    · exact h.incompat_ncompRight_iff f g n
  · rintro ⟨hL, hR⟩
    refine ⟨fun f g n ↦ ?_, fun f g n ↦ ?_⟩
    · have hg : g ∈ N.incompatSet (N.ncompLeft f n) ↔ g ∈ precomp f ⁻¹' N.incompatSet n := by
        rw [hL f n]
      exact hg
    · have hf : f ∈ N.incompatSet (N.ncompRight n g) ↔ f ∈ postcomp g ⁻¹' N.incompatSet n := by
        rw [hR n g]
      exact hf

end SetReformulation

section ThinCategory

variable {C : Type u} [Category.{v} C]

/-- Positive reflexivity in any category: every object has at least one endomorphism (its
identity). -/
theorem nonempty_hom_self (a : C) : Nonempty (a ⟶ a) :=
  ⟨𝟙 a⟩

/-- Negative irreflexivity dual to identity existence: no hom-set `a ⟶ a` can be empty. -/
theorem not_isEmpty_hom_self (a : C) : ¬ IsEmpty (a ⟶ a) :=
  fun h ↦ h.false (𝟙 a)

/-- Non-constructive decomposition of hom-set emptiness: if there is no morphism `a ⟶ c`, then for
every intermediate object `b` either `a ⟶ b` is empty or `b ⟶ c` is empty. -/
theorem isEmpty_hom_or_of_isEmpty_comp {a c : C} (h : IsEmpty (a ⟶ c)) (b : C) :
    IsEmpty (a ⟶ b) ∨ IsEmpty (b ⟶ c) := by
  by_cases hab : Nonempty (a ⟶ b)
  · right
    obtain ⟨f⟩ := hab
    exact ⟨fun g ↦ h.false (f ≫ g)⟩
  · left
    exact not_nonempty_iff.mp hab

/-- Constructive same-source catalyst rule: a morphism `a ⟶ b` and emptiness of `a ⟶ c` yield
emptiness of `b ⟶ c`. -/
theorem isEmpty_hom_of_hom_of_isEmpty {a b c : C} (f : a ⟶ b) (h : IsEmpty (a ⟶ c)) :
    IsEmpty (b ⟶ c) :=
  ⟨fun g ↦ h.false (f ≫ g)⟩

/-- Constructive same-target catalyst rule: emptiness of `a ⟶ c` and a morphism `b ⟶ c` yield
emptiness of `a ⟶ b`. -/
theorem isEmpty_hom_of_isEmpty_of_hom {a b c : C} (h : IsEmpty (a ⟶ c)) (g : b ⟶ c) :
    IsEmpty (a ⟶ b) :=
  ⟨fun f ↦ h.false (f ≫ g)⟩

/-- Refutation norphisms do not compose directly like morphisms: even in a thin category (such as
the discrete category on `ULift Bool`), `IsEmpty (a ⟶ b)` and `IsEmpty (b ⟶ c)` do not imply
`IsEmpty (a ⟶ c)`. -/
theorem not_isEmpty_hom_trans_general :
    ¬ ∀ (D : Type u) [Category.{v} D] [Quiver.IsThin D] (a b c : D),
      IsEmpty (a ⟶ b) → IsEmpty (b ⟶ c) → IsEmpty (a ⟶ c) := by
  intro h
  let instCat : Category.{v} (ULift.{u} Bool) :=
    { Hom := fun x y ↦ ULift.{v} (PLift (x = y))
      id := fun _ ↦ ⟨⟨rfl⟩⟩
      comp := fun f g ↦ ⟨⟨f.down.down.trans g.down.down⟩⟩ }
  let instThin : @Quiver.IsThin (ULift.{u} Bool) instCat.toQuiver :=
    fun _ _ ↦ ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  have htf : @IsEmpty (@Quiver.Hom (ULift.{u} Bool) instCat.toQuiver ⟨true⟩ ⟨false⟩) :=
    ⟨fun f ↦ Bool.noConfusion (congrArg ULift.down f.down.down)⟩
  have hft : @IsEmpty (@Quiver.Hom (ULift.{u} Bool) instCat.toQuiver ⟨false⟩ ⟨true⟩) :=
    ⟨fun f ↦ Bool.noConfusion (congrArg ULift.down f.down.down)⟩
  have htt := @h (ULift.{u} Bool) instCat instThin ⟨true⟩ ⟨false⟩ ⟨true⟩ htf hft
  exact @not_isEmpty_hom_self (ULift.{u} Bool) instCat ⟨true⟩ htt

/-- The thin-category refutation nategory over any category `C`, whose norphisms from `a` to `b`
are witnesses `ULift.{v} (PLift (IsEmpty (a ⟶ b)))` that no morphism `a ⟶ b` exists, excluding all
morphisms `a ⟶ b` with catalyst composition given by the same-source and same-target refutation
rules. -/
def thinRefutation (C : Type u) [Category.{v} C] : Nategory C where
  Nom a b := ULift.{v} (PLift (IsEmpty (a ⟶ b)))
  incompat _ _ := true
  ncompLeft f n := ⟨⟨isEmpty_hom_of_hom_of_isEmpty f n.down.down⟩⟩
  ncompRight n g := ⟨⟨isEmpty_hom_of_isEmpty_of_hom n.down.down g⟩⟩
  incompat_ncompLeft _ _ _ _ := rfl
  incompat_ncompRight _ _ _ _ := rfl

@[simp]
theorem thinRefutation_Nom (a b : C) :
    (thinRefutation C).Nom a b = ULift.{v} (PLift (IsEmpty (a ⟶ b))) := rfl

@[simp]
theorem thinRefutation_incompat {a b : C} (n : (thinRefutation C).Nom a b) (f : a ⟶ b) :
    (thinRefutation C).incompat n f = true := rfl

@[simp]
theorem thinRefutation_ncompLeft {a b c : C} (f : a ⟶ b) (n : (thinRefutation C).Nom a c) :
    (thinRefutation C).ncompLeft f n = ⟨⟨isEmpty_hom_of_hom_of_isEmpty f n.down.down⟩⟩ := rfl

@[simp]
theorem thinRefutation_ncompRight {a b c : C} (n : (thinRefutation C).Nom a c) (g : b ⟶ c) :
    (thinRefutation C).ncompRight n g = ⟨⟨isEmpty_hom_of_isEmpty_of_hom n.down.down g⟩⟩ := rfl

/-- The refutation nategory `thinRefutation C` is exact. -/
theorem isExact_thinRefutation (C : Type u) [Category.{v} C] :
    (thinRefutation C).IsExact where
  incompat_ncompLeft_iff _ _ _ := Iff.rfl
  incompat_ncompRight_iff _ _ _ := Iff.rfl

/-- The refutation nategory `thinRefutation C` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_thinRefutation (C : Type u) [Category.{v} C] :
    (thinRefutation C).IsActionCompatible where
  ncompLeft_id := fun ⟨⟨_⟩⟩ ↦ rfl
  ncompRight_id := fun ⟨⟨_⟩⟩ ↦ rfl
  ncompLeft_comp _ _ _ := rfl
  ncompRight_comp _ _ _ := rfl
  ncompLeft_ncompRight_comm _ _ _ := rfl

end ThinCategory

end Nategory

end Papers.arxiv_2207_13589
