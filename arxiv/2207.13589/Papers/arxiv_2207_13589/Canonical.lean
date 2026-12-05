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

public import Papers.arxiv_2207_13589.Nategory

/-!
# Canonical Nategory Constructions

This module formalizes the four canonical constructions turning any category `C` into a nategory:

1. `Papers.arxiv_2207_13589.Nategory.empty`: empty norphism sets with uniquely determined
   empty-domain operations.
2. `Papers.arxiv_2207_13589.Nategory.singleton`: singleton norphism sets whose unique norphism
   excludes every morphism, with uniquely determined composition operations.
3. `Papers.arxiv_2207_13589.Nategory.powerset`: powerset norphism sets (`Set (a ⟶ b)`) with
   membership incompatibility and preimage catalyst composition under pre- and post-composition.
4. `Papers.arxiv_2207_13589.Nategory.weak`: powerset norphism sets with trivial (constantly empty)
   catalyst composition, serving as a counterexample to exactness and to identity neutrality (hence
   to action compatibility) whenever `C` is nonempty.

## Main declarations

- `Papers.arxiv_2207_13589.Nategory.empty`, `isExact_empty`, `isActionCompatible_empty`,
  `empty_incompat_unique`, `empty_ncompLeft_unique`, `empty_ncompRight_unique`.
- `Papers.arxiv_2207_13589.Nategory.singleton`, `isExact_singleton`,
  `isActionCompatible_singleton`, `singleton_ncompLeft_unique`, `singleton_ncompRight_unique`.
- `Papers.arxiv_2207_13589.Nategory.powerset`, `isExact_powerset`,
  `isActionCompatible_powerset`.
- `Papers.arxiv_2207_13589.Nategory.weak`, `not_isExact_weak`, `not_ncompLeft_id_weak`,
  `not_ncompRight_id_weak`, `not_isActionCompatible_weak`.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `41-canonical.tex`: ,
  , , and
  .
- `90-enrichment-gc.tex`: counterexample remark on failure of  and
   for .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589.Nategory

open CategoryTheory

universe u v

section Empty

variable {C : Type u} [Category.{v} C]

/-- The canonical nategory over `C` with no norphisms (`Nom a b = PEmpty`). -/
def empty (C : Type u) [Category.{v} C] : Nategory C where
  Nom _ _ := PEmpty.{v + 1}
  incompat := PEmpty.elim
  ncompLeft _ := PEmpty.elim
  ncompRight := PEmpty.elim
  incompat_ncompLeft _ _ := fun n ↦ PEmpty.elim n
  incompat_ncompRight _ _ := fun n ↦ PEmpty.elim n

@[simp]
theorem empty_Nom (a b : C) : (empty C).Nom a b = PEmpty.{v + 1} := rfl

/-- Eliminates any element of `(empty C).Nom a b` since it is `PEmpty`. -/
def emptyNomElim {a b : C} {α : Sort*} (n : (empty C).Nom a b) : α :=
  PEmpty.elim n

/-- Any incompatibility function out of `(empty C).Nom a b` equals `(empty C).incompat`. -/
theorem empty_incompat_unique {a b : C}
    (i : (empty C).Nom a b → (a ⟶ b) → Bool) :
    i = (empty C).incompat := by
  funext n
  exact PEmpty.elim n

/-- Any left catalyst composition out of `(empty C).Nom a c` equals `(empty C).ncompLeft`. -/
theorem empty_ncompLeft_unique {a b c : C}
    (l : (a ⟶ b) → (empty C).Nom a c → (empty C).Nom b c) :
    l = (empty C).ncompLeft := by
  funext _ n
  exact PEmpty.elim n

/-- Any right catalyst composition out of `(empty C).Nom a c` equals `(empty C).ncompRight`. -/
theorem empty_ncompRight_unique {a b c : C}
    (r : (empty C).Nom a c → (b ⟶ c) → (empty C).Nom a b) :
    r = (empty C).ncompRight := by
  funext n
  exact PEmpty.elim n

/-- The empty-norphism nategory `empty C` is exact. -/
theorem isExact_empty (C : Type u) [Category.{v} C] : (empty C).IsExact where
  incompat_ncompLeft_iff _ _ n := PEmpty.elim n
  incompat_ncompRight_iff _ _ n := PEmpty.elim n

/-- The empty-norphism nategory `empty C` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_empty (C : Type u) [Category.{v} C] :
    (empty C).IsActionCompatible where
  ncompLeft_id n := PEmpty.elim n
  ncompRight_id n := PEmpty.elim n
  ncompLeft_comp _ _ n := PEmpty.elim n
  ncompRight_comp _ _ n := PEmpty.elim n
  ncompLeft_ncompRight_comm _ _ n := PEmpty.elim n

end Empty

section Singleton

variable {C : Type u} [Category.{v} C]

/-- The canonical nategory over `C` with singleton norphism sets (`Nom a b = PUnit`), where the
unique norphism is incompatible with every morphism. -/
def singleton (C : Type u) [Category.{v} C] : Nategory C where
  Nom _ _ := PUnit.{v + 1}
  incompat _ _ := true
  ncompLeft _ _ := PUnit.unit
  ncompRight _ _ := PUnit.unit
  incompat_ncompLeft _ _ _ _ := rfl
  incompat_ncompRight _ _ _ _ := rfl

/-- The unique norphism in `(singleton C).Nom a b`. -/
def singletonNom (a b : C) : (singleton C).Nom a b :=
  PUnit.unit

@[simp]
theorem singleton_Nom (a b : C) : (singleton C).Nom a b = PUnit.{v + 1} := rfl

@[simp]
theorem singleton_incompat {a b : C} (n : (singleton C).Nom a b) (f : a ⟶ b) :
    (singleton C).incompat n f = true := rfl

@[simp]
theorem singleton_incompatSet {a b : C} (n : (singleton C).Nom a b) :
    (singleton C).incompatSet n = Set.univ := by
  ext f
  simp

@[simp]
theorem singleton_ncompLeft {a b c : C} (f : a ⟶ b) (n : (singleton C).Nom a c) :
    (singleton C).ncompLeft f n = singletonNom b c := rfl

@[simp]
theorem singleton_ncompRight {a b c : C} (n : (singleton C).Nom a c) (g : b ⟶ c) :
    (singleton C).ncompRight n g = singletonNom a b := rfl

/-- Left catalyst composition into `(singleton C).Nom b c` is uniquely determined. -/
theorem singleton_ncompLeft_unique {a b c : C}
    (l : (a ⟶ b) → (singleton C).Nom a c → (singleton C).Nom b c) :
    l = (singleton C).ncompLeft := by
  funext f n
  cases l f n
  rfl

/-- Right catalyst composition into `(singleton C).Nom a b` is uniquely determined. -/
theorem singleton_ncompRight_unique {a b c : C}
    (r : (singleton C).Nom a c → (b ⟶ c) → (singleton C).Nom a b) :
    r = (singleton C).ncompRight := by
  funext n g
  cases r n g
  rfl

/-- The singleton-norphism nategory `singleton C` is exact. -/
theorem isExact_singleton (C : Type u) [Category.{v} C] : (singleton C).IsExact where
  incompat_ncompLeft_iff _ _ _ := Iff.rfl
  incompat_ncompRight_iff _ _ _ := Iff.rfl

/-- The singleton-norphism nategory `singleton C` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_singleton (C : Type u) [Category.{v} C] :
    (singleton C).IsActionCompatible where
  ncompLeft_id n := by cases n; rfl
  ncompRight_id n := by cases n; rfl
  ncompLeft_comp _ _ _ := rfl
  ncompRight_comp _ _ _ := rfl
  ncompLeft_ncompRight_comm _ _ _ := rfl

end Singleton

section Powerset

variable {C : Type u} [Category.{v} C]

/-- The canonical powerset nategory over `C`, with norphisms `Set (a ⟶ b)`, incompatibility given
by membership `f ∈ n`, and catalyst compositions given by preimages under `precomp` and
`postcomp`. -/
noncomputable def powerset (C : Type u) [Category.{v} C] : Nategory C :=
  ofProp
    (fun a b ↦ Set (a ⟶ b))
    (fun n f ↦ f ∈ n)
    (fun f n ↦ precomp f ⁻¹' n)
    (fun n g ↦ postcomp g ⁻¹' n)
    (fun _ _ _ h ↦ h)
    (fun _ _ _ h ↦ h)

@[simp]
theorem powerset_Nom (a b : C) : (powerset C).Nom a b = Set (a ⟶ b) := rfl

@[simp]
theorem powerset_incompat_eq_true {a b : C} (n : Set (a ⟶ b)) (f : a ⟶ b) :
    (powerset C).incompat n f = true ↔ f ∈ n :=
  ofProp_incompat_eq_true (fun a b ↦ Set (a ⟶ b)) (fun n f ↦ f ∈ n)
    (fun f n ↦ precomp f ⁻¹' n) (fun n g ↦ postcomp g ⁻¹' n)
    (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h) n f

@[simp]
theorem powerset_incompatSet {a b : C} (n : Set (a ⟶ b)) :
    (powerset C).incompatSet n = n := by
  ext f
  exact (mem_incompatSet_iff (powerset C) n f).trans (powerset_incompat_eq_true n f)

@[simp]
theorem powerset_ncompLeft {a b c : C} (f : a ⟶ b) (n : Set (a ⟶ c)) :
    (powerset C).ncompLeft f n = precomp f ⁻¹' n := rfl

@[simp]
theorem powerset_ncompRight {a b c : C} (n : Set (a ⟶ c)) (g : b ⟶ c) :
    (powerset C).ncompRight n g = postcomp g ⁻¹' n := rfl

/-- The powerset nategory `powerset C` is exact. -/
theorem isExact_powerset (C : Type u) [Category.{v} C] : (powerset C).IsExact where
  incompat_ncompLeft_iff f g (n : Set _) := by
    simp [Set.mem_preimage]
  incompat_ncompRight_iff f g (n : Set _) := by
    simp [Set.mem_preimage]

/-- The powerset nategory `powerset C` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_powerset (C : Type u) [Category.{v} C] :
    (powerset C).IsActionCompatible where
  ncompLeft_id (n : Set _) := by
    change precomp (𝟙 _) ⁻¹' n = n
    ext g
    simp [Set.mem_preimage]
  ncompRight_id (n : Set _) := by
    change postcomp (𝟙 _) ⁻¹' n = n
    ext f
    simp [Set.mem_preimage]
  ncompLeft_comp f g (n : Set _) := by
    change precomp (f ≫ g) ⁻¹' n = precomp g ⁻¹' (precomp f ⁻¹' n)
    ext h
    simp [Set.mem_preimage, Category.assoc]
  ncompRight_comp g h (n : Set _) := by
    change postcomp (g ≫ h) ⁻¹' n = postcomp g ⁻¹' (postcomp h ⁻¹' n)
    ext f
    simp [Set.mem_preimage, Category.assoc]
  ncompLeft_ncompRight_comm f h (n : Set _) := by
    change precomp f ⁻¹' (postcomp h ⁻¹' n) = postcomp h ⁻¹' (precomp f ⁻¹' n)
    ext g
    simp [Set.mem_preimage, Category.assoc]

end Powerset

section Weak

variable {C : Type u} [Category.{v} C]

/-- The weak powerset nategory over `C`, with norphisms `Set (a ⟶ b)` and membership
incompatibility, but constantly empty catalyst compositions. -/
noncomputable def weak (C : Type u) [Category.{v} C] : Nategory C :=
  ofProp
    (fun a b ↦ Set (a ⟶ b))
    (fun n f ↦ f ∈ n)
    (fun _ _ ↦ ∅)
    (fun _ _ ↦ ∅)
    (fun _ _ _ h ↦ False.elim h)
    (fun _ _ _ h ↦ False.elim h)

@[simp]
theorem weak_Nom (a b : C) : (weak C).Nom a b = Set (a ⟶ b) := rfl

@[simp]
theorem weak_incompat_eq_true {a b : C} (n : Set (a ⟶ b)) (f : a ⟶ b) :
    (weak C).incompat n f = true ↔ f ∈ n :=
  ofProp_incompat_eq_true (fun a b ↦ Set (a ⟶ b)) (fun n f ↦ f ∈ n)
    (fun _ _ ↦ (∅ : Set _)) (fun _ _ ↦ (∅ : Set _))
    (fun _ _ _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h) n f

@[simp]
theorem weak_incompatSet {a b : C} (n : Set (a ⟶ b)) :
    (weak C).incompatSet n = n := by
  ext f
  exact (mem_incompatSet_iff (weak C) n f).trans (weak_incompat_eq_true n f)

@[simp]
theorem weak_ncompLeft {a b c : C} (f : a ⟶ b) (n : Set (a ⟶ c)) :
    (weak C).ncompLeft f n = (∅ : Set (b ⟶ c)) := rfl

@[simp]
theorem weak_ncompRight {a b c : C} (n : Set (a ⟶ c)) (g : b ⟶ c) :
    (weak C).ncompRight n g = (∅ : Set (a ⟶ b)) := rfl

/-- Whenever `C` is nonempty, the weak powerset nategory `weak C` is not exact. -/
theorem not_isExact_weak (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ (weak C).IsExact := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty C›
  have hiff := h.incompat_ncompLeft_iff (𝟙 a) (𝟙 a) (Set.univ : Set (a ⟶ a))
  have h1 : (weak C).incompat (∅ : Set (a ⟶ a)) (𝟙 a) = true ↔ 𝟙 a ∈ (∅ : Set (a ⟶ a)) :=
    weak_incompat_eq_true (∅ : Set (a ⟶ a)) (𝟙 a)
  have h2 : (weak C).incompat (Set.univ : Set (a ⟶ a)) (𝟙 a ≫ 𝟙 a) = true ↔
      𝟙 a ≫ 𝟙 a ∈ (Set.univ : Set (a ⟶ a)) :=
    weak_incompat_eq_true (Set.univ : Set (a ⟶ a)) (𝟙 a ≫ 𝟙 a)
  change (weak C).incompat (∅ : Set (a ⟶ a)) (𝟙 a) = true ↔
    (weak C).incompat (Set.univ : Set (a ⟶ a)) (𝟙 a ≫ 𝟙 a) = true at hiff
  rw [h1, h2] at hiff
  exact hiff.mpr (Set.mem_univ _)

/-- Whenever `C` is nonempty, left identity neutrality fails in `weak C`. -/
theorem not_ncompLeft_id_weak (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ ∀ {a b : C} (n : (weak C).Nom a b), (weak C).ncompLeft (𝟙 a) n = n := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty C›
  have hEq : (∅ : Set (a ⟶ a)) = Set.univ := h (Set.univ : Set (a ⟶ a))
  have hmem : 𝟙 a ∈ (∅ : Set (a ⟶ a)) := hEq ▸ Set.mem_univ (𝟙 a)
  exact hmem

/-- Whenever `C` is nonempty, right identity neutrality fails in `weak C`. -/
theorem not_ncompRight_id_weak (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ ∀ {a b : C} (n : (weak C).Nom a b), (weak C).ncompRight n (𝟙 b) = n := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty C›
  have hEq : (∅ : Set (a ⟶ a)) = Set.univ := h (Set.univ : Set (a ⟶ a))
  have hmem : 𝟙 a ∈ (∅ : Set (a ⟶ a)) := hEq ▸ Set.mem_univ (𝟙 a)
  exact hmem

/-- Whenever `C` is nonempty, the weak powerset nategory `weak C` is not action-compatible. -/
theorem not_isActionCompatible_weak (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ (weak C).IsActionCompatible :=
  fun h ↦ not_ncompLeft_id_weak C h.ncompLeft_id

end Weak

end Papers.arxiv_2207_13589.Nategory
