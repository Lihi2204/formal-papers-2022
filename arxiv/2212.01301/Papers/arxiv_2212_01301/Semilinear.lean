module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Semilinear Languages, Parikh Images, and Closure Properties

This module formalizes the basic definitions and closure properties of Parikh images and
semilinear languages from Section 2 and Section 5 of Ibarra and McQuillan,
"Semilinearity of Families of Languages" (`arXiv:2212.01301`), building on Mathlib's
`IsLinearSet` / `IsSemilinearSet` (`Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear`)
and Cslib's `Language.Hom` / `Language.IsRegular`.

## Main definitions

- `parikh`: the Parikh vector `w ↦ (fun a => w.count a)` in `α → ℕ`.
- `parikhImage`: the Parikh image `{ v | ∃ w ∈ L, parikh w = v }` of a language `L : Language α`.
- `commClosure`: the commutative closure `{ w | parikh w ∈ parikhImage L }`.
- `LetterEquivalent`: equality of Parikh images.
- `IsSemilinear`: a language whose Parikh image satisfies `IsSemilinearSet`.
- `IsWeakCoding`: a language homomorphism `h` with `(h [a]).length ≤ 1` for all `a`.
- `langSubst`: language substitution `τ(L)` for `τ : α → Language β`.

## Main results

- `isRegular_image_hom`: regular languages are closed under arbitrary `Language.Hom`.
- `isSemilinear_of_isRegular` and `isSemilinear_iff_exists_regular_letterEquivalent`:
  Harrison's characterization of semilinear languages as languages letter-equivalent to regular
  languages.
- `isSemilinear_subst`: Ginsburg-Spanier closure of semilinear languages under substitution.
- `isSemilinear_preimage_weakCoding`: semilinear languages are closed under inverse weak codings.
- `not_isSemilinear_squares` and `not_isSemilinearSet_triangular`: concrete non-semilinear
  witnesses.
- `mem_kstar_of_mem`: membership in Kleene star helper used across closure proofs.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib.Language

/-! ### Parikh Map and Basic Definitions -/

/-- The Parikh vector of a word `w : List α`, counting occurrences of each symbol `a : α`. -/
noncomputable def parikh {α : Type*} (w : List α) : α → ℕ :=
  let _ := Classical.decEq α
  fun a => w.count a

/-- The Parikh image of a language `L : Language α`. -/
noncomputable def parikhImage {α : Type*} (L : Language α) : Set (α → ℕ) :=
  { v | ∃ w ∈ L, parikh w = v }

/-- The commutative closure of a language `L : Language α`. -/
noncomputable def commClosure {α : Type*} (L : Language α) : Language α :=
  { w : List α | parikh w ∈ parikhImage L }

/-- Two languages over `α` are letter-equivalent if they have the same Parikh image. -/
def LetterEquivalent {α : Type*} (L₁ L₂ : Language α) : Prop :=
  parikhImage L₁ = parikhImage L₂

/-- A language `L : Language α` is semilinear if its Parikh image is a semilinear set. -/
def IsSemilinear {α : Type*} (L : Language α) : Prop :=
  IsSemilinearSet (parikhImage L)

/-- A language homomorphism `h : Language.Hom α β` is a weak coding (decreasing homomorphism)
if `|h(a)| ≤ 1` for every letter `a : α`. -/
def IsWeakCoding {α β : Type*} (h : Language.Hom α β) : Prop :=
  ∀ a : α, (h [a]).length ≤ 1

theorem letterEquivalent_iff {α : Type*} {L₁ L₂ : Language α} :
    LetterEquivalent L₁ L₂ ↔ parikhImage L₁ = parikhImage L₂ := by
  rfl

theorem mem_commClosure {α : Type*} {L : Language α} {w : List α} :
    w ∈ commClosure L ↔ parikh w ∈ parikhImage L := by
  rfl

theorem isWeakCoding_iff {α β : Type*} {h : Language.Hom α β} :
    IsWeakCoding h ↔ ∀ a : α, (h [a]).length ≤ 1 := by
  rfl

theorem isSemilinear_iff {α : Type*} {L : Language α} :
    IsSemilinear L ↔ IsSemilinearSet (parikhImage L) := by
  rfl

/-! ### Basic Language and Parikh Identities -/

theorem mem_parikhImage {α : Type*} {L : Language α} {v : α → ℕ} :
    v ∈ parikhImage L ↔ ∃ w ∈ L, parikh w = v := by
  rfl

theorem append_mem_kstar {α : Type*} {L : Language α} {u v : List α}
    (hu : u ∈ L∗) (hv : v ∈ L∗) : u ++ v ∈ L∗ := by
  rw [Language.mem_kstar] at hu hv ⊢
  rcases hu with ⟨S₁, rfl, hS₁⟩
  rcases hv with ⟨S₂, rfl, hS₂⟩
  refine ⟨S₁ ++ S₂, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact hS₁ x h
  · exact hS₂ x h

theorem mem_kstar_of_mem {α : Type*} {L : Language α} {w : List α} (hw : w ∈ L) :
    w ∈ L∗ :=
  Language.mem_kstar.mpr ⟨[w], by simp, by simpa⟩

@[simp]
theorem parikh_nil {α : Type*} : parikh ([] : List α) = 0 := by
  ext a
  simp [parikh]

@[simp]
theorem parikh_singleton {α : Type*} [DecidableEq α] (a : α) :
    parikh [a] = Pi.single a 1 := by
  ext b
  classical
  simp only [parikh, List.count_singleton, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem parikh_singleton_self {α : Type*} (a : α) : parikh [a] a = 1 := by
  classical
  rw [parikh_singleton]
  simp

theorem parikh_singleton_ne {α : Type*} {a b : α} (h : b ≠ a) : parikh [a] b = 0 := by
  classical
  rw [parikh_singleton]
  simp [h]

theorem parikh_singleton_apply {α : Type*} [DecidableEq α] (a b : α) :
    parikh [a] b = if b = a then 1 else 0 := by
  rw [parikh_singleton]
  simp [Pi.single_apply]

@[simp]
theorem parikh_append {α : Type*} (u v : List α) :
    parikh (u ++ v) = parikh u + parikh v := by
  ext a
  classical
  simp [parikh, List.count_append]

theorem parikh_cons {α : Type*} (a : α) (w : List α) :
    parikh (a :: w) = parikh [a] + parikh w := by
  rw [← List.singleton_append, parikh_append]

theorem parikh_replicate {α : Type*} (n : ℕ) (a : α) :
    parikh (List.replicate n a) = n • parikh [a] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, parikh_cons, ih, succ_nsmul']

theorem parikh_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    parikh w a = w.count a := by
  classical
  unfold parikh
  congr!

theorem sum_parikh_eq_length {α : Type*} [Fintype α] (w : List α) :
    ∑ a : α, parikh w a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    classical
    rw [parikh_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : ∑ b : α, parikh [a] b = 1 := by
      simp [parikh_singleton]
    rw [h1, Nat.add_comm]

theorem parikh_eq_zero_iff {α : Type*} {w : List α} : parikh w = 0 ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a w =>
      have ha : parikh (a :: w) a = 0 := congrFun h a
      rw [parikh_cons, Pi.add_apply, parikh_singleton_self] at ha
      omega
  · rintro rfl; simp

/-- Every vector `v : α → ℕ` over a finite alphabet is realized by a word in `List α`. -/
theorem exists_word_parikh {α : Type*} [Finite α] (v : α → ℕ) :
    ∃ w : List α, parikh w = v := by
  classical
  have := Fintype.ofFinite α
  refine ⟨Finset.univ.toList.flatMap fun a => List.replicate (v a) a, ?_⟩
  have aux : ∀ (l : List α), l.Nodup →
      parikh (l.flatMap fun a => List.replicate (v a) a) =
        fun b => if b ∈ l then v b else 0 := by
    intro l hl
    induction l with
    | nil => ext b; simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, parikh_append, parikh_replicate, ih hl.2]
      ext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.mem_cons]
      by_cases hba : b = a
      · subst hba
        simp [hl.1]
      · simp [hba, parikh_singleton_ne hba]
  rw [aux Finset.univ.toList (Finset.nodup_toList _)]
  ext b
  simp

/-! ### Parikh Image Identities -/

theorem parikhImage_zero {α : Type*} : parikhImage (0 : Language α) = ∅ := by
  ext v
  simp only [mem_parikhImage, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro w hw
  exact False.elim hw

theorem parikhImage_one {α : Type*} : parikhImage (1 : Language α) = {0} := by
  ext v
  simp only [mem_parikhImage, Language.mem_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩; simp
  · rintro rfl; exact ⟨[], rfl, by simp⟩

theorem parikhImage_singleton {α : Type*} (w : List α) :
    parikhImage ({w} : Language α) = {parikh w} := by
  ext v
  simp only [mem_parikhImage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : u = w := hu
    rw [this]
  · rintro rfl
    exact ⟨w, rfl, rfl⟩

theorem parikhImage_add {α : Type*} (L₁ L₂ : Language α) :
    parikhImage (L₁ + L₂) = parikhImage L₁ ∪ parikhImage L₂ := by
  ext v
  simp only [mem_parikhImage, Language.mem_add, Set.mem_union]
  constructor
  · rintro ⟨w, hw | hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, Or.inl hw, rfl⟩
    · exact ⟨w, Or.inr hw, rfl⟩

theorem parikhImage_iSup {α ι : Type*} (L : ι → Language α) :
    parikhImage (⨆ i, L i) = ⋃ i, parikhImage (L i) := by
  ext v
  simp only [mem_parikhImage, Language.mem_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨w, ⟨i, hw⟩, rfl⟩
    exact ⟨i, w, hw, rfl⟩
  · rintro ⟨i, w, hw, rfl⟩
    exact ⟨w, ⟨i, hw⟩, rfl⟩

theorem parikhImage_mul {α : Type*} (L₁ L₂ : Language α) :
    parikhImage (L₁ * L₂) = parikhImage L₁ + parikhImage L₂ := by
  ext v
  simp only [mem_parikhImage, Language.mem_mul, Set.mem_add]
  constructor
  · rintro ⟨w, ⟨u, hu, r, hr, rfl⟩, rfl⟩
    exact ⟨parikh u, ⟨u, hu, rfl⟩, parikh r, ⟨r, hr, rfl⟩, (parikh_append u r).symm⟩
  · rintro ⟨v₁, ⟨u, hu, rfl⟩, v₂, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨u ++ r, ⟨u, hu, r, hr, rfl⟩, parikh_append u r⟩

theorem parikhImage_kstar {α : Type*} (L : Language α) :
    parikhImage (L∗) = (AddSubmonoid.closure (parikhImage L) : Set (α → ℕ)) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨ws, rfl, hws⟩
    induction ws with
    | nil => simp
    | cons u ws ih =>
      simp only [List.flatten_cons, parikh_append]
      refine AddSubmonoid.add_mem _ ?_ (ih fun x hx => hws x (List.mem_cons_of_mem _ hx))
      exact AddSubmonoid.subset_closure ⟨u, hws u List.mem_cons_self, rfl⟩
  · intro hv
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hv
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, mem_kstar_of_mem hw, rfl⟩
    · exact ⟨[], Language.nil_mem_kstar L, by simp⟩
    · rintro x y _ _ ⟨u, hu, rfl⟩ ⟨r, hr, rfl⟩
      exact ⟨u ++ r, append_mem_kstar hu hr, parikh_append u r⟩

/-! ### Linear Map Induced by a Language Homomorphism -/

/-- The additive monoid homomorphism `(α → ℕ) →+ (β → ℕ)` induced by a language homomorphism
`h : Language.Hom α β` on finite alphabets. -/
noncomputable def parikhHom {α β : Type*} [Fintype α] (h : Language.Hom α β) :
    (α → ℕ) →+ (β → ℕ) where
  toFun v := fun b => ∑ a : α, v a * parikh (h [a]) b
  map_zero' := by ext b; simp
  map_add' u v := by
    ext b
    simp [add_mul, Finset.sum_add_distrib]

theorem parikh_hom_eq {α β : Type*} [Fintype α] (h : Language.Hom α β) (w : List α) :
    parikh (h w) = parikhHom h (parikh w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Language.Hom.map_cons, parikh_append, ih, parikh_cons, map_add]
    congr 1
    ext b
    classical
    simp only [parikhHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, parikh_singleton]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha

theorem parikhHom_apply {α β : Type*} [Fintype α] (h : Language.Hom α β)
    (v : α → ℕ) (b : β) :
    parikhHom h v b = ∑ a : α, v a * parikh (h [a]) b := by
  rfl

theorem parikhImage_image_hom {α β : Type*} [Fintype α]
    (h : Language.Hom α β) (L : Language α) :
    parikhImage (L.image h) = parikhHom h '' parikhImage L := by
  ext v
  simp only [mem_parikhImage, Language.mem_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨parikh w, ⟨w, hw, rfl⟩, (parikh_hom_eq h w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨h w, ⟨w, hw, rfl⟩, parikh_hom_eq h w⟩

/-! ### Basic Closure Properties of Semilinear Languages -/

theorem isSemilinear_zero {α : Type*} : IsSemilinear (0 : Language α) := by
  rw [IsSemilinear, parikhImage_zero]
  exact IsSemilinearSet.empty

theorem isSemilinear_one {α : Type*} : IsSemilinear (1 : Language α) := by
  rw [IsSemilinear, parikhImage_one]
  exact IsSemilinearSet.singleton 0

theorem isSemilinear_singleton {α : Type*} (w : List α) : IsSemilinear ({w} : Language α) := by
  rw [IsSemilinear, parikhImage_singleton]
  exact IsSemilinearSet.singleton (parikh w)

theorem isSemilinear_univ {α : Type*} [Finite α] : IsSemilinear (⊤ : Language α) := by
  have := Fintype.ofFinite α
  rw [IsSemilinear]
  have h : parikhImage (⊤ : Language α) = Set.univ := by
    ext v
    simp only [mem_parikhImage, Set.mem_univ, iff_true]
    obtain ⟨w, hw⟩ := exists_word_parikh v
    exact ⟨w, trivial, hw⟩
  rw [h]
  exact IsSemilinearSet.univ

theorem IsSemilinear.add {α : Type*} {L₁ L₂ : Language α}
    (h₁ : IsSemilinear L₁) (h₂ : IsSemilinear L₂) : IsSemilinear (L₁ + L₂) := by
  rw [IsSemilinear, parikhImage_add]
  exact h₁.union h₂

theorem IsSemilinear.mul {α : Type*} {L₁ L₂ : Language α}
    (h₁ : IsSemilinear L₁) (h₂ : IsSemilinear L₂) : IsSemilinear (L₁ * L₂) := by
  rw [IsSemilinear, parikhImage_mul]
  exact IsSemilinearSet.add h₁ h₂

theorem IsSemilinear.kstar {α : Type*} {L : Language α} (h : IsSemilinear L) :
    IsSemilinear (L∗) := by
  rw [IsSemilinear, parikhImage_kstar]
  exact h.closure

theorem IsSemilinear.image_hom {α β : Type*} [Finite α]
    {L : Language α} (hL : IsSemilinear L) (h : Language.Hom α β) :
    IsSemilinear (L.image h) := by
  have := Fintype.ofFinite α
  rw [IsSemilinear, parikhImage_image_hom]
  exact hL.image (parikhHom h)

theorem IsSemilinear.of_letterEquivalent {α : Type*} {L₁ L₂ : Language α}
    (heq : LetterEquivalent L₁ L₂) (h₂ : IsSemilinear L₂) : IsSemilinear L₁ := by
  rwa [IsSemilinear, heq]

theorem IsSemilinear.of_finite {α : Type*} {L : Language α} (hL : Set.Finite (L : Set (List α))) :
    IsSemilinear L := by
  have : parikhImage L = parikh '' (L : Set (List α)) := rfl
  rw [IsSemilinear, this]
  exact IsSemilinearSet.of_finite (hL.image parikh)

/-! ### Regular Languages: Homomorphic Images and Semilinearity -/

/-- The regular expression matching a single concrete word `w : List α`. -/
def regexOfWord {α : Type*} : List α → RegularExpression α
  | [] => RegularExpression.epsilon
  | a :: w => RegularExpression.comp (RegularExpression.char a) (regexOfWord w)

theorem matches'_regexOfWord {α : Type*} (w : List α) :
    (regexOfWord w).matches' = ({w} : Language α) := by
  induction w with
  | nil =>
    ext u
    simp [regexOfWord, RegularExpression.matches'_epsilon, Language.mem_one]
  | cons a w ih =>
    ext u
    have hcomp : (RegularExpression.comp (RegularExpression.char a) (regexOfWord w)).matches' =
        ({[a]} : Language α) * (regexOfWord w).matches' := rfl
    rw [regexOfWord, hcomp, ih, Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx' : x = [a] := hx
      have hy' : y = w := hy
      subst hx'; subst hy'; rfl
    · intro hu
      have hu' : u = a :: w := hu
      subst hu'
      exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Applying a language homomorphism `h : Language.Hom α β` structurally to a regular expression. -/
def regexMapHom {α β : Type*} (h : Language.Hom α β) :
    RegularExpression α → RegularExpression β
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => regexOfWord (h [a])
  | .plus r₁ r₂ => .plus (regexMapHom h r₁) (regexMapHom h r₂)
  | .comp r₁ r₂ => .comp (regexMapHom h r₁) (regexMapHom h r₂)
  | .star r => .star (regexMapHom h r)

theorem matches'_regexMapHom {α β : Type*} (h : Language.Hom α β) (r : RegularExpression α) :
    (regexMapHom h r).matches' = r.matches'.image h := by
  induction r with
  | zero => simp [regexMapHom, RegularExpression.matches'_zero]
  | epsilon =>
    simp [regexMapHom, RegularExpression.matches'_epsilon, Language.image_one]
  | char a =>
    simp [regexMapHom, matches'_regexOfWord, Language.image_singleton]
  | plus r₁ r₂ ih₁ ih₂ =>
    change (regexMapHom h r₁).matches' + (regexMapHom h r₂).matches' =
      (r₁.matches' + r₂.matches').image h
    rw [ih₁, ih₂, Language.image_add]
  | comp r₁ r₂ ih₁ ih₂ =>
    change (regexMapHom h r₁).matches' * (regexMapHom h r₂).matches' =
      (r₁.matches' * r₂.matches').image h
    rw [ih₁, ih₂, Language.image_mul]
  | star r ih =>
    change ((regexMapHom h r).matches')∗ = (r.matches'∗).image h
    rw [ih, Language.image_kstar]

/-- Regular languages over finite alphabets are closed under arbitrary language homomorphisms. -/
theorem isRegular_image_hom {α β : Type*} [Finite α]
    {L : Language α} (hL : L.IsRegular) (h : Language.Hom α β) :
    (L.image h).IsRegular := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp hL
  rw [← matches'_regexMapHom h r]
  exact IsRegular.regex _

/-- Every language matched by a regular expression is semilinear. -/
theorem isSemilinear_matches' {α : Type*} (r : RegularExpression α) :
    IsSemilinear r.matches' := by
  induction r with
  | zero => simpa [RegularExpression.matches'_zero] using isSemilinear_zero
  | epsilon => simpa [RegularExpression.matches'_epsilon] using isSemilinear_one
  | char a => simpa [RegularExpression.matches'_char] using isSemilinear_singleton [a]
  | plus r₁ r₂ ih₁ ih₂ =>
    exact ih₁.add ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    exact ih₁.mul ih₂
  | star r ih =>
    exact ih.kstar

/-- Every regular language over a finite alphabet is semilinear. -/
theorem isSemilinear_of_isRegular {α : Type*} [Finite α] {L : Language α} (hL : L.IsRegular) :
    IsSemilinear L := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp hL
  exact isSemilinear_matches' r

/-- Every linear set in `α → ℕ` (for finite `α`) is the Parikh image of a regular language. -/
theorem exists_regular_parikhImage_of_isLinearSet {α : Type*} [Finite α]
    {S : Set (α → ℕ)} (hS : IsLinearSet S) :
    ∃ R : Language α, R.IsRegular ∧ parikhImage R = S := by
  rw [isLinearSet_iff] at hS
  rcases hS with ⟨a, t, rfl⟩
  obtain ⟨w₀, hw₀⟩ := exists_word_parikh a
  have hper : ∀ p ∈ t, ∃ w : List α, parikh w = p := fun p _ => exists_word_parikh p
  choose f hf using hper
  let Lbase : Language α := {w₀}
  let Lper : Language α := ⨆ p ∈ (Set.univ : Set t), ({f p.1 p.2} : Language α)
  have hLbase_reg : Lbase.IsRegular := by
    change ({w₀} : Language α).IsRegular
    rw [← matches'_regexOfWord w₀]
    exact IsRegular.regex _
  have hLper_reg : Lper.IsRegular := by
    refine IsRegular.iSup fun p _ => ?_
    rw [← matches'_regexOfWord (f p.1 p.2)]
    exact IsRegular.regex _
  refine ⟨Lbase * Lper∗, Cslib.Language.IsRegular.mul hLbase_reg (IsRegular.kstar hLper_reg), ?_⟩
  rw [parikhImage_mul, parikhImage_singleton, hw₀, parikhImage_kstar]
  have hU : parikhImage Lper = (t : Set (α → ℕ)) := by
    ext v
    simp only [Lper, mem_parikhImage, Language.mem_iSup, Finset.mem_coe]
    constructor
    · rintro ⟨w, ⟨⟨p, hp⟩, _, hw⟩, rfl⟩
      have hw' : w = f p hp := hw
      rw [hw', hf p hp]
      exact hp
    · intro hv
      exact ⟨f v hv, ⟨⟨v, hv⟩, trivial, rfl⟩, hf v hv⟩
  rw [hU]
  ext v
  simp [Set.mem_vadd_set, vadd_eq_add]

/-- Harrison's theorem (cited in Section 2): a language over a finite alphabet is semilinear if
and only if it is letter-equivalent to some regular language. -/
theorem isSemilinear_iff_exists_regular_letterEquivalent {α : Type*} [Finite α]
    {L : Language α} :
    IsSemilinear L ↔ ∃ R : Language α, R.IsRegular ∧ LetterEquivalent L R := by
  constructor
  · intro hL
    rw [IsSemilinear, isSemilinearSet_iff] at hL
    rcases hL with ⟨S, hS, hEq⟩
    have hex : ∀ s : S, ∃ R : Language α, R.IsRegular ∧ parikhImage R = s.1 :=
      fun s => exists_regular_parikhImage_of_isLinearSet (hS s.1 s.2)
    choose R hRreg hRpar using hex
    refine ⟨⨆ s ∈ (Set.univ : Set S), R s, IsRegular.iSup fun s _ => hRreg s, ?_⟩
    rw [LetterEquivalent, hEq]
    ext v
    simp only [mem_parikhImage, Set.mem_sUnion, SetLike.mem_coe, Language.mem_iSup]
    constructor
    · rintro ⟨s, hs, hv⟩
      have hv' : v ∈ parikhImage (R ⟨s, hs⟩) := by rw [hRpar]; exact hv
      rcases hv' with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨⟨s, hs⟩, trivial, hw⟩, rfl⟩
    · rintro ⟨w, ⟨⟨s, hs⟩, _, hw⟩, rfl⟩
      have hmem : parikh w ∈ parikhImage (R ⟨s, hs⟩) := ⟨w, hw, rfl⟩
      rw [hRpar ⟨s, hs⟩] at hmem
      exact ⟨s, hs, hmem⟩
  · rintro ⟨R, hR, hEq⟩
    exact (isSemilinear_of_isRegular hR).of_letterEquivalent hEq

/-! ### Language Substitution and Ginsburg-Spanier Semilinearity -/

/-- Applying a substitution `τ : α → Language β` to a single word `w : List α`. -/
def wordSubst {α β : Type*} (τ : α → Language β) : List α → Language β
  | [] => 1
  | a :: w => τ a * wordSubst τ w

/-- Language substitution `τ(L) = ⋃_{w ∈ L} τ(w)`. -/
def langSubst {α β : Type*} (τ : α → Language β) (L : Language α) : Language β :=
  { y : List β | ∃ w ∈ L, y ∈ wordSubst τ w }

theorem wordSubst_nil {α β : Type*} (τ : α → Language β) :
    wordSubst τ [] = 1 := by
  rw [wordSubst]

theorem wordSubst_cons {α β : Type*} (τ : α → Language β) (a : α) (w : List α) :
    wordSubst τ (a :: w) = τ a * wordSubst τ w := by
  rw [wordSubst]

theorem wordSubst_append {α β : Type*} (τ : α → Language β) (u v : List α) :
    wordSubst τ (u ++ v) = wordSubst τ u * wordSubst τ v := by
  induction u with
  | nil => simp [wordSubst_nil]
  | cons a u ih => simp [wordSubst_cons, ih, mul_assoc]

theorem mem_langSubst {α β : Type*} (τ : α → Language β) (L : Language α) (y : List β) :
    y ∈ langSubst τ L ↔ ∃ w ∈ L, y ∈ wordSubst τ w := Iff.rfl

theorem langSubst_zero {α β : Type*} (τ : α → Language β) :
    langSubst τ 0 = 0 := by
  ext y
  simp only [mem_langSubst]
  constructor
  · rintro ⟨_, hw, _⟩; exact hw
  · intro hy; exact False.elim hy

theorem langSubst_one {α β : Type*} (τ : α → Language β) :
    langSubst τ 1 = 1 := by
  ext y
  simp only [mem_langSubst, Language.mem_one]
  constructor
  · rintro ⟨_, rfl, hy⟩
    rwa [wordSubst_nil, Language.mem_one] at hy
  · rintro rfl
    exact ⟨[], rfl, by rw [wordSubst_nil, Language.mem_one]⟩

theorem langSubst_add {α β : Type*} (τ : α → Language β) (L₁ L₂ : Language α) :
    langSubst τ (L₁ + L₂) = langSubst τ L₁ + langSubst τ L₂ := by
  ext y
  simp only [mem_langSubst, Language.mem_add]
  constructor
  · rintro ⟨w, hw | hw, hy⟩
    · exact Or.inl ⟨w, hw, hy⟩
    · exact Or.inr ⟨w, hw, hy⟩
  · rintro (⟨w, hw, hy⟩ | ⟨w, hw, hy⟩)
    · exact ⟨w, Or.inl hw, hy⟩
    · exact ⟨w, Or.inr hw, hy⟩

theorem langSubst_mul {α β : Type*} (τ : α → Language β) (L₁ L₂ : Language α) :
    langSubst τ (L₁ * L₂) = langSubst τ L₁ * langSubst τ L₂ := by
  ext y
  simp only [mem_langSubst, Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, hy⟩
    rw [wordSubst_append, Language.mem_mul] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨y₁, ⟨u, hu, hy₁⟩, y₂, ⟨v, hv, hy₂⟩, rfl⟩
  · rintro ⟨y₁, ⟨u, hu, hy₁⟩, y₂, ⟨v, hv, hy₂⟩, rfl⟩
    refine ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [wordSubst_append, Language.mem_mul]
    exact ⟨y₁, hy₁, y₂, hy₂, rfl⟩

theorem langSubst_kstar {α β : Type*} (τ : α → Language β) (L : Language α) :
    langSubst τ (L∗) = (langSubst τ L)∗ := by
  ext y
  constructor
  · rintro ⟨w, hw, hy⟩
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨ws, rfl, hws⟩
    induction ws generalizing y with
    | nil =>
      simp only [List.flatten_nil, wordSubst_nil, Language.mem_one] at hy
      subst hy
      exact Language.nil_mem_kstar _
    | cons u ws ih =>
      simp only [List.flatten_cons, wordSubst_append, Language.mem_mul] at hy
      rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hu : y₁ ∈ langSubst τ L := ⟨u, hws u List.mem_cons_self, hy₁⟩
      have hws' : y₂ ∈ (langSubst τ L)∗ :=
        ih y₂ (fun x hx => hws x (List.mem_cons_of_mem _ hx)) hy₂
      exact append_mem_kstar (mem_kstar_of_mem hu) hws'
  · intro hy
    rw [Language.mem_kstar] at hy
    rcases hy with ⟨ys, rfl, hys⟩
    induction ys with
    | nil =>
      exact ⟨[], Language.nil_mem_kstar L, by rw [wordSubst_nil, Language.mem_one]; rfl⟩
    | cons y₁ ys ih =>
      rcases hys y₁ List.mem_cons_self with ⟨u, hu, hy₁⟩
      rcases ih (fun x hx => hys x (List.mem_cons_of_mem _ hx)) with ⟨v, hv, hys'⟩
      refine ⟨u ++ v, append_mem_kstar (mem_kstar_of_mem hu) hv, ?_⟩
      rw [wordSubst_append, Language.mem_mul]
      exact ⟨y₁, hy₁, ys.flatten, hys', rfl⟩

theorem langSubst_image_hom {α β γ : Type*} (τ : α → Language β) (h : Language.Hom β γ)
    (L : Language α) :
    (langSubst τ L).image h = langSubst (fun a => (τ a).image h) L := by
  have hword : ∀ w : List α, (wordSubst τ w).image h = wordSubst (fun a => (τ a).image h) w := by
    intro w
    induction w with
    | nil => simp [wordSubst_nil, Language.image_one]
    | cons a w ih => simp [wordSubst_cons, Language.image_mul, ih]
  ext z
  simp only [Language.mem_image, mem_langSubst]
  constructor
  · rintro ⟨y, ⟨w, hw, hy⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [← hword w]
    exact ⟨y, hy, rfl⟩
  · rintro ⟨w, hw, hz⟩
    rw [← hword w] at hz
    rcases hz with ⟨y, hy, rfl⟩
    exact ⟨y, ⟨w, hw, hy⟩, rfl⟩

/-- Sum of `n` copies of a set `S : Set M` in an `AddCommMonoid M`. -/
private def setNsmul {M : Type*} [AddCommMonoid M] : ℕ → Set M → Set M
  | 0, _ => {0}
  | n + 1, S => S + setNsmul n S

private theorem setNsmul_add {M : Type*} [AddCommMonoid M] (m n : ℕ) (S : Set M) :
    setNsmul (m + n) S = setNsmul m S + setNsmul n S := by
  induction m with
  | zero => simp [setNsmul]
  | succ m ih =>
    rw [Nat.succ_add, setNsmul, ih, setNsmul, add_assoc]

private theorem isSemilinearSet_setNsmul {M : Type*} [AddCommMonoid M]
    (n : ℕ) {S : Set M} (hS : IsSemilinearSet S) :
    IsSemilinearSet (setNsmul n S) := by
  induction n with
  | zero => exact IsSemilinearSet.singleton 0
  | succ n ih => exact IsSemilinearSet.add hS ih

private def vecSetSumAux {α M : Type*} [AddCommMonoid M]
    (S : α → Set M) (v : α → ℕ) : List α → Set M
  | [] => {0}
  | a :: l => setNsmul (v a) (S a) + vecSetSumAux S v l

/-- Weighted sum of a family of sets `S : α → Set M` indexed by a count vector `v : α → ℕ`. -/
private noncomputable def vecSetSum {α M : Type*} [Fintype α] [AddCommMonoid M]
    (S : α → Set M) (v : α → ℕ) : Set M :=
  vecSetSumAux S v Finset.univ.toList

private theorem vecSetSumAux_zero {α M : Type*} [AddCommMonoid M] (S : α → Set M) (l : List α) :
    vecSetSumAux S 0 l = {0} := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [vecSetSumAux, setNsmul, ih]

private theorem vecSetSum_zero {α M : Type*} [Fintype α] [AddCommMonoid M] (S : α → Set M) :
    vecSetSum S 0 = {0} :=
  vecSetSumAux_zero S _

private theorem vecSetSumAux_add {α M : Type*} [AddCommMonoid M]
    (S : α → Set M) (u v : α → ℕ) (l : List α) :
    vecSetSumAux S (u + v) l = vecSetSumAux S u l + vecSetSumAux S v l := by
  induction l with
  | nil => simp [vecSetSumAux]
  | cons a l ih =>
    simp only [vecSetSumAux, Pi.add_apply, setNsmul_add, ih]
    ac_rfl

private theorem vecSetSum_add {α M : Type*} [Fintype α] [AddCommMonoid M]
    (S : α → Set M) (u v : α → ℕ) :
    vecSetSum S (u + v) = vecSetSum S u + vecSetSum S v :=
  vecSetSumAux_add S u v _

private theorem vecSetSum_single {α M : Type*} [Fintype α] [AddCommMonoid M]
    (S : α → Set M) (a : α) :
    vecSetSum S (parikh [a]) = S a := by
  classical
  have aux : ∀ (l : List α), l.Nodup →
      vecSetSumAux S (parikh [a]) l = if a ∈ l then S a else {0} := by
    intro l hl
    induction l with
    | nil => simp [vecSetSumAux]
    | cons b l ih =>
      rw [List.nodup_cons] at hl
      rw [vecSetSumAux, ih hl.2]
      by_cases hab : a = b
      · subst hab
        simp [setNsmul, hl.1]
      · simp [parikh_singleton_ne (Ne.symm hab), setNsmul, hab]
  unfold vecSetSum
  rw [aux Finset.univ.toList (Finset.nodup_toList _)]
  simp

private theorem parikhImage_wordSubst {α β : Type*} [Fintype α]
    (τ : α → Language β) (w : List α) :
    parikhImage (wordSubst τ w) = vecSetSum (fun a => parikhImage (τ a)) (parikh w) := by
  induction w with
  | nil => simp [wordSubst_nil, parikhImage_one, vecSetSum_zero]
  | cons a w ih =>
    rw [wordSubst_cons, parikhImage_mul, ih, parikh_cons, vecSetSum_add, vecSetSum_single]

private theorem isSemilinearSet_vecSetSumAux {α M : Type*} [AddCommMonoid M]
    {S : α → Set M} (hS : ∀ a, IsSemilinearSet (S a)) (v : α → ℕ) (l : List α) :
    IsSemilinearSet (vecSetSumAux S v l) := by
  induction l with
  | nil => exact IsSemilinearSet.singleton 0
  | cons a l ih =>
    exact IsSemilinearSet.add (isSemilinearSet_setNsmul (v a) (hS a)) ih

private theorem isSemilinearSet_vecSetSum {α M : Type*} [Fintype α] [AddCommMonoid M]
    {S : α → Set M} (hS : ∀ a, IsSemilinearSet (S a)) (v : α → ℕ) :
    IsSemilinearSet (vecSetSum S v) :=
  isSemilinearSet_vecSetSumAux hS v _

private theorem vecSetSum_nsmul {α M : Type*} [Fintype α] [AddCommMonoid M]
    (S : α → Set M) (n : ℕ) (v : α → ℕ) :
    vecSetSum S (n • v) = setNsmul n (vecSetSum S v) := by
  induction n with
  | zero => simp [vecSetSum_zero, setNsmul]
  | succ n ih =>
    rw [succ_nsmul', vecSetSum_add, ih, setNsmul]

private theorem mem_closure_iff_exists_setNsmul {M : Type*} [AddCommMonoid M]
    (S : Set M) (x : M) :
    x ∈ (AddSubmonoid.closure S : Set M) ↔ ∃ n : ℕ, x ∈ setNsmul n S := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
    · intro y hy
      exact ⟨1, by simpa [setNsmul] using hy⟩
    · exact ⟨0, rfl⟩
    · rintro y z _ _ ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, ?_⟩
      rw [setNsmul_add]
      exact Set.add_mem_add hm hn
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      simp only [setNsmul, Set.mem_singleton_iff] at hn
      subst hn
      exact AddSubmonoid.zero_mem _
    | succ n ih =>
      rcases hn with ⟨y, hy, z, hz, rfl⟩
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hy) (ih z hz)

private theorem isSemilinearSet_iUnion_linear_vecSetSum {α M : Type*} [Fintype α]
    [AddCommMonoid M] {S : α → Set M} (hS : ∀ a, IsSemilinearSet (S a))
    {Q : Set (α → ℕ)} (hQ : IsLinearSet Q) :
    IsSemilinearSet (⋃ v ∈ Q, vecSetSum S v) := by
  rw [isLinearSet_iff] at hQ
  rcases hQ with ⟨v₀, t, rfl⟩
  have hclosure : ∀ (s : Finset (α → ℕ)),
      IsSemilinearSet (⋃ v ∈ (AddSubmonoid.closure (s : Set (α → ℕ)) : Set (α → ℕ)),
        vecSetSum S v) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      rw [Finset.coe_empty]
      have : (⋃ v ∈ (AddSubmonoid.closure (∅ : Set (α → ℕ)) : Set (α → ℕ)), vecSetSum S v) =
          {0} := by
        ext x
        simp [vecSetSum_zero]
      rw [this]
      exact IsSemilinearSet.singleton 0
    | @insert p s _ ih =>
      have heq : (⋃ v ∈ (AddSubmonoid.closure (insert p (s : Set (α → ℕ))) : Set (α → ℕ)),
          vecSetSum S v) =
          (AddSubmonoid.closure (vecSetSum S p) : Set M) +
            (⋃ v ∈ (AddSubmonoid.closure (s : Set (α → ℕ)) : Set (α → ℕ)), vecSetSum S v) := by
        ext x
        simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_add]
        constructor
        · rintro ⟨v, hv, hx⟩
          rw [Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.mem_sup] at hv
          rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          rw [AddSubmonoid.mem_closure_singleton] at hv₁
          rcases hv₁ with ⟨n, rfl⟩
          rw [vecSetSum_add, vecSetSum_nsmul] at hx
          rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
          exact ⟨x₁, (mem_closure_iff_exists_setNsmul _ _).mpr ⟨n, hx₁⟩,
            x₂, ⟨v₂, hv₂, hx₂⟩, rfl⟩
        · rintro ⟨x₁, hx₁, x₂, ⟨v₂, hv₂, hx₂⟩, rfl⟩
          rcases (mem_closure_iff_exists_setNsmul _ _).mp hx₁ with ⟨n, hn⟩
          refine ⟨n • p + v₂, ?_, ?_⟩
          · exact AddSubmonoid.add_mem _
              (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert p _)) n)
              (AddSubmonoid.closure_mono (Set.subset_insert p _) hv₂)
          · rw [vecSetSum_add, vecSetSum_nsmul]
            exact Set.add_mem_add hn hx₂
      simpa only [Finset.coe_insert, heq] using
        IsSemilinearSet.add (isSemilinearSet_vecSetSum hS p).closure ih
  have hfull : (⋃ v ∈ v₀ +ᵥ (AddSubmonoid.closure (t : Set (α → ℕ)) : Set (α → ℕ)),
      vecSetSum S v) =
      vecSetSum S v₀ +
        (⋃ v ∈ (AddSubmonoid.closure (t : Set (α → ℕ)) : Set (α → ℕ)), vecSetSum S v) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hx⟩
      rw [vecSetSum_add] at hx
      rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact ⟨x₁, hx₁, x₂, ⟨v, hv, hx₂⟩, rfl⟩
    · rintro ⟨x₁, hx₁, x₂, ⟨v, hv, hx₂⟩, rfl⟩
      refine ⟨v₀ + v, ⟨v, hv, rfl⟩, ?_⟩
      rw [vecSetSum_add]
      exact Set.add_mem_add hx₁ hx₂
  rw [hfull]
  exact IsSemilinearSet.add (isSemilinearSet_vecSetSum hS v₀) (hclosure t)

/-- Ginsburg-Spanier (1971) closure of semilinear languages under substitution: if `L` is
semilinear and `τ a` is semilinear for every `a : α`, then `langSubst τ L` is semilinear. -/
theorem isSemilinear_subst {α β : Type*} [Finite α]
    {L : Language α} {τ : α → Language β}
    (hL : IsSemilinear L) (hτ : ∀ a, IsSemilinear (τ a)) :
    IsSemilinear (langSubst τ L) := by
  have := Fintype.ofFinite α
  rw [IsSemilinear] at hL ⊢
  have hpar : parikhImage (langSubst τ L) =
      ⋃ v ∈ parikhImage L, vecSetSum (fun a => parikhImage (τ a)) v := by
    ext y
    simp only [mem_parikhImage, mem_langSubst, Set.mem_iUnion]
    constructor
    · rintro ⟨z, ⟨w, hw, hz⟩, rfl⟩
      refine ⟨parikh w, ⟨w, hw, rfl⟩, ?_⟩
      rw [← parikhImage_wordSubst]
      exact ⟨z, hz, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hy⟩
      rw [← parikhImage_wordSubst] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨w, hw, hz⟩, rfl⟩
  rw [hpar]
  rw [isSemilinearSet_iff] at hL
  rcases hL with ⟨S, hS, hEq⟩
  rw [hEq]
  have hU : (⋃ v ∈ ⋃₀ (S : Set (Set (α → ℕ))), vecSetSum (fun a => parikhImage (τ a)) v) =
      ⋃ Q ∈ S, ⋃ v ∈ Q, vecSetSum (fun a => parikhImage (τ a)) v := by
    ext y; simp
  rw [hU]
  exact IsSemilinearSet.biUnion_finset fun Q hQ =>
    isSemilinearSet_iUnion_linear_vecSetSum hτ (hS Q hQ)

/-! ### Closure Under Inverse Weak Codings -/

/-- Inverse weak codings preserve semilinearity (Section 5, after Proposition 752). -/
theorem isSemilinear_preimage_weakCoding {α β : Type*} [Finite α] [Finite β]
    {L : Language β} (hL : IsSemilinear L)
    {h : Language.Hom α β} (hh : IsWeakCoding h) :
    IsSemilinear (L.preimage h) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hpre : parikhImage (L.preimage h) = parikhHom h ⁻¹' parikhImage L := by
    ext v
    simp only [mem_parikhImage, Language.mem_preimage, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨h w, hw, parikh_hom_eq h w⟩
    · rintro ⟨y, hy, hvy⟩
      have hcount : ∀ b : β,
          ∑ a ∈ Finset.univ.filter (fun a : α => h [a] = [b]), v a = parikh y b := by
        intro b
        have hb := congrFun hvy b
        simp only [parikhHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hb
        rw [hb, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hlen := hh a
        rcases hha : h [a] with _ | ⟨c, _ | ⟨_, _⟩⟩
        · simp
        · by_cases hcb : c = b
          · subst hcb; simp
          · simp [hcb, parikh_singleton_ne (Ne.symm hcb)]
        · simp [hha] at hlen
      have hbuild : ∀ (u : List β) (c : α → ℕ),
          (∀ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => h [a] = [b]), c a = parikh u b) →
          ∃ w : List α, h w = u ∧ parikh w = fun a => if h [a] = [] then 0 else c a := by
        intro u
        induction u with
        | nil =>
          intro c hc
          refine ⟨[], by simp, ?_⟩
          ext a
          by_cases ha : h [a] = []
          · simp [ha]
          · have hlen := hh a
            rcases hha : h [a] with _ | ⟨b, _ | ⟨_, _⟩⟩
            · exact absurd hha ha
            · have hsum := hc b
              simp only [parikh_nil, Pi.zero_apply, Finset.sum_eq_zero_iff,
                Finset.mem_filter, Finset.mem_univ, true_and] at hsum
              simp [hsum a hha]
            · simp [hha] at hlen
        | cons b u ih =>
          intro c hc
          have hpos : 0 < ∑ a ∈ Finset.univ.filter (fun a : α => h [a] = [b]), c a := by
            rw [hc b, parikh_cons, Pi.add_apply, parikh_singleton_self]
            omega
          obtain ⟨a₀, ha₀_mem, ha₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_mem
          let c' : α → ℕ := fun a => if a = a₀ then c a - 1 else c a
          have hc' : ∀ d : β,
              ∑ a ∈ Finset.univ.filter (fun a : α => h [a] = [d]), c' a = parikh u d := by
            intro d
            have hcd := hc d
            rw [parikh_cons, Pi.add_apply] at hcd
            by_cases hdb : d = b
            · subst hdb
              rw [parikh_singleton_self] at hcd
              have ha₀_in : a₀ ∈ Finset.univ.filter (fun a : α => h [a] = [d]) := by
                simp [ha₀_mem]
              have hsplit := Finset.add_sum_erase
                (Finset.univ.filter (fun a : α => h [a] = [d])) c' ha₀_in
              have hsplit0 := Finset.add_sum_erase
                (Finset.univ.filter (fun a : α => h [a] = [d])) c ha₀_in
              have hrest :
                  ∑ a ∈ (Finset.univ.filter (fun a : α => h [a] = [d])).erase a₀, c' a =
                  ∑ a ∈ (Finset.univ.filter (fun a : α => h [a] = [d])).erase a₀, c a := by
                refine Finset.sum_congr rfl fun a ha => ?_
                have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
                simp [c', hne]
              rw [← hsplit, hrest]
              simp only [c', ↓reduceIte]
              omega
            · rw [parikh_singleton_ne hdb, zero_add] at hcd
              rw [← hcd]
              refine Finset.sum_congr rfl fun a ha => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              have hne : a ≠ a₀ := by
                intro heq; subst heq; rw [ha₀_mem] at ha; exact hdb (by simpa using ha.symm)
              simp [c', hne]
          obtain ⟨w', hw'_h, hw'_p⟩ := ih c' hc'
          refine ⟨a₀ :: w', ?_, ?_⟩
          · rw [Language.Hom.map_cons, ha₀_mem, hw'_h]; rfl
          · ext a
            rw [parikh_cons, Pi.add_apply, hw'_p]
            by_cases ha : a = a₀
            · subst ha
              rw [parikh_singleton_self]
              simp only [ha₀_mem, c', ↓reduceIte]
              have hne : ([b] : List β) ≠ [] := List.cons_ne_nil _ _
              simp only [hne, ↓reduceIte]
              omega
            · rw [parikh_singleton_ne ha, zero_add]
              simp [ha, c']
      obtain ⟨w₁, hw₁_h, hw₁_p⟩ := hbuild y v hcount
      obtain ⟨w₂, hw₂_p⟩ := exists_word_parikh (fun a : α => if h [a] = [] then v a else 0)
      have hw₂_h : h w₂ = [] := by
        rw [← parikh_eq_zero_iff, parikh_hom_eq, hw₂_p]
        ext b
        simp only [parikhHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with ha
        · simp [ha]
        · simp
      refine ⟨w₁ ++ w₂, ?_, ?_⟩
      · rw [Language.Hom.map_append, hw₁_h, hw₂_h, List.append_nil]; exact hy
      · rw [parikh_append, hw₁_p, hw₂_p]
        ext a
        by_cases ha : h [a] = [] <;> simp [ha]
  rw [IsSemilinear, hpre]
  exact hL.preimage (parikhHom h)

/-! ### Non-Semilinear Witnesses -/

/-- A set of natural numbers with unbounded gaps is not semilinear. -/
theorem not_isSemilinearSet_nat_of_unbounded_gaps {s : Set ℕ}
    (hinf : ∀ N : ℕ, ∃ n ≥ N, n ∈ s)
    (hgaps : ∀ p > 0, ∃ N : ℕ, ∀ n ≥ N, n ∈ s → n + p ∉ s) :
    ¬ IsSemilinearSet s := by
  intro hs
  rw [Nat.isSemilinearSet_iff_ultimately_periodic] at hs
  rcases hs with ⟨k, p, hp, hper⟩
  obtain ⟨N, hN⟩ := hgaps p hp
  obtain ⟨n, hn, hns⟩ := hinf (max k N)
  have hnk : n ≥ k := le_trans (le_max_left k N) hn
  have hnN : n ≥ N := le_trans (le_max_right k N) hn
  exact hN n hnN hns ((hper n hnk).mp hns)

/-- The set of squares `{ n ^ 2 | n : ℕ }` is not semilinear. -/
theorem not_isSemilinearSet_squares : ¬ IsSemilinearSet { m : ℕ | ∃ n : ℕ, m = n * n } := by
  apply not_isSemilinearSet_nat_of_unbounded_gaps
  · intro N
    exact ⟨N * N, Nat.le_mul_self N, N, rfl⟩
  · intro p hp
    refine ⟨p * p, fun m hm ⟨n, hn⟩ ⟨k, hk⟩ => ?_⟩
    subst hn
    have hnp : p ≤ n := by nlinarith
    have hkn : n < k := by nlinarith
    have hk1 : n + 1 ≤ k := hkn
    have hsq : (n + 1) * (n + 1) ≤ k * k := Nat.mul_le_mul hk1 hk1
    nlinarith

/-- The unary language `{ a ^ (n ^ 2) | n : ℕ }` is not semilinear. -/
theorem not_isSemilinear_squares :
    ¬ IsSemilinear
      ({ w : List Unit | ∃ n : ℕ, w = List.replicate (n * n) () } : Language Unit) := by
  intro h
  have hproj : IsSemilinearSet ((fun v : Unit → ℕ => v ()) ''
      parikhImage ({ w : List Unit | ∃ n : ℕ, w = List.replicate (n * n) () } : Language Unit)) :=
    h.image (Pi.evalAddMonoidHom (fun _ : Unit => ℕ) ())
  have heq : (fun v : Unit → ℕ => v ()) ''
      parikhImage ({ w : List Unit | ∃ n : ℕ, w = List.replicate (n * n) () } : Language Unit) =
      { m : ℕ | ∃ n : ℕ, m = n * n } := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, by simp [parikh_replicate]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨parikh (List.replicate (n * n) ()), ⟨_, ⟨n, rfl⟩, rfl⟩,
        by simp [parikh_replicate]⟩
  rw [heq] at hproj
  exact not_isSemilinearSet_squares hproj

/-- The set of positive triangular numbers `{ k * (k + 1) / 2 | k ≥ 1 }` is not semilinear. -/
theorem not_isSemilinearSet_triangular :
    ¬ IsSemilinearSet { m : ℕ | ∃ k ≥ 1, m = k * (k + 1) / 2 } := by
  apply not_isSemilinearSet_nat_of_unbounded_gaps
  · intro N
    refine ⟨(N + 1) * (N + 2) / 2, ?_, N + 1, by omega, rfl⟩
    have h2 : 2 * N ≤ (N + 1) * (N + 2) := by nlinarith
    omega
  · intro p hp
    refine ⟨(p + 1) * (p + 2) / 2, fun m hm ⟨k, hk1, hkm⟩ ⟨j, hj1, hjm⟩ => ?_⟩
    subst hkm
    have heven_k : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    have heven_j : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
    have h2m : k * (k + 1) + 2 * p = j * (j + 1) := by omega
    have hkp : p + 1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have : k * (k + 1) ≤ p * (p + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : k * (k + 1) / 2 < (p + 1) * (p + 2) / 2 := by
        have hlt2 : k * (k + 1) + 2 ≤ (p + 1) * (p + 2) := by nlinarith
        omega
      omega
    have hjk : k + 1 ≤ j := by nlinarith
    have hdiff : (k + 1) * (k + 2) ≤ j * (j + 1) := Nat.mul_le_mul hjk (by omega)
    nlinarith

end Papers.arxiv_2212_01301
