module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.Replicate
public import Papers.arxiv_2203_01600.CoreIdeas

/-!
# Modal Logic `S5` Sequent Calculus (Ohnishi–Matsumoto): Definitions, Compatibility & Basics

This module formalizes the sequent calculus `S5` from Section 4.1 (`sec-SF`, lines 1172–1283) of
Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`), extending Gentzen's classical propositional
calculus `LK` with the modal rules `T` and `5` (equation `SFrules`):

* `Papers.arxiv_2203_01600.S5.Formula`, `S5.Sequent`, `S5.Proof`: syntax, sequents, and proof
  trees of `S5`.
* `Papers.arxiv_2203_01600.S5.sound`, `S5.consistent`: soundness and consistency of `S5`.
* `Papers.arxiv_2203_01600.S5.Proof.genAxiom`: axiom expansion (`A ⇒ A` cut-free).
* `Papers.arxiv_2203_01600.S5.Proof.hasSubformulaProperty_of_isLocallyAnalytic`: local analyticity
  implies the subformula property.
* **Section 4 Example & Section 4.1 (lines 1163 & 1203–1205)**: `S5.box_rightCompatible` (`□` is
  right-compatible in `S5`).
-/

public section

namespace Papers.arxiv_2203_01600

universe u

namespace S5

/-- Formulas of propositional modal logic `S5` over a type `α` of atomic propositions. -/
inductive Formula (α : Type u) : Type u
  /-- Atomic proposition `p`. -/
  | atom (p : α) : Formula α
  /-- Logical truth `⊤`. -/
  | top : Formula α
  /-- Logical falsehood `⊥`. -/
  | bot : Formula α
  /-- Classical negation `¬A`. -/
  | neg (A : Formula α) : Formula α
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula α) : Formula α
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula α) : Formula α
  /-- Classical implication `A ⊃ B`. -/
  | imp (A B : Formula α) : Formula α
  /-- Necessity modality `□A`. -/
  | box (A : Formula α) : Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α : Type u}

/-- Syntactic size of an `S5` formula. -/
@[expose]
def size : Formula α → ℕ
  | .atom _ => 1
  | .top => 1
  | .bot => 1
  | .neg A => A.size + 1
  | .and A B => A.size + B.size + 1
  | .or A B => A.size + B.size + 1
  | .imp A B => A.size + B.size + 1
  | .box A => A.size + 1

@[simp] theorem size_atom (p : α) : (Formula.atom p).size = 1 := rfl
@[simp] theorem size_top : (Formula.top (α := α)).size = 1 := rfl
@[simp] theorem size_bot : (Formula.bot (α := α)).size = 1 := rfl
@[simp] theorem size_neg (A : Formula α) : A.neg.size = A.size + 1 := rfl
@[simp] theorem size_and (A B : Formula α) : (A.and B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_or (A B : Formula α) : (A.or B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_imp (A B : Formula α) : (A.imp B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_box (A : Formula α) : A.box.size = A.size + 1 := rfl

/-- Every `S5` formula has strictly positive size. -/
theorem size_pos (A : Formula α) : 0 < A.size := by
  cases A <;> simp only [size_atom, size_top, size_bot, size_neg, size_and, size_or,
    size_imp, size_box] <;> omega

/-- Predicate asserting that a formula has `□` as its outermost connective. -/
def IsBox : Formula α → Prop
  | .box _ => True
  | _ => False

/-- Characterization of `Formula.IsBox`. -/
theorem isBox_iff {A : Formula α} : A.IsBox ↔ ∃ B, A = .box B := by
  cases A with
  | box B => exact ⟨fun _ ↦ ⟨B, rfl⟩, fun _ ↦ trivial⟩
  | _ => exact ⟨fun h ↦ h.elim, fun ⟨_, h⟩ ↦ nomatch h⟩

/-- Every `Formula.box A` satisfies `IsBox`. -/
@[simp]
theorem isBox_box (A : Formula α) : (Formula.box A).IsBox := trivial

/-- Predicate asserting that every formula in a multiset is boxed (`□Γ`). -/
def AllBox (M : Multiset (Formula α)) : Prop :=
  ∀ F ∈ M, F.IsBox

/-- Characterization of `AllBox`. -/
theorem allBox_iff {M : Multiset (Formula α)} : AllBox M ↔ ∀ F ∈ M, F.IsBox := Iff.rfl

/-- `AllBox M` iff `M` is of the form `Γ.map Formula.box`. -/
theorem allBox_iff_exists_map {M : Multiset (Formula α)} :
    AllBox M ↔ ∃ Γ : Multiset (Formula α), M = Γ.map Formula.box := by
  constructor
  · intro h
    induction M using Multiset.induction_on with
    | empty => exact ⟨0, by simp only [Multiset.map_zero]⟩
    | cons F M' ih =>
      obtain ⟨B, rfl⟩ := isBox_iff.mp (h F (Multiset.mem_cons_self F M'))
      obtain ⟨Γ, hΓ⟩ := ih (fun G hG ↦ h G (Multiset.mem_cons_of_mem hG))
      exact ⟨B ::ₘ Γ, by rw [Multiset.map_cons, hΓ]⟩
  · rintro ⟨Γ, rfl⟩ F hF
    obtain ⟨B, _, rfl⟩ := Multiset.mem_map.mp hF
    exact isBox_box B

/-- `IsSubformula A B` holds when `A` occurs as a subformula of `B`. -/
inductive IsSubformula : Formula α → Formula α → Prop
  /-- Reflexivity. -/
  | refl (A : Formula α) : IsSubformula A A
  /-- Subformula of `¬B`. -/
  | neg {A B : Formula α} : IsSubformula A B → IsSubformula A (.neg B)
  /-- Subformula of left conjunct. -/
  | andLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.and B C)
  /-- Subformula of right conjunct. -/
  | andRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.and B C)
  /-- Subformula of left disjunct. -/
  | orLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.or B C)
  /-- Subformula of right disjunct. -/
  | orRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.or B C)
  /-- Subformula of implication antecedent. -/
  | impLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.imp B C)
  /-- Subformula of implication succedent. -/
  | impRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.imp B C)
  /-- Subformula of `□B`. -/
  | box {A B : Formula α} : IsSubformula A B → IsSubformula A (.box B)

/-- Proper subformula relation on `S5` formulas. -/
def IsProperSubformula (A B : Formula α) : Prop :=
  IsSubformula A B ∧ A ≠ B

/-- Characterization of `IsProperSubformula`. -/
theorem isProperSubformula_iff {A B : Formula α} :
    IsProperSubformula A B ↔ IsSubformula A B ∧ A ≠ B := Iff.rfl

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {A B C : Formula α}
    (hAB : IsSubformula A B) (hBC : IsSubformula B C) : IsSubformula A C := by
  induction hBC with
  | refl => exact hAB
  | neg _ ih => exact .neg ih
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | impLeft _ ih => exact .impLeft ih
  | impRight _ ih => exact .impRight ih
  | box _ ih => exact .box ih

/-- Subformula size monotonicity. -/
theorem IsSubformula.size_le {A B : Formula α} (h : IsSubformula A B) : A.size ≤ B.size := by
  induction h with
  | refl => exact le_rfl
  | neg _ ih | box _ ih => simp only [size_neg, size_box]; omega
  | andLeft _ ih | andRight _ ih | orLeft _ ih | orRight _ ih | impLeft _ ih | impRight _ ih =>
    simp only [size_and, size_or, size_imp]; omega

/-- Proper subformulas have strictly smaller size. -/
theorem IsProperSubformula.size_lt {A B : Formula α} (h : IsProperSubformula A B) :
    A.size < B.size := by
  rcases h with ⟨hsub, hne⟩
  cases hsub with
  | refl => exact (hne rfl).elim
  | neg h' | box h' => have := h'.size_le; simp only [size_neg, size_box]; omega
  | andLeft h' | andRight h' | orLeft h' | orRight h' | impLeft h' | impRight h' =>
    have := h'.size_le; simp only [size_and, size_or, size_imp]; omega

/-- Antisymmetry of `IsSubformula`. -/
theorem IsSubformula.antisymm {A B : Formula α}
    (hAB : IsSubformula A B) (hBA : IsSubformula B A) : A = B := by
  by_contra hne
  have h1 := IsProperSubformula.size_lt ⟨hAB, hne⟩
  have h2 := hBA.size_le
  omega

/-- Finite set of all subformulas of an `S5` formula. -/
def subformulas [DecidableEq α] : Formula α → Finset (Formula α)
  | .atom p => {.atom p}
  | .top => {.top}
  | .bot => {.bot}
  | .neg A => insert (.neg A) A.subformulas
  | .and A B => insert (.and A B) (A.subformulas ∪ B.subformulas)
  | .or A B => insert (.or A B) (A.subformulas ∪ B.subformulas)
  | .imp A B => insert (.imp A B) (A.subformulas ∪ B.subformulas)
  | .box A => insert (.box A) A.subformulas

/-- Membership in `subformulas B` coincides with `IsSubformula A B`. -/
theorem mem_subformulas_iff [DecidableEq α] {A B : Formula α} :
    A ∈ B.subformulas ↔ IsSubformula A B := by
  induction B with
  | atom p =>
    simp only [subformulas, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ .refl _, fun h ↦ by cases h; rfl⟩
  | top =>
    simp only [subformulas, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ .refl _, fun h ↦ by cases h; rfl⟩
  | bot =>
    simp only [subformulas, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ .refl _, fun h ↦ by cases h; rfl⟩
  | neg B ih =>
    simp only [subformulas, Finset.mem_insert, ih]
    exact ⟨by rintro (rfl | h); exacts [.refl _, .neg h],
      fun h ↦ by cases h with | refl => exact Or.inl rfl | neg h' => exact Or.inr h'⟩
  | and B C ihB ihC =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union, ihB, ihC]
    exact ⟨by rintro (rfl | h | h); exacts [.refl _, .andLeft h, .andRight h],
      fun h ↦ by
        cases h with
        | refl => exact Or.inl rfl
        | andLeft h' => exact Or.inr (Or.inl h')
        | andRight h' => exact Or.inr (Or.inr h')⟩
  | or B C ihB ihC =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union, ihB, ihC]
    exact ⟨by rintro (rfl | h | h); exacts [.refl _, .orLeft h, .orRight h],
      fun h ↦ by
        cases h with
        | refl => exact Or.inl rfl
        | orLeft h' => exact Or.inr (Or.inl h')
        | orRight h' => exact Or.inr (Or.inr h')⟩
  | imp B C ihB ihC =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union, ihB, ihC]
    exact ⟨by rintro (rfl | h | h); exacts [.refl _, .impLeft h, .impRight h],
      fun h ↦ by
        cases h with
        | refl => exact Or.inl rfl
        | impLeft h' => exact Or.inr (Or.inl h')
        | impRight h' => exact Or.inr (Or.inr h')⟩
  | box B ih =>
    simp only [subformulas, Finset.mem_insert, ih]
    exact ⟨by rintro (rfl | h); exacts [.refl _, .box h],
      fun h ↦ by cases h with | refl => exact Or.inl rfl | box h' => exact Or.inr h'⟩

/-- Substitute every occurrence of atomic proposition `p` by `x`. -/
@[expose]
def substAtom [DecidableEq α] : Formula α → α → Formula α → Formula α
  | .atom q, p, x => if q = p then x else .atom q
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .neg A, p, x => .neg (A.substAtom p x)
  | .and A B, p, x => .and (A.substAtom p x) (B.substAtom p x)
  | .or A B, p, x => .or (A.substAtom p x) (B.substAtom p x)
  | .imp A B, p, x => .imp (A.substAtom p x) (B.substAtom p x)
  | .box A, p, x => .box (A.substAtom p x)

@[simp] theorem substAtom_atom_self [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.atom p).substAtom p x = x := by simp only [substAtom, ↓reduceIte]
@[simp] theorem substAtom_top [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.top (α := α)).substAtom p x = .top := rfl
@[simp] theorem substAtom_bot [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.bot (α := α)).substAtom p x = .bot := rfl
@[simp] theorem substAtom_neg [DecidableEq α] (p : α) (x A : Formula α) :
    A.neg.substAtom p x = (A.substAtom p x).neg := rfl
@[simp] theorem substAtom_and [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.and B).substAtom p x = (A.substAtom p x).and (B.substAtom p x) := rfl
@[simp] theorem substAtom_or [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.or B).substAtom p x = (A.substAtom p x).or (B.substAtom p x) := rfl
@[simp] theorem substAtom_imp [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.imp B).substAtom p x = (A.substAtom p x).imp (B.substAtom p x) := rfl
@[simp] theorem substAtom_box [DecidableEq α] (p : α) (x A : Formula α) :
    A.box.substAtom p x = (A.substAtom p x).box := rfl

/-- Atomic substitution preserves the subformula relation. -/
theorem IsSubformula.substAtom [DecidableEq α] {A B : Formula α} (p : α) (x : Formula α)
    (h : IsSubformula A B) : IsSubformula (A.substAtom p x) (B.substAtom p x) := by
  induction h with
  | refl => exact .refl _
  | neg _ ih => exact .neg ih
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | impLeft _ ih => exact .impLeft ih
  | impRight _ ih => exact .impRight ih
  | box _ ih => exact .box ih

/-- Substituting an atom that does not occur in `A` leaves `A` unchanged. -/
theorem substAtom_eq_self [DecidableEq α] {p : α} {x A : Formula α}
    (h : ¬ IsSubformula (.atom p) A) : A.substAtom p x = A := by
  induction A with
  | atom q =>
    simp only [substAtom]
    split_ifs with hq
    · subst hq; exact (h (.refl _)).elim
    · rfl
  | top | bot => rfl
  | neg A ih => rw [substAtom_neg, ih (fun hA ↦ h (.neg hA))]
  | and A B ihA ihB =>
    rw [substAtom_and, ihA (fun hA ↦ h (.andLeft hA)), ihB (fun hB ↦ h (.andRight hB))]
  | or A B ihA ihB =>
    rw [substAtom_or, ihA (fun hA ↦ h (.orLeft hA)), ihB (fun hB ↦ h (.orRight hB))]
  | imp A B ihA ihB =>
    rw [substAtom_imp, ihA (fun hA ↦ h (.impLeft hA)), ihB (fun hB ↦ h (.impRight hB))]
  | box A ih => rw [substAtom_box, ih (fun hA ↦ h (.box hA))]

end Formula

/-- A two-sided `S5` sequent `Γ ⇒ Δ`. -/
@[ext]
structure Sequent (α : Type u) : Type u where
  /-- Antecedent multiset. -/
  lhs : Multiset (Formula α)
  /-- Succedent multiset. -/
  rhs : Multiset (Formula α)

namespace Sequent

variable {α : Type u}

/-- `HasSubformula s A` holds when `A` is a subformula of some formula in `s.lhs` or `s.rhs`. -/
def HasSubformula (s : Sequent α) (A : Formula α) : Prop :=
  (∃ B ∈ s.lhs, A.IsSubformula B) ∨ (∃ B ∈ s.rhs, A.IsSubformula B)

/-- Characterization of `S5.Sequent.HasSubformula`. -/
theorem hasSubformula_iff {s : Sequent α} {A : Formula α} :
    s.HasSubformula A ↔ (∃ B ∈ s.lhs, A.IsSubformula B) ∨ (∃ B ∈ s.rhs, A.IsSubformula B) :=
  Iff.rfl

/-- Every antecedent formula is a subformula of the sequent. -/
theorem hasSubformula_of_mem_lhs {s : Sequent α} {A : Formula α} (h : A ∈ s.lhs) :
    s.HasSubformula A :=
  Or.inl ⟨A, h, .refl A⟩

/-- Every succedent formula is a subformula of the sequent. -/
theorem hasSubformula_of_mem_rhs {s : Sequent α} {A : Formula α} (h : A ∈ s.rhs) :
    s.HasSubformula A :=
  Or.inr ⟨A, h, .refl A⟩

/-- Transitivity of `HasSubformula`. -/
theorem HasSubformula.trans {s : Sequent α} {A B : Formula α}
    (hAB : A.IsSubformula B) (hBs : s.HasSubformula B) : s.HasSubformula A := by
  rcases hBs with ⟨C, hC, hBC⟩ | ⟨C, hC, hBC⟩
  · exact Or.inl ⟨C, hC, hAB.trans hBC⟩
  · exact Or.inr ⟨C, hC, hAB.trans hBC⟩

/-- Monotonicity of `HasSubformula` under weakening. -/
theorem HasSubformula.mono {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} {A : Formula α}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : (Sequent.mk Γ₁ Δ₁).HasSubformula A) :
    (Sequent.mk Γ₂ Δ₂).HasSubformula A := by
  rcases h with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
  · exact Or.inl ⟨B, Multiset.mem_of_le hΓ hB, hAB⟩
  · exact Or.inr ⟨B, Multiset.mem_of_le hΔ hB, hAB⟩

end Sequent

variable {α : Type u}

/-- Proof trees in the Ohnishi–Matsumoto sequent calculus `S5` (Section 4.1, equation `SFrules`),
extending Gentzen's classical propositional calculus `LK` with the modal rules `T` and `5`. -/
inductive Proof : Multiset (Formula α) → Multiset (Formula α) → Type u
  /-- Atomic initial sequent `p ⇒ p`. -/
  | init (p : α) : Proof {.atom p} {.atom p}
  /-- Additive `cut` rule. -/
  | cut {Γ Δ : Multiset (Formula α)} (A : Formula α) :
      Proof Γ (A ::ₘ Δ) → Proof (A ::ₘ Γ) Δ → Proof Γ Δ
  /-- Weakening `w`. -/
  | w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α)) :
      Proof Γ Δ → Proof (Γ + Φ) (Δ + Ψ)
  /-- Contraction `contr`. -/
  | contr {Γ Φ Δ Ψ : Multiset (Formula α)} :
      Proof (Γ + Φ + Φ) (Δ + Δ + Ψ) → Proof (Γ + Φ) (Δ + Ψ)
  /-- Right truth `⊤_R`. -/
  | topR : Proof 0 {.top}
  /-- Left falsehood `⊥_L`. -/
  | botL : Proof {.bot} 0
  /-- Left negation `¬_L`. -/
  | negL {Γ Δ : Multiset (Formula α)} {A : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof (.neg A ::ₘ Γ) Δ
  /-- Right negation `¬_R`. -/
  | negR {Γ Δ : Multiset (Formula α)} {A : Formula α} :
      Proof (A ::ₘ Γ) Δ → Proof Γ (.neg A ::ₘ Δ)
  /-- Left conjunction `∧_L`. -/
  | andL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ B ::ₘ Γ) Δ → Proof (.and A B ::ₘ Γ) Δ
  /-- Right conjunction `∧_R`. -/
  | andR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof Γ (B ::ₘ Δ) → Proof Γ (.and A B ::ₘ Δ)
  /-- Left disjunction `∨_L`. -/
  | orL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ Γ) Δ → Proof (B ::ₘ Γ) Δ → Proof (.or A B ::ₘ Γ) Δ
  /-- Right disjunction `∨_R`. -/
  | orR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ B ::ₘ Δ) → Proof Γ (.or A B ::ₘ Δ)
  /-- Classical left implication `⊃_L`. -/
  | impL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof (B ::ₘ Γ) Δ → Proof (.imp A B ::ₘ Γ) Δ
  /-- Classical right implication `⊃_R` (with succedent context `Δ`). -/
  | impR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ Γ) (B ::ₘ Δ) → Proof Γ (.imp A B ::ₘ Δ)
  /-- Modal rule `T` (`□_L`): from `Γ, A ⇒ Δ` infer `Γ, □A ⇒ Δ`. -/
  | boxL {Γ Δ : Multiset (Formula α)} {A : Formula α} :
      Proof (A ::ₘ Γ) Δ → Proof (.box A ::ₘ Γ) Δ
  /-- Modal rule `5` (`□_R`): from `□Γ ⇒ A, □Θ` infer `□Γ ⇒ □A, □Θ`. -/
  | boxR {Γ Θ : Multiset (Formula α)} {A : Formula α} :
      Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box) →
      Proof (Γ.map Formula.box) (.box A ::ₘ Θ.map Formula.box)

/-- Provability of a sequent in `S5`. -/
def Provable (s : Sequent α) : Prop :=
  Nonempty (Proof s.lhs s.rhs)

/-- Characterization of `S5.Provable`. -/
theorem provable_iff {s : Sequent α} : Provable s ↔ Nonempty (Proof s.lhs s.rhs) := Iff.rfl

/-- Analyticity of a `cut` instance in `S5`. -/
def IsAnalyticCut (A : Formula α) (Γ Δ : Multiset (Formula α)) : Prop :=
  (Sequent.mk Γ Δ).HasSubformula A

/-- Characterization of `S5.IsAnalyticCut`. -/
theorem isAnalyticCut_iff {A : Formula α} {Γ Δ : Multiset (Formula α)} :
    IsAnalyticCut A Γ Δ ↔ (Sequent.mk Γ Δ).HasSubformula A := Iff.rfl

/-- Classical trivial-modality evaluation of `S5` formulas (`□A` evaluated identically to `A`,
corresponding to a one-world reflexive Kripke frame). Used to establish consistency of `S5`. -/
@[expose]
def eval (v : α → Bool) : Formula α → Bool
  | .atom p => v p
  | .top => true
  | .bot => false
  | .neg A => !(eval v A)
  | .and A B => eval v A && eval v B
  | .or A B => eval v A || eval v B
  | .imp A B => !(eval v A) || eval v B
  | .box A => eval v A

/-- Soundness of `S5` over one-world valuations. -/
theorem sound {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (v : α → Bool)
    (hΓ : ∀ A ∈ Γ, eval v A = true) : ∃ B ∈ Δ, eval v B = true := by
  induction d with
  | init p =>
    exact ⟨.atom p, Multiset.mem_singleton_self _, hΓ _ (Multiset.mem_singleton_self _)⟩
  | cut A _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨B, hB, hvB⟩
    rcases Multiset.mem_cons.mp hB with rfl | hBΔ
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F hFΓ)
    · exact ⟨B, hBΔ, hvB⟩
  | w Φ Ψ _ ih =>
    rcases ih (fun F hF ↦ hΓ F (Multiset.mem_add.mpr (Or.inl hF))) with ⟨B, hB, hvB⟩
    exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hvB⟩
  | @contr Γ' Φ' Δ' Ψ' _ ih =>
    have hprem : ∀ F ∈ Γ' + Φ' + Φ', eval v F = true := by
      intro F hF
      rcases Multiset.mem_add.mp hF with h12 | h2
      · exact hΓ F h12
      · exact hΓ F (Multiset.mem_add.mpr (Or.inr h2))
    rcases ih hprem with ⟨B, hB, hvB⟩
    rcases Multiset.mem_add.mp hB with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h1
      · exact ⟨B, Multiset.mem_add.mpr (Or.inl h1), hvB⟩
      · exact ⟨B, Multiset.mem_add.mpr (Or.inl h1), hvB⟩
    · exact ⟨B, Multiset.mem_add.mpr (Or.inr h3), hvB⟩
  | topR => exact ⟨.top, Multiset.mem_singleton_self _, rfl⟩
  | botL =>
    have hbot := hΓ .bot (Multiset.mem_singleton_self _)
    simp only [eval, Bool.false_eq_true] at hbot
  | @negL Γ' Δ' A _ ih =>
    have hneg := hΓ (.neg A) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.not_eq_true'] at hneg
    rcases ih (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hXΔ
    · subst hXA; rw [hneg] at hvX; simp only [Bool.false_eq_true] at hvX
    · exact ⟨X, hXΔ, hvX⟩
  | @negR Γ' Δ' A _ ih =>
    by_cases hvA : eval v A = true
    · rcases ih (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvA
        · exact hΓ F hFΓ) with ⟨X, hX, hvX⟩
      exact ⟨X, Multiset.mem_cons_of_mem hX, hvX⟩
    · have hvAf : eval v A = false := Bool.eq_false_iff.mpr hvA
      exact ⟨.neg A, Multiset.mem_cons_self _ _, by simp only [eval, hvAf]; rfl⟩
  | @andL Γ' Δ' A B _ ih =>
    have hand := hΓ (.and A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.and_eq_true] at hand
    exact ih (fun F hF ↦ by
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.1
      · rcases Multiset.mem_cons.mp hF' with rfl | hFΓ
        · exact hand.2
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @andR Γ' Δ' A B _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hXΔ
    · subst hXA
      rcases ih₂ hΓ with ⟨Y, hY, hvY⟩
      rcases Multiset.mem_cons.mp hY with hYB | hYΔ
      · subst hYB
        exact ⟨.and X Y, Multiset.mem_cons_self _ _,
          by simp only [eval, hvX, hvY, Bool.and_self]⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem hYΔ, hvY⟩
    · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩
  | @orL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hor := hΓ (.or A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.or_eq_true] at hor
    rcases hor with hvA | hvB
    · exact ih₁ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvA
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @orR Γ' Δ' A B _ ih =>
    rcases ih hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hX'
    · subst hXA
      exact ⟨.or X B, Multiset.mem_cons_self _ _, by simp only [eval, hvX, Bool.true_or]⟩
    · rcases Multiset.mem_cons.mp hX' with hXB | hXΔ
      · subst hXB
        exact ⟨.or A X, Multiset.mem_cons_self _ _, by simp only [eval, hvX, Bool.or_true]⟩
      · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩
  | @impL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have himp := hΓ (.imp A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with hvA | hvB
    · rcases ih₁ (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) with ⟨X, hX, hvX⟩
      rcases Multiset.mem_cons.mp hX with hXA | hXΔ
      · subst hXA; rw [hvA] at hvX; simp only [Bool.false_eq_true] at hvX
      · exact ⟨X, hXΔ, hvX⟩
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @impR Γ' Δ' A B _ ih =>
    by_cases hvA : eval v A = true
    · rcases ih (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvA
        · exact hΓ F hFΓ) with ⟨X, hX, hvX⟩
      rcases Multiset.mem_cons.mp hX with hXB | hXΔ
      · subst hXB
        exact ⟨.imp A X, Multiset.mem_cons_self _ _, by simp only [eval, hvX, Bool.or_true]⟩
      · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩
    · have hvAf : eval v A = false := Bool.eq_false_iff.mpr hvA
      exact ⟨.imp A B, Multiset.mem_cons_self _ _, by simp only [eval, hvAf]; rfl⟩
  | @boxL Γ' Δ' A _ ih =>
    have hbox := hΓ (.box A) (Multiset.mem_cons_self _ _)
    exact ih (fun F hF ↦ by
      rcases Multiset.mem_cons.mp hF with rfl | hFΓ
      · exact hbox
      · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @boxR Γ' Θ' A _ ih =>
    rcases ih hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hXΘ
    · subst hXA
      exact ⟨.box X, Multiset.mem_cons_self _ _, hvX⟩
    · exact ⟨X, Multiset.mem_cons_of_mem hXΘ, hvX⟩

/-- Consistency of `S5`: the empty sequent `∅ ⇒ ∅` is not provable. -/
theorem consistent : ¬ Provable (α := α) ⟨0, 0⟩ := by
  rw [provable_iff]
  rintro ⟨d⟩
  rcases sound d (fun _ ↦ false) (fun _ h ↦ (Multiset.notMem_zero _ h).elim) with ⟨B, hB, _⟩
  exact Multiset.notMem_zero B hB

/-- Every provable sequent in `S5` is non-empty. -/
theorem nonempty_of_proof {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    Γ ≠ 0 ∨ Δ ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨rfl, rfl⟩
  exact consistent (provable_iff.mpr ⟨d⟩)

namespace Proof

/-- Cast an `S5` proof along equalities of antecedent and succedent multisets. -/
def cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : Proof Γ₂ Δ₂ :=
  hΓ ▸ hΔ ▸ d

@[simp] theorem cast_rfl {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.cast rfl rfl = d := by rfl

/-- Cut-freeness predicate for `S5` proofs. -/
def IsCutFree {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ | .topR | .botL => True
  | .cut _ _ _ => False
  | .w _ _ d | .contr d | .negL d | .negR d | .andL d | .orR d
  | .impR d | .boxL d | .boxR d => d.IsCutFree
  | .andR d₁ d₂ | .orL d₁ d₂ | .impL d₁ d₂ => d₁.IsCutFree ∧ d₂.IsCutFree

/-- Local analyticity predicate for `S5` proofs (Definition `def-anal`). -/
def IsLocallyAnalytic {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ | .topR | .botL => True
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | .w _ _ d | .contr d | .negL d | .negR d | .andL d | .orR d
  | .impR d | .boxL d | .boxR d => d.IsLocallyAnalytic
  | .andR d₁ d₂ | .orL d₁ d₂ | .impL d₁ d₂ => d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic

/-- Every cut in `d` is either analytic or has cut-formula of size `< n`. -/
def AllNonAnalyticLt (n : ℕ) {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ | .topR | .botL => True
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      (IsAnalyticCut A Γ Δ ∨ A.size < n) ∧ d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n
  | .w _ _ d | .contr d | .negL d | .negR d | .andL d | .orR d
  | .impR d | .boxL d | .boxR d => d.AllNonAnalyticLt n
  | .andR d₁ d₂ | .orL d₁ d₂ | .impL d₁ d₂ => d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n

@[simp] theorem isCutFree_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂)
    (hΔ : Δ₁ = Δ₂) (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).IsCutFree ↔ d.IsCutFree := by
  subst hΓ; subst hΔ; exact Iff.rfl

@[simp] theorem isLocallyAnalytic_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂)
    (hΔ : Δ₁ = Δ₂) (d : Proof Γ₁ Δ₁) :
    (d.cast hΓ hΔ).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := by
  subst hΓ; subst hΔ; exact Iff.rfl

@[simp] theorem allNonAnalyticLt_cast {n : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : Proof Γ₁ Δ₁) :
    (d.cast hΓ hΔ).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := by
  subst hΓ; subst hΔ; exact Iff.rfl

@[simp] theorem isCutFree_init (p : α) : (Proof.init p).IsCutFree := trivial
@[simp] theorem isCutFree_cut {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).IsCutFree ↔ False := Iff.rfl
@[simp] theorem isCutFree_w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α))
    (d : Proof Γ Δ) : (Proof.w Φ Ψ d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_contr {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) : (Proof.contr d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_topR : (Proof.topR (α := α)).IsCutFree := trivial
@[simp] theorem isCutFree_botL : (Proof.botL (α := α)).IsCutFree := trivial
@[simp] theorem isCutFree_negL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ Δ)) : (Proof.negL d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_negR {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.negR d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ B ::ₘ Γ) Δ) : (Proof.andL d).IsCutFree ↔ d.IsCutFree := Iff.rfl
theorem isCutFree_andR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) :
    (Proof.andR d₁ d₂).IsCutFree ↔ d₁.IsCutFree ∧ d₂.IsCutFree := Iff.rfl
theorem isCutFree_orL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.orL d₁ d₂).IsCutFree ↔ d₁.IsCutFree ∧ d₂.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (A ::ₘ B ::ₘ Δ)) : (Proof.orR d).IsCutFree ↔ d.IsCutFree := Iff.rfl
theorem isCutFree_impL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.impL d₁ d₂).IsCutFree ↔ d₁.IsCutFree ∧ d₂.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_impR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) (B ::ₘ Δ)) : (Proof.impR d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_boxL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.boxL d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_boxR {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box)) :
    (Proof.boxR d).IsCutFree ↔ d.IsCutFree := Iff.rfl

@[simp] theorem isLocallyAnalytic_init (p : α) : (Proof.init p).IsLocallyAnalytic := trivial
theorem isLocallyAnalytic_cut_iff {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).IsLocallyAnalytic ↔
      IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α))
    (d : Proof Γ Δ) : (Proof.w Φ Ψ d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_contr {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) :
    (Proof.contr d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_topR : (Proof.topR (α := α)).IsLocallyAnalytic := trivial
@[simp] theorem isLocallyAnalytic_botL : (Proof.botL (α := α)).IsLocallyAnalytic := trivial
@[simp] theorem isLocallyAnalytic_negL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ Δ)) : (Proof.negL d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_negR {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.negR d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ B ::ₘ Γ) Δ) :
    (Proof.andL d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
theorem isLocallyAnalytic_andR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) :
    (Proof.andR d₁ d₂).IsLocallyAnalytic ↔ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := Iff.rfl
theorem isLocallyAnalytic_orL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.orL d₁ d₂).IsLocallyAnalytic ↔ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (A ::ₘ B ::ₘ Δ)) :
    (Proof.orR d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
theorem isLocallyAnalytic_impL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.impL d₁ d₂).IsLocallyAnalytic ↔ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_impR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) (B ::ₘ Δ)) :
    (Proof.impR d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_boxL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.boxL d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_boxR {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box)) :
    (Proof.boxR d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl

@[simp] theorem allNonAnalyticLt_init (n : ℕ) (p : α) :
    (Proof.init p).AllNonAnalyticLt n := trivial
theorem allNonAnalyticLt_cut_iff {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).AllNonAnalyticLt n ↔
      (IsAnalyticCut A Γ Δ ∨ A.size < n) ∧ d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_w {n : ℕ} {Γ Δ : Multiset (Formula α)}
    (Φ Ψ : Multiset (Formula α)) (d : Proof Γ Δ) :
    (Proof.w Φ Ψ d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_contr {n : ℕ} {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) :
    (Proof.contr d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_topR (n : ℕ) : (Proof.topR (α := α)).AllNonAnalyticLt n := trivial
@[simp] theorem allNonAnalyticLt_botL (n : ℕ) : (Proof.botL (α := α)).AllNonAnalyticLt n := trivial
@[simp] theorem allNonAnalyticLt_negL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ Δ)) : (Proof.negL d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_negR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.negR d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_andL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ B ::ₘ Γ) Δ) :
    (Proof.andL d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
theorem allNonAnalyticLt_andR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) :
    (Proof.andR d₁ d₂).AllNonAnalyticLt n ↔
      d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n := Iff.rfl
theorem allNonAnalyticLt_orL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.orL d₁ d₂).AllNonAnalyticLt n ↔
      d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_orR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (A ::ₘ B ::ₘ Δ)) :
    (Proof.orR d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
theorem allNonAnalyticLt_impL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.impL d₁ d₂).AllNonAnalyticLt n ↔
      d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_impR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) (B ::ₘ Δ)) :
    (Proof.impR d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_boxL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.boxL d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_boxR {n : ℕ} {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box)) :
    (Proof.boxR d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl

/-- Cut-free `S5` proofs are locally analytic. -/
theorem IsCutFree.isLocallyAnalytic {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ}
    (h : d.IsCutFree) : d.IsLocallyAnalytic := by
  induction d with
  | init _ | topR | botL => trivial
  | cut _ _ _ _ _ => exact h.elim
  | w _ _ _ ih | contr _ ih | negL _ ih | negR _ ih | andL _ ih | orR _ ih
  | impR _ ih | boxL _ ih | boxR _ ih => exact ih h
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Locally analytic `S5` proofs satisfy `AllNonAnalyticLt n` for every `n`. -/
theorem IsLocallyAnalytic.allNonAnalyticLt {n : ℕ} {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ}
    (h : d.IsLocallyAnalytic) : d.AllNonAnalyticLt n := by
  induction d with
  | init _ | topR | botL => trivial
  | cut _ _ _ ih₁ ih₂ => exact ⟨Or.inl h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | w _ _ _ ih | contr _ ih | negL _ ih | negR _ ih | andL _ ih | orR _ ih
  | impR _ ih | boxL _ ih | boxR _ ih => exact ih h
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Prepend a single formula to the antecedent via weakening. -/
def wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α) (d : Proof Γ Δ) :
    Proof (A ::ₘ Γ) Δ :=
  (Proof.w {A} 0 d).cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (Multiset.add_zero Δ)

/-- Prepend a single formula to the succedent via weakening. -/
def wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α) (d : Proof Γ Δ) :
    Proof Γ (A ::ₘ Δ) :=
  (Proof.w 0 {A} d).cast (Multiset.add_zero Γ) (by rw [Multiset.add_comm, Multiset.singleton_add])

theorem isCutFree_wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wConsLeft A).IsCutFree := by
  unfold wConsLeft; simpa only [isCutFree_cast, isCutFree_w] using h

theorem isCutFree_wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wConsRight A).IsCutFree := by
  unfold wConsRight; simpa only [isCutFree_cast, isCutFree_w] using h

theorem isLocallyAnalytic_wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wConsLeft A).IsLocallyAnalytic := by
  unfold wConsLeft; simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_w] using h

theorem isLocallyAnalytic_wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wConsRight A).IsLocallyAnalytic := by
  unfold wConsRight; simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_w] using h

theorem allNonAnalyticLt_wConsLeft {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wConsLeft A).AllNonAnalyticLt n := by
  unfold wConsLeft; simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h

theorem allNonAnalyticLt_wConsRight {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wConsRight A).AllNonAnalyticLt n := by
  unfold wConsRight; simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h

/-- Axiom expansion for `S5` (Section 4.1, line 1197): `A ⇒ A` is derivable cut-free. -/
def genAxiom : (A : Formula α) → Proof {A} {A}
  | .atom p => Proof.init p
  | .top =>
    (Proof.w {.top} 0 Proof.topR).cast (Multiset.zero_add _) (Multiset.add_zero _)
  | .bot =>
    (Proof.w 0 {.bot} Proof.botL).cast (Multiset.add_zero _) (Multiset.zero_add _)
  | .neg A =>
    Proof.negL ((Proof.negR (genAxiom A)).cast rfl (Multiset.cons_swap (.neg A) A 0))
  | .and A B =>
    Proof.andL (Proof.andR
      ((genAxiom A).wConsLeft B |>.cast (Multiset.cons_swap B A 0) rfl)
      ((genAxiom B).wConsLeft A))
  | .or A B =>
    Proof.orR (Proof.orL
      ((genAxiom A).wConsRight B |>.cast rfl (Multiset.cons_swap B A 0))
      ((genAxiom B).wConsRight A))
  | .imp A B =>
    Proof.impR ((Proof.impL
      ((genAxiom A).wConsRight B |>.cast rfl (Multiset.cons_swap B A 0))
      ((genAxiom B).wConsLeft A |>.cast (Multiset.cons_swap A B 0) rfl)).cast
      (Multiset.cons_swap (.imp A B) A 0) rfl)
  | .box A =>
    (Proof.boxR (Γ := {A}) (Θ := 0) (A := A)
      ((Proof.boxL (genAxiom A)).cast
        (show {Formula.box A} = ({A} : Multiset (Formula α)).map Formula.box by
          simp only [Multiset.map_singleton])
        (show {A} = A ::ₘ (0 : Multiset (Formula α)).map Formula.box by
          simp only [Multiset.map_zero, Multiset.cons_zero]))).cast
      (show ({A} : Multiset (Formula α)).map Formula.box = {Formula.box A} by
        simp only [Multiset.map_singleton])
      (show Formula.box A ::ₘ (0 : Multiset (Formula α)).map Formula.box = {Formula.box A} by
        simp only [Multiset.map_zero, Multiset.cons_zero])

/-- `S5.Proof.genAxiom A` is cut-free. -/
theorem genAxiom_isCutFree (A : Formula α) : (genAxiom A).IsCutFree := by
  induction A with
  | atom _ => exact isCutFree_init _
  | top => simp only [genAxiom, isCutFree_cast, isCutFree_w, isCutFree_topR]
  | bot => simp only [genAxiom, isCutFree_cast, isCutFree_w, isCutFree_botL]
  | neg _ ih => simp only [genAxiom, isCutFree_negL, isCutFree_negR, isCutFree_cast]; exact ih
  | and _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_andL, isCutFree_andR, isCutFree_cast]
    exact ⟨isCutFree_wConsLeft _ ihA, isCutFree_wConsLeft _ ihB⟩
  | or _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_orR, isCutFree_orL, isCutFree_cast]
    exact ⟨isCutFree_wConsRight _ ihA, isCutFree_wConsRight _ ihB⟩
  | imp _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_impR, isCutFree_cast, isCutFree_impL]
    exact ⟨isCutFree_wConsRight _ ihA, isCutFree_wConsLeft _ ihB⟩
  | box _ ih =>
    rw [genAxiom, isCutFree_cast, isCutFree_boxR, isCutFree_cast, isCutFree_boxL]; exact ih

/-- Any `S5` sequent sharing a common formula `A ∈ Γ` and `A ∈ Δ` has a cut-free proof. -/
theorem exists_cutFree_of_mem_both {A : Formula α} {Γ Δ : Multiset (Formula α)}
    (hΓ : A ∈ Γ) (hΔ : A ∈ Δ) : ∃ d : Proof Γ Δ, d.IsCutFree := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hΓ
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hΔ
  refine ⟨(Proof.w Γ' Δ' (genAxiom A)).cast
    (Multiset.singleton_add A Γ') (Multiset.singleton_add A Δ'), ?_⟩
  rw [isCutFree_cast, isCutFree_w]
  exact genAxiom_isCutFree A

/-- Contract any multiset `M` whose elements all occur in `N` out of `M + N ⇒ Δ`. -/
theorem exists_contrSubsetLeft {n : ℕ} {M N Δ : Multiset (Formula α)}
    (hsub : ∀ F ∈ M, F ∈ N) (d : Proof (M + N) Δ) (hd : d.AllNonAnalyticLt n) :
    ∃ d' : Proof N Δ, d'.AllNonAnalyticLt n := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨d.cast (Multiset.zero_add N) rfl, (allNonAnalyticLt_cast _ _ d).mpr hd⟩
  | cons F M' ih =>
    obtain ⟨N', hN'⟩ := Multiset.exists_cons_of_mem (hsub F (Multiset.mem_cons_self F M'))
    have hcast₁ : F ::ₘ M' + N = (M' + N') + {F} + {F} := by
      rw [hN', Multiset.cons_add, Multiset.add_cons, ← Multiset.singleton_add F,
        ← Multiset.singleton_add F, Multiset.add_comm {F} (M' + N'),
        Multiset.add_comm {F} ((M' + N') + {F}), Multiset.add_assoc]
    have hcast₂ : (M' + N') + {F} = M' + N := by
      rw [hN', Multiset.add_comm (M' + N') {F}, Multiset.singleton_add, Multiset.add_cons]
    let d1 : Proof (M' + N) Δ :=
      (Proof.contr (Γ := M' + N') (Φ := {F}) (Δ := 0) (Ψ := Δ)
        (d.cast hcast₁ (show Δ = 0 + 0 + Δ by simp only [Multiset.zero_add]))).cast
        hcast₂ (Multiset.zero_add Δ)
    have hd1 : d1.AllNonAnalyticLt n := by
      dsimp only [d1]
      rw [allNonAnalyticLt_cast, allNonAnalyticLt_contr, allNonAnalyticLt_cast]; exact hd
    exact ih (fun G hG ↦ hsub G (Multiset.mem_cons_of_mem hG)) d1 hd1

/-- Contract any multiset `M` whose elements all occur in `N` out of `Γ ⇒ A ::ₘ (M + N)`. -/
theorem exists_contrSubsetRightCons {n : ℕ} {Γ M N : Multiset (Formula α)} {A : Formula α}
    (hsub : ∀ F ∈ M, F ∈ N) (d : Proof Γ (A ::ₘ (M + N))) (hd : d.AllNonAnalyticLt n) :
    ∃ d' : Proof Γ (A ::ₘ N), d'.AllNonAnalyticLt n := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨d.cast rfl (by rw [Multiset.zero_add]), (allNonAnalyticLt_cast _ _ d).mpr hd⟩
  | cons F M' ih =>
    obtain ⟨N', hN'⟩ := Multiset.exists_cons_of_mem (hsub F (Multiset.mem_cons_self F M'))
    have hcast₁ : A ::ₘ (F ::ₘ M' + N) = {F} + {F} + (A ::ₘ (M' + N')) := by
      rw [hN', Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_swap A F, Multiset.cons_swap A F,
        ← Multiset.singleton_add F, ← Multiset.singleton_add F, Multiset.add_assoc]
    have hcast₂ : {F} + (A ::ₘ (M' + N')) = A ::ₘ (M' + N) := by
      rw [hN', Multiset.singleton_add, Multiset.cons_swap F A, Multiset.add_cons]
    let d1 : Proof Γ (A ::ₘ (M' + N)) :=
      (Proof.contr (Γ := Γ) (Φ := 0) (Δ := {F}) (Ψ := A ::ₘ (M' + N'))
        (d.cast (show Γ = Γ + 0 + 0 by simp only [Multiset.add_zero]) hcast₁)).cast
        (Multiset.add_zero Γ) hcast₂
    have hd1 : d1.AllNonAnalyticLt n := by
      dsimp only [d1]
      rw [allNonAnalyticLt_cast, allNonAnalyticLt_contr, allNonAnalyticLt_cast]; exact hd
    exact ih (fun G hG ↦ hsub G (Multiset.mem_cons_of_mem hG)) d1 hd1

/-- Atomic substitution on `S5` proofs. -/
def substAtom [DecidableEq α] (p : α) (x : Formula α)
    {Γ Δ : Multiset (Formula α)} :
    Proof Γ Δ →
      Proof (Γ.map (fun F : Formula α ↦ F.substAtom p x))
        (Δ.map (fun F : Formula α ↦ F.substAtom p x))
  | .init q =>
    (genAxiom ((Formula.atom q).substAtom p x)).cast
      (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) (.atom q)).symm
      (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) (.atom q)).symm
  | .cut A d₁ d₂ =>
    Proof.cut (A.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A _))
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A _) rfl)
  | .w Φ Ψ d =>
    (Proof.w (Φ.map (fun F : Formula α ↦ F.substAtom p x))
      (Ψ.map (fun F : Formula α ↦ F.substAtom p x))
      (d.substAtom p x)).cast
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
  | .contr (Γ := Γ') (Φ := Φ') (Δ := Δ') (Ψ := Ψ') d =>
    (Proof.contr
      (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Φ := Φ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Ψ := Ψ'.map (fun F : Formula α ↦ F.substAtom p x))
      ((d.substAtom p x).cast
        (by simp only [Multiset.map_add]) (by simp only [Multiset.map_add]))).cast
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
  | .topR =>
    Proof.topR.cast (Multiset.map_zero (fun F : Formula α ↦ F.substAtom p x)).symm
      (show {Formula.top} = ({Formula.top} : Multiset (Formula α)).map
          (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_top])
  | .botL =>
    Proof.botL.cast
      (show {Formula.bot} = ({Formula.bot} : Multiset (Formula α)).map
          (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_bot])
      (Multiset.map_zero (fun F : Formula α ↦ F.substAtom p x)).symm
  | .negL (Γ := Γ') (Δ := Δ') (A := A) d =>
    (Proof.negL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x)) (A := A.substAtom p x)
      ((d.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))).cast
      (show (A.substAtom p x).neg ::ₘ Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.neg ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_neg])
      rfl
  | .negR (Γ := Γ') (Δ := Δ') (A := A) d =>
    (Proof.negR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x)) (A := A.substAtom p x)
      ((d.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ') rfl)).cast
      rfl
      (show (A.substAtom p x).neg ::ₘ Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.neg ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_neg])
  | .andL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.andL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast (by simp only [Multiset.map_cons]) rfl)).cast
      (show (A.substAtom p x).and (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.and B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_and])
      rfl
  | .andR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.andR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))
      ((d₂.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Δ'))).cast
      rfl
      (show (A.substAtom p x).and (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.and B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_and])
  | .orL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.orL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ') rfl)
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Γ') rfl)).cast
      (show (A.substAtom p x).or (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.or B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_or])
      rfl
  | .orR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.orR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast rfl (by simp only [Multiset.map_cons]))).cast
      rfl
      (show (A.substAtom p x).or (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.or B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_or])
  | .impL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.impL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Γ') rfl)).cast
      (show (A.substAtom p x).imp (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.imp B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_imp])
      rfl
  | .impR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.impR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ')
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Δ'))).cast
      rfl
      (show (A.substAtom p x).imp (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.imp B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_imp])
  | .boxL (Γ := Γ') (Δ := Δ') (A := A) d =>
    (Proof.boxL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x)) (A := A.substAtom p x)
      ((d.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ') rfl)).cast
      (show (A.substAtom p x).box ::ₘ Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.box ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_box])
      rfl
  | .boxR (Γ := Γ') (Θ := Θ') (A := A) d =>
    (Proof.boxR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Θ := Θ'.map (fun F : Formula α ↦ F.substAtom p x)) (A := A.substAtom p x)
      ((d.substAtom p x).cast
        (by simp only [Multiset.map_map, Function.comp_def, Formula.substAtom_box])
        (by simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def,
          Formula.substAtom_box]))).cast
      (show (Γ'.map (fun F : Formula α ↦ F.substAtom p x)).map Formula.box =
          (Γ'.map Formula.box).map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_map, Function.comp_def, Formula.substAtom_box])
      (show (A.substAtom p x).box ::ₘ
          (Θ'.map (fun F : Formula α ↦ F.substAtom p x)).map Formula.box =
          (A.box ::ₘ Θ'.map Formula.box).map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def,
          Formula.substAtom_box])

/-- Atomic substitution preserves local analyticity in `S5`. -/
theorem isLocallyAnalytic_substAtom [DecidableEq α] (p : α) (x : Formula α)
    {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ} (hla : d.IsLocallyAnalytic) :
    (d.substAtom p x).IsLocallyAnalytic := by
  induction d with
  | init q =>
    rw [substAtom, isLocallyAnalytic_cast]
    exact (genAxiom_isCutFree _).isLocallyAnalytic
  | cut A _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    rw [substAtom, isLocallyAnalytic_cut_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · exact Or.inl ⟨B.substAtom p x, Multiset.mem_map_of_mem _ hB, hAB.substAtom p x⟩
      · exact Or.inr ⟨B.substAtom p x, Multiset.mem_map_of_mem _ hB, hAB.substAtom p x⟩
    · simpa only [isLocallyAnalytic_cast] using ih₁ hla₁
    · simpa only [isLocallyAnalytic_cast] using ih₂ hla₂
  | w _ _ _ ih =>
    rw [isLocallyAnalytic_w] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_w] using ih hla
  | contr _ ih =>
    rw [isLocallyAnalytic_contr] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_contr] using ih hla
  | topR => simp only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_topR]
  | botL => simp only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_botL]
  | negL _ ih =>
    rw [isLocallyAnalytic_negL] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_negL] using ih hla
  | negR _ ih =>
    rw [isLocallyAnalytic_negR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_negR] using ih hla
  | andL _ ih =>
    rw [isLocallyAnalytic_andL] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_andL] using ih hla
  | orR _ ih =>
    rw [isLocallyAnalytic_orR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_orR] using ih hla
  | impR _ ih =>
    rw [isLocallyAnalytic_impR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_impR] using ih hla
  | boxL _ ih =>
    rw [isLocallyAnalytic_boxL] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_boxL] using ih hla
  | boxR _ ih =>
    rw [isLocallyAnalytic_boxR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_boxR] using ih hla
  | andR _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_andR] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_andR]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩
  | orL _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_orL] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_orL]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩
  | impL _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_impL] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_impL]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩

/-- Predicate stating that every formula occurring in any sequent of `d` is a subformula of `s`. -/
def AllFormulasSubformulaOf (s : Sequent α) {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init p => s.HasSubformula (.atom p)
  | .cut (Γ := Γ) (Δ := Δ) _ d₁ d₂ =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d₁.AllFormulasSubformulaOf s ∧ d₂.AllFormulasSubformulaOf s
  | .w (Γ := Γ) (Δ := Δ) Φ Ψ d =>
      (∀ F ∈ Γ + Φ, s.HasSubformula F) ∧ (∀ F ∈ Δ + Ψ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .contr (Γ := Γ) (Φ := Φ) (Δ := Δ) (Ψ := Ψ) d =>
      (∀ F ∈ Γ + Φ, s.HasSubformula F) ∧ (∀ F ∈ Δ + Ψ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .topR => s.HasSubformula .top
  | .botL => s.HasSubformula .bot
  | .negL (Γ := Γ) (Δ := Δ) (A := A) d =>
      (∀ F ∈ Formula.neg A ::ₘ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .negR (Γ := Γ) (Δ := Δ) (A := A) d =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Formula.neg A ::ₘ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .andL (Γ := Γ) (Δ := Δ) (A := A) (B := B) d =>
      (∀ F ∈ Formula.and A B ::ₘ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .andR (Γ := Γ) (Δ := Δ) (A := A) (B := B) d₁ d₂ =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Formula.and A B ::ₘ Δ, s.HasSubformula F) ∧
        d₁.AllFormulasSubformulaOf s ∧ d₂.AllFormulasSubformulaOf s
  | .orL (Γ := Γ) (Δ := Δ) (A := A) (B := B) d₁ d₂ =>
      (∀ F ∈ Formula.or A B ::ₘ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d₁.AllFormulasSubformulaOf s ∧ d₂.AllFormulasSubformulaOf s
  | .orR (Γ := Γ) (Δ := Δ) (A := A) (B := B) d =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Formula.or A B ::ₘ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .impL (Γ := Γ) (Δ := Δ) (A := A) (B := B) d₁ d₂ =>
      (∀ F ∈ Formula.imp A B ::ₘ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d₁.AllFormulasSubformulaOf s ∧ d₂.AllFormulasSubformulaOf s
  | .impR (Γ := Γ) (Δ := Δ) (A := A) (B := B) d =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Formula.imp A B ::ₘ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .boxL (Γ := Γ) (Δ := Δ) (A := A) d =>
      (∀ F ∈ Formula.box A ::ₘ Γ, s.HasSubformula F) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .boxR (Γ := Γ) (Θ := Θ) (A := A) d =>
      (∀ F ∈ Γ.map Formula.box, s.HasSubformula F) ∧
        (∀ F ∈ Formula.box A ::ₘ Θ.map Formula.box, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s

/-- A proof `d : S5.Proof Γ Δ` has the *subformula property* if every formula occurring in `d` is
a subformula of `Γ ⇒ Δ`. -/
def HasSubformulaProperty {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) : Prop :=
  d.AllFormulasSubformulaOf ⟨Γ, Δ⟩

/-- Every locally analytic `S5`-proof whose endsequent formulas are subformulas of `s` contains
only subformulas of `s`. -/
theorem allFormulasSubformulaOf_of_isLocallyAnalytic {s : Sequent α}
    {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (hla : d.IsLocallyAnalytic)
    (hΓ : ∀ F ∈ Γ, s.HasSubformula F) (hΔ : ∀ F ∈ Δ, s.HasSubformula F) :
    d.AllFormulasSubformulaOf s := by
  induction d with
  | init p => exact hΓ (.atom p) (Multiset.mem_singleton_self _)
  | cut A _ _ ih₁ ih₂ =>
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    have hAs : s.HasSubformula A := by
      rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · exact (hΓ B hB).trans hAB
      · exact (hΔ B hB).trans hAB
    refine ⟨hΓ, hΔ, ih₁ hla₁ hΓ ?_, ih₂ hla₂ ?_ hΔ⟩
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hAs
      · exact hΔ F hF'
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hAs
      · exact hΓ F hF'
  | w _ _ _ ih =>
    exact ⟨hΓ, hΔ, ih hla (fun F hF ↦ hΓ F (Multiset.mem_add.mpr (Or.inl hF)))
      (fun F hF ↦ hΔ F (Multiset.mem_add.mpr (Or.inl hF)))⟩
  | contr _ ih =>
    refine ⟨hΓ, hΔ, ih hla ?_ ?_⟩
    · intro F hF; rcases Multiset.mem_add.mp hF with h12 | h2
      · exact hΓ F h12
      · exact hΓ F (Multiset.mem_add.mpr (Or.inr h2))
    · intro F hF; rcases Multiset.mem_add.mp hF with h12 | h3
      · rcases Multiset.mem_add.mp h12 with h1 | h1
        · exact hΔ F (Multiset.mem_add.mpr (Or.inl h1))
        · exact hΔ F (Multiset.mem_add.mpr (Or.inl h1))
      · exact hΔ F (Multiset.mem_add.mpr (Or.inr h3))
  | topR => exact hΔ .top (Multiset.mem_singleton_self _)
  | botL => exact hΓ .bot (Multiset.mem_singleton_self _)
  | @negL Γ' Δ' A _ ih =>
    have hneg := hΓ (.neg A) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) ?_⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hneg.trans (.neg (.refl _))
    · exact hΔ F hF'
  | @negR Γ' Δ' A _ ih =>
    have hneg := hΔ (.neg A) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla ?_ (fun F hF ↦ hΔ F (Multiset.mem_cons_of_mem hF))⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hneg.trans (.neg (.refl _))
    · exact hΓ F hF'
  | @andL Γ' Δ' A B _ ih =>
    have hand := hΓ (.and A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla ?_ hΔ⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hand.trans (.andLeft (.refl _))
    · rcases Multiset.mem_cons.mp hF' with rfl | hF''
      · exact hand.trans (.andRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF'')
  | @andR Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hand := hΔ (.and A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 hΓ ?_, ih₂ hla.2 hΓ ?_⟩
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.trans (.andLeft (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.trans (.andRight (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
  | @orL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hor := hΓ (.or A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 ?_ hΔ, ih₂ hla.2 ?_ hΔ⟩
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hor.trans (.orLeft (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hor.trans (.orRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
  | @orR Γ' Δ' A B _ ih =>
    have hor := hΔ (.or A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla hΓ ?_⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hor.trans (.orLeft (.refl _))
    · rcases Multiset.mem_cons.mp hF' with rfl | hF''
      · exact hor.trans (.orRight (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF'')
  | @impL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have himp := hΓ (.imp A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) ?_,
      ih₂ hla.2 ?_ hΔ⟩
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impLeft (.refl _))
      · exact hΔ F hF'
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
  | @impR Γ' Δ' A B _ ih =>
    have himp := hΔ (.imp A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla ?_ ?_⟩
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impLeft (.refl _))
      · exact hΓ F hF'
    · intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impRight (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
  | @boxL Γ' Δ' A _ ih =>
    have hbox := hΓ (.box A) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla ?_ hΔ⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hbox.trans (.box (.refl _))
    · exact hΓ F (Multiset.mem_cons_of_mem hF')
  | @boxR Γ' Θ' A _ ih =>
    have hbox := hΔ (.box A) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla hΓ ?_⟩
    intro F hF; rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hbox.trans (.box (.refl _))
    · exact hΔ F (Multiset.mem_cons_of_mem hF')

/-- Every locally analytic `S5`-proof has the subformula property. -/
theorem hasSubformulaProperty_of_isLocallyAnalytic {Γ Δ : Multiset (Formula α)}
    {d : Proof Γ Δ} (hla : d.IsLocallyAnalytic) : d.HasSubformulaProperty :=
  d.allFormulasSubformulaOf_of_isLocallyAnalytic hla
    (fun _ h ↦ Sequent.hasSubformula_of_mem_lhs h)
    (fun _ h ↦ Sequent.hasSubformula_of_mem_rhs h)

end Proof

/-- `S5` has the analytic cut property if every provable sequent has a locally analytic proof. -/
def HasAnalyticCutProperty (α : Type u) : Prop :=
  ∀ s : Sequent α, Provable s → ∃ d : Proof s.lhs s.rhs, d.IsLocallyAnalytic

/-- Characterization of `S5.HasAnalyticCutProperty`. -/
theorem hasAnalyticCutProperty_iff :
    HasAnalyticCutProperty α ↔
      ∀ s : Sequent α, Provable s → ∃ d : Proof s.lhs s.rhs, d.IsLocallyAnalytic := Iff.rfl

section BoxCompatibility

/-- All non-initial rule instances of `S5`. -/
inductive NonInitRuleInstance (α : Type u) : Type u
  /-- Instance of `cut`. -/
  | cut (Γ Δ : Multiset (Formula α)) (A : Formula α)
  /-- Instance of `w`. -/
  | w (Γ Δ Φ Ψ : Multiset (Formula α))
  /-- Instance of `contr`. -/
  | contr (Γ Φ Δ Ψ : Multiset (Formula α))
  /-- Instance of `¬_L`. -/
  | negL (Γ Δ : Multiset (Formula α)) (A : Formula α)
  /-- Instance of `¬_R`. -/
  | negR (Γ Δ : Multiset (Formula α)) (A : Formula α)
  /-- Instance of `∧_L`. -/
  | andL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∧_R`. -/
  | andR (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∨_L`. -/
  | orL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∨_R`. -/
  | orR (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `⊃_L`. -/
  | impL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `⊃_R`. -/
  | impR (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `T` (`□_L`). -/
  | boxL (Γ Δ : Multiset (Formula α)) (A : Formula α)
  /-- Instance of `5` (`□_R`). -/
  | boxR (Γ Θ : Multiset (Formula α)) (A : Formula α)

namespace NonInitRuleInstance

/-- Antecedent context of a non-initial `S5` rule instance. -/
@[expose]
def antContext : NonInitRuleInstance α → Multiset (Formula α)
  | .cut Γ _ _ | .w Γ _ _ _ | .contr Γ _ _ _ | .negL Γ _ _ | .negR Γ _ _
  | .andL Γ _ _ _ | .andR Γ _ _ _ | .orL Γ _ _ _ | .orR Γ _ _ _
  | .impL Γ _ _ _ | .impR Γ _ _ _ | .boxL Γ _ _ => Γ
  | .boxR Γ _ _ => Γ.map Formula.box

/-- Succedent context of a non-initial `S5` rule instance. -/
@[expose]
def sucContext : NonInitRuleInstance α → Multiset (Formula α)
  | .cut _ Δ _ | .w _ Δ _ _ | .contr _ _ _ Δ | .negL _ Δ _ | .negR _ Δ _
  | .andL _ Δ _ _ | .andR _ Δ _ _ | .orL _ Δ _ _ | .orR _ Δ _ _
  | .impL _ Δ _ _ | .impR _ Δ _ _ | .boxL _ Δ _ => Δ
  | .boxR _ Θ _ => Θ.map Formula.box

/-- Convert an `S5` non-initial rule instance into a generic `RuleInstance`. -/
def toRuleInstance : NonInitRuleInstance α → RuleInstance (Formula α)
  | .cut Γ Δ A => ⟨[(Γ, A ::ₘ Δ), (A ::ₘ Γ, Δ)], (Γ, Δ)⟩
  | .w Γ Δ Φ Ψ => ⟨[(Γ, Δ)], (Γ + Φ, Δ + Ψ)⟩
  | .contr Γ Φ Δ Ψ => ⟨[(Γ + Φ + Φ, Δ + Δ + Ψ)], (Γ + Φ, Δ + Ψ)⟩
  | .negL Γ Δ A => ⟨[(Γ, A ::ₘ Δ)], (.neg A ::ₘ Γ, Δ)⟩
  | .negR Γ Δ A => ⟨[(A ::ₘ Γ, Δ)], (Γ, .neg A ::ₘ Δ)⟩
  | .andL Γ Δ A B => ⟨[(A ::ₘ B ::ₘ Γ, Δ)], (.and A B ::ₘ Γ, Δ)⟩
  | .andR Γ Δ A B => ⟨[(Γ, A ::ₘ Δ), (Γ, B ::ₘ Δ)], (Γ, .and A B ::ₘ Δ)⟩
  | .orL Γ Δ A B => ⟨[(A ::ₘ Γ, Δ), (B ::ₘ Γ, Δ)], (.or A B ::ₘ Γ, Δ)⟩
  | .orR Γ Δ A B => ⟨[(Γ, A ::ₘ B ::ₘ Δ)], (Γ, .or A B ::ₘ Δ)⟩
  | .impL Γ Δ A B => ⟨[(Γ, A ::ₘ Δ), (B ::ₘ Γ, Δ)], (.imp A B ::ₘ Γ, Δ)⟩
  | .impR Γ Δ A B => ⟨[(A ::ₘ Γ, B ::ₘ Δ)], (Γ, .imp A B ::ₘ Δ)⟩
  | .boxL Γ Δ A => ⟨[(A ::ₘ Γ, Δ)], (.box A ::ₘ Γ, Δ)⟩
  | .boxR Γ Θ A => ⟨[(Γ.map Formula.box, A ::ₘ Θ.map Formula.box)],
      (Γ.map Formula.box, .box A ::ₘ Θ.map Formula.box)⟩

end NonInitRuleInstance

/-- Validity of a non-initial `S5` rule instance. -/
def IsValidNonInitRule (ri : RuleInstance (Formula α)) : Prop :=
  ∃ r : NonInitRuleInstance α, r.toRuleInstance = ri

/-- Context multisets `(X, Y)` permitted in rule `5` (`□_R`): both `X` and `Y` consist solely of
boxed formulas (`AllBox X ∧ AllBox Y`). -/
def PermittedBoxRCtx (X Y : Multiset (Formula α)) : Prop :=
  Formula.AllBox X ∧ Formula.AllBox Y

/-- Appending any pair `(X, Y)` of multisets of boxed formulas to any non-initial rule instance of
`S5` yields a valid non-initial rule instance of `S5` (Section 4.1, lines 1203–1205). -/
theorem appendBoxed_valid {X Y : Multiset (Formula α)}
    (hX : Formula.AllBox X) (hY : Formula.AllBox Y) (r : NonInitRuleInstance α) :
    IsValidNonInitRule ((r.toRuleInstance).appendContext X Y) := by
  cases r with
  | cut Γ Δ A =>
    refine ⟨.cut (Γ + X) (Δ + Y) A, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | w Γ Δ Φ Ψ =>
    refine ⟨.w (Γ + X) (Δ + Y) Φ Ψ, RuleInstance.ext ?_ ?_⟩
    · simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        List.map_cons, List.map_nil]
    · simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_conclusion,
        Prod.mk.injEq]
      exact ⟨by rw [Multiset.add_assoc, Multiset.add_comm X Φ, ← Multiset.add_assoc],
        by rw [Multiset.add_assoc, Multiset.add_comm Y Ψ, ← Multiset.add_assoc]⟩
  | contr Γ Φ Δ Ψ =>
    refine ⟨.contr (Γ + X) Φ Δ (Ψ + Y), RuleInstance.ext ?_ ?_⟩
    · simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, Multiset.add_assoc]
      rw [Multiset.add_comm X (Φ + Φ), Multiset.add_assoc]
    · simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_conclusion,
        Prod.mk.injEq, Multiset.add_assoc, and_true]
      rw [Multiset.add_comm X Φ]
  | negL Γ Δ A =>
    refine ⟨.negL (Γ + X) (Δ + Y) A, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | negR Γ Δ A =>
    refine ⟨.negR (Γ + X) (Δ + Y) A, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | andL Γ Δ A B =>
    refine ⟨.andL (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | andR Γ Δ A B =>
    refine ⟨.andR (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | orL Γ Δ A B =>
    refine ⟨.orL (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | orR Γ Δ A B =>
    refine ⟨.orR (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | impL Γ Δ A B =>
    refine ⟨.impL (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | impR Γ Δ A B =>
    refine ⟨.impR (Γ + X) (Δ + Y) A B, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | boxL Γ Δ A =>
    refine ⟨.boxL (Γ + X) (Δ + Y) A, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.cons_add]
  | boxR Γ Θ A =>
    obtain ⟨X₀, rfl⟩ := Formula.allBox_iff_exists_map.mp hX
    obtain ⟨Y₀, rfl⟩ := Formula.allBox_iff_exists_map.mp hY
    refine ⟨.boxR (Γ + X₀) (Θ + Y₀) A, RuleInstance.ext ?_ ?_⟩ <;>
      simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext_premises,
        RuleInstance.appendContext_conclusion, List.map_cons, List.map_nil, Multiset.map_add,
        Multiset.cons_add]

/-- **Section 4 Example & Section 4.1 (lines 1163 & 1203–1205)**: `□` is right-compatible in
`S5`. -/
theorem box_rightCompatible :
    IsRightCompatible (Form := Formula α) (R := NonInitRuleInstance α)
      PermittedBoxRCtx
      (fun r ↦ r.antContext ≠ 0) (fun r ↦ r.sucContext ≠ 0)
      NonInitRuleInstance.toRuleInstance IsValidNonInitRule := by
  rw [isRightCompatible_iff]
  intro X Y ⟨hX, hY⟩
  exact ⟨fun r _ ↦ appendBoxed_valid hX hY r, fun r _ ↦ appendBoxed_valid hY hX r⟩

end BoxCompatibility

end S5

end Papers.arxiv_2203_01600
