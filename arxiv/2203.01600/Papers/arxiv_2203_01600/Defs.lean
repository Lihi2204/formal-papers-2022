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

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.Replicate

/-!
# Bi-Intuitionistic Logic Sequent Calculus (`BiInt`): Definitions and Core API

This module formalizes the syntax of bi-intuitionistic propositional logic, subformulas,
formula duality, multisets-based sequents, the additive sequent calculus `BiInt`
(Figure 1 of Ciabattoni, Lang, and Ramanayake, `arXiv:2203.01600`), and the predicates for
cut-free proofs, analytic cuts, locally analytic proofs, the analytic cut property, and
the subformula property (Definitions in Section 3, `def-anal`).

## Main definitions

* `Papers.arxiv_2203_01600.Formula`: formulas of bi-intuitionistic logic over a type of
  atomic propositions `α`, with logical constants `⊤`, `⊥` distinct from atoms, and
  connectives `∧`, `∨`, `⊃`, `≺`.
* `Papers.arxiv_2203_01600.Formula.IsSubformula`, `Formula.IsProperSubformula`: subformula
  and proper subformula relations.
* `Papers.arxiv_2203_01600.Formula.dual`: the involution `(-)^♯` exchanging `(⊤, ⊥)`,
  `(∧, ∨)`, and `(⊃, ≺)` while inverting argument order on `(⊃, ≺)`.
* `Papers.arxiv_2203_01600.Sequent`: two-sided sequent `Γ ⇒ Δ` of formula multisets.
* `Papers.arxiv_2203_01600.BiInt.Proof`: proof trees in the sequent calculus `BiInt`.
* `Papers.arxiv_2203_01600.BiInt.IsAnalyticCut`, `BiInt.Proof.IsLocallyAnalytic`,
  `BiInt.HasAnalyticCutProperty`, `BiInt.Proof.HasSubformulaProperty`.
-/

public section

namespace Papers.arxiv_2203_01600

universe u

/-- Formulas of bi-intuitionistic propositional logic over a type `α` of atomic propositions.
Logical constants `top` (`⊤`) and `bot` (`⊥`) are distinct from atomic propositions (`atom p`). -/
inductive Formula (α : Type u) : Type u
  /-- An atomic proposition `p`. -/
  | atom (p : α) : Formula α
  /-- Logical truth `⊤`. -/
  | top : Formula α
  /-- Logical falsehood `⊥`. -/
  | bot : Formula α
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula α) : Formula α
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula α) : Formula α
  /-- Implication `A ⊃ B`. -/
  | imp (A B : Formula α) : Formula α
  /-- Coimplication (subtraction) `A ≺ B`. -/
  | coimp (A B : Formula α) : Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α : Type u}

/-- The syntactic size (number of nodes in the syntax tree) of a formula. -/
@[expose]
def size : Formula α → ℕ
  | .atom _ => 1
  | .top => 1
  | .bot => 1
  | .and A B => A.size + B.size + 1
  | .or A B => A.size + B.size + 1
  | .imp A B => A.size + B.size + 1
  | .coimp A B => A.size + B.size + 1

@[simp] theorem size_atom (p : α) : (Formula.atom p).size = 1 := rfl
@[simp] theorem size_top : (Formula.top (α := α)).size = 1 := rfl
@[simp] theorem size_bot : (Formula.bot (α := α)).size = 1 := rfl
@[simp] theorem size_and (A B : Formula α) : (A.and B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_or (A B : Formula α) : (A.or B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_imp (A B : Formula α) : (A.imp B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_coimp (A B : Formula α) : (A.coimp B).size = A.size + B.size + 1 := rfl

/-- Every formula has strictly positive size. -/
theorem size_pos (A : Formula α) : 0 < A.size := by
  cases A <;> simp only [size_atom, size_top, size_bot, size_and, size_or, size_imp, size_coimp] <;>
    omega

/-- `IsSubformula A B` means that `A` occurs as a subformula of `B`. -/
inductive IsSubformula : Formula α → Formula α → Prop
  /-- Every formula is a subformula of itself. -/
  | refl (A : Formula α) : IsSubformula A A
  /-- Subformula of the left conjunct. -/
  | andLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.and B C)
  /-- Subformula of the right conjunct. -/
  | andRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.and B C)
  /-- Subformula of the left disjunct. -/
  | orLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.or B C)
  /-- Subformula of the right disjunct. -/
  | orRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.or B C)
  /-- Subformula of the antecedent of an implication. -/
  | impLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.imp B C)
  /-- Subformula of the succedent of an implication. -/
  | impRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.imp B C)
  /-- Subformula of the left argument of a coimplication. -/
  | coimpLeft {A B C : Formula α} : IsSubformula A B → IsSubformula A (.coimp B C)
  /-- Subformula of the right argument of a coimplication. -/
  | coimpRight {A B C : Formula α} : IsSubformula A C → IsSubformula A (.coimp B C)

/-- `IsProperSubformula A B` means `A` is a subformula of `B` distinct from `B`. -/
def IsProperSubformula (A B : Formula α) : Prop :=
  IsSubformula A B ∧ A ≠ B

/-- Characterization of `IsProperSubformula`. -/
theorem isProperSubformula_iff {A B : Formula α} :
    IsProperSubformula A B ↔ IsSubformula A B ∧ A ≠ B :=
  Iff.rfl

/-- Subformula relation is transitive. -/
theorem IsSubformula.trans {A B C : Formula α}
    (hAB : IsSubformula A B) (hBC : IsSubformula B C) : IsSubformula A C := by
  induction hBC with
  | refl => exact hAB
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | impLeft _ ih => exact .impLeft ih
  | impRight _ ih => exact .impRight ih
  | coimpLeft _ ih => exact .coimpLeft ih
  | coimpRight _ ih => exact .coimpRight ih

/-- Subformulas have size at most that of the containing formula. -/
theorem IsSubformula.size_le {A B : Formula α} (h : IsSubformula A B) : A.size ≤ B.size := by
  induction h with
  | refl => exact le_rfl
  | andLeft _ ih => simp only [size_and]; omega
  | andRight _ ih => simp only [size_and]; omega
  | orLeft _ ih => simp only [size_or]; omega
  | orRight _ ih => simp only [size_or]; omega
  | impLeft _ ih => simp only [size_imp]; omega
  | impRight _ ih => simp only [size_imp]; omega
  | coimpLeft _ ih => simp only [size_coimp]; omega
  | coimpRight _ ih => simp only [size_coimp]; omega

/-- Proper subformulas have strictly smaller size. -/
theorem IsProperSubformula.size_lt {A B : Formula α} (h : IsProperSubformula A B) :
    A.size < B.size := by
  rcases h with ⟨hsub, hne⟩
  cases hsub with
  | refl => exact (hne rfl).elim
  | andLeft h' => have := h'.size_le; simp only [size_and]; omega
  | andRight h' => have := h'.size_le; simp only [size_and]; omega
  | orLeft h' => have := h'.size_le; simp only [size_or]; omega
  | orRight h' => have := h'.size_le; simp only [size_or]; omega
  | impLeft h' => have := h'.size_le; simp only [size_imp]; omega
  | impRight h' => have := h'.size_le; simp only [size_imp]; omega
  | coimpLeft h' => have := h'.size_le; simp only [size_coimp]; omega
  | coimpRight h' => have := h'.size_le; simp only [size_coimp]; omega

/-- Subformula relation is antisymmetric. -/
theorem IsSubformula.antisymm {A B : Formula α}
    (hAB : IsSubformula A B) (hBA : IsSubformula B A) : A = B := by
  by_contra hne
  have h1 : A.size < B.size := IsProperSubformula.size_lt ⟨hAB, hne⟩
  have h2 : B.size ≤ A.size := hBA.size_le
  omega

/-- Subformulas of an atomic formula are only itself. -/
@[simp]
theorem isSubformula_atom_iff {A : Formula α} {p : α} :
    IsSubformula A (.atom p) ↔ A = .atom p := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl _

/-- Subformulas of `⊤` are only `⊤`. -/
@[simp]
theorem isSubformula_top_iff {A : Formula α} :
    IsSubformula A .top ↔ A = .top := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl _

/-- Subformulas of `⊥` are only `⊥`. -/
@[simp]
theorem isSubformula_bot_iff {A : Formula α} :
    IsSubformula A .bot ↔ A = .bot := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl _

/-- Predicate identifying atomic formulas and logical constants `⊤`, `⊥`. -/
def IsAtomOrConst : Formula α → Prop
  | .atom _ => True
  | .top => True
  | .bot => True
  | _ => False

/-- Every formula has an atomic formula or logical constant as a subformula. -/
theorem exists_atomOrConst_subformula (A : Formula α) :
    ∃ x : Formula α, IsAtomOrConst x ∧ IsSubformula x A := by
  induction A with
  | atom p => exact ⟨.atom p, trivial, .refl _⟩
  | top => exact ⟨.top, trivial, .refl _⟩
  | bot => exact ⟨.bot, trivial, .refl _⟩
  | and A B ihA _ =>
    rcases ihA with ⟨x, hx, hsub⟩
    exact ⟨x, hx, .andLeft hsub⟩
  | or A B ihA _ =>
    rcases ihA with ⟨x, hx, hsub⟩
    exact ⟨x, hx, .orLeft hsub⟩
  | imp A B ihA _ =>
    rcases ihA with ⟨x, hx, hsub⟩
    exact ⟨x, hx, .impLeft hsub⟩
  | coimp A B ihA _ =>
    rcases ihA with ⟨x, hx, hsub⟩
    exact ⟨x, hx, .coimpLeft hsub⟩

/-- The duality translation `(-)^♯` from Section 3 (Remark): swaps `⊤ ↔ ⊥`, `∧ ↔ ∨`,
and sends `A ⊃ B` to `B^♯ ≺ A^♯` and `A ≺ B` to `B^♯ ⊃ A^♯`. -/
@[expose]
def dual : Formula α → Formula α
  | .atom p => .atom p
  | .top => .bot
  | .bot => .top
  | .and A B => .or A.dual B.dual
  | .or A B => .and A.dual B.dual
  | .imp A B => .coimp B.dual A.dual
  | .coimp A B => .imp B.dual A.dual

@[simp] theorem dual_atom (p : α) : (Formula.atom p).dual = .atom p := rfl
@[simp] theorem dual_top : (Formula.top (α := α)).dual = .bot := rfl
@[simp] theorem dual_bot : (Formula.bot (α := α)).dual = .top := rfl
@[simp] theorem dual_and (A B : Formula α) : (A.and B).dual = A.dual.or B.dual := rfl
@[simp] theorem dual_or (A B : Formula α) : (A.or B).dual = A.dual.and B.dual := rfl
@[simp] theorem dual_imp (A B : Formula α) : (A.imp B).dual = B.dual.coimp A.dual := rfl
@[simp] theorem dual_coimp (A B : Formula α) : (A.coimp B).dual = B.dual.imp A.dual := rfl

/-- Duality is an involution: `(A^♯)^♯ = A`. -/
@[simp]
theorem dual_dual (A : Formula α) : A.dual.dual = A := by
  induction A with
  | atom _ | top | bot => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB | coimp _ _ ihA ihB =>
    simp only [dual_and, dual_or, dual_imp, dual_coimp, ihA, ihB]

/-- Duality preserves formula size. -/
@[simp]
theorem size_dual (A : Formula α) : A.dual.size = A.size := by
  induction A with
  | atom _ | top | bot => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [dual_and, dual_or, size_and, size_or, ihA, ihB]
  | imp _ _ ihA ihB | coimp _ _ ihA ihB =>
    simp only [dual_imp, dual_coimp, size_imp, size_coimp, ihA, ihB]; omega

/-- Duality preserves the subformula relation. -/
theorem IsSubformula.dual {A B : Formula α} (h : IsSubformula A B) :
    IsSubformula A.dual B.dual := by
  induction h with
  | refl => exact .refl _
  | andLeft _ ih => exact .orLeft ih
  | andRight _ ih => exact .orRight ih
  | orLeft _ ih => exact .andLeft ih
  | orRight _ ih => exact .andRight ih
  | impLeft _ ih => exact .coimpRight ih
  | impRight _ ih => exact .coimpLeft ih
  | coimpLeft _ ih => exact .impRight ih
  | coimpRight _ ih => exact .impLeft ih

/-- `A^♯` is a subformula of `B^♯` iff `A` is a subformula of `B`. -/
theorem isSubformula_dual_iff {A B : Formula α} :
    IsSubformula A.dual B.dual ↔ IsSubformula A B :=
  ⟨fun h ↦ by simpa only [dual_dual] using h.dual, IsSubformula.dual⟩

/-- Substitute every occurrence of atomic proposition `p` in a formula by `x`. -/
@[expose]
def substAtom [DecidableEq α] : Formula α → α → Formula α → Formula α
  | .atom q, p, x => if q = p then x else .atom q
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .and A B, p, x => .and (A.substAtom p x) (B.substAtom p x)
  | .or A B, p, x => .or (A.substAtom p x) (B.substAtom p x)
  | .imp A B, p, x => .imp (A.substAtom p x) (B.substAtom p x)
  | .coimp A B, p, x => .coimp (A.substAtom p x) (B.substAtom p x)

@[simp]
theorem substAtom_atom_self [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.atom p).substAtom p x = x := by
  simp only [substAtom, ↓reduceIte]

@[simp]
theorem substAtom_top [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.top (α := α)).substAtom p x = .top := rfl

@[simp]
theorem substAtom_bot [DecidableEq α] (p : α) (x : Formula α) :
    (Formula.bot (α := α)).substAtom p x = .bot := rfl

@[simp]
theorem substAtom_and [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.and B).substAtom p x = (A.substAtom p x).and (B.substAtom p x) := rfl

@[simp]
theorem substAtom_or [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.or B).substAtom p x = (A.substAtom p x).or (B.substAtom p x) := rfl

@[simp]
theorem substAtom_imp [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.imp B).substAtom p x = (A.substAtom p x).imp (B.substAtom p x) := rfl

@[simp]
theorem substAtom_coimp [DecidableEq α] (p : α) (x A B : Formula α) :
    (A.coimp B).substAtom p x = (A.substAtom p x).coimp (B.substAtom p x) := rfl

/-- Atomic substitution preserves the subformula relation. -/
theorem IsSubformula.substAtom [DecidableEq α] {A B : Formula α} (p : α) (x : Formula α)
    (h : IsSubformula A B) : IsSubformula (A.substAtom p x) (B.substAtom p x) := by
  induction h with
  | refl => exact .refl _
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | impLeft _ ih => exact .impLeft ih
  | impRight _ ih => exact .impRight ih
  | coimpLeft _ ih => exact .coimpLeft ih
  | coimpRight _ ih => exact .coimpRight ih

/-- Substituting an atom that does not occur in `A` leaves `A` unchanged. -/
theorem substAtom_eq_self [DecidableEq α] {p : α} {x A : Formula α}
    (h : ¬ IsSubformula (.atom p) A) : A.substAtom p x = A := by
  induction A with
  | atom q =>
    simp only [substAtom]
    split_ifs with hq
    · subst hq; exact (h (.refl _)).elim
    · rfl
  | top => rfl
  | bot => rfl
  | and A B ihA ihB =>
    rw [substAtom_and, ihA (fun hA ↦ h (.andLeft hA)), ihB (fun hB ↦ h (.andRight hB))]
  | or A B ihA ihB =>
    rw [substAtom_or, ihA (fun hA ↦ h (.orLeft hA)), ihB (fun hB ↦ h (.orRight hB))]
  | imp A B ihA ihB =>
    rw [substAtom_imp, ihA (fun hA ↦ h (.impLeft hA)), ihB (fun hB ↦ h (.impRight hB))]
  | coimp A B ihA ihB =>
    rw [substAtom_coimp, ihA (fun hA ↦ h (.coimpLeft hA)), ihB (fun hB ↦ h (.coimpRight hB))]

end Formula

/-- A two-sided sequent `Γ ⇒ Δ` consisting of an antecedent multiset `lhs` and a succedent
multiset `rhs` of `BiInt` formulas. -/
@[ext]
structure Sequent (α : Type u) : Type u where
  /-- The antecedent multiset of formulas. -/
  lhs : Multiset (Formula α)
  /-- The succedent multiset of formulas. -/
  rhs : Multiset (Formula α)

namespace Sequent

variable {α : Type u}

/-- `HasSubformula s A` holds when `A` is a subformula of at least one formula appearing
in `s.lhs` or `s.rhs`. -/
def HasSubformula (s : Sequent α) (A : Formula α) : Prop :=
  (∃ B ∈ s.lhs, A.IsSubformula B) ∨ (∃ B ∈ s.rhs, A.IsSubformula B)

/-- Characterization of `Sequent.HasSubformula`. -/
theorem hasSubformula_iff {s : Sequent α} {A : Formula α} :
    s.HasSubformula A ↔ (∃ B ∈ s.lhs, A.IsSubformula B) ∨ (∃ B ∈ s.rhs, A.IsSubformula B) :=
  Iff.rfl

/-- Every formula occurring in the antecedent is a subformula of the sequent. -/
theorem hasSubformula_of_mem_lhs {s : Sequent α} {A : Formula α} (h : A ∈ s.lhs) :
    s.HasSubformula A :=
  Or.inl ⟨A, h, .refl A⟩

/-- Every formula occurring in the succedent is a subformula of the sequent. -/
theorem hasSubformula_of_mem_rhs {s : Sequent α} {A : Formula α} (h : A ∈ s.rhs) :
    s.HasSubformula A :=
  Or.inr ⟨A, h, .refl A⟩

/-- Subformulas of subformulas of a sequent are subformulas of the sequent. -/
theorem HasSubformula.trans {s : Sequent α} {A B : Formula α}
    (hAB : A.IsSubformula B) (hBs : s.HasSubformula B) : s.HasSubformula A := by
  rcases hBs with ⟨C, hC, hBC⟩ | ⟨C, hC, hBC⟩
  · exact Or.inl ⟨C, hC, hAB.trans hBC⟩
  · exact Or.inr ⟨C, hC, hAB.trans hBC⟩

/-- Weakening a sequent preserves `HasSubformula`. -/
theorem HasSubformula.mono {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} {A : Formula α}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : (Sequent.mk Γ₁ Δ₁).HasSubformula A) :
    (Sequent.mk Γ₂ Δ₂).HasSubformula A := by
  rcases h with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
  · exact Or.inl ⟨B, Multiset.mem_of_le hΓ hB, hAB⟩
  · exact Or.inr ⟨B, Multiset.mem_of_le hΔ hB, hAB⟩

/-- The dual sequent `(Γ ⇒ Δ)^♯ = Δ^♯ ⇒ Γ^♯`. -/
@[expose]
def dual (s : Sequent α) : Sequent α :=
  ⟨s.rhs.map Formula.dual, s.lhs.map Formula.dual⟩

@[simp]
theorem dual_dual (s : Sequent α) : s.dual.dual = s := by
  cases s with
  | mk lhs rhs =>
    simp only [dual, Multiset.map_map, Function.comp_def, Formula.dual_dual, Multiset.map_id']

/-- Duality preserves sequent subformulas. -/
theorem hasSubformula_dual_iff {s : Sequent α} {A : Formula α} :
    s.dual.HasSubformula A.dual ↔ s.HasSubformula A := by
  simp only [hasSubformula_iff, dual, Multiset.mem_map]
  constructor
  · rintro (⟨_, ⟨B, hB, rfl⟩, h⟩ | ⟨_, ⟨B, hB, rfl⟩, h⟩)
    · exact Or.inr ⟨B, hB, Formula.isSubformula_dual_iff.mp h⟩
    · exact Or.inl ⟨B, hB, Formula.isSubformula_dual_iff.mp h⟩
  · rintro (⟨B, hB, h⟩ | ⟨B, hB, h⟩)
    · exact Or.inr ⟨B.dual, ⟨B, hB, rfl⟩, h.dual⟩
    · exact Or.inl ⟨B.dual, ⟨B, hB, rfl⟩, h.dual⟩

end Sequent

namespace BiInt

variable {α : Type u}

/-- Proof trees in the additive sequent calculus `BiInt` (Figure 1 of `arXiv:2203.01600`).
Each constructor corresponds literally to a rule schema of `BiInt`. -/
inductive Proof : Multiset (Formula α) → Multiset (Formula α) → Type u
  /-- Atomic initial sequent `init`: `p ⇒ p` (`p` atomic). -/
  | init (p : α) : Proof {.atom p} {.atom p}
  /-- Additive `cut` rule: from `Γ ⇒ A, Δ` and `Γ, A ⇒ Δ` infer `Γ ⇒ Δ`. -/
  | cut {Γ Δ : Multiset (Formula α)} (A : Formula α) :
      Proof Γ (A ::ₘ Δ) → Proof (A ::ₘ Γ) Δ → Proof Γ Δ
  /-- Weakening `w`: from `Γ ⇒ Δ` infer `Γ, Φ ⇒ Δ, Ψ`. -/
  | w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α)) :
      Proof Γ Δ → Proof (Γ + Φ) (Δ + Ψ)
  /-- Contraction `contr`: from `Γ, Φ, Φ ⇒ Δ, Δ, Ψ` infer `Γ, Φ ⇒ Δ, Ψ`. -/
  | contr {Γ Φ Δ Ψ : Multiset (Formula α)} :
      Proof (Γ + Φ + Φ) (Δ + Δ + Ψ) → Proof (Γ + Φ) (Δ + Ψ)
  /-- Right truth initial sequent `⊤_R`: `⇒ ⊤`. -/
  | topR : Proof 0 {.top}
  /-- Left falsehood initial sequent `⊥_L`: `⊥ ⇒`. -/
  | botL : Proof {.bot} 0
  /-- Left conjunction `∧_L`: from `Γ, A, B ⇒ Δ` infer `Γ, A ∧ B ⇒ Δ`. -/
  | andL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ B ::ₘ Γ) Δ → Proof (.and A B ::ₘ Γ) Δ
  /-- Right conjunction `∧_R`: from `Γ ⇒ A, Δ` and `Γ ⇒ B, Δ` infer `Γ ⇒ A ∧ B, Δ`. -/
  | andR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof Γ (B ::ₘ Δ) → Proof Γ (.and A B ::ₘ Δ)
  /-- Left disjunction `∨_L`: from `Γ, A ⇒ Δ` and `Γ, B ⇒ Δ` infer `Γ, A ∨ B ⇒ Δ`. -/
  | orL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ Γ) Δ → Proof (B ::ₘ Γ) Δ → Proof (.or A B ::ₘ Γ) Δ
  /-- Right disjunction `∨_R`: from `Γ ⇒ A, B, Δ` infer `Γ ⇒ A ∨ B, Δ`. -/
  | orR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ B ::ₘ Δ) → Proof Γ (.or A B ::ₘ Δ)
  /-- Left implication `⊃_L`: from `Γ ⇒ A, Δ` and `Γ, B ⇒ Δ` infer `Γ, A ⊃ B ⇒ Δ`. -/
  | impL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof (B ::ₘ Γ) Δ → Proof (.imp A B ::ₘ Γ) Δ
  /-- Right implication `⊃_R`: from `Γ, A ⇒ B` infer `Γ ⇒ A ⊃ B` (empty succedent context). -/
  | impR {Γ : Multiset (Formula α)} {A B : Formula α} :
      Proof (A ::ₘ Γ) {B} → Proof Γ {.imp A B}
  /-- Left coimplication `≺_L`: from `A ⇒ B, Δ` infer `A ≺ B ⇒ Δ` (empty antecedent context). -/
  | coimpL {Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof {A} (B ::ₘ Δ) → Proof {.coimp A B} Δ
  /-- Right coimplication `≺_R`: from `Γ ⇒ A, Δ` and `Γ, B ⇒ Δ` infer `Γ ⇒ A ≺ B, Δ`. -/
  | coimpR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ (A ::ₘ Δ) → Proof (B ::ₘ Γ) Δ → Proof Γ (.coimp A B ::ₘ Δ)

/-- A sequent `s` is provable in `BiInt` if there exists a `BiInt` proof tree for it. -/
def Provable (s : Sequent α) : Prop :=
  Nonempty (Proof s.lhs s.rhs)

/-- Characterization of `BiInt.Provable`. -/
theorem provable_iff {s : Sequent α} : Provable s ↔ Nonempty (Proof s.lhs s.rhs) :=
  Iff.rfl

/-- An instance of the `cut` rule with cut-formula `A` and conclusion `Γ ⇒ Δ` is *analytic*
if `A` is a subformula of `Γ ∪ Δ` (Definition `def-anal`). -/
def IsAnalyticCut (A : Formula α) (Γ Δ : Multiset (Formula α)) : Prop :=
  (Sequent.mk Γ Δ).HasSubformula A

/-- Characterization of `IsAnalyticCut`. -/
theorem isAnalyticCut_iff {A : Formula α} {Γ Δ : Multiset (Formula α)} :
    IsAnalyticCut A Γ Δ ↔ (Sequent.mk Γ Δ).HasSubformula A :=
  Iff.rfl

namespace Proof

/-- Cast a proof along equalities of antecedent and succedent multisets. -/
def cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : Proof Γ₂ Δ₂ :=
  hΓ ▸ hΔ ▸ d

/-- The size (number of inference nodes) of a `BiInt` proof tree. -/
@[expose]
def size {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → ℕ
  | .init _ => 1
  | .cut _ d₁ d₂ => d₁.size + d₂.size + 1
  | .w _ _ d => d.size + 1
  | .contr d => d.size + 1
  | .topR => 1
  | .botL => 1
  | .andL d => d.size + 1
  | .andR d₁ d₂ => d₁.size + d₂.size + 1
  | .orL d₁ d₂ => d₁.size + d₂.size + 1
  | .orR d => d.size + 1
  | .impL d₁ d₂ => d₁.size + d₂.size + 1
  | .impR d => d.size + 1
  | .coimpL d => d.size + 1
  | .coimpR d₁ d₂ => d₁.size + d₂.size + 1

@[simp]
theorem size_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).size = d.size := by
  subst hΓ; subst hΔ; rfl

/-- A `BiInt` proof is *cut-free* if it contains no application of the `cut` rule. -/
def IsCutFree {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ => True
  | .cut _ _ _ => False
  | .w _ _ d => d.IsCutFree
  | .contr d => d.IsCutFree
  | .topR => True
  | .botL => True
  | .andL d => d.IsCutFree
  | .andR d₁ d₂ => d₁.IsCutFree ∧ d₂.IsCutFree
  | .orL d₁ d₂ => d₁.IsCutFree ∧ d₂.IsCutFree
  | .orR d => d.IsCutFree
  | .impL d₁ d₂ => d₁.IsCutFree ∧ d₂.IsCutFree
  | .impR d => d.IsCutFree
  | .coimpL d => d.IsCutFree
  | .coimpR d₁ d₂ => d₁.IsCutFree ∧ d₂.IsCutFree

@[simp] theorem isCutFree_init (p : α) : (Proof.init p).IsCutFree := trivial
@[simp] theorem isCutFree_cut {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) : ¬ (Proof.cut A d₁ d₂).IsCutFree := id
@[simp] theorem isCutFree_w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α))
    (d : Proof Γ Δ) : (Proof.w Φ Ψ d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_contr {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) : (Proof.contr d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_topR : (Proof.topR (α := α)).IsCutFree := trivial
@[simp] theorem isCutFree_botL : (Proof.botL (α := α)).IsCutFree := trivial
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
@[simp] theorem isCutFree_impR {Γ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) {B}) : (Proof.impR d).IsCutFree ↔ d.IsCutFree := Iff.rfl
@[simp] theorem isCutFree_coimpL {Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof {A} (B ::ₘ Δ)) : (Proof.coimpL d).IsCutFree ↔ d.IsCutFree := Iff.rfl
theorem isCutFree_coimpR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.coimpR d₁ d₂).IsCutFree ↔ d₁.IsCutFree ∧ d₂.IsCutFree := Iff.rfl

/-- A `BiInt` proof is *locally analytic* if every `cut` inference occurring in it is analytic
(Definition `def-anal`). -/
def IsLocallyAnalytic {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ => True
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | .w _ _ d => d.IsLocallyAnalytic
  | .contr d => d.IsLocallyAnalytic
  | .topR => True
  | .botL => True
  | .andL d => d.IsLocallyAnalytic
  | .andR d₁ d₂ => d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | .orL d₁ d₂ => d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | .orR d => d.IsLocallyAnalytic
  | .impL d₁ d₂ => d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | .impR d => d.IsLocallyAnalytic
  | .coimpL d => d.IsLocallyAnalytic
  | .coimpR d₁ d₂ => d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic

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
@[simp] theorem isLocallyAnalytic_impR {Γ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) {B}) :
    (Proof.impR d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
@[simp] theorem isLocallyAnalytic_coimpL {Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof {A} (B ::ₘ Δ)) :
    (Proof.coimpL d).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := Iff.rfl
theorem isLocallyAnalytic_coimpR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.coimpR d₁ d₂).IsLocallyAnalytic ↔ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := Iff.rfl

@[simp]
theorem isCutFree_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).IsCutFree ↔ d.IsCutFree := by
  subst hΓ; subst hΔ; exact Iff.rfl

@[simp]
theorem isLocallyAnalytic_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).IsLocallyAnalytic ↔ d.IsLocallyAnalytic := by
  subst hΓ; subst hΔ; exact Iff.rfl

/-- Every cut-free proof is locally analytic. -/
theorem IsCutFree.isLocallyAnalytic {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ}
    (h : d.IsCutFree) : d.IsLocallyAnalytic := by
  induction d with
  | init _ | topR | botL => trivial
  | cut _ _ _ _ _ => exact h.elim
  | w _ _ _ ih | contr _ ih | andL _ ih | orR _ ih | impR _ ih | coimpL _ ih => exact ih h
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂ | coimpR _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Every cut in `d` is either analytic or has cut-formula of size strictly less than `n`. -/
def AllNonAnalyticLt (n : ℕ) {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .init _ => True
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      (IsAnalyticCut A Γ Δ ∨ A.size < n) ∧ d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n
  | .w _ _ d => d.AllNonAnalyticLt n
  | .contr d => d.AllNonAnalyticLt n
  | .topR => True
  | .botL => True
  | .andL d => d.AllNonAnalyticLt n
  | .andR d₁ d₂ => d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n
  | .orL d₁ d₂ => d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n
  | .orR d => d.AllNonAnalyticLt n
  | .impL d₁ d₂ => d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n
  | .impR d => d.AllNonAnalyticLt n
  | .coimpL d => d.AllNonAnalyticLt n
  | .coimpR d₁ d₂ => d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n

@[simp] theorem allNonAnalyticLt_init (n : ℕ) (p : α) :
    (Proof.init p).AllNonAnalyticLt n := trivial
theorem allNonAnalyticLt_cut_iff {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).AllNonAnalyticLt n ↔
      (IsAnalyticCut A Γ Δ ∨ A.size < n) ∧ d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n :=
  Iff.rfl
@[simp] theorem allNonAnalyticLt_w {n : ℕ} {Γ Δ : Multiset (Formula α)}
    (Φ Ψ : Multiset (Formula α)) (d : Proof Γ Δ) :
    (Proof.w Φ Ψ d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_contr {n : ℕ} {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) :
    (Proof.contr d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_topR (n : ℕ) :
    (Proof.topR (α := α)).AllNonAnalyticLt n := trivial
@[simp] theorem allNonAnalyticLt_botL (n : ℕ) :
    (Proof.botL (α := α)).AllNonAnalyticLt n := trivial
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
@[simp] theorem allNonAnalyticLt_impR {n : ℕ} {Γ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) {B}) :
    (Proof.impR d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
@[simp] theorem allNonAnalyticLt_coimpL {n : ℕ} {Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof {A} (B ::ₘ Δ)) :
    (Proof.coimpL d).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := Iff.rfl
theorem allNonAnalyticLt_coimpR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.coimpR d₁ d₂).AllNonAnalyticLt n ↔
      d₁.AllNonAnalyticLt n ∧ d₂.AllNonAnalyticLt n := Iff.rfl

@[simp]
theorem allNonAnalyticLt_cast {n : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂)
    (hΔ : Δ₁ = Δ₂) (d : Proof Γ₁ Δ₁) :
    (d.cast hΓ hΔ).AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := by
  subst hΓ; subst hΔ; exact Iff.rfl

/-- Every locally analytic proof satisfies `AllNonAnalyticLt n` for every `n`. -/
theorem IsLocallyAnalytic.allNonAnalyticLt {n : ℕ} {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ}
    (h : d.IsLocallyAnalytic) : d.AllNonAnalyticLt n := by
  induction d with
  | init _ | topR | botL => trivial
  | cut _ _ _ ih₁ ih₂ => exact ⟨Or.inl h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | w _ _ _ ih | contr _ ih | andL _ ih | orR _ ih | impR _ ih | coimpL _ ih => exact ih h
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂ | coimpR _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩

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
  | .impR (Γ := Γ) (A := A) (B := B) d =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ s.HasSubformula (.imp A B) ∧
        d.AllFormulasSubformulaOf s
  | .coimpL (Δ := Δ) (A := A) (B := B) d =>
      s.HasSubformula (.coimp A B) ∧ (∀ F ∈ Δ, s.HasSubformula F) ∧
        d.AllFormulasSubformulaOf s
  | .coimpR (Γ := Γ) (Δ := Δ) (A := A) (B := B) d₁ d₂ =>
      (∀ F ∈ Γ, s.HasSubformula F) ∧ (∀ F ∈ Formula.coimp A B ::ₘ Δ, s.HasSubformula F) ∧
        d₁.AllFormulasSubformulaOf s ∧ d₂.AllFormulasSubformulaOf s

/-- A proof `d : Proof Γ Δ` has the *subformula property* if every formula occurring anywhere in
`d` is a subformula of its endsequent `Γ ⇒ Δ`. -/
def HasSubformulaProperty {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) : Prop :=
  d.AllFormulasSubformulaOf ⟨Γ, Δ⟩

/-- Characterization of `HasSubformulaProperty`. -/
theorem hasSubformulaProperty_iff {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.HasSubformulaProperty ↔ d.AllFormulasSubformulaOf ⟨Γ, Δ⟩ :=
  Iff.rfl

/-- Every formula occurring in a locally analytic `BiInt`-proof whose endsequent consists of
subformulas of `s` is itself a subformula of `s`. -/
theorem allFormulasSubformulaOf_of_isLocallyAnalytic {s : Sequent α}
    {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (hla : d.IsLocallyAnalytic)
    (hΓ : ∀ F ∈ Γ, s.HasSubformula F) (hΔ : ∀ F ∈ Δ, s.HasSubformula F) :
    d.AllFormulasSubformulaOf s := by
  induction d with
  | init p =>
    exact hΓ (.atom p) (Multiset.mem_singleton_self _)
  | cut A _ _ ih₁ ih₂ =>
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    have hAs : s.HasSubformula A := by
      rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · exact (hΓ B hB).trans hAB
      · exact (hΔ B hB).trans hAB
    refine ⟨hΓ, hΔ, ih₁ hla₁ hΓ ?_, ih₂ hla₂ ?_ hΔ⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hAs
      · exact hΔ F hF'
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hAs
      · exact hΓ F hF'
  | w Φ Ψ _ ih =>
    refine ⟨hΓ, hΔ, ih hla
      (fun F hF ↦ hΓ F (Multiset.mem_add.mpr (Or.inl hF)))
      (fun F hF ↦ hΔ F (Multiset.mem_add.mpr (Or.inl hF)))⟩
  | contr _ ih =>
    refine ⟨hΓ, hΔ, ih hla ?_ ?_⟩
    · intro F hF
      rcases Multiset.mem_add.mp hF with hF12 | hF2
      · exact hΓ F hF12
      · exact hΓ F (Multiset.mem_add.mpr (Or.inr hF2))
    · intro F hF
      rcases Multiset.mem_add.mp hF with hF12 | hF3
      · rcases Multiset.mem_add.mp hF12 with hF1 | hF1
        · exact hΔ F (Multiset.mem_add.mpr (Or.inl hF1))
        · exact hΔ F (Multiset.mem_add.mpr (Or.inl hF1))
      · exact hΔ F (Multiset.mem_add.mpr (Or.inr hF3))
  | topR => exact hΔ .top (Multiset.mem_singleton_self _)
  | botL => exact hΓ .bot (Multiset.mem_singleton_self _)
  | @andL Γ' Δ' A B _ ih =>
    have hand := hΓ (.and A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla ?_ hΔ⟩
    intro F hF
    rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hand.trans (.andLeft (.refl _))
    · rcases Multiset.mem_cons.mp hF' with rfl | hF''
      · exact hand.trans (.andRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF'')
  | @andR Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hand := hΔ (.and A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 hΓ ?_, ih₂ hla.2 hΓ ?_⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.trans (.andLeft (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.trans (.andRight (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
  | @orL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hor := hΓ (.or A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 ?_ hΔ, ih₂ hla.2 ?_ hΔ⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hor.trans (.orLeft (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hor.trans (.orRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
  | @orR Γ' Δ' A B _ ih =>
    have hor := hΔ (.or A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih hla hΓ ?_⟩
    intro F hF
    rcases Multiset.mem_cons.mp hF with rfl | hF'
    · exact hor.trans (.orLeft (.refl _))
    · rcases Multiset.mem_cons.mp hF' with rfl | hF''
      · exact hor.trans (.orRight (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF'')
  | @impL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have himp := hΓ (.imp A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) ?_,
      ih₂ hla.2 ?_ hΔ⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impLeft (.refl _))
      · exact hΔ F hF'
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impRight (.refl _))
      · exact hΓ F (Multiset.mem_cons_of_mem hF')
  | @impR Γ' A B _ ih =>
    have himp := hΔ (.imp A B) (Multiset.mem_singleton_self _)
    refine ⟨hΓ, himp, ih hla ?_ ?_⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact himp.trans (.impLeft (.refl _))
      · exact hΓ F hF'
    · intro F hF
      rw [Multiset.mem_singleton.mp hF]
      exact himp.trans (.impRight (.refl _))
  | @coimpL Δ' A B _ ih =>
    have hco := hΓ (.coimp A B) (Multiset.mem_singleton_self _)
    refine ⟨hco, hΔ, ih hla ?_ ?_⟩
    · intro F hF
      rw [Multiset.mem_singleton.mp hF]
      exact hco.trans (.coimpLeft (.refl _))
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hco.trans (.coimpRight (.refl _))
      · exact hΔ F hF'
  | @coimpR Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hco := hΔ (.coimp A B) (Multiset.mem_cons_self _ _)
    refine ⟨hΓ, hΔ, ih₁ hla.1 hΓ ?_, ih₂ hla.2 ?_ (fun F hF ↦ hΔ F (Multiset.mem_cons_of_mem hF))⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hco.trans (.coimpLeft (.refl _))
      · exact hΔ F (Multiset.mem_cons_of_mem hF')
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hco.trans (.coimpRight (.refl _))
      · exact hΓ F hF'

/-- Every locally analytic `BiInt`-proof has the subformula property (Section 3, lines 635–639). -/
theorem hasSubformulaProperty_of_isLocallyAnalytic {Γ Δ : Multiset (Formula α)}
    {d : Proof Γ Δ} (hla : d.IsLocallyAnalytic) : d.HasSubformulaProperty :=
  d.allFormulasSubformulaOf_of_isLocallyAnalytic hla
    (fun _ h ↦ Sequent.hasSubformula_of_mem_lhs h)
    (fun _ h ↦ Sequent.hasSubformula_of_mem_rhs h)

/-- Predicate stating that `d` is locally analytic aside from a single non-analytic cut as its
lowest inference (as in the statement of Theorem `thm:main`). -/
def IsSingleNonAnalyticCut {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | _ => False

/-- Characterization of `IsSingleNonAnalyticCut` on a `cut` proof. -/
theorem isSingleNonAnalyticCut_cut_iff {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).IsSingleNonAnalyticCut ↔
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic :=
  Iff.rfl

/-- Elimination principle for `IsSingleNonAnalyticCut`: any such proof is a root `cut`. -/
theorem IsSingleNonAnalyticCut.exists_cut {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ}
    (h : d.IsSingleNonAnalyticCut) :
    ∃ (A : Formula α) (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ),
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic := by
  cases d with
  | cut A d₁ d₂ => exact ⟨A, d₁, d₂, h⟩
  | _ => exact h.elim

/-- The multiset of all cut-formulas appearing in a `BiInt` proof. -/
def cutFormulas {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Multiset (Formula α)
  | .init _ => 0
  | .cut A d₁ d₂ => A ::ₘ (d₁.cutFormulas + d₂.cutFormulas)
  | .w _ _ d => d.cutFormulas
  | .contr d => d.cutFormulas
  | .topR => 0
  | .botL => 0
  | .andL d => d.cutFormulas
  | .andR d₁ d₂ => d₁.cutFormulas + d₂.cutFormulas
  | .orL d₁ d₂ => d₁.cutFormulas + d₂.cutFormulas
  | .orR d => d.cutFormulas
  | .impL d₁ d₂ => d₁.cutFormulas + d₂.cutFormulas
  | .impR d => d.cutFormulas
  | .coimpL d => d.cutFormulas
  | .coimpR d₁ d₂ => d₁.cutFormulas + d₂.cutFormulas

@[simp] theorem cutFormulas_init (p : α) : (Proof.init p).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_cut {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).cutFormulas = A ::ₘ (d₁.cutFormulas + d₂.cutFormulas) := by rfl
@[simp] theorem cutFormulas_w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α))
    (d : Proof Γ Δ) : (Proof.w Φ Ψ d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_contr {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) : (Proof.contr d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_topR : (Proof.topR (α := α)).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_botL : (Proof.botL (α := α)).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ B ::ₘ Γ) Δ) : (Proof.andL d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_andR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) :
    (Proof.andR d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_orL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.orL d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (A ::ₘ B ::ₘ Δ)) : (Proof.orR d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_impL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.impL d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_impR {Γ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) {B}) : (Proof.impR d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_coimpL {Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof {A} (B ::ₘ Δ)) : (Proof.coimpL d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_coimpR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.coimpR d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl

@[simp]
theorem cutFormulas_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).cutFormulas = d.cutFormulas := by
  subst hΓ; subst hΔ; rfl

/-- A proof is cut-free iff its multiset of cut-formulas is empty. -/
theorem isCutFree_iff_cutFormulas_eq_zero {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.IsCutFree ↔ d.cutFormulas = 0 := by
  induction d with
  | init _ | topR | botL => simp only [IsCutFree, cutFormulas]
  | cut _ _ _ _ _ => simp only [IsCutFree, cutFormulas, Multiset.cons_ne_zero]
  | w _ _ _ ih | contr _ ih | andL _ ih | orR _ ih | impR _ ih | coimpL _ ih => exact ih
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ | impL _ _ ih₁ ih₂ | coimpR _ _ ih₁ ih₂ =>
    simp only [IsCutFree, cutFormulas, ih₁, ih₂, ← Multiset.card_eq_zero, Multiset.card_add]
    omega

end Proof

/-- `BiInt` has the *analytic cut property* if every provable sequent has a locally analytic proof
(Definition `def-anal`). -/
def HasAnalyticCutProperty (α : Type u) : Prop :=
  ∀ s : Sequent α, Provable s → ∃ d : Proof s.lhs s.rhs, d.IsLocallyAnalytic

/-- Characterization of `HasAnalyticCutProperty`. -/
theorem hasAnalyticCutProperty_iff {α : Type u} :
    HasAnalyticCutProperty α ↔
      ∀ s : Sequent α, Provable s → ∃ d : Proof s.lhs s.rhs, d.IsLocallyAnalytic :=
  Iff.rfl

end BiInt

section MultisetHelpers

variable {β : Type u}

/-- Riesz decomposition for a multiset sum against a replicated element:
if `A + B = U + replicate k c`, we can split `A` and `B` into their `U`-parts and `c`-parts. -/
theorem multiset_riesz_replicate {A B U : Multiset β} {k : ℕ} {c : β}
    (h : A + B = U + Multiset.replicate k c) :
    ∃ (U₁ U₂ : Multiset β) (k₁ k₂ : ℕ),
      A = U₁ + Multiset.replicate k₁ c ∧
      B = U₂ + Multiset.replicate k₂ c ∧
      U = U₁ + U₂ ∧
      k = k₁ + k₂ := by
  classical
  let k₁ := min (A.count c) k
  let k₂ := k - k₁
  have hk : k = k₁ + k₂ := (Nat.add_sub_of_le (Nat.min_le_right _ _)).symm
  have hk₁A : k₁ ≤ A.count c := Nat.min_le_left _ _
  have hcount : A.count c + B.count c = U.count c + k := by
    have := congrArg (Multiset.count c) h
    simpa only [Multiset.count_add, Multiset.count_replicate_self] using this
  have hk₂B : k₂ ≤ B.count c := by
    dsimp only [k₁, k₂]
    omega
  refine ⟨A - Multiset.replicate k₁ c, B - Multiset.replicate k₂ c, k₁, k₂, ?_, ?_, ?_, hk⟩
  · ext x
    by_cases hx : x = c
    · subst hx
      simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate_self]
      omega
    · simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hx h'.symm).elim)]
      omega
  · ext x
    by_cases hx : x = c
    · subst hx
      simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate_self]
      omega
    · simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hx h'.symm).elim)]
      omega
  · ext x
    have hx_eq := congrArg (Multiset.count x) h
    by_cases hx : x = c
    · subst hx
      simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate_self] at hx_eq ⊢
      omega
    · simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate] at hx_eq ⊢
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hx h'.symm).elim)] at hx_eq
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hx h'.symm).elim)]
      rw [ite_eq_right_iff.mpr (fun h' ↦ (hx h'.symm).elim)]
      omega

/-- Decomposition of `a ::ₘ M = U + replicate k c` when `a ≠ c`: `a` must come from `U`. -/
theorem multiset_cons_eq_add_replicate_of_ne {a c : β} {M U : Multiset β} {k : ℕ}
    (hne : a ≠ c) (h : a ::ₘ M = U + Multiset.replicate k c) :
    ∃ U' : Multiset β, U = a ::ₘ U' ∧ M = U' + Multiset.replicate k c := by
  have haU : a ∈ U := by
    have hmem : a ∈ U + Multiset.replicate k c := h ▸ Multiset.mem_cons_self a M
    rcases Multiset.mem_add.mp hmem with hU | hrep
    · exact hU
    · exact (hne (Multiset.eq_of_mem_replicate hrep)).elim
  obtain ⟨U', hU'⟩ := Multiset.exists_cons_of_mem haU
  refine ⟨U', hU', ?_⟩
  rw [hU', Multiset.cons_add] at h
  exact (Multiset.cons_inj_right a).mp h

/-- Decomposition of `c ::ₘ M = U + replicate k c` when `k ≥ 1`: peel one `c` off the replicate. -/
theorem multiset_cons_eq_add_replicate_of_pos {c : β} {M U : Multiset β} {k : ℕ}
    (hk : 0 < k) (h : c ::ₘ M = U + Multiset.replicate k c) :
    M = U + Multiset.replicate (k - 1) c := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k' =>
    rw [Multiset.replicate_succ, Multiset.add_cons] at h
    exact (Multiset.cons_inj_right c).mp h

/-- Decomposition of `{a} = U + replicate k c` when `k ≥ 1`: `a = c`, `U = 0`, `k = 1`. -/
theorem multiset_singleton_eq_add_replicate_of_pos {a c : β} {U : Multiset β} {k : ℕ}
    (hk : 0 < k) (h : ({a} : Multiset β) = U + Multiset.replicate k c) :
    a = c ∧ U = 0 ∧ k = 1 := by
  have hcard : 1 = Multiset.card U + k := by
    have := congrArg Multiset.card h
    simpa only [Multiset.card_singleton, Multiset.card_add, Multiset.card_replicate] using this
  have hk1 : k = 1 := by omega
  have hU0 : U = 0 := Multiset.card_eq_zero.mp (by omega)
  subst hk1; subst hU0
  simp only [Multiset.zero_add, Multiset.replicate_one, Multiset.singleton_inj] at h
  exact ⟨h, rfl, rfl⟩

/-- Addition of multisets preserves `≤` in both arguments. -/
theorem multiset_add_le_add {a₁ a₂ b₁ b₂ : Multiset β}
    (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) : a₁ + b₁ ≤ a₂ + b₂ := by
  classical
  exact Multiset.le_iff_count.mpr fun x ↦ by
    simp only [Multiset.count_add]
    exact Nat.add_le_add (Multiset.le_iff_count.mp h₁ x) (Multiset.le_iff_count.mp h₂ x)

end MultisetHelpers

end Papers.arxiv_2203_01600
