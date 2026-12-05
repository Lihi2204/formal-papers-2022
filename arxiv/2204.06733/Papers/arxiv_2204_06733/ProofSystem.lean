module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg Grigoriev and Dmitry Zaitsev, "Cyclic Negations and Four-valuedness", arXiv:2204.06733 (v1)
(https://arxiv.org/abs/2204.06733; EPTCS 358, 2022, pp. 216-226, DOI: 10.4204/EPTCS.358.16).
Original paper copyright (c) 2022 Oleg Grigoriev and Dmitry Zaitsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_06733.Semantics

/-!
# Binary Consequence Systems for $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$

This module formalizes the binary consequence calculi for $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$ from Section 3 of Oleg Grigoriev and Dmitry Zaitsev,
*Cyclic Negations and Four-valuedness* (`arXiv:2204.06733v1`, EPTCS 358, 2022, pp. 216–226):

1. **Axiomatic schemata and rules of inference**:
   - `Papers.arxiv_2204_06733.CommonAxiom`: common axiomatic schemata (a1)–(a10).
   - `Papers.arxiv_2204_06733.CNLAxiom`: $\mathbf{CNL}_4^2$ additional axiomatic schemata
     (b1)–(b2).
   - `Papers.arxiv_2204_06733.CNLLAxiom`: $\mathbf{CNLL}_4^2$ additional axiomatic schemata
     (c1)–(c8).
   - `Papers.arxiv_2204_06733.LogicAxiom`, `Papers.arxiv_2204_06733.CyclicDeriv`,
     `Papers.arxiv_2204_06733.Formula.Provable`: inference rules (r1)–(r4) and binary sequent
     provability $A \vdash_L B$.
   - `Papers.arxiv_2204_06733.Formula.IsProofStep`,
     `Papers.arxiv_2204_06733.Formula.IsProofList`,
     `Papers.arxiv_2204_06733.Formula.IsProofListFor`, and
     `Papers.arxiv_2204_06733.Formula.provable_iff_exists_isProofListFor`: equivalence with
     list-based proofs ending in $(A, B)$.
2. **Derived sequents and uniform structural tools**:
   - Reflexivity (`Formula.Provable.refl`), variable renaming (`Formula.Provable.map`), uniform
     substitution (`Formula.Provable.bind`), and monotone/commutative connective lemmas.
   - Half De Morgan sequents for $\mathbf{CNL}_4^2$ (`Formula.provable_cnl_halfdm_one`,
     `Formula.provable_cnl_halfdm_two`).
   - Uniform classical double-negation De Morgan laws and tertium non datur for both logics
     (`Formula.provable_de1_left`, `Formula.provable_de1_right`, `Formula.provable_de2_left`,
     `Formula.provable_de2_right`, `Formula.provable_tertium`).
3. **Finite conjunctions and set provability**:
   - `Papers.arxiv_2204_06733.Formula.IsFinConj` and
     `Papers.arxiv_2204_06733.Formula.SetProvable` supporting finite-conjunction and
     distributivity arguments for prime theories.

## Main declarations

- `Papers.arxiv_2204_06733.CommonAxiom`, `Papers.arxiv_2204_06733.CNLAxiom`,
  `Papers.arxiv_2204_06733.CNLLAxiom`, `Papers.arxiv_2204_06733.LogicAxiom`,
  `Papers.arxiv_2204_06733.CyclicDeriv`, `Papers.arxiv_2204_06733.Formula.Provable`:
  axiomatic schemata and binary consequence derivations for $\mathbf{CNL}_4^2$ and
  $\mathbf{CNLL}_4^2$.
- `Papers.arxiv_2204_06733.Formula.IsProofStep`,
  `Papers.arxiv_2204_06733.Formula.IsProofList`,
  `Papers.arxiv_2204_06733.Formula.IsProofListFor`,
  `Papers.arxiv_2204_06733.Formula.provable_iff_exists_isProofListFor`: list-of-sequents
  characterization of provability.
- `Papers.arxiv_2204_06733.Formula.Provable.refl`,
  `Papers.arxiv_2204_06733.Formula.Provable.map`,
  `Papers.arxiv_2204_06733.Formula.Provable.bind`,
  `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_one`,
  `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_two`,
  `Papers.arxiv_2204_06733.Formula.provable_de1_left`,
  `Papers.arxiv_2204_06733.Formula.provable_de1_right`,
  `Papers.arxiv_2204_06733.Formula.provable_de2_left`,
  `Papers.arxiv_2204_06733.Formula.provable_de2_right`,
  `Papers.arxiv_2204_06733.Formula.provable_tertium`:
  derived sequents and uniform structural rules.
- `Papers.arxiv_2204_06733.Formula.IsFinConj`,
  `Papers.arxiv_2204_06733.Formula.SetProvable`,
  `Papers.arxiv_2204_06733.Formula.SetProvable.disj_elim`: finite conjunctions and set
  consequence.

## Source correspondence

From `paper36.tex`:

- Section 3:
  - List-of-sequents proof definition: `Papers.arxiv_2204_06733.Formula.IsProofStep`,
    `Papers.arxiv_2204_06733.Formula.IsProofList`,
    `Papers.arxiv_2204_06733.Formula.IsProofListFor`,
    `Papers.arxiv_2204_06733.Formula.provable_iff_exists_isProofListFor`
  - Common schemata (a1)–(a10): `Papers.arxiv_2204_06733.CommonAxiom`
  - Rules (r1)–(r4): `Papers.arxiv_2204_06733.CyclicDeriv`
  - Additional $\mathbf{CNL}_4^2$ schemata (b1)–(b2): `Papers.arxiv_2204_06733.CNLAxiom`
  - Additional $\mathbf{CNLL}_4^2$ schemata (c1)–(c8): `Papers.arxiv_2204_06733.CNLLAxiom`
  - Proposition : `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_one`,
    `Papers.arxiv_2204_06733.Formula.provable_cnl_halfdm_two`
  - Proposition : `Papers.arxiv_2204_06733.Formula.provable_de1_left`,
    `Papers.arxiv_2204_06733.Formula.provable_de1_right`,
    `Papers.arxiv_2204_06733.Formula.provable_de2_left`,
    `Papers.arxiv_2204_06733.Formula.provable_de2_right`,
    `Papers.arxiv_2204_06733.Formula.provable_tertium`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06733

section AxiomSchemata

/-- Common axiomatic sequent schemata (a1)–(a10) shared by $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$. -/
inductive CommonAxiom (V : Type*) : Formula V → Formula V → Type _
  /-- (a1): $A \wedge B \vdash A$. -/
  | a1 (A B : Formula V) : CommonAxiom V (.conj A B) A
  /-- (a2): $A \wedge B \vdash B$. -/
  | a2 (A B : Formula V) : CommonAxiom V (.conj A B) B
  /-- (a3): $B \vdash A \vee B$. -/
  | a3 (A B : Formula V) : CommonAxiom V B (.disj A B)
  /-- (a4): $A \vdash A \vee B$. -/
  | a4 (A B : Formula V) : CommonAxiom V A (.disj A B)
  /-- (a5): $A \vdash {\sim}^4 A$. -/
  | a5 (A : Formula V) : CommonAxiom V A (A.iterNeg 4)
  /-- (a6): ${\sim}^4 A \vdash A$. -/
  | a6 (A : Formula V) : CommonAxiom V (A.iterNeg 4) A
  /-- (a7): ${\sim}A \wedge {\sim}B \vdash {\sim}(A \wedge B)$. -/
  | a7 (A B : Formula V) : CommonAxiom V (.conj (.neg A) (.neg B)) (.neg (.conj A B))
  /-- (a8): ${\sim}(A \vee B) \vdash {\sim}A \vee {\sim}B$. -/
  | a8 (A B : Formula V) : CommonAxiom V (.neg (.disj A B)) (.disj (.neg A) (.neg B))
  /-- (a9): $A \wedge {\sim}^2 A \vdash B$. -/
  | a9 (A B : Formula V) : CommonAxiom V (.conj A (A.iterNeg 2)) B
  /-- (a10): $A \wedge (B \vee C) \vdash (A \wedge B) \vee (A \wedge C)$. -/
  | a10 (A B C : Formula V) :
      CommonAxiom V (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C))

/-- Additional axiomatic sequent schemata (b1)–(b2) specific to $\mathbf{CNL}_4^2$. -/
inductive CNLAxiom (V : Type*) : Formula V → Formula V → Type _
  /-- (b1): ${\sim}(A \wedge B) \vdash {\sim}A \wedge {\sim}B$. -/
  | b1 (A B : Formula V) : CNLAxiom V (.neg (.conj A B)) (.conj (.neg A) (.neg B))
  /-- (b2): ${\sim}A \vee {\sim}B \vdash {\sim}(A \vee B)$. -/
  | b2 (A B : Formula V) : CNLAxiom V (.disj (.neg A) (.neg B)) (.neg (.disj A B))

/-- Additional axiomatic sequent schemata (c1)–(c8) specific to $\mathbf{CNLL}_4^2$. -/
inductive CNLLAxiom (V : Type*) : Formula V → Formula V → Type _
  /-- (c1): ${\sim}A \wedge {\sim}B \vdash {\sim}(A \vee B)$. -/
  | c1 (A B : Formula V) : CNLLAxiom V (.conj (.neg A) (.neg B)) (.neg (.disj A B))
  /-- (c2): ${\sim}(A \wedge B) \vdash {\sim}A \vee {\sim}B$. -/
  | c2 (A B : Formula V) : CNLLAxiom V (.neg (.conj A B)) (.disj (.neg A) (.neg B))
  /-- (c3): ${\sim}A \wedge {\sim}^2 A \vdash {\sim}(A \wedge B)$. -/
  | c3 (A B : Formula V) : CNLLAxiom V (.conj (.neg A) (A.iterNeg 2)) (.neg (.conj A B))
  /-- (c4): $A \wedge {\sim}A \vdash {\sim}(A \vee B)$. -/
  | c4 (A B : Formula V) : CNLLAxiom V (.conj A (.neg A)) (.neg (.disj A B))
  /-- (c5): ${\sim}(A \vee B) \vdash {\sim}A \vee B$. -/
  | c5 (A B : Formula V) : CNLLAxiom V (.neg (.disj A B)) (.disj (.neg A) B)
  /-- (c6): ${\sim}(A \vee B) \vdash {\sim}(B \vee A)$. -/
  | c6 (A B : Formula V) : CNLLAxiom V (.neg (.disj A B)) (.neg (.disj B A))
  /-- (c7): ${\sim}(A \wedge B) \vdash {\sim}(B \wedge A)$. -/
  | c7 (A B : Formula V) : CNLLAxiom V (.neg (.conj A B)) (.neg (.conj B A))
  /-- (c8): $({\sim}(A \vee B) \wedge {\sim}(A \wedge B)) \vdash {\sim}A \wedge {\sim}B$. -/
  | c8 (A B : Formula V) :
      CNLLAxiom V (.conj (.neg (.disj A B)) (.neg (.conj A B))) (.conj (.neg A) (.neg B))

/-- Combined axiomatic sequent schemata for logic
$L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$. -/
inductive LogicAxiom (V : Type*) : CyclicLogic → Formula V → Formula V → Type _
  /-- Common schema (a1)–(a10). -/
  | common {L : CyclicLogic} {A B : Formula V} : CommonAxiom V A B → LogicAxiom V L A B
  /-- $\mathbf{CNL}_4^2$ schema (b1)–(b2). -/
  | cnl {A B : Formula V} : CNLAxiom V A B → LogicAxiom V .cnl A B
  /-- $\mathbf{CNLL}_4^2$ schema (c1)–(c8). -/
  | cnll {A B : Formula V} : CNLLAxiom V A B → LogicAxiom V .cnll A B

/-- Uniform substitution along `σ : V → Formula W` preserves common axiom schemata. -/
def CommonAxiom.bind {V W : Type*} (σ : V → Formula W) {A B : Formula V} :
    CommonAxiom V A B → CommonAxiom W (A.bind σ) (B.bind σ)
  | .a1 A B => .a1 (A.bind σ) (B.bind σ)
  | .a2 A B => .a2 (A.bind σ) (B.bind σ)
  | .a3 A B => .a3 (A.bind σ) (B.bind σ)
  | .a4 A B => .a4 (A.bind σ) (B.bind σ)
  | .a5 A => .a5 (A.bind σ)
  | .a6 A => .a6 (A.bind σ)
  | .a7 A B => .a7 (A.bind σ) (B.bind σ)
  | .a8 A B => .a8 (A.bind σ) (B.bind σ)
  | .a9 A B => .a9 (A.bind σ) (B.bind σ)
  | .a10 A B C => .a10 (A.bind σ) (B.bind σ) (C.bind σ)

/-- Uniform substitution along `σ : V → Formula W` preserves $\mathbf{CNL}_4^2$ schemata. -/
def CNLAxiom.bind {V W : Type*} (σ : V → Formula W) {A B : Formula V} :
    CNLAxiom V A B → CNLAxiom W (A.bind σ) (B.bind σ)
  | .b1 A B => .b1 (A.bind σ) (B.bind σ)
  | .b2 A B => .b2 (A.bind σ) (B.bind σ)

/-- Uniform substitution along `σ : V → Formula W` preserves $\mathbf{CNLL}_4^2$ schemata. -/
def CNLLAxiom.bind {V W : Type*} (σ : V → Formula W) {A B : Formula V} :
    CNLLAxiom V A B → CNLLAxiom W (A.bind σ) (B.bind σ)
  | .c1 A B => .c1 (A.bind σ) (B.bind σ)
  | .c2 A B => .c2 (A.bind σ) (B.bind σ)
  | .c3 A B => .c3 (A.bind σ) (B.bind σ)
  | .c4 A B => .c4 (A.bind σ) (B.bind σ)
  | .c5 A B => .c5 (A.bind σ) (B.bind σ)
  | .c6 A B => .c6 (A.bind σ) (B.bind σ)
  | .c7 A B => .c7 (A.bind σ) (B.bind σ)
  | .c8 A B => .c8 (A.bind σ) (B.bind σ)

/-- Uniform substitution along `σ : V → Formula W` preserves `LogicAxiom`. -/
def LogicAxiom.bind {V W : Type*} (σ : V → Formula W) {L : CyclicLogic} {A B : Formula V} :
    LogicAxiom V L A B → LogicAxiom W L (A.bind σ) (B.bind σ)
  | .common h => .common (h.bind σ)
  | .cnl h => .cnl (h.bind σ)
  | .cnll h => .cnll (h.bind σ)

end AxiomSchemata

section Derivations

/-- Binary consequence derivation tree for sequent $A \vdash B$ in logic $L$, built from
axiomatic schemata and rules (r1)–(r4). -/
inductive CyclicDeriv {V : Type*} (L : CyclicLogic) : Formula V → Formula V → Type _
  /-- Instance of an axiomatic schema of $L$. -/
  | ax {A B : Formula V} : LogicAxiom V L A B → CyclicDeriv L A B
  /-- (r1): $A \vdash B, B \vdash C / A \vdash C$. -/
  | r1 {A B C : Formula V} : CyclicDeriv L A B → CyclicDeriv L B C → CyclicDeriv L A C
  /-- (r2): $A \vdash B, A \vdash C / A \vdash B \wedge C$. -/
  | r2 {A B C : Formula V} : CyclicDeriv L A B → CyclicDeriv L A C → CyclicDeriv L A (.conj B C)
  /-- (r3): $A \vdash C, B \vdash C / A \vee B \vdash C$. -/
  | r3 {A B C : Formula V} : CyclicDeriv L A C → CyclicDeriv L B C → CyclicDeriv L (.disj A B) C
  /-- (r4): $A \vdash B / {\sim}^2 B \vdash {\sim}^2 A$. -/
  | r4 {A B : Formula V} : CyclicDeriv L A B → CyclicDeriv L (B.iterNeg 2) (A.iterNeg 2)

/-- Uniform substitution along `σ : V → Formula W` preserves `CyclicDeriv`. -/
def CyclicDeriv.bind {V W : Type*} {L : CyclicLogic} (σ : V → Formula W)
    {A B : Formula V} : CyclicDeriv L A B → CyclicDeriv L (A.bind σ) (B.bind σ)
  | .ax h => .ax (h.bind σ)
  | .r1 h₁ h₂ => .r1 (h₁.bind σ) (h₂.bind σ)
  | .r2 h₁ h₂ => .r2 (h₁.bind σ) (h₂.bind σ)
  | .r3 h₁ h₂ => .r3 (h₁.bind σ) (h₂.bind σ)
  | .r4 h => .r4 (h.bind σ)

namespace Formula

/-- Sequent provability $A \vdash_L B$: existence of a binary consequence derivation of
$A \vdash B$ in $L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$. -/
def Provable {V : Type*} (L : CyclicLogic) (A B : Formula V) : Prop :=
  Nonempty (CyclicDeriv L A B)

lemma provable_def {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L A B ↔ Nonempty (CyclicDeriv L A B) := Iff.rfl

/-- An ordered pair $(A, B)$ of formulas is an axiomatic sequent of logic $L$. -/
def IsAxiomSeq {V : Type*} (L : CyclicLogic) (s : Formula V × Formula V) : Prop :=
  Nonempty (LogicAxiom V L s.1 s.2)

lemma isAxiomSeq_def {V : Type*} (L : CyclicLogic) (s : Formula V × Formula V) :
    IsAxiomSeq L s ↔ Nonempty (LogicAxiom V L s.1 s.2) := Iff.rfl

/-- One valid step in a sequential list proof: either an axiom of $L$ or a sequent obtained from
earlier items of `prev` via one of the inference rules (r1)–(r4). -/
def IsProofStep {V : Type*} (L : CyclicLogic) (prev : List (Formula V × Formula V))
    (c : Formula V × Formula V) : Prop :=
  IsAxiomSeq L c ∨
    (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.2 = s₂.1 ∧ c = (s₁.1, s₂.2)) ∨
    (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.1 = s₂.1 ∧ c = (s₁.1, .conj s₁.2 s₂.2)) ∨
    (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.2 = s₂.2 ∧ c = (.disj s₁.1 s₂.1, s₁.2)) ∨
    (∃ s ∈ prev, c = (s.2.iterNeg 2, s.1.iterNeg 2))

lemma isProofStep_def {V : Type*} (L : CyclicLogic) (prev : List (Formula V × Formula V))
    (c : Formula V × Formula V) :
    IsProofStep L prev c ↔
      IsAxiomSeq L c ∨
        (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.2 = s₂.1 ∧ c = (s₁.1, s₂.2)) ∨
        (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.1 = s₂.1 ∧ c = (s₁.1, .conj s₁.2 s₂.2)) ∨
        (∃ s₁ ∈ prev, ∃ s₂ ∈ prev, s₁.2 = s₂.2 ∧ c = (.disj s₁.1 s₂.1, s₁.2)) ∨
        (∃ s ∈ prev, c = (s.2.iterNeg 2, s.1.iterNeg 2)) := Iff.rfl

private lemma isProofStep_mono {V : Type*} {L : CyclicLogic}
    {prev₁ prev₂ : List (Formula V × Formula V)} (hsub : ∀ s ∈ prev₁, s ∈ prev₂)
    {c : Formula V × Formula V} (h : IsProofStep L prev₁ c) : IsProofStep L prev₂ c := by
  rcases h with hax | ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ | ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ |
    ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ | ⟨s, hs, rfl⟩
  · exact Or.inl hax
  · exact Or.inr (Or.inl ⟨s₁, hsub s₁ hs₁, s₂, hsub s₂ hs₂, heq, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s₁, hsub s₁ hs₁, s₂, hsub s₂ hs₂, heq, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s₁, hsub s₁ hs₁, s₂, hsub s₂ hs₂, heq, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hsub s hs, rfl⟩)))

/-- A sequential $L$-proof list: each appended sequent is either an axiom of $L$ or derived
from previous items in the list by rules (r1)–(r4). -/
inductive IsProofList {V : Type*} (L : CyclicLogic) : List (Formula V × Formula V) → Prop
  /-- The empty list is vacuously a proof list. -/
  | nil : IsProofList L []
  /-- Appending a valid step extends a proof list. -/
  | snoc {xs : List (Formula V × Formula V)} {c : Formula V × Formula V} :
      IsProofList L xs → IsProofStep L xs c → IsProofList L (xs ++ [c])

/-- `IsProofListFor L xs A B` states that `xs` is a sequential $L$-proof whose last item is
$(A, B)$. -/
def IsProofListFor {V : Type*} (L : CyclicLogic) (xs : List (Formula V × Formula V))
    (A B : Formula V) : Prop :=
  IsProofList L xs ∧ xs.getLast? = some (A, B)

lemma isProofListFor_def {V : Type*} (L : CyclicLogic) (xs : List (Formula V × Formula V))
    (A B : Formula V) :
    IsProofListFor L xs A B ↔ IsProofList L xs ∧ xs.getLast? = some (A, B) := Iff.rfl

private lemma isProofList_append {V : Type*} {L : CyclicLogic}
    {xs ys : List (Formula V × Formula V)} (hxs : IsProofList L xs) (hys : IsProofList L ys) :
    IsProofList L (xs ++ ys) := by
  induction hys with
  | nil => simpa using hxs
  | @snoc ys c _ hstep ih =>
      rw [← List.append_assoc]
      exact .snoc ih (isProofStep_mono (fun s hs ↦ List.mem_append_right xs hs) hstep)

private lemma exists_isProofListFor_of_deriv {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (d : CyclicDeriv L A B) : ∃ xs, IsProofListFor L xs A B := by
  induction d with
  | @ax A B h =>
      refine ⟨[(A, B)], ?_, rfl⟩
      simpa using IsProofList.snoc .nil (Or.inl ⟨h⟩)
  | @r1 A B C _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨xs, hxs, hlast₁⟩
      rcases ih₂ with ⟨ys, hys, hlast₂⟩
      refine ⟨(xs ++ ys) ++ [(A, C)], .snoc (isProofList_append hxs hys) ?_, by simp⟩
      exact Or.inr (Or.inl ⟨(A, B), List.mem_append_left ys (List.mem_of_getLast? hlast₁),
        (B, C), List.mem_append_right xs (List.mem_of_getLast? hlast₂), rfl, rfl⟩)
  | @r2 A B C _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨xs, hxs, hlast₁⟩
      rcases ih₂ with ⟨ys, hys, hlast₂⟩
      refine ⟨(xs ++ ys) ++ [(A, .conj B C)], .snoc (isProofList_append hxs hys) ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inl ⟨(A, B), List.mem_append_left ys (List.mem_of_getLast? hlast₁),
        (A, C), List.mem_append_right xs (List.mem_of_getLast? hlast₂), rfl, rfl⟩))
  | @r3 A B C _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨xs, hxs, hlast₁⟩
      rcases ih₂ with ⟨ys, hys, hlast₂⟩
      refine ⟨(xs ++ ys) ++ [(.disj A B, C)], .snoc (isProofList_append hxs hys) ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(A, C),
        List.mem_append_left ys (List.mem_of_getLast? hlast₁),
        (B, C), List.mem_append_right xs (List.mem_of_getLast? hlast₂), rfl, rfl⟩)))
  | @r4 A B _ ih =>
      rcases ih with ⟨xs, hxs, hlast⟩
      refine ⟨xs ++ [(B.iterNeg 2, A.iterNeg 2)], .snoc hxs ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(A, B), List.mem_of_getLast? hlast, rfl⟩)))

private lemma provable_of_mem_isProofList {V : Type*} {L : CyclicLogic}
    {xs : List (Formula V × Formula V)} (hxs : IsProofList L xs) :
    ∀ s ∈ xs, Provable L s.1 s.2 := by
  induction hxs with
  | nil => intro _ hs; simp at hs
  | @snoc xs c _ hstep ih =>
      intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact ih s hs
      · rcases hstep with ⟨⟨hax⟩⟩ | ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ |
          ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ | ⟨s₁, hs₁, s₂, hs₂, heq, rfl⟩ | ⟨t, ht, rfl⟩
        · exact ⟨.ax hax⟩
        · rcases ih s₁ hs₁ with ⟨d₁⟩
          rcases ih s₂ hs₂ with ⟨d₂⟩
          exact ⟨.r1 d₁ (heq ▸ d₂)⟩
        · rcases ih s₁ hs₁ with ⟨d₁⟩
          rcases ih s₂ hs₂ with ⟨d₂⟩
          exact ⟨.r2 d₁ (heq ▸ d₂)⟩
        · rcases ih s₁ hs₁ with ⟨d₁⟩
          rcases ih s₂ hs₂ with ⟨d₂⟩
          exact ⟨.r3 d₁ (heq ▸ d₂)⟩
        · rcases ih t ht with ⟨dt⟩
          exact ⟨.r4 dt⟩

/-- Tree-based binary consequence provability `Formula.Provable` coincides with the existence of a
sequential $L$-proof list ending in $(A, B)$. -/
theorem provable_iff_exists_isProofListFor {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L A B ↔ ∃ xs, IsProofListFor L xs A B := by
  constructor
  · rintro ⟨d⟩
    exact exists_isProofListFor_of_deriv d
  · rintro ⟨xs, hxs, hlast⟩
    exact provable_of_mem_isProofList hxs (A, B) (List.mem_of_getLast? hlast)

end Formula

end Derivations

section DerivedRules

namespace Formula

namespace Provable

/-- Schema (a1): $A \wedge B \vdash_L A$. -/
theorem a1 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj A B) A := ⟨.ax (.common (.a1 A B))⟩

/-- Schema (a2): $A \wedge B \vdash_L B$. -/
theorem a2 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj A B) B := ⟨.ax (.common (.a2 A B))⟩

/-- Schema (a3): $B \vdash_L A \vee B$. -/
theorem a3 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L B (.disj A B) := ⟨.ax (.common (.a3 A B))⟩

/-- Schema (a4): $A \vdash_L A \vee B$. -/
theorem a4 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L A (.disj A B) := ⟨.ax (.common (.a4 A B))⟩

/-- Schema (a5): $A \vdash_L {\sim}^4 A$. -/
theorem a5 {V : Type*} (L : CyclicLogic) (A : Formula V) :
    Provable L A (A.iterNeg 4) := ⟨.ax (.common (.a5 A))⟩

/-- Schema (a6): ${\sim}^4 A \vdash_L A$. -/
theorem a6 {V : Type*} (L : CyclicLogic) (A : Formula V) :
    Provable L (A.iterNeg 4) A := ⟨.ax (.common (.a6 A))⟩

/-- Schema (a7): ${\sim}A \wedge {\sim}B \vdash_L {\sim}(A \wedge B)$. -/
theorem a7 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj (.neg A) (.neg B)) (.neg (.conj A B)) := ⟨.ax (.common (.a7 A B))⟩

/-- Schema (a8): ${\sim}(A \vee B) \vdash_L {\sim}A \vee {\sim}B$. -/
theorem a8 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.neg (.disj A B)) (.disj (.neg A) (.neg B)) := ⟨.ax (.common (.a8 A B))⟩

/-- Schema (a9): $A \wedge {\sim}^2 A \vdash_L B$. -/
theorem a9 {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj A (A.iterNeg 2)) B := ⟨.ax (.common (.a9 A B))⟩

/-- Schema (a10): $A \wedge (B \vee C) \vdash_L (A \wedge B) \vee (A \wedge C)$. -/
theorem a10 {V : Type*} (L : CyclicLogic) (A B C : Formula V) :
    Provable L (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C)) :=
  ⟨.ax (.common (.a10 A B C))⟩

/-- Schema (b1) in $\mathbf{CNL}_4^2$: ${\sim}(A \wedge B) \vdash {\sim}A \wedge {\sim}B$. -/
theorem b1 {V : Type*} (A B : Formula V) :
    Provable .cnl (.neg (.conj A B)) (.conj (.neg A) (.neg B)) := ⟨.ax (.cnl (.b1 A B))⟩

/-- Schema (b2) in $\mathbf{CNL}_4^2$: ${\sim}A \vee {\sim}B \vdash {\sim}(A \vee B)$. -/
theorem b2 {V : Type*} (A B : Formula V) :
    Provable .cnl (.disj (.neg A) (.neg B)) (.neg (.disj A B)) := ⟨.ax (.cnl (.b2 A B))⟩

/-- Schema (c1) in $\mathbf{CNLL}_4^2$: ${\sim}A \wedge {\sim}B \vdash {\sim}(A \vee B)$. -/
theorem c1 {V : Type*} (A B : Formula V) :
    Provable .cnll (.conj (.neg A) (.neg B)) (.neg (.disj A B)) := ⟨.ax (.cnll (.c1 A B))⟩

/-- Schema (c2) in $\mathbf{CNLL}_4^2$: ${\sim}(A \wedge B) \vdash {\sim}A \vee {\sim}B$. -/
theorem c2 {V : Type*} (A B : Formula V) :
    Provable .cnll (.neg (.conj A B)) (.disj (.neg A) (.neg B)) := ⟨.ax (.cnll (.c2 A B))⟩

/-- Schema (c3) in $\mathbf{CNLL}_4^2$: ${\sim}A \wedge {\sim}^2 A \vdash {\sim}(A \wedge B)$. -/
theorem c3 {V : Type*} (A B : Formula V) :
    Provable .cnll (.conj (.neg A) (A.iterNeg 2)) (.neg (.conj A B)) := ⟨.ax (.cnll (.c3 A B))⟩

/-- Schema (c4) in $\mathbf{CNLL}_4^2$: $A \wedge {\sim}A \vdash {\sim}(A \vee B)$. -/
theorem c4 {V : Type*} (A B : Formula V) :
    Provable .cnll (.conj A (.neg A)) (.neg (.disj A B)) := ⟨.ax (.cnll (.c4 A B))⟩

/-- Schema (c5) in $\mathbf{CNLL}_4^2$: ${\sim}(A \vee B) \vdash {\sim}A \vee B$. -/
theorem c5 {V : Type*} (A B : Formula V) :
    Provable .cnll (.neg (.disj A B)) (.disj (.neg A) B) := ⟨.ax (.cnll (.c5 A B))⟩

/-- Schema (c6) in $\mathbf{CNLL}_4^2$: ${\sim}(A \vee B) \vdash {\sim}(B \vee A)$. -/
theorem c6 {V : Type*} (A B : Formula V) :
    Provable .cnll (.neg (.disj A B)) (.neg (.disj B A)) := ⟨.ax (.cnll (.c6 A B))⟩

/-- Schema (c7) in $\mathbf{CNLL}_4^2$: ${\sim}(A \wedge B) \vdash {\sim}(B \wedge A)$. -/
theorem c7 {V : Type*} (A B : Formula V) :
    Provable .cnll (.neg (.conj A B)) (.neg (.conj B A)) := ⟨.ax (.cnll (.c7 A B))⟩

/-- Schema (c8) in $\mathbf{CNLL}_4^2$:
$({\sim}(A \vee B) \wedge {\sim}(A \wedge B)) \vdash {\sim}A \wedge {\sim}B$. -/
theorem c8 {V : Type*} (A B : Formula V) :
    Provable .cnll (.conj (.neg (.disj A B)) (.neg (.conj A B))) (.conj (.neg A) (.neg B)) :=
  ⟨.ax (.cnll (.c8 A B))⟩

/-- Rule (r1) (cut / transitivity): $A \vdash_L B$ and $B \vdash_L C$ imply $A \vdash_L C$. -/
theorem r1 {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (h₁ : Provable L A B) (h₂ : Provable L B C) : Provable L A C := by
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  exact ⟨.r1 d₁ d₂⟩

/-- Rule (r2) (conjunction introduction): $A \vdash_L B$ and $A \vdash_L C$ imply
$A \vdash_L B \wedge C$. -/
theorem r2 {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (h₁ : Provable L A B) (h₂ : Provable L A C) : Provable L A (.conj B C) := by
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  exact ⟨.r2 d₁ d₂⟩

/-- Rule (r3) (disjunction elimination): $A \vdash_L C$ and $B \vdash_L C$ imply
$A \vee B \vdash_L C$. -/
theorem r3 {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (h₁ : Provable L A C) (h₂ : Provable L B C) : Provable L (.disj A B) C := by
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  exact ⟨.r3 d₁ d₂⟩

/-- Rule (r4) (double-negation contraposition): $A \vdash_L B$ implies
${\sim}^2 B \vdash_L {\sim}^2 A$. -/
theorem r4 {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (h : Provable L A B) : Provable L (B.iterNeg 2) (A.iterNeg 2) := by
  rcases h with ⟨d⟩
  exact ⟨.r4 d⟩

/-- Reflexivity of binary consequence provability: $A \vdash_L A$. -/
theorem refl {V : Type*} (L : CyclicLogic) (A : Formula V) : Provable L A A :=
  r1 (a5 L A) (a6 L A)

/-- Provability is closed under uniform substitution `Formula.bind`. -/
theorem bind {V W : Type*} {L : CyclicLogic} (σ : V → Formula W) {A B : Formula V}
    (h : Provable L A B) : Provable L (A.bind σ) (B.bind σ) := by
  rcases h with ⟨d⟩
  exact ⟨d.bind σ⟩

/-- Provability is closed under variable renaming `Formula.map`. -/
theorem map {V W : Type*} {L : CyclicLogic} (f : V → W) {A B : Formula V}
    (h : Provable L A B) : Provable L (A.map f) (B.map f) := by
  simpa [Formula.map_eq_bind] using bind (fun p ↦ .var (f p)) h

/-- Commutativity of conjunction: $A \wedge B \vdash_L B \wedge A$. -/
theorem conj_comm {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj A B) (.conj B A) :=
  r2 (a2 L A B) (a1 L A B)

/-- Commutativity of disjunction: $A \vee B \vdash_L B \vee A$. -/
theorem disj_comm {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.disj A B) (.disj B A) :=
  r3 (a3 L B A) (a4 L B A)

/-- Monotonicity of conjunction: $A \vdash_L A'$ and $B \vdash_L B'$ imply
$A \wedge B \vdash_L A' \wedge B'$. -/
theorem conj_mono {V : Type*} {L : CyclicLogic} {A A' B B' : Formula V}
    (hA : Provable L A A') (hB : Provable L B B') : Provable L (.conj A B) (.conj A' B') :=
  r2 (r1 (a1 L A B) hA) (r1 (a2 L A B) hB)

/-- Monotonicity of disjunction: $A \vdash_L A'$ and $B \vdash_L B'$ imply
$A \vee B \vdash_L A' \vee B'$. -/
theorem disj_mono {V : Type*} {L : CyclicLogic} {A A' B B' : Formula V}
    (hA : Provable L A A') (hB : Provable L B B') : Provable L (.disj A B) (.disj A' B') :=
  r3 (r1 hA (a4 L A' B')) (r1 hB (a3 L A' B'))

end Provable

/-- Half De Morgan law (1) in $\mathbf{CNL}_4^2$:
${\sim}A \wedge {\sim}B \vdash_{\mathbf{CNL}_4^2} {\sim}(A \vee B)$. -/
theorem provable_cnl_halfdm_one {V : Type*} (A B : Formula V) :
    Provable .cnl (.conj (.neg A) (.neg B)) (.neg (.disj A B)) :=
  .r1 (.r1 (.a1 .cnl (.neg A) (.neg B)) (.a4 .cnl (.neg A) (.neg B))) (.b2 A B)

/-- Half De Morgan law (2) in $\mathbf{CNL}_4^2$:
${\sim}(A \wedge B) \vdash_{\mathbf{CNL}_4^2} {\sim}A \vee {\sim}B$. -/
theorem provable_cnl_halfdm_two {V : Type*} (A B : Formula V) :
    Provable .cnl (.neg (.conj A B)) (.disj (.neg A) (.neg B)) :=
  .r1 (.b1 A B) (.r1 (.a1 .cnl (.neg A) (.neg B)) (.a4 .cnl (.neg A) (.neg B)))

/-- Double-negation De Morgan law (De1, forward) in both logics:
${\sim}^2 A \wedge {\sim}^2 B \vdash_L {\sim}^2 (A \vee B)$. -/
theorem provable_de1_left {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.conj (A.iterNeg 2) (B.iterNeg 2)) ((Formula.disj A B).iterNeg 2) := by
  have hA : Provable L A ((Formula.conj (A.iterNeg 2) (B.iterNeg 2)).iterNeg 2) := by
    have h₁ := Provable.r4 (.a1 L (A.iterNeg 2) (B.iterNeg 2))
    rw [← Formula.iterNeg_add 2 2] at h₁
    exact .r1 (.a5 L A) h₁
  have hB : Provable L B ((Formula.conj (A.iterNeg 2) (B.iterNeg 2)).iterNeg 2) := by
    have h₂ := Provable.r4 (.a2 L (A.iterNeg 2) (B.iterNeg 2))
    rw [← Formula.iterNeg_add 2 2] at h₂
    exact .r1 (.a5 L B) h₂
  have hdisj := Provable.r4 (.r3 hA hB)
  rw [← Formula.iterNeg_add 2 2] at hdisj
  exact .r1 (.a5 L _) hdisj

/-- Double-negation De Morgan law (De1, converse) in both logics:
${\sim}^2 (A \vee B) \vdash_L {\sim}^2 A \wedge {\sim}^2 B$. -/
theorem provable_de1_right {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L ((Formula.disj A B).iterNeg 2) (.conj (A.iterNeg 2) (B.iterNeg 2)) :=
  .r2 (.r4 (.a4 L A B)) (.r4 (.a3 L A B))

/-- Double-negation De Morgan law (De2, forward) in both logics:
${\sim}^2 A \vee {\sim}^2 B \vdash_L {\sim}^2 (A \wedge B)$. -/
theorem provable_de2_left {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L (.disj (A.iterNeg 2) (B.iterNeg 2)) ((Formula.conj A B).iterNeg 2) :=
  .r3 (.r4 (.a1 L A B)) (.r4 (.a2 L A B))

/-- Double-negation De Morgan law (De2, converse) in both logics:
${\sim}^2 (A \wedge B) \vdash_L {\sim}^2 A \vee {\sim}^2 B$. -/
theorem provable_de2_right {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L ((Formula.conj A B).iterNeg 2) (.disj (A.iterNeg 2) (B.iterNeg 2)) := by
  have hA : Provable L ((Formula.disj (A.iterNeg 2) (B.iterNeg 2)).iterNeg 2) A := by
    have h₁ := Provable.r4 (.a4 L (A.iterNeg 2) (B.iterNeg 2))
    rw [← Formula.iterNeg_add 2 2] at h₁
    exact .r1 h₁ (.a6 L A)
  have hB : Provable L ((Formula.disj (A.iterNeg 2) (B.iterNeg 2)).iterNeg 2) B := by
    have h₂ := Provable.r4 (.a3 L (A.iterNeg 2) (B.iterNeg 2))
    rw [← Formula.iterNeg_add 2 2] at h₂
    exact .r1 h₂ (.a6 L B)
  have hconj := Provable.r4 (.r2 hA hB)
  rw [← Formula.iterNeg_add 2 2] at hconj
  exact .r1 hconj (.a6 L _)

/-- Derivable law of excluded middle (T) for double cyclic negation in both logics:
$B \vdash_L A \vee {\sim}^2 A$. -/
theorem provable_tertium {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L B (.disj A (A.iterNeg 2)) := by
  have hA : Provable L ((Formula.disj A (A.iterNeg 2)).iterNeg 2) A := by
    have h₁ := Provable.r4 (.a3 L A (A.iterNeg 2))
    rw [← Formula.iterNeg_add 2 2] at h₁
    exact .r1 h₁ (.a6 L A)
  have hNA : Provable L ((Formula.disj A (A.iterNeg 2)).iterNeg 2) (A.iterNeg 2) :=
    .r4 (.a4 L A (A.iterNeg 2))
  have hbot : Provable L ((Formula.disj A (A.iterNeg 2)).iterNeg 2) (B.iterNeg 2) :=
    .r1 (.r2 hA hNA) (.a9 L A (B.iterNeg 2))
  have hcontra := Provable.r4 hbot
  rw [← Formula.iterNeg_add 2 2, ← Formula.iterNeg_add 2 2] at hcontra
  exact .r1 (.a5 L B) (.r1 hcontra (.a6 L (.disj A (A.iterNeg 2))))

/-- Finite nonempty conjunctions built from formulas in a set $\Gamma$. -/
inductive IsFinConj {V : Type*} (Γ : Set (Formula V)) : Formula V → Prop
  /-- Any single member of $\Gamma$ is a finite conjunction from $\Gamma$. -/
  | mem {A : Formula V} : A ∈ Γ → IsFinConj Γ A
  /-- Conjunction of two finite conjunctions from $\Gamma$. -/
  | conj {A B : Formula V} : IsFinConj Γ A → IsFinConj Γ B → IsFinConj Γ (.conj A B)

/-- A finite conjunction from $\Gamma$ remains a finite conjunction from any superset $\Delta$. -/
lemma IsFinConj.mono {V : Type*} {Γ Δ : Set (Formula V)} (hsub : Γ ⊆ Δ) {E : Formula V}
    (hE : IsFinConj Γ E) : IsFinConj Δ E := by
  induction hE with
  | mem h => exact .mem (hsub h)
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂

/-- Set consequence $\Gamma \vdash_L B$: some finite nonempty conjunction $E$ of elements of
$\Gamma$ satisfies $E \vdash_L B$. -/
def SetProvable {V : Type*} (L : CyclicLogic) (Γ : Set (Formula V)) (B : Formula V) : Prop :=
  ∃ E : Formula V, IsFinConj Γ E ∧ Provable L E B

lemma setProvable_def {V : Type*} (L : CyclicLogic) (Γ : Set (Formula V)) (B : Formula V) :
    SetProvable L Γ B ↔ ∃ E : Formula V, IsFinConj Γ E ∧ Provable L E B := Iff.rfl

/-- `Formula.SetProvable` is monotone with respect to set inclusion. -/
theorem SetProvable.mono {V : Type*} {L : CyclicLogic} {Γ Δ : Set (Formula V)} (hsub : Γ ⊆ Δ)
    {B : Formula V} (h : SetProvable L Γ B) : SetProvable L Δ B := by
  rcases h with ⟨E, hE, hEB⟩
  exact ⟨E, hE.mono hsub, hEB⟩

/-- Any formula $A \in \Gamma$ is set-provable from $\Gamma$. -/
theorem SetProvable.mem {V : Type*} (L : CyclicLogic) {Γ : Set (Formula V)} {A : Formula V}
    (hA : A ∈ Γ) : SetProvable L Γ A :=
  ⟨A, .mem hA, .refl L A⟩

/-- `Formula.SetProvable` is closed under sequent provability:
$\Gamma \vdash_L A$ and $A \vdash_L B$ imply $\Gamma \vdash_L B$. -/
theorem SetProvable.provable {V : Type*} {L : CyclicLogic} {Γ : Set (Formula V)}
    {A B : Formula V} (hA : SetProvable L Γ A) (hAB : Provable L A B) : SetProvable L Γ B := by
  rcases hA with ⟨E, hE, hEA⟩
  exact ⟨E, hE, .r1 hEA hAB⟩

/-- `Formula.SetProvable` is closed under conjunction:
$\Gamma \vdash_L A$ and $\Gamma \vdash_L B$ imply $\Gamma \vdash_L A \wedge B$. -/
theorem SetProvable.conj {V : Type*} {L : CyclicLogic} {Γ : Set (Formula V)}
    {A B : Formula V} (hA : SetProvable L Γ A) (hB : SetProvable L Γ B) :
    SetProvable L Γ (.conj A B) := by
  rcases hA with ⟨E₁, hE₁, h₁⟩
  rcases hB with ⟨E₂, hE₂, h₂⟩
  exact ⟨.conj E₁ E₂, .conj hE₁ hE₂, .conj_mono h₁ h₂⟩

private lemma exists_finConj_insert_deriv {V : Type*} (L : CyclicLogic) {Γ : Set (Formula V)}
    (hne : Γ.Nonempty) (C : Formula V) {X : Formula V} (hX : IsFinConj (insert C Γ) X) :
    ∃ E : Formula V, IsFinConj Γ E ∧ Provable L (.conj E C) X := by
  induction hX with
  | @mem X hX =>
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · rcases hne with ⟨A₀, hA₀⟩
        exact ⟨A₀, .mem hA₀, .a2 L A₀ X⟩
      · exact ⟨X, .mem hXΓ, .a1 L X C⟩
  | conj _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨E₁, hE₁, hd₁⟩
      rcases ih₂ with ⟨E₂, hE₂, hd₂⟩
      refine ⟨.conj E₁ E₂, .conj hE₁ hE₂, .r2 ?_ ?_⟩
      · exact .r1 (.conj_mono (.a1 L E₁ E₂) (.refl L C)) hd₁
      · exact .r1 (.conj_mono (.a2 L E₁ E₂) (.refl L C)) hd₂

/-- Single-formula extension characterization: when $\Gamma$ is nonempty,
$\Gamma \cup \{C\} \vdash_L B$ yields a finite conjunction $E$ of elements of $\Gamma$ with
$E \wedge C \vdash_L B$. -/
theorem SetProvable.exists_conj_deriv_of_insert {V : Type*} {L : CyclicLogic}
    {Γ : Set (Formula V)} (hne : Γ.Nonempty) {C B : Formula V}
    (h : SetProvable L (insert C Γ) B) :
    ∃ E : Formula V, IsFinConj Γ E ∧ Provable L (.conj E C) B := by
  rcases h with ⟨X, hX, hXB⟩
  rcases exists_finConj_insert_deriv L hne C hX with ⟨E, hE, hEX⟩
  exact ⟨E, hE, .r1 hEX hXB⟩

/-- Disjunction elimination for set consequence via rules (r3), (a10), and (r1):
if $\Gamma \cup \{C\} \vdash_L B$, $\Gamma \cup \{D\} \vdash_L B$, and $C \vee D \in \Gamma$,
then $\Gamma \vdash_L B$. -/
theorem SetProvable.disj_elim {V : Type*} {L : CyclicLogic} {Γ : Set (Formula V)}
    {C D B : Formula V} (hdisj : .disj C D ∈ Γ)
    (hC : SetProvable L (insert C Γ) B) (hD : SetProvable L (insert D Γ) B) :
    SetProvable L Γ B := by
  have hne : Γ.Nonempty := ⟨.disj C D, hdisj⟩
  rcases hC.exists_conj_deriv_of_insert hne with ⟨E₁, hE₁, hd₁⟩
  rcases hD.exists_conj_deriv_of_insert hne with ⟨E₂, hE₂, hd₂⟩
  refine ⟨.conj (.conj E₁ E₂) (.disj C D), .conj (.conj hE₁ hE₂) (.mem hdisj), ?_⟩
  have hc : Provable L (.conj (.conj E₁ E₂) C) B :=
    .r1 (.conj_mono (.a1 L E₁ E₂) (.refl L C)) hd₁
  have hd : Provable L (.conj (.conj E₁ E₂) D) B :=
    .r1 (.conj_mono (.a2 L E₁ E₂) (.refl L D)) hd₂
  exact .r1 (.a10 L (.conj E₁ E₂) C D) (.r3 hc hd)

/-- Concrete non-vacuity witness for syntactic provability in $\mathbf{CNL}_4^2$:
$p_0 \wedge p_1 \vdash_{\mathbf{CNL}_4^2} p_0$. -/
theorem exists_provable_cnl : ∃ A B : Formula (Fin 2), Provable .cnl A B :=
  ⟨.conj (.var 0) (.var 1), .var 0, .a1 .cnl (.var 0) (.var 1)⟩

/-- Concrete non-vacuity witness for syntactic provability in $\mathbf{CNLL}_4^2$:
$p_0 \wedge p_1 \vdash_{\mathbf{CNLL}_4^2} p_0$. -/
theorem exists_provable_cnll : ∃ A B : Formula (Fin 2), Provable .cnll A B :=
  ⟨.conj (.var 0) (.var 1), .var 0, .a1 .cnll (.var 0) (.var 1)⟩

end Formula

end DerivedRules

end Papers.arxiv_2204_06733
