module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v2),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_06217.SyntaxAndContexts

/-!
# Types and Named-Variable Contexts for the Multimodal Lambda Calculus

Formalization of pre-types, well-formed types, named-variable pre-contexts, bound-variable
freshness and uniqueness, well-formed term contexts, the lock-composition homomorphism, context
equality modulo the lock laws, and quotient term contexts from Section 5 of G. A. Kavvos and
Daniel Gratzer, *Under Lock and Key: A Proof System for a Multimodal Logic* (arXiv:2211.06217v2,
`smtt.tex`).

## Main declarations

- **Types**: `MultimodalLogic.PreType`, `PreType.prod`, `PreType.sum`, and `PreFormula.IsType`.
- **Named-variable pre-contexts and freshness**: `MultimodalLogic.TermPreContext`,
  `TermPreContext.erase`, `TermPreContext.append`, `TermPreContext.MemVar`,
  `TermPreContext.DisjointVars`, and `TermPreContext.NoDupVars`.
- **Well-formed term contexts and `locks`**: `TermPreContext.IsCx`, `TermPreContext.IsExt`,
  `TermPreContext.isCx_iff_noDupVars_and_erase`, `TermPreContext.isExt_iff_noDupVars_and_erase`,
  `TermPreContext.isCx_append_iff`, `TermPreContext.IsExt.append_iff`, `TermPreContext.locks`,
  `TermPreContext.locks_append`, and `TermPreContext.locks_erase`.
- **Term-context equality and quotient contexts**: `MultimodalLogic.EqTermCx`,
  `EqTermCx.memVar_iff`, `EqTermCx.left_isCx`, `EqTermCx.right_isCx`, `EqTermCx.erase`,
  `EqTermCx.locks_eq`, `MultimodalLogic.TermCtx`, `TermCtx.lock_id`, `TermCtx.lock_comp`, and
  `TermCtx.locks`.

## Source correspondence

- `smtt.tex` (Section 5, lines 1446–1551):
  `\label{section:terms}`, pre-types and type formation rules (lines 1449–1506), named-variable
  context formation and variable uniqueness (lines 1507–1535), and the `locks` homomorphism on
  concatenated term pre-contexts (lines 1536–1550).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u' u''

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Pre-types and well-formed types -/

/-- Pre-types of the multimodal lambda calculus coincide with multimodal pre-formulas. -/
abbrev PreType (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') :
    Type (max u v u') :=
  PreFormula M PropVar

namespace PreType

section TypeSyntax

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Product type `A × B`, corresponding under Curry–Howard to conjunction `A ∧ B`. -/
abbrev prod (A B : PreType M PropVar) : PreType M PropVar := PreFormula.conj A B

/-- Sum type `A + B`, corresponding under Curry–Howard to disjunction `A ∨ B`. -/
abbrev sum (A B : PreType M PropVar) : PreType M PropVar := PreFormula.disj A B

end TypeSyntax

end PreType

namespace PreFormula

/-- Type well-formedness judgement `A type @ m`, identical to `A.IsWff m`. -/
abbrev IsType {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}
    (A : PreFormula M PropVar) (m : M) : Prop :=
  A.IsWff m

end PreFormula

/-! ### Named-variable pre-contexts, erasure, and variable freshness -/

/-- Raw syntax of named-variable pre-contexts built from the empty context, unique variable
bindings `x : (μ | A)`, and contravariant locks `🔒_μ`. -/
inductive TermPreContext (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u')
    (TermVar : Type u'') : Type (max u v u' u'') where
  /-- Empty context `·`. -/
  | emp : TermPreContext M PropVar TermVar
  /-- Named tagged assumption extension `Γ, x : (μ | A)`. -/
  | ext : TermPreContext M PropVar TermVar → TermVar → {n m : M} → (n ⟶ m) →
      PreFormula M PropVar → TermPreContext M PropVar TermVar
  /-- Contravariant lock extension `Γ, 🔒_μ`. -/
  | lock : TermPreContext M PropVar TermVar → {n m : M} → (n ⟶ m) →
      TermPreContext M PropVar TermVar

namespace TermPreContext

section SyntaxAndVars

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Variable-name erasure mapping a term pre-context to its underlying logical `PreContext`. -/
def erase : TermPreContext M PropVar TermVar → PreContext M PropVar
  | .emp => .emp
  | .ext Γ _ μ A => Γ.erase.ext μ A
  | .lock Γ μ => Γ.erase.lock μ

@[simp, grind =] theorem erase_emp :
    (emp : TermPreContext M PropVar TermVar).erase = .emp := by rfl

@[simp, grind =] theorem erase_ext (Γ : TermPreContext M PropVar TermVar) (x : TermVar)
    {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) :
    (Γ.ext x μ A).erase = Γ.erase.ext μ A := by rfl

@[simp, grind =] theorem erase_lock (Γ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) :
    (Γ.lock μ).erase = Γ.erase.lock μ := by rfl

/-- Concatenation `Γ, Δ` of term pre-contexts by structural recursion on `Δ`. -/
def append (Γ : TermPreContext M PropVar TermVar) :
    TermPreContext M PropVar TermVar → TermPreContext M PropVar TermVar
  | .emp => Γ
  | .ext Δ x μ A => (Γ.append Δ).ext x μ A
  | .lock Δ μ => (Γ.append Δ).lock μ

@[simp, grind =] theorem append_emp (Γ : TermPreContext M PropVar TermVar) :
    Γ.append .emp = Γ := by rfl

@[simp, grind =] theorem emp_append (Γ : TermPreContext M PropVar TermVar) :
    (emp : TermPreContext M PropVar TermVar).append Γ = Γ := by
  induction Γ with
  | emp => rfl
  | ext Δ x μ A ih => simp [append, ih]
  | lock Δ μ ih => simp [append, ih]

@[simp, grind =] theorem append_ext (Γ Δ : TermPreContext M PropVar TermVar) (x : TermVar)
    {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) :
    Γ.append (Δ.ext x μ A) = (Γ.append Δ).ext x μ A := by rfl

@[simp, grind =] theorem append_lock (Γ Δ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) :
    Γ.append (Δ.lock μ) = (Γ.append Δ).lock μ := by rfl

/-- Concatenation of term pre-contexts is associative. -/
@[simp, grind =] theorem append_assoc (Γ Δ Θ : TermPreContext M PropVar TermVar) :
    (Γ.append Δ).append Θ = Γ.append (Δ.append Θ) := by
  induction Θ with
  | emp => rfl
  | ext Θ x μ A ih => simp [ih]
  | lock Θ μ ih => simp [ih]

/-- Variable erasure is a strict homomorphism with respect to context concatenation. -/
@[simp, grind =] theorem erase_append (Γ Δ : TermPreContext M PropVar TermVar) :
    (Γ.append Δ).erase = Γ.erase.append Δ.erase := by
  induction Δ with
  | emp => simp
  | ext Δ x μ A ih => simp [ih]
  | lock Δ μ ih => simp [ih]

/-- Membership of a variable name `x` among the assumptions declared in `Γ`. -/
def MemVar : TermPreContext M PropVar TermVar → TermVar → Prop
  | .emp, _ => False
  | .ext Γ y _ _, x => x = y ∨ Γ.MemVar x
  | .lock Γ _, x => Γ.MemVar x

@[simp] theorem memVar_emp (x : TermVar) :
    ¬ (emp : TermPreContext M PropVar TermVar).MemVar x := by simp [MemVar]

@[simp, grind =] theorem memVar_ext_iff (Γ : TermPreContext M PropVar TermVar) (y : TermVar)
    {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) (x : TermVar) :
    (Γ.ext y μ A).MemVar x ↔ x = y ∨ Γ.MemVar x := by rfl

@[simp, grind =] theorem memVar_lock_iff (Γ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) (x : TermVar) :
    (Γ.lock μ).MemVar x ↔ Γ.MemVar x := by rfl

@[simp, grind =] theorem memVar_append_iff (Γ Δ : TermPreContext M PropVar TermVar)
    (x : TermVar) :
    (Γ.append Δ).MemVar x ↔ Γ.MemVar x ∨ Δ.MemVar x := by
  induction Δ with
  | emp => simp
  | ext Δ y μ A ih => simp [ih]; tauto
  | lock Δ μ ih => simp [ih]

/-- Disjointness of declared variable names between two term pre-contexts. -/
def DisjointVars (Γ Δ : TermPreContext M PropVar TermVar) : Prop :=
  ∀ x, ¬ (Γ.MemVar x ∧ Δ.MemVar x)

theorem disjointVars_def (Γ Δ : TermPreContext M PropVar TermVar) :
    Γ.DisjointVars Δ ↔ ∀ x, ¬ (Γ.MemVar x ∧ Δ.MemVar x) := by rfl

/-- Symmetry of variable disjointness. -/
theorem DisjointVars.symm {Γ Δ : TermPreContext M PropVar TermVar}
    (h : Γ.DisjointVars Δ) : Δ.DisjointVars Γ :=
  fun x ⟨hΔ, hΓ⟩ ↦ h x ⟨hΓ, hΔ⟩

theorem DisjointVars.not_mem_right {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar}
    (h : Γ.DisjointVars Δ) (hx : Γ.MemVar x) : ¬ Δ.MemVar x :=
  fun hxΔ ↦ h x ⟨hx, hxΔ⟩

theorem DisjointVars.not_mem_left {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar}
    (h : Γ.DisjointVars Δ) (hx : Δ.MemVar x) : ¬ Γ.MemVar x :=
  fun hxΓ ↦ h x ⟨hxΓ, hx⟩

@[simp] theorem disjointVars_emp_left (Δ : TermPreContext M PropVar TermVar) :
    (emp : TermPreContext M PropVar TermVar).DisjointVars Δ := fun _ ⟨h, _⟩ ↦ h

@[simp] theorem disjointVars_emp_right (Γ : TermPreContext M PropVar TermVar) :
    Γ.DisjointVars .emp := fun _ ⟨_, h⟩ ↦ h

@[simp] theorem disjointVars_ext_left_iff (Γ Δ : TermPreContext M PropVar TermVar)
    (x : TermVar) {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) :
    (Γ.ext x μ A).DisjointVars Δ ↔ ¬ Δ.MemVar x ∧ Γ.DisjointVars Δ := by
  simp only [DisjointVars, memVar_ext_iff]
  exact ⟨fun h ↦ ⟨fun hx ↦ h x ⟨Or.inl rfl, hx⟩, fun y ⟨hΓ, hΔ⟩ ↦ h y ⟨Or.inr hΓ, hΔ⟩⟩,
    by rintro ⟨hx, h⟩ y ⟨rfl | hΓ, hΔ⟩; exacts [hx hΔ, h y ⟨hΓ, hΔ⟩]⟩

@[simp] theorem disjointVars_ext_right_iff (Γ Δ : TermPreContext M PropVar TermVar)
    (x : TermVar) {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) :
    Γ.DisjointVars (Δ.ext x μ A) ↔ ¬ Γ.MemVar x ∧ Γ.DisjointVars Δ := by
  simp only [DisjointVars, memVar_ext_iff]
  exact ⟨fun h ↦ ⟨fun hx ↦ h x ⟨hx, Or.inl rfl⟩, fun y ⟨hΓ, hΔ⟩ ↦ h y ⟨hΓ, Or.inr hΔ⟩⟩,
    by rintro ⟨hx, h⟩ y ⟨hΓ, rfl | hΔ⟩; exacts [hx hΓ, h y ⟨hΓ, hΔ⟩]⟩

@[simp] theorem disjointVars_lock_left_iff (Γ Δ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) :
    (Γ.lock μ).DisjointVars Δ ↔ Γ.DisjointVars Δ := by rfl

@[simp] theorem disjointVars_lock_right_iff (Γ Δ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) :
    Γ.DisjointVars (Δ.lock μ) ↔ Γ.DisjointVars Δ := by rfl

@[simp] theorem disjointVars_append_left_iff (Γ₁ Γ₂ Δ : TermPreContext M PropVar TermVar) :
    (Γ₁.append Γ₂).DisjointVars Δ ↔ Γ₁.DisjointVars Δ ∧ Γ₂.DisjointVars Δ := by
  simp only [DisjointVars, memVar_append_iff]
  exact ⟨fun h ↦ ⟨fun x ⟨h₁, hΔ⟩ ↦ h x ⟨Or.inl h₁, hΔ⟩,
    fun x ⟨h₂, hΔ⟩ ↦ h x ⟨Or.inr h₂, hΔ⟩⟩,
    fun ⟨h₁, h₂⟩ x ⟨h₁₂, hΔ⟩ ↦ h₁₂.elim (fun hx ↦ h₁ x ⟨hx, hΔ⟩) (fun hx ↦ h₂ x ⟨hx, hΔ⟩)⟩

@[simp] theorem disjointVars_append_right_iff (Γ Δ₁ Δ₂ : TermPreContext M PropVar TermVar) :
    Γ.DisjointVars (Δ₁.append Δ₂) ↔ Γ.DisjointVars Δ₁ ∧ Γ.DisjointVars Δ₂ := by
  simp only [DisjointVars, memVar_append_iff]
  exact ⟨fun h ↦ ⟨fun x ⟨hΓ, h₁⟩ ↦ h x ⟨hΓ, Or.inl h₁⟩,
    fun x ⟨hΓ, h₂⟩ ↦ h x ⟨hΓ, Or.inr h₂⟩⟩,
    fun ⟨h₁, h₂⟩ x ⟨hΓ, h₁₂⟩ ↦ h₁₂.elim (fun hx ↦ h₁ x ⟨hΓ, hx⟩) (fun hx ↦ h₂ x ⟨hΓ, hx⟩)⟩

/-- Pairwise uniqueness of bound variable names across all assumptions in a pre-context. -/
def NoDupVars : TermPreContext M PropVar TermVar → Prop
  | .emp => True
  | .ext Γ x _ _ => ¬ Γ.MemVar x ∧ Γ.NoDupVars
  | .lock Γ _ => Γ.NoDupVars

@[simp] theorem noDupVars_emp : (emp : TermPreContext M PropVar TermVar).NoDupVars := trivial

@[simp] theorem noDupVars_ext_iff (Γ : TermPreContext M PropVar TermVar) (x : TermVar)
    {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar) :
    (Γ.ext x μ A).NoDupVars ↔ ¬ Γ.MemVar x ∧ Γ.NoDupVars := by rfl

@[simp] theorem noDupVars_lock_iff (Γ : TermPreContext M PropVar TermVar)
    {n m : M} (μ : n ⟶ m) :
    (Γ.lock μ).NoDupVars ↔ Γ.NoDupVars := by rfl

/-- `Γ, Δ` has unique variable names iff `Γ` and `Δ` each have unique variable names and are
mutually disjoint. -/
@[simp] theorem noDupVars_append_iff (Γ Δ : TermPreContext M PropVar TermVar) :
    (Γ.append Δ).NoDupVars ↔ Γ.NoDupVars ∧ Δ.NoDupVars ∧ Γ.DisjointVars Δ := by
  induction Δ with
  | emp => simp
  | ext Δ x μ A ih => simp only [append_ext, noDupVars_ext_iff, memVar_append_iff,
      disjointVars_ext_right_iff, ih]; tauto
  | lock Δ μ ih => simp [ih]

/-! ### Well-formed term contexts, typed suffixes, and `locks` -/

/-- Well-formedness judgement `Γ ctx @ m` for named-variable term pre-contexts, enforcing both
modal boundary typing and freshness of every newly bound variable. -/
inductive IsCx : TermPreContext M PropVar TermVar → M → Prop where
  /-- The empty context is well-formed at every mode `m`. -/
  | emp {m : M} : IsCx .emp m
  /-- Extending `Γ` at `m` by a fresh variable `x : (μ | A)` with `μ : n ⟶ m` and `A type @ n`. -/
  | ext {Γ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M}
      (hΓ : IsCx Γ m) (hx : ¬ Γ.MemVar x) (μ : n ⟶ m)
      {A : PreFormula M PropVar} (hA : A.IsWff n) : IsCx (Γ.ext x μ A) m
  /-- Locking `Γ` at `m` by `μ : n ⟶ m` transports the context contravariantly to `n`. -/
  | lock {Γ : TermPreContext M PropVar TermVar} {n m : M}
      (hΓ : IsCx Γ m) (μ : n ⟶ m) : IsCx (Γ.lock μ) n

@[simp] theorem isCx_emp (m : M) : (emp : TermPreContext M PropVar TermVar).IsCx m := .emp

@[simp] theorem isCx_ext_iff {Γ : TermPreContext M PropVar TermVar} {x : TermVar}
    {n m k : M} {μ : n ⟶ m} {A : PreFormula M PropVar} :
    (Γ.ext x μ A).IsCx k ↔ k = m ∧ Γ.IsCx m ∧ ¬ Γ.MemVar x ∧ A.IsWff n :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›, ‹_›, ‹_›⟩,
    fun ⟨hk, hΓ, hx, hA⟩ ↦ hk ▸ hΓ.ext hx μ hA⟩

@[simp] theorem isCx_lock_iff {Γ : TermPreContext M PropVar TermVar} {n m k : M}
    {μ : n ⟶ m} :
    (Γ.lock μ).IsCx k ↔ k = n ∧ Γ.IsCx m :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›⟩, fun ⟨hk, hΓ⟩ ↦ hk ▸ hΓ.lock μ⟩

/-- Exact characterization: a term pre-context is well-formed iff its bound variables are
pairwise distinct and its variable erasure is a well-formed logical pre-context. -/
theorem isCx_iff_noDupVars_and_erase {Γ : TermPreContext M PropVar TermVar} {m : M} :
    Γ.IsCx m ↔ Γ.NoDupVars ∧ Γ.erase.IsCx m := by
  induction Γ generalizing m with
  | emp => simp
  | ext Γ x μ A ih => simp only [isCx_ext_iff, noDupVars_ext_iff, erase_ext,
      PreContext.isCx_ext_iff, ih]; tauto
  | lock Γ μ ih => simp only [isCx_lock_iff, noDupVars_lock_iff, erase_lock,
      PreContext.isCx_lock_iff, ih]; tauto

theorem IsCx.noDupVars {Γ : TermPreContext M PropVar TermVar} {m : M} (h : Γ.IsCx m) :
    Γ.NoDupVars := (isCx_iff_noDupVars_and_erase.mp h).1

theorem IsCx.erase {Γ : TermPreContext M PropVar TermVar} {m : M} (h : Γ.IsCx m) :
    Γ.erase.IsCx m := (isCx_iff_noDupVars_and_erase.mp h).2

/-- Typed suffix relation `IsExt r Δ p` for named-variable pre-contexts from root mode `r` to
target mode `p`. -/
inductive IsExt : M → TermPreContext M PropVar TermVar → M → Prop where
  /-- Empty suffix from `m` to `m`. -/
  | emp (m : M) : IsExt m .emp m
  /-- Extending a suffix at `m` by a fresh variable `x : (μ | A)` stays at `m`. -/
  | ext {r n m : M} {Δ : TermPreContext M PropVar TermVar} {x : TermVar}
      (hΔ : IsExt r Δ m) (hx : ¬ Δ.MemVar x) (μ : n ⟶ m)
      {A : PreFormula M PropVar} (hA : A.IsWff n) : IsExt r (Δ.ext x μ A) m
  /-- Locking a suffix at `m` by `μ : n ⟶ m` moves the target mode to `n`. -/
  | lock {r n m : M} {Δ : TermPreContext M PropVar TermVar}
      (hΔ : IsExt r Δ m) (μ : n ⟶ m) : IsExt r (Δ.lock μ) n

@[simp] theorem isExt_emp_iff {r p : M} :
    IsExt r (.emp : TermPreContext M PropVar TermVar) p ↔ r = p :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .emp r⟩

@[simp] theorem isExt_ext_iff {r n m p : M} {Δ : TermPreContext M PropVar TermVar}
    {x : TermVar} {μ : n ⟶ m} {A : PreFormula M PropVar} :
    IsExt r (Δ.ext x μ A) p ↔ p = m ∧ IsExt r Δ m ∧ ¬ Δ.MemVar x ∧ A.IsWff n :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›, ‹_›, ‹_›⟩,
    fun ⟨hp, hΔ, hx, hA⟩ ↦ hp ▸ hΔ.ext hx μ hA⟩

@[simp] theorem isExt_lock_iff {r n m p : M} {Δ : TermPreContext M PropVar TermVar}
    {μ : n ⟶ m} :
    IsExt r (Δ.lock μ) p ↔ p = n ∧ IsExt r Δ m :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›⟩, fun ⟨hp, hΔ⟩ ↦ hp ▸ hΔ.lock μ⟩

/-- Exact characterization: `IsExt r Δ p` holds iff `Δ` has pairwise distinct variables and
`PreContext.IsExt r Δ.erase p`. -/
theorem isExt_iff_noDupVars_and_erase {r p : M} {Δ : TermPreContext M PropVar TermVar} :
    IsExt r Δ p ↔ Δ.NoDupVars ∧ PreContext.IsExt r Δ.erase p := by
  induction Δ generalizing p with
  | emp => simp
  | ext Δ x μ A ih => simp only [isExt_ext_iff, noDupVars_ext_iff, erase_ext,
      PreContext.isExt_ext_iff, ih]; tauto
  | lock Δ μ ih => simp only [isExt_lock_iff, noDupVars_lock_iff, erase_lock,
      PreContext.isExt_lock_iff, ih]; tauto

theorem IsExt.noDupVars {r p : M} {Δ : TermPreContext M PropVar TermVar}
    (h : IsExt r Δ p) : Δ.NoDupVars := (isExt_iff_noDupVars_and_erase.mp h).1

theorem IsExt.erase {r p : M} {Δ : TermPreContext M PropVar TermVar}
    (h : IsExt r Δ p) : PreContext.IsExt r Δ.erase p := (isExt_iff_noDupVars_and_erase.mp h).2

/-- Any typed suffix determines a well-formed term pre-context at its target mode. -/
theorem IsExt.toIsCx {r m : M} {Δ : TermPreContext M PropVar TermVar}
    (h : IsExt r Δ m) : Δ.IsCx m :=
  isCx_iff_noDupVars_and_erase.mpr ⟨h.noDupVars, h.erase.toIsCx⟩

/-- A term pre-context is well-formed at `m` iff it is a typed suffix from some root mode `r`. -/
theorem isCx_iff_exists_isExt {Γ : TermPreContext M PropVar TermVar} {m : M} :
    Γ.IsCx m ↔ ∃ r, IsExt r Γ m := by
  simp only [isCx_iff_noDupVars_and_erase, isExt_iff_noDupVars_and_erase,
    PreContext.isCx_iff_exists_isExt]
  exact ⟨fun ⟨hnd, r, hr⟩ ↦ ⟨r, hnd, hr⟩, fun ⟨r, hnd, hr⟩ ↦ ⟨hnd, r, hr⟩⟩

/-- Root mode uniqueness for typed term-context suffixes. -/
theorem IsExt.unique_left {r₁ r₂ p : M} {Δ : TermPreContext M PropVar TermVar}
    (h₁ : IsExt r₁ Δ p) (h₂ : IsExt r₂ Δ p) : r₁ = r₂ :=
  h₁.erase.unique_left h₂.erase

/-- Target mode uniqueness for typed term-context suffixes. -/
theorem IsExt.unique_right {r p₁ p₂ : M} {Δ : TermPreContext M PropVar TermVar}
    (h₁ : IsExt r Δ p₁) (h₂ : IsExt r Δ p₂) : p₁ = p₂ :=
  h₁.erase.unique_right h₂.erase

/-- Concatenating two variable-disjoint typed suffixes yields a typed suffix. -/
theorem IsExt.append {r m p : M} {Δ₁ Δ₂ : TermPreContext M PropVar TermVar}
    (h₁ : IsExt r Δ₁ m) (h₂ : IsExt m Δ₂ p) (hdisj : Δ₁.DisjointVars Δ₂) :
    IsExt r (Δ₁.append Δ₂) p := by
  rw [isExt_iff_noDupVars_and_erase, noDupVars_append_iff, erase_append]
  exact ⟨⟨h₁.noDupVars, h₂.noDupVars, hdisj⟩, h₁.erase.append h₂.erase⟩

/-- Splitting characterization of `IsExt` across term pre-context concatenation. -/
theorem IsExt.append_iff {r p : M} {Δ₁ Δ₂ : TermPreContext M PropVar TermVar} :
    IsExt r (Δ₁.append Δ₂) p ↔
      Δ₁.DisjointVars Δ₂ ∧ ∃ m, IsExt r Δ₁ m ∧ IsExt m Δ₂ p := by
  simp only [isExt_iff_noDupVars_and_erase, noDupVars_append_iff, erase_append,
    PreContext.IsExt.append_iff]
  exact ⟨fun ⟨⟨hnd₁, hnd₂, hdisj⟩, m, h₁, h₂⟩ ↦ ⟨hdisj, m, ⟨hnd₁, h₁⟩, ⟨hnd₂, h₂⟩⟩,
    fun ⟨hdisj, m, ⟨hnd₁, h₁⟩, ⟨hnd₂, h₂⟩⟩ ↦ ⟨⟨hnd₁, hnd₂, hdisj⟩, m, h₁, h₂⟩⟩

/-- Appending a disjoint typed suffix `IsExt m Δ p` to `Γ ctx @ m` yields `(Γ, Δ) ctx @ p`. -/
theorem IsCx.append {Γ Δ : TermPreContext M PropVar TermVar} {m p : M}
    (hΓ : Γ.IsCx m) (hΔ : IsExt m Δ p) (hdisj : Γ.DisjointVars Δ) :
    (Γ.append Δ).IsCx p := by
  rw [isCx_iff_noDupVars_and_erase, noDupVars_append_iff, erase_append]
  exact ⟨⟨hΓ.noDupVars, hΔ.noDupVars, hdisj⟩, hΓ.erase.append hΔ.erase⟩

/-- Exact splitting characterization for well-formedness of `(Γ, Δ) ctx @ p`. -/
theorem isCx_append_iff {Γ Δ : TermPreContext M PropVar TermVar} {p : M} :
    (Γ.append Δ).IsCx p ↔ Γ.DisjointVars Δ ∧ ∃ m, Γ.IsCx m ∧ IsExt m Δ p := by
  simp only [isCx_iff_noDupVars_and_erase, isExt_iff_noDupVars_and_erase,
    noDupVars_append_iff, erase_append, PreContext.isCx_append_iff]
  exact ⟨fun ⟨⟨hnd₁, hnd₂, hdisj⟩, m, h₁, h₂⟩ ↦ ⟨hdisj, m, ⟨hnd₁, h₁⟩, ⟨hnd₂, h₂⟩⟩,
    fun ⟨hdisj, m, ⟨hnd₁, h₁⟩, ⟨hnd₂, h₂⟩⟩ ↦ ⟨⟨hnd₁, hnd₂, hdisj⟩, m, h₁, h₂⟩⟩

/-- Lock-composition morphism `locks(Δ) : p ⟶ r` of a typed term-context suffix `IsExt r Δ p`. -/
def locks : ∀ (Δ : TermPreContext M PropVar TermVar) {r p : M}, IsExt r Δ p → (p ⟶ r)
  | .emp, r, _, h => (isExt_emp_iff.mp h) ▸ 𝟙 r
  | .ext Δ _ _ _, _, _, h =>
    let ⟨hp, hΔ, _, _⟩ := isExt_ext_iff.mp h
    hp.symm ▸ Δ.locks hΔ
  | .lock Δ μ, _, _, h =>
    let ⟨hp, hΔ⟩ := isExt_lock_iff.mp h
    hp.symm ▸ (μ ≫ Δ.locks hΔ)

@[simp] theorem locks_emp (m : M) :
    (emp : TermPreContext M PropVar TermVar).locks (.emp m) = 𝟙 m := by rfl

@[simp] theorem locks_ext {Δ : TermPreContext M PropVar TermVar} {x : TermVar} {r n m : M}
    (hΔ : IsExt r Δ m) (hx : ¬ Δ.MemVar x) (μ : n ⟶ m)
    {A : PreFormula M PropVar} (hA : A.IsWff n) :
    (Δ.ext x μ A).locks (hΔ.ext hx μ hA) = Δ.locks hΔ := by rfl

theorem locks_ext_of {Δ : TermPreContext M PropVar TermVar} {x : TermVar} {r n m : M}
    (μ : n ⟶ m) {A : PreFormula M PropVar} (h : IsExt r (Δ.ext x μ A) m) :
    (Δ.ext x μ A).locks h = Δ.locks (isExt_ext_iff.mp h).2.1 := by rfl

@[simp] theorem locks_lock {Δ : TermPreContext M PropVar TermVar} {r n m : M}
    (hΔ : IsExt r Δ m) (μ : n ⟶ m) :
    (Δ.lock μ).locks (hΔ.lock μ) = μ ≫ Δ.locks hΔ := by rfl

theorem locks_lock_of {Δ : TermPreContext M PropVar TermVar} {r n m : M}
    (μ : n ⟶ m) (h : IsExt r (Δ.lock μ) n) :
    (Δ.lock μ).locks h = μ ≫ Δ.locks (isExt_lock_iff.mp h).2 := by rfl

/-- `TermPreContext.locks` agrees identically with `PreContext.locks` on the erased context. -/
theorem locks_erase {Δ : TermPreContext M PropVar TermVar} {r p : M} (h : IsExt r Δ p) :
    Δ.locks h = Δ.erase.locks h.erase := by
  induction h with
  | emp => exact (PreContext.locks_emp r).symm
  | ext hΔ hx μ hA ih => exact ih.trans (PreContext.locks_ext hΔ.erase μ hA).symm
  | lock hΔ μ ih => exact (congrArg (μ ≫ ·) ih).trans (PreContext.locks_lock hΔ.erase μ).symm

end SyntaxAndVars

section StrictLocks

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

/-- Homomorphism property of `locks` across concatenated term pre-contexts:
`locks(Δ₁, Δ₂) = locks(Δ₂) ≫ locks(Δ₁)`. -/
theorem locks_append {Δ₁ Δ₂ : TermPreContext M PropVar TermVar} {r m p : M}
    (h₁ : IsExt r Δ₁ m) (h₂ : IsExt m Δ₂ p) (hdisj : Δ₁.DisjointVars Δ₂) :
    (Δ₁.append Δ₂).locks (h₁.append h₂ hdisj) = Δ₂.locks h₂ ≫ Δ₁.locks h₁ := by
  induction Δ₂ generalizing p with
  | emp => cases isExt_emp_iff.mp h₂; simp
  | ext Δ₂ x μ A ih =>
    rcases isExt_ext_iff.mp h₂ with ⟨rfl, h₂', hx, hA⟩
    exact ih h₂' (disjointVars_ext_right_iff _ _ _ _ _ |>.mp hdisj).2
  | lock Δ₂ μ ih =>
    rcases isExt_lock_iff.mp h₂ with ⟨rfl, h₂'⟩
    change μ ≫ (Δ₁.append Δ₂).locks (h₁.append h₂' hdisj) =
      (μ ≫ Δ₂.locks h₂') ≫ Δ₁.locks h₁
    rw [ih h₂' hdisj, Category.assoc]

end StrictLocks

end TermPreContext

/-! ### Term-context equality and quotient term contexts -/

section EqTermCxSection

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Context equality `Γ₁ = Γ₂ ctx @ m` on named-variable contexts generated by congruence on
well-formed contexts together with the identity-lock and composite-lock equations. -/
inductive EqTermCx :
    TermPreContext M PropVar TermVar → TermPreContext M PropVar TermVar → M → Prop where
  /-- Reflexivity on well-formed term contexts. -/
  | refl {Γ : TermPreContext M PropVar TermVar} {m : M} (hΓ : Γ.IsCx m) : EqTermCx Γ Γ m
  /-- Symmetry of term-context equality. -/
  | symm {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
      (h : EqTermCx Γ₁ Γ₂ m) : EqTermCx Γ₂ Γ₁ m
  /-- Transitivity of term-context equality. -/
  | trans {Γ₁ Γ₂ Γ₃ : TermPreContext M PropVar TermVar} {m : M}
      (h₁ : EqTermCx Γ₁ Γ₂ m) (h₂ : EqTermCx Γ₂ Γ₃ m) : EqTermCx Γ₁ Γ₃ m
  /-- Congruence under fresh named variable extension. -/
  | ext {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M}
      (hΓ : EqTermCx Γ₁ Γ₂ m) (hx : ¬ Γ₁.MemVar x) (μ : n ⟶ m)
      {A : PreFormula M PropVar} (hA : A.IsWff n) :
      EqTermCx (Γ₁.ext x μ A) (Γ₂.ext x μ A) m
  /-- Congruence under lock extension. -/
  | lock {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {n m : M}
      (hΓ : EqTermCx Γ₁ Γ₂ m) (μ : n ⟶ m) :
      EqTermCx (Γ₁.lock μ) (Γ₂.lock μ) n
  /-- Identity lock law: `(Γ, 🔒_{1_m}) = Γ ctx @ m`. -/
  | lockId {Γ : TermPreContext M PropVar TermVar} {m : M} (hΓ : Γ.IsCx m) :
      EqTermCx (Γ.lock (𝟙 m)) Γ m
  /-- Composite lock law: `((Γ, 🔒_μ), 🔒_ν) = (Γ, 🔒_{ν ≫ μ}) ctx @ o`. -/
  | lockComp {Γ : TermPreContext M PropVar TermVar} {o n m : M} (hΓ : Γ.IsCx m)
      (μ : n ⟶ m) (ν : o ⟶ n) :
      EqTermCx ((Γ.lock μ).lock ν) (Γ.lock (ν ≫ μ)) o

namespace EqTermCx

/-- Equal term contexts declare the exact same bound variable names. -/
theorem memVar_iff {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) (x : TermVar) : Γ₁.MemVar x ↔ Γ₂.MemVar x := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ _ _ _ ih => simp [ih]
  | lock _ _ ih => exact ih
  | lockId _ => exact Iff.rfl
  | lockComp _ _ _ => exact Iff.rfl

private theorem isCx_both {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) : Γ₁.IsCx m ∧ Γ₂.IsCx m := by
  induction h with
  | refl hΓ => exact ⟨hΓ, hΓ⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | ext hΓ hx μ hA ih =>
    exact ⟨ih.1.ext hx μ hA, ih.2.ext (fun hx₂ ↦ hx ((hΓ.memVar_iff _).mpr hx₂)) μ hA⟩
  | lock _ μ ih => exact ⟨ih.1.lock μ, ih.2.lock μ⟩
  | lockId hΓ => exact ⟨hΓ.lock (𝟙 _), hΓ⟩
  | lockComp hΓ μ ν => exact ⟨(hΓ.lock μ).lock ν, hΓ.lock (ν ≫ μ)⟩

/-- Left-hand term context in `EqTermCx Γ₁ Γ₂ m` is well-formed at `m`. -/
theorem left_isCx {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) : Γ₁.IsCx m := h.isCx_both.1

/-- Right-hand term context in `EqTermCx Γ₁ Γ₂ m` is well-formed at `m`. -/
theorem right_isCx {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) : Γ₂.IsCx m := h.isCx_both.2

/-- Variable erasure sends `EqTermCx` to logical context equality `EqCx`. -/
theorem erase {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) : EqCx Γ₁.erase Γ₂.erase m := by
  induction h with
  | refl hΓ => exact .refl hΓ.erase
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ _ μ hA ih => exact ih.ext μ hA
  | lock _ μ ih => exact ih.lock μ
  | lockId hΓ => exact .lockId hΓ.erase
  | lockComp hΓ μ ν => exact .lockComp hΓ.erase μ ν

theorem disjointVars_left_iff {Γ₁ Γ₂ Δ : TermPreContext M PropVar TermVar} {m : M}
    (h : EqTermCx Γ₁ Γ₂ m) : Γ₁.DisjointVars Δ ↔ Γ₂.DisjointVars Δ := by
  simp only [TermPreContext.DisjointVars, h.memVar_iff]

/-- Equal term contexts admit the same root modes under `TermPreContext.IsExt`. -/
theorem isExt_left_iff {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {r m : M}
    (h : EqTermCx Γ₁ Γ₂ m) :
    TermPreContext.IsExt r Γ₁ m ↔ TermPreContext.IsExt r Γ₂ m := by
  rw [TermPreContext.isExt_iff_noDupVars_and_erase,
    TermPreContext.isExt_iff_noDupVars_and_erase, h.erase.isExt_left_iff]
  exact ⟨fun ⟨_, he⟩ ↦ ⟨h.right_isCx.noDupVars, he⟩,
    fun ⟨_, he⟩ ↦ ⟨h.left_isCx.noDupVars, he⟩⟩

/-- Congruence of `EqTermCx` on the left of context concatenation by a disjoint typed suffix. -/
theorem append_left {Γ₁ Γ₂ Δ : TermPreContext M PropVar TermVar} {m p : M}
    (hΓ : EqTermCx Γ₁ Γ₂ m) (hΔ : TermPreContext.IsExt m Δ p)
    (hdisj : Γ₁.DisjointVars Δ) :
    EqTermCx (Γ₁.append Δ) (Γ₂.append Δ) p := by
  induction Δ generalizing p with
  | emp => cases TermPreContext.isExt_emp_iff.mp hΔ; exact hΓ
  | ext Δ x μ A ih =>
    rcases TermPreContext.isExt_ext_iff.mp hΔ with ⟨rfl, hΔ', hxΔ, hA⟩
    rcases (TermPreContext.disjointVars_ext_right_iff _ _ _ _ _).mp hdisj with ⟨hxΓ₁, hdisj'⟩
    have hx : ¬ (Γ₁.append Δ).MemVar x := by simp [hxΓ₁, hxΔ]
    exact (ih hΔ' hdisj').ext hx μ hA
  | lock Δ μ ih =>
    rcases TermPreContext.isExt_lock_iff.mp hΔ with ⟨rfl, hΔ'⟩
    exact (ih hΔ' hdisj).lock μ

/-- Congruence of `EqTermCx` on the right of context concatenation given a disjoint prefix `Γ`. -/
theorem append_right {Γ Δ₁ Δ₂ : TermPreContext M PropVar TermVar} {r p : M}
    (hΓ : Γ.IsCx r) (hΔ : EqTermCx Δ₁ Δ₂ p) (hExt : TermPreContext.IsExt r Δ₁ p)
    (hdisj : Γ.DisjointVars Δ₁) :
    EqTermCx (Γ.append Δ₁) (Γ.append Δ₂) p := by
  induction hΔ with
  | refl _ => exact .refl (hΓ.append hExt hdisj)
  | symm h ih =>
    have hdisj' := (h.disjointVars_left_iff.mpr hdisj.symm).symm
    exact (ih (h.isExt_left_iff.mpr hExt) hdisj').symm
  | trans h₁ _ ih₁ ih₂ =>
    have hdisj₂ := (h₁.disjointVars_left_iff.mp hdisj.symm).symm
    exact (ih₁ hExt hdisj).trans (ih₂ (h₁.isExt_left_iff.mp hExt) hdisj₂)
  | ext _ hxΔ μ hA ih =>
    rcases TermPreContext.isExt_ext_iff.mp hExt with ⟨_, hExt', _, _⟩
    rcases (TermPreContext.disjointVars_ext_right_iff _ _ _ _ _).mp hdisj with ⟨hxΓ, hdisj'⟩
    exact (ih hExt' hdisj').ext (by simp [hxΓ, hxΔ]) μ hA
  | lock _ μ ih =>
    rcases TermPreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩
    exact (ih hExt' hdisj).lock μ
  | lockId _ =>
    rcases TermPreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩
    exact .lockId (hΓ.append hExt' hdisj)
  | lockComp _ μ ν =>
    rcases TermPreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩
    rcases TermPreContext.isExt_lock_iff.mp hExt' with ⟨_, hExt''⟩
    exact .lockComp (hΓ.append hExt'' hdisj) μ ν

end EqTermCx

/-- Setoid on well-formed term pre-contexts at mode `m` induced by `EqTermCx`. -/
def TermPreContext.eqTermCxSetoid (M : Type u) [Bicategory.{w, v} M]
    (PropVar : Type u') (TermVar : Type u'') (m : M) :
    Setoid { Γ : TermPreContext M PropVar TermVar // Γ.IsCx m } where
  r x y := EqTermCx x.1 y.1 m
  iseqv :=
    { refl := fun x ↦ EqTermCx.refl x.2
      symm := fun h ↦ EqTermCx.symm h
      trans := fun h₁ h₂ ↦ EqTermCx.trans h₁ h₂ }

/-- Well-formed named-variable contexts at mode `m` quotiented by the lock laws `EqTermCx`. -/
def TermCtx (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u')
    (TermVar : Type u'') (m : M) : Type (max u v u' u'') :=
  Quotient (TermPreContext.eqTermCxSetoid M PropVar TermVar m)

namespace TermCtx

/-- Quotient projection from a well-formed term pre-context into `TermCtx`. -/
def mk {m : M} (Γ : TermPreContext M PropVar TermVar) (hΓ : Γ.IsCx m) :
    TermCtx M PropVar TermVar m :=
  Quotient.mk _ ⟨Γ, hΓ⟩

theorem ind {m : M} {P : TermCtx M PropVar TermVar m → Prop}
    (h : ∀ (Γ : TermPreContext M PropVar TermVar) (hΓ : Γ.IsCx m), P (mk Γ hΓ))
    (Γ : TermCtx M PropVar TermVar m) : P Γ :=
  Quotient.ind (fun x ↦ h x.1 x.2) Γ

@[simp] theorem mk_eq_mk_iff {m : M} {Γ₁ Γ₂ : TermPreContext M PropVar TermVar}
    (h₁ : Γ₁.IsCx m) (h₂ : Γ₂.IsCx m) :
    mk Γ₁ h₁ = mk Γ₂ h₂ ↔ EqTermCx Γ₁ Γ₂ m := Quotient.eq

/-- Locking a quotient term context at `m` by `μ : n ⟶ m`. -/
def lock {n m : M} (Γ : TermCtx M PropVar TermVar m) (μ : n ⟶ m) :
    TermCtx M PropVar TermVar n :=
  Quotient.map (fun x ↦ ⟨x.1.lock μ, x.2.lock μ⟩)
    (fun _ _ h ↦ by change EqTermCx _ _ _; exact EqTermCx.lock h μ) Γ

@[simp] theorem lock_mk {n m : M} (Γ : TermPreContext M PropVar TermVar) (hΓ : Γ.IsCx m)
    (μ : n ⟶ m) :
    (mk Γ hΓ).lock μ = mk (Γ.lock μ) (hΓ.lock μ) := by rfl

/-- Identity lock law on quotient term contexts: `Γ, 🔒_{1_m} = Γ`. -/
@[simp] theorem lock_id {m : M} (Γ : TermCtx M PropVar TermVar m) :
    Γ.lock (𝟙 m) = Γ := by
  induction Γ using TermCtx.ind with | h Γ₀ hΓ₀ => exact Quotient.sound (EqTermCx.lockId hΓ₀)

/-- Composite lock law on quotient term contexts: `(Γ, 🔒_μ), 🔒_ν = Γ, 🔒_{ν ≫ μ}`. -/
@[simp] theorem lock_comp {o n m : M} (Γ : TermCtx M PropVar TermVar m)
    (μ : n ⟶ m) (ν : o ⟶ n) :
    (Γ.lock μ).lock ν = Γ.lock (ν ≫ μ) := by
  induction Γ using TermCtx.ind with
  | h Γ₀ hΓ₀ => exact Quotient.sound (EqTermCx.lockComp hΓ₀ μ ν)

/-- Rooted suffix predicate lifted to quotient term contexts. -/
def IsExt {m : M} (Γ : TermCtx M PropVar TermVar m) (r : M) : Prop :=
  Quotient.lift (fun x ↦ TermPreContext.IsExt r x.1 m)
    (fun _ _ h ↦ propext (EqTermCx.isExt_left_iff h)) Γ

@[simp] theorem isExt_mk_iff {r m : M} {Γ : TermPreContext M PropVar TermVar}
    (hΓ : Γ.IsCx m) :
    (mk Γ hΓ).IsExt r ↔ TermPreContext.IsExt r Γ m := by rfl

end TermCtx

end EqTermCxSection

section StrictEqTermCx

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

/-- Term-context equality preserves `TermPreContext.locks`. -/
theorem EqTermCx.locks_eq {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {r m : M}
    (h : EqTermCx Γ₁ Γ₂ m) (h₁ : TermPreContext.IsExt r Γ₁ m)
    (h₂ : TermPreContext.IsExt r Γ₂ m) :
    Γ₁.locks h₁ = Γ₂.locks h₂ := by
  rw [TermPreContext.locks_erase, TermPreContext.locks_erase]
  exact h.erase.locks_eq h₁.erase h₂.erase

namespace TermCtx

/-- Well-defined `locks` morphism on quotient term contexts `TermCtx`. -/
def locks {m : M} (Γ : TermCtx M PropVar TermVar m) {r : M} (h : Γ.IsExt r) : m ⟶ r :=
  let L : TermCtx M PropVar TermVar m → Σ' (P : Prop), P → (m ⟶ r) :=
    Quotient.lift
      (fun x ↦ ⟨TermPreContext.IsExt r x.1 m, fun hx ↦ x.1.locks hx⟩)
      (fun _ _ hxy ↦ by
        have psigma_eq :
            ∀ {P Q : Prop} (hp : P = Q) {f : P → (m ⟶ r)} {g : Q → (m ⟶ r)},
              (∀ hx hy, f hx = g hy) → (⟨P, f⟩ : Σ' (R : Prop), R → (m ⟶ r)) = ⟨Q, g⟩ := by
          intro P Q hp f g hfg; cases hp; congr 1; funext hx; exact hfg hx hx
        exact psigma_eq (propext (EqTermCx.isExt_left_iff hxy))
          (fun hx hy ↦ EqTermCx.locks_eq hxy hx hy))
  have fst_eq : (L Γ).1 = Γ.IsExt r :=
    @Quotient.ind _ (TermPreContext.eqTermCxSetoid M PropVar TermVar m)
      (fun (q : TermCtx M PropVar TermVar m) ↦ (L q).1 = q.IsExt r) (fun _ ↦ rfl) Γ
  (L Γ).2 (fst_eq.mpr h)

@[simp] theorem locks_mk {r m : M} {Γ : TermPreContext M PropVar TermVar} (hΓ : Γ.IsCx m)
    (h : (mk Γ hΓ).IsExt r) :
    (mk Γ hΓ).locks h = Γ.locks ((isExt_mk_iff hΓ).mp h) := by
  dsimp [locks]; rfl

end TermCtx

end StrictEqTermCx

end MultimodalLogic

end Papers.arxiv_2211_06217

end
