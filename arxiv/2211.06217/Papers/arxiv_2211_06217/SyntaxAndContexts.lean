module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v1),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Mode Theories, Formulas, Contexts, and Quotient Contexts

Formalization of mode theories, pre-formulas, well-formed formulas, pre-contexts, well-formed
contexts, context equality, and quotient contexts from Sections 2 and 3.1–3.3 of G. A. Kavvos and
Daniel Gratzer, *Under Lock and Key: A Proof System for a Multimodal Logic* (arXiv:2211.06217v1,
`smtt.tex`).

A mode theory is modeled directly on Mathlib's strict bicategory carrier
`[Bicategory.{w, v} M] [Bicategory.Strict M]`, using diagram-order composition `ν ≫ μ` for the
paper's `μ ∘ ν`, and `μ ≫ locks(Γ)` for `locks(Γ) ∘ μ`.

## Main declarations

- **Formulas**: `MultimodalLogic.PreFormula`, `PreFormula.plainImp`, `PreFormula.neg`,
  `PreFormula.iff`, `PreFormula.IsWff`, and complete `@[simp]` inversion lemmas.
- **Pre-contexts and lock composition**: `MultimodalLogic.PreContext`, `PreContext.append`,
  `PreContext.IsCx`, `PreContext.IsExt`, `PreContext.IsExt.toIsCx`,
  `PreContext.isCx_iff_exists_isExt`, `PreContext.IsExt.append`, `PreContext.isCx_append_iff`,
  `PreContext.IsExt.unique_left`, `PreContext.IsExt.unique_right`, `PreContext.IsExt.append_iff`,
  `PreContext.locks`, and `PreContext.locks_append`.
- **Context equality and quotient contexts**: `MultimodalLogic.EqCx`, `EqCx.left_isCx`,
  `EqCx.right_isCx`, `EqCx.append_left`, `EqCx.append_right`, `EqCx.isExt_left_iff`,
  `EqCx.locks_eq`, `MultimodalLogic.Ctx`, `Ctx.mk`, `Ctx.IsExt`, and `Ctx.locks`.

## Source correspondence

- `smtt.tex` (Sections 2 and 3.1–3.3, lines 122–694 and 838–846):
  `\label{section:mode-theories}`, and
  `\label{equation:ctxlockcomp}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u'

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Pre-formulas and well-formed formulas -/

/-- Raw syntax of multimodal pre-formulas over a mode theory `M` and variables `PropVar`. -/
inductive PreFormula (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') :
    Type (max u v u') where
  /-- Propositional variable `p_i`. -/
  | var : PropVar → PreFormula M PropVar
  /-- Falsum `⊥`. -/
  | bot : PreFormula M PropVar
  /-- Verum `⊤`. -/
  | top : PreFormula M PropVar
  /-- Disjunction `φ ∨ ψ`. -/
  | disj : PreFormula M PropVar → PreFormula M PropVar → PreFormula M PropVar
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : PreFormula M PropVar → PreFormula M PropVar → PreFormula M PropVar
  /-- Modal implication `(μ | φ) → ψ`. -/
  | imp : {n m : M} → (n ⟶ m) → PreFormula M PropVar → PreFormula M PropVar →
      PreFormula M PropVar
  /-- Modality `⟨μ | φ⟩`. -/
  | mod : {n m : M} → (n ⟶ m) → PreFormula M PropVar → PreFormula M PropVar

namespace PreFormula

section Formulas

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Mode-local implication `φ → ψ` at mode `m`, defined as `(𝟙 m | φ) → ψ`. -/
def plainImp (m : M) (φ ψ : PreFormula M PropVar) : PreFormula M PropVar :=
  PreFormula.imp (𝟙 m) φ ψ

/-- Definitional expansion of `PreFormula.plainImp`. -/
theorem plainImp_def (m : M) (φ ψ : PreFormula M PropVar) :
    plainImp m φ ψ = PreFormula.imp (𝟙 m) φ ψ := by rfl

/-- Intuitionistic negation `¬φ` at mode `m`, defined as `(𝟙 m | φ) → ⊥`. -/
def neg (m : M) (φ : PreFormula M PropVar) : PreFormula M PropVar :=
  PreFormula.plainImp m φ .bot

/-- Definitional expansion of `PreFormula.neg`. -/
theorem neg_def (m : M) (φ : PreFormula M PropVar) :
    neg m φ = PreFormula.plainImp m φ .bot := by rfl

/-- Mode-local bi-implication `φ ↔ ψ` at mode `m`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (m : M) (φ ψ : PreFormula M PropVar) : PreFormula M PropVar :=
  PreFormula.conj (PreFormula.plainImp m φ ψ) (PreFormula.plainImp m ψ φ)

/-- Definitional expansion of `PreFormula.iff`. -/
theorem iff_def (m : M) (φ ψ : PreFormula M PropVar) :
    iff m φ ψ = PreFormula.conj (PreFormula.plainImp m φ ψ) (PreFormula.plainImp m ψ φ) := by
  rfl

/-- Well-formedness judgement `φ wff @ m` isolating well-typed formulas at mode `m`. -/
inductive IsWff : PreFormula M PropVar → M → Prop where
  /-- Propositional variables are well-formed at every mode. -/
  | var {p : PropVar} {m : M} : IsWff (.var p) m
  /-- Verum `⊤` is well-formed at every mode. -/
  | top {m : M} : IsWff .top m
  /-- Falsum `⊥` is well-formed at every mode. -/
  | bot {m : M} : IsWff .bot m
  /-- Conjunction `φ ∧ ψ` is well-formed at `m` when both `φ` and `ψ` are. -/
  | conj {φ ψ : PreFormula M PropVar} {m : M} : IsWff φ m → IsWff ψ m → IsWff (.conj φ ψ) m
  /-- Disjunction `φ ∨ ψ` is well-formed at `m` when both `φ` and `ψ` are. -/
  | disj {φ ψ : PreFormula M PropVar} {m : M} : IsWff φ m → IsWff ψ m → IsWff (.disj φ ψ) m
  /-- Modal implication `(μ | φ) → ψ` is well-formed at `m` when `φ wff @ n` and `ψ wff @ m`. -/
  | imp {n m : M} {μ : n ⟶ m} {φ ψ : PreFormula M PropVar} :
      IsWff φ n → IsWff ψ m → IsWff (.imp μ φ ψ) m
  /-- Modal formula `⟨μ | φ⟩` is well-formed at `m` when `φ wff @ n`. -/
  | mod {n m : M} {μ : n ⟶ m} {φ : PreFormula M PropVar} :
      IsWff φ n → IsWff (.mod μ φ) m

/-- Propositional variables are always well-formed. -/
@[simp] theorem isWff_var (p : PropVar) (m : M) :
    (PreFormula.var p : PreFormula M PropVar).IsWff m := IsWff.var

/-- `⊤` is always well-formed. -/
@[simp] theorem isWff_top (m : M) : (PreFormula.top : PreFormula M PropVar).IsWff m := IsWff.top

/-- `⊥` is always well-formed. -/
@[simp] theorem isWff_bot (m : M) : (PreFormula.bot : PreFormula M PropVar).IsWff m := IsWff.bot

/-- Inversion lemma for well-formedness of conjunctions. -/
@[simp, grind =] theorem isWff_conj_iff (φ ψ : PreFormula M PropVar) (m : M) :
    (PreFormula.conj φ ψ).IsWff m ↔ φ.IsWff m ∧ ψ.IsWff m :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨hφ, hψ⟩ ↦ hφ.conj hψ⟩

/-- Inversion lemma for well-formedness of disjunctions. -/
@[simp, grind =] theorem isWff_disj_iff (φ ψ : PreFormula M PropVar) (m : M) :
    (PreFormula.disj φ ψ).IsWff m ↔ φ.IsWff m ∧ ψ.IsWff m :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨hφ, hψ⟩ ↦ hφ.disj hψ⟩

/-- Inversion lemma for well-formedness of modal implications. -/
@[simp] theorem isWff_imp_iff {n m k : M} (μ : n ⟶ m) (φ ψ : PreFormula M PropVar) :
    (PreFormula.imp μ φ ψ).IsWff k ↔ k = m ∧ φ.IsWff n ∧ ψ.IsWff m :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›, ‹_›⟩, by rintro ⟨rfl, hφ, hψ⟩; exact IsWff.imp hφ hψ⟩

/-- Inversion lemma for well-formedness of modal formulas. -/
@[simp] theorem isWff_mod_iff {n m k : M} (μ : n ⟶ m) (φ : PreFormula M PropVar) :
    (PreFormula.mod μ φ).IsWff k ↔ k = m ∧ φ.IsWff n :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›⟩, by rintro ⟨rfl, hφ⟩; exact IsWff.mod hφ⟩

/-- Inversion lemma for well-formedness of mode-local implications. -/
@[simp] theorem isWff_plainImp_iff {m k : M} (φ ψ : PreFormula M PropVar) :
    (plainImp m φ ψ).IsWff k ↔ k = m ∧ φ.IsWff m ∧ ψ.IsWff m :=
  isWff_imp_iff (𝟙 m) φ ψ

/-- Inversion lemma for well-formedness of negations. -/
@[simp] theorem isWff_neg_iff {m k : M} (φ : PreFormula M PropVar) :
    (neg m φ).IsWff k ↔ k = m ∧ φ.IsWff m := by simp [neg]

/-- Inversion lemma for well-formedness of bi-implications. -/
@[simp] theorem isWff_iff_iff {m k : M} (φ ψ : PreFormula M PropVar) :
    (iff m φ ψ).IsWff k ↔ k = m ∧ φ.IsWff m ∧ ψ.IsWff m := by
  simp only [iff, isWff_conj_iff, isWff_plainImp_iff]; tauto

end Formulas

end PreFormula

/-! ### Pre-contexts, context extensions, and `locks` -/

/-- Raw syntax of contexts built from the empty context, tagged assumptions `(μ | φ)`, and
postfixed locks `🔒_μ`. -/
inductive PreContext (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') :
    Type (max u v u') where
  /-- Empty context `·`. -/
  | emp : PreContext M PropVar
  /-- Tagged assumption extension `Γ, (μ | φ)`. -/
  | ext : PreContext M PropVar → {n m : M} → (n ⟶ m) → PreFormula M PropVar →
      PreContext M PropVar
  /-- Contravariant lock extension `Γ, 🔒_μ`. -/
  | lock : PreContext M PropVar → {n m : M} → (n ⟶ m) → PreContext M PropVar

namespace PreContext

section ContextSyntax

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Concatenation `Γ, Δ` of pre-contexts by recursion on the right-hand pre-context `Δ`. -/
def append (Γ : PreContext M PropVar) : PreContext M PropVar → PreContext M PropVar
  | .emp => Γ
  | .ext Δ μ φ => (Γ.append Δ).ext μ φ
  | .lock Δ μ => (Γ.append Δ).lock μ

/-- Appending the empty pre-context on the right is the identity. -/
@[simp, grind =] theorem append_emp (Γ : PreContext M PropVar) : Γ.append .emp = Γ := by rfl

/-- Appending the empty pre-context on the left is the identity. -/
@[simp, grind =] theorem emp_append (Γ : PreContext M PropVar) :
    (PreContext.emp : PreContext M PropVar).append Γ = Γ := by
  induction Γ with
  | emp => rfl
  | ext Δ μ φ ih => simp [append, ih]
  | lock Δ μ ih => simp [append, ih]

/-- Appending a tagged assumption extension on the right commutes with `append`. -/
@[simp, grind =] theorem append_ext (Γ Δ : PreContext M PropVar) {n m : M} (μ : n ⟶ m)
    (φ : PreFormula M PropVar) :
    Γ.append (Δ.ext μ φ) = (Γ.append Δ).ext μ φ := by rfl

/-- Appending a lock extension on the right commutes with `append`. -/
@[simp, grind =] theorem append_lock (Γ Δ : PreContext M PropVar) {n m : M} (μ : n ⟶ m) :
    Γ.append (Δ.lock μ) = (Γ.append Δ).lock μ := by rfl

/-- Pre-context concatenation is associative. -/
@[simp, grind =] theorem append_assoc (Γ Δ Θ : PreContext M PropVar) :
    (Γ.append Δ).append Θ = Γ.append (Δ.append Θ) := by
  induction Θ with
  | emp => rfl
  | ext Θ μ φ ih => simp [ih]
  | lock Θ μ ih => simp [ih]

/-- Well-formedness judgement `Γ ctx @ m` for pre-contexts at mode `m`. -/
inductive IsCx : PreContext M PropVar → M → Prop where
  /-- The empty context is well-formed at every mode `m`. -/
  | emp {m : M} : IsCx .emp m
  /-- Extending a context at `m` by `(μ | φ)` with `μ : n ⟶ m` and `φ wff @ n` stays at `m`. -/
  | ext {Γ : PreContext M PropVar} {n m : M} (hΓ : IsCx Γ m) (μ : n ⟶ m)
      {φ : PreFormula M PropVar} (hφ : φ.IsWff n) : IsCx (Γ.ext μ φ) m
  /-- Locking a context at `m` by `μ : n ⟶ m` transports it contravariantly to `n`. -/
  | lock {Γ : PreContext M PropVar} {n m : M} (hΓ : IsCx Γ m) (μ : n ⟶ m) :
      IsCx (Γ.lock μ) n

/-- The empty pre-context is well-formed at every mode. -/
@[simp] theorem isCx_emp (m : M) : (PreContext.emp : PreContext M PropVar).IsCx m := IsCx.emp

/-- Inversion lemma for well-formedness of tagged extensions. -/
@[simp] theorem isCx_ext_iff {Γ : PreContext M PropVar} {n m k : M} {μ : n ⟶ m}
    {φ : PreFormula M PropVar} :
    (Γ.ext μ φ).IsCx k ↔ k = m ∧ Γ.IsCx m ∧ φ.IsWff n :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›, ‹_›⟩, fun ⟨hk, hΓ, hφ⟩ ↦ hk ▸ hΓ.ext μ hφ⟩

/-- Inversion lemma for well-formedness of lock extensions. -/
@[simp] theorem isCx_lock_iff {Γ : PreContext M PropVar} {n m k : M} {μ : n ⟶ m} :
    (Γ.lock μ).IsCx k ↔ k = n ∧ Γ.IsCx m :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›⟩, fun ⟨hk, hΓ⟩ ↦ hk ▸ hΓ.lock μ⟩

/-- Typed context suffix relation `IsExt r Δ p` expressing that `Δ` is a well-formed context
extension starting at root mode `r` and ending at target mode `p`. -/
inductive IsExt : M → PreContext M PropVar → M → Prop where
  /-- Empty suffix from `m` to `m`. -/
  | emp (m : M) : IsExt m .emp m
  /-- Extending a suffix from `r` to `m` by `(μ | φ)` yields a suffix from `r` to `m`. -/
  | ext {r n m : M} {Δ : PreContext M PropVar} (hΔ : IsExt r Δ m) (μ : n ⟶ m)
      {φ : PreFormula M PropVar} (hφ : φ.IsWff n) : IsExt r (Δ.ext μ φ) m
  /-- Locking a suffix from `r` to `m` by `μ : n ⟶ m` yields a suffix from `r` to `n`. -/
  | lock {r n m : M} {Δ : PreContext M PropVar} (hΔ : IsExt r Δ m) (μ : n ⟶ m) :
      IsExt r (Δ.lock μ) n

/-- Inversion lemma for `IsExt` on the empty pre-context. -/
@[simp] theorem isExt_emp_iff {r p : M} :
    IsExt r (.emp : PreContext M PropVar) p ↔ r = p :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsExt.emp r⟩

/-- Inversion lemma for `IsExt` on a tagged assumption extension. -/
@[simp] theorem isExt_ext_iff {r n m p : M} {Δ : PreContext M PropVar} {μ : n ⟶ m}
    {φ : PreFormula M PropVar} :
    IsExt r (Δ.ext μ φ) p ↔ p = m ∧ IsExt r Δ m ∧ φ.IsWff n :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›, ‹_›⟩, fun ⟨hp, hΔ, hφ⟩ ↦ hp ▸ hΔ.ext μ hφ⟩

/-- Inversion lemma for `IsExt` on a lock extension. -/
@[simp] theorem isExt_lock_iff {r n m p : M} {Δ : PreContext M PropVar} {μ : n ⟶ m} :
    IsExt r (Δ.lock μ) p ↔ p = n ∧ IsExt r Δ m :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, ‹_›⟩, fun ⟨hp, hΔ⟩ ↦ hp ▸ hΔ.lock μ⟩

/-- Any typed context suffix `IsExt r Δ m` determines a well-formed context `Δ ctx @ m`. -/
theorem IsExt.toIsCx {r m : M} {Δ : PreContext M PropVar} (h : IsExt r Δ m) : Δ.IsCx m := by
  induction h with
  | emp => exact .emp
  | ext _ μ hφ ih => exact ih.ext μ hφ
  | lock _ μ ih => exact ih.lock μ

/-- A pre-context is well-formed at mode `m` iff it is a typed suffix from some root mode `r`. -/
theorem isCx_iff_exists_isExt {Γ : PreContext M PropVar} {m : M} :
    Γ.IsCx m ↔ ∃ r, IsExt r Γ m := by
  constructor
  · intro h
    induction h with
    | emp => exact ⟨_, .emp _⟩
    | ext _ μ hφ ih => rcases ih with ⟨r, hr⟩; exact ⟨r, hr.ext μ hφ⟩
    | lock _ μ ih => rcases ih with ⟨r, hr⟩; exact ⟨r, hr.lock μ⟩
  · rintro ⟨r, h⟩; exact h.toIsCx

/-- Composing two typed context suffixes gives a typed suffix for `Δ₁.append Δ₂`. -/
theorem IsExt.append {r m p : M} {Δ₁ Δ₂ : PreContext M PropVar}
    (h₁ : IsExt r Δ₁ m) (h₂ : IsExt m Δ₂ p) : IsExt r (Δ₁.append Δ₂) p := by
  induction Δ₂ generalizing p with
  | emp => cases isExt_emp_iff.mp h₂; exact h₁
  | ext Δ₂ μ φ ih => rcases isExt_ext_iff.mp h₂ with ⟨rfl, hΔ, hφ⟩; exact (ih hΔ).ext μ hφ
  | lock Δ₂ μ ih => rcases isExt_lock_iff.mp h₂ with ⟨rfl, hΔ⟩; exact (ih hΔ).lock μ

/-- Appending a typed suffix `IsExt m Δ p` to a well-formed context at `m` gives a well-formed
context at `p`. -/
theorem IsCx.append {Γ Δ : PreContext M PropVar} {m p : M}
    (hΓ : Γ.IsCx m) (hΔ : IsExt m Δ p) : (Γ.append Δ).IsCx p := by
  rcases isCx_iff_exists_isExt.mp hΓ with ⟨r, hr⟩
  exact (hr.append hΔ).toIsCx

/-- Well-formedness of `Γ, Δ` at `p` iff `Γ` is well-formed at some `m` and `IsExt m Δ p`. -/
theorem isCx_append_iff {Γ Δ : PreContext M PropVar} {p : M} :
    (Γ.append Δ).IsCx p ↔ ∃ m, Γ.IsCx m ∧ IsExt m Δ p := by
  induction Δ generalizing p with
  | emp =>
    simp only [append_emp, isExt_emp_iff]
    exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨m, h, hm⟩ ↦ hm ▸ h⟩
  | ext Δ μ φ ih =>
    simp only [append_ext, isCx_ext_iff, isExt_ext_iff, ih]
    exact ⟨by rintro ⟨rfl, ⟨m, hΓ, hΔ⟩, hφ⟩; exact ⟨m, hΓ, rfl, hΔ, hφ⟩,
      by rintro ⟨m, hΓ, rfl, hΔ, hφ⟩; exact ⟨rfl, ⟨m, hΓ, hΔ⟩, hφ⟩⟩
  | lock Δ μ ih =>
    simp only [append_lock, isCx_lock_iff, isExt_lock_iff, ih]
    exact ⟨by rintro ⟨rfl, m, hΓ, hΔ⟩; exact ⟨m, hΓ, rfl, hΔ⟩,
      by rintro ⟨m, hΓ, rfl, hΔ⟩; exact ⟨rfl, m, hΓ, hΔ⟩⟩

/-- The root mode of a typed context suffix is uniquely determined by suffix and target mode. -/
theorem IsExt.unique_left {r₁ r₂ p : M} {Δ : PreContext M PropVar}
    (h₁ : IsExt r₁ Δ p) (h₂ : IsExt r₂ Δ p) : r₁ = r₂ := by
  induction Δ generalizing p with
  | emp => rw [isExt_emp_iff] at h₁ h₂; exact h₁.trans h₂.symm
  | ext Δ μ φ ih =>
    rcases isExt_ext_iff.mp h₁ with ⟨_, h₁', _⟩
    rcases isExt_ext_iff.mp h₂ with ⟨_, h₂', _⟩
    exact ih h₁' h₂'
  | lock Δ μ ih =>
    rcases isExt_lock_iff.mp h₁ with ⟨_, h₁'⟩
    rcases isExt_lock_iff.mp h₂ with ⟨_, h₂'⟩
    exact ih h₁' h₂'

/-- The target mode of a typed context suffix is uniquely determined by suffix and root mode. -/
theorem IsExt.unique_right {r p₁ p₂ : M} {Δ : PreContext M PropVar}
    (h₁ : IsExt r Δ p₁) (h₂ : IsExt r Δ p₂) : p₁ = p₂ := by
  induction Δ generalizing p₁ p₂ with
  | emp => rw [isExt_emp_iff] at h₁ h₂; exact h₁.symm.trans h₂
  | ext Δ μ φ _ =>
    rcases isExt_ext_iff.mp h₁ with ⟨rfl, _⟩; rcases isExt_ext_iff.mp h₂ with ⟨rfl, _⟩; rfl
  | lock Δ μ _ =>
    rcases isExt_lock_iff.mp h₁ with ⟨rfl, _⟩; rcases isExt_lock_iff.mp h₂ with ⟨rfl, _⟩; rfl

/-- Splitting lemma for `IsExt` across pre-context concatenation `Δ₁, Δ₂`. -/
theorem IsExt.append_iff {r p : M} {Δ₁ Δ₂ : PreContext M PropVar} :
    IsExt r (Δ₁.append Δ₂) p ↔ ∃ m, IsExt r Δ₁ m ∧ IsExt m Δ₂ p := by
  induction Δ₂ generalizing p with
  | emp =>
    simp only [append_emp, isExt_emp_iff]
    exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨m, h, hm⟩ ↦ hm ▸ h⟩
  | ext Δ₂ μ φ ih =>
    simp only [append_ext, isExt_ext_iff, ih]
    exact ⟨by rintro ⟨rfl, ⟨m, h₁, h₂⟩, hφ⟩; exact ⟨m, h₁, rfl, h₂, hφ⟩,
      by rintro ⟨m, h₁, rfl, h₂, hφ⟩; exact ⟨rfl, ⟨m, h₁, h₂⟩, hφ⟩⟩
  | lock Δ₂ μ ih =>
    simp only [append_lock, isExt_lock_iff, ih]
    exact ⟨by rintro ⟨rfl, m, h₁, h₂⟩; exact ⟨m, h₁, rfl, h₂⟩,
      by rintro ⟨m, h₁, rfl, h₂⟩; exact ⟨rfl, m, h₁, h₂⟩⟩

/-- Constructive lock-composition morphism `locks(Δ) : p ⟶ r` for a typed context suffix
`IsExt r Δ p`, defined by structural recursion on `Δ` (contravariant order `μ ≫ locks(Δ)`). -/
def locks : ∀ (Δ : PreContext M PropVar) {r p : M}, IsExt r Δ p → (p ⟶ r)
  | .emp, r, _, h => (isExt_emp_iff.mp h) ▸ 𝟙 r
  | .ext Δ _ _, _, _, h =>
    let ⟨hp, hΔ, _⟩ := isExt_ext_iff.mp h
    hp.symm ▸ Δ.locks hΔ
  | .lock Δ μ, _, _, h =>
    let ⟨hp, hΔ⟩ := isExt_lock_iff.mp h
    hp.symm ▸ (μ ≫ Δ.locks hΔ)

/-- `locks` on the empty suffix is the identity modality. -/
@[simp] theorem locks_emp (m : M) :
    (PreContext.emp : PreContext M PropVar).locks (.emp m) = 𝟙 m := by rfl

/-- `locks` ignores tagged variable extensions. -/
@[simp] theorem locks_ext {Δ : PreContext M PropVar} {r n m : M} (hΔ : IsExt r Δ m)
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    (Δ.ext μ φ).locks (hΔ.ext μ hφ) = Δ.locks hΔ := by rfl

/-- `locks` on a lock extension precomposes by the lock modality (`μ ≫ locks(Δ)`). -/
@[simp] theorem locks_lock {Δ : PreContext M PropVar} {r n m : M} (hΔ : IsExt r Δ m)
    (μ : n ⟶ m) :
    (Δ.lock μ).locks (hΔ.lock μ) = μ ≫ Δ.locks hΔ := by rfl

/-- Projection form of `PreContext.locks` on a tagged assumption extension. -/
theorem locks_ext_of {Δ : PreContext M PropVar} {r n m : M} (μ : n ⟶ m)
    {φ : PreFormula M PropVar} (h : IsExt r (Δ.ext μ φ) m) :
    (Δ.ext μ φ).locks h = Δ.locks (isExt_ext_iff.mp h).2.1 := by rfl

/-- Projection form of `PreContext.locks` on a lock extension. -/
theorem locks_lock_of {Δ : PreContext M PropVar} {r n m : M} (μ : n ⟶ m)
    (h : IsExt r (Δ.lock μ) n) :
    (Δ.lock μ).locks h = μ ≫ Δ.locks (isExt_lock_iff.mp h).2 := by rfl

end ContextSyntax

section StrictLocks

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- `locks` reverses concatenation into composition in `M`. -/
theorem locks_append {Δ₁ Δ₂ : PreContext M PropVar} {r m p : M}
    (h₁ : IsExt r Δ₁ m) (h₂ : IsExt m Δ₂ p) :
    (Δ₁.append Δ₂).locks (h₁.append h₂) = Δ₂.locks h₂ ≫ Δ₁.locks h₁ := by
  induction Δ₂ generalizing p with
  | emp => cases isExt_emp_iff.mp h₂; simp
  | ext Δ₂ μ φ ih =>
    rcases isExt_ext_iff.mp h₂ with ⟨rfl, h₂', hφ⟩
    exact ih h₂'
  | lock Δ₂ μ ih =>
    rcases isExt_lock_iff.mp h₂ with ⟨rfl, h₂'⟩
    change μ ≫ (Δ₁.append Δ₂).locks (h₁.append h₂') = (μ ≫ Δ₂.locks h₂') ≫ Δ₁.locks h₁
    rw [ih h₂', Category.assoc]

end StrictLocks

end PreContext

/-! ### Context equality and quotient contexts -/

section EqCxAndQuotient

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Context equality judgement `Γ = Δ ctx @ m` generated by congruence on well-formed contexts
together with the lock identity and lock composition laws. -/
inductive EqCx : PreContext M PropVar → PreContext M PropVar → M → Prop where
  /-- Reflexivity on well-formed contexts. -/
  | refl {Γ : PreContext M PropVar} {m : M} (hΓ : Γ.IsCx m) : EqCx Γ Γ m
  /-- Symmetry of context equality. -/
  | symm {Γ₁ Γ₂ : PreContext M PropVar} {m : M} (h : EqCx Γ₁ Γ₂ m) : EqCx Γ₂ Γ₁ m
  /-- Transitivity of context equality. -/
  | trans {Γ₁ Γ₂ Γ₃ : PreContext M PropVar} {m : M}
      (h₁ : EqCx Γ₁ Γ₂ m) (h₂ : EqCx Γ₂ Γ₃ m) : EqCx Γ₁ Γ₃ m
  /-- Congruence under tagged variable extension. -/
  | ext {Γ₁ Γ₂ : PreContext M PropVar} {n m : M} (hΓ : EqCx Γ₁ Γ₂ m) (μ : n ⟶ m)
      {φ : PreFormula M PropVar} (hφ : φ.IsWff n) : EqCx (Γ₁.ext μ φ) (Γ₂.ext μ φ) m
  /-- Congruence under lock extension. -/
  | lock {Γ₁ Γ₂ : PreContext M PropVar} {n m : M} (hΓ : EqCx Γ₁ Γ₂ m) (μ : n ⟶ m) :
      EqCx (Γ₁.lock μ) (Γ₂.lock μ) n
  /-- Identity lock law: `(Γ, 🔒_{1_m}) = Γ ctx @ m`. -/
  | lockId {Γ : PreContext M PropVar} {m : M} (hΓ : Γ.IsCx m) :
      EqCx (Γ.lock (𝟙 m)) Γ m
  /-- Composite lock law: `((Γ, 🔒_μ), 🔒_ν) = (Γ, 🔒_{ν ≫ μ}) ctx @ o`. -/
  | lockComp {Γ : PreContext M PropVar} {o n m : M} (hΓ : Γ.IsCx m)
      (μ : n ⟶ m) (ν : o ⟶ n) : EqCx ((Γ.lock μ).lock ν) (Γ.lock (ν ≫ μ)) o

namespace EqCx

private theorem isCx_both {Γ₁ Γ₂ : PreContext M PropVar} {m : M}
    (h : EqCx Γ₁ Γ₂ m) : Γ₁.IsCx m ∧ Γ₂.IsCx m := by
  induction h with
  | refl hΓ => exact ⟨hΓ, hΓ⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | ext _ μ hφ ih => exact ⟨ih.1.ext μ hφ, ih.2.ext μ hφ⟩
  | lock _ μ ih => exact ⟨ih.1.lock μ, ih.2.lock μ⟩
  | lockId hΓ => exact ⟨hΓ.lock (𝟙 _), hΓ⟩
  | lockComp hΓ μ ν => exact ⟨(hΓ.lock μ).lock ν, hΓ.lock (ν ≫ μ)⟩

/-- Left-hand context in `EqCx Γ₁ Γ₂ m` is well-formed at `m`. -/
theorem left_isCx {Γ₁ Γ₂ : PreContext M PropVar} {m : M} (h : EqCx Γ₁ Γ₂ m) :
    Γ₁.IsCx m := h.isCx_both.1

/-- Right-hand context in `EqCx Γ₁ Γ₂ m` is well-formed at `m`. -/
theorem right_isCx {Γ₁ Γ₂ : PreContext M PropVar} {m : M} (h : EqCx Γ₁ Γ₂ m) :
    Γ₂.IsCx m := h.isCx_both.2

/-- Congruence of `EqCx` on the left of context concatenation by a typed suffix. -/
theorem append_left {Γ₁ Γ₂ Δ : PreContext M PropVar} {m p : M}
    (hΓ : EqCx Γ₁ Γ₂ m) (hΔ : PreContext.IsExt m Δ p) :
    EqCx (Γ₁.append Δ) (Γ₂.append Δ) p := by
  induction Δ generalizing p with
  | emp => cases PreContext.isExt_emp_iff.mp hΔ; exact hΓ
  | ext Δ μ φ ih =>
    rcases PreContext.isExt_ext_iff.mp hΔ with ⟨rfl, hΔ', hφ⟩; exact (ih hΔ').ext μ hφ
  | lock Δ μ ih =>
    rcases PreContext.isExt_lock_iff.mp hΔ with ⟨rfl, hΔ'⟩; exact (ih hΔ').lock μ

/-- Equal contexts admit the same root mode under `PreContext.IsExt`. -/
theorem isExt_left_iff {Γ₁ Γ₂ : PreContext M PropVar} {r m : M} (h : EqCx Γ₁ Γ₂ m) :
    PreContext.IsExt r Γ₁ m ↔ PreContext.IsExt r Γ₂ m := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ μ hφ ih => simp [ih]
  | lock _ μ ih => simp [ih]
  | lockId _ => simp
  | lockComp _ μ ν => simp [PreContext.isExt_lock_iff]

/-- Congruence of `EqCx` on the right of context concatenation given a well-formed prefix `Γ`. -/
theorem append_right {Γ Δ₁ Δ₂ : PreContext M PropVar} {r p : M}
    (hΓ : Γ.IsCx r) (hΔ : EqCx Δ₁ Δ₂ p) (hExt : PreContext.IsExt r Δ₁ p) :
    EqCx (Γ.append Δ₁) (Γ.append Δ₂) p := by
  induction hΔ with
  | refl _ => exact .refl (hΓ.append hExt)
  | symm h ih => exact (ih (h.isExt_left_iff.mpr hExt)).symm
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hExt).trans (ih₂ (h₁.isExt_left_iff.mp hExt))
  | ext _ μ hφ ih =>
    rcases PreContext.isExt_ext_iff.mp hExt with ⟨_, hExt', _⟩; exact (ih hExt').ext μ hφ
  | lock _ μ ih =>
    rcases PreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩; exact (ih hExt').lock μ
  | lockId _ =>
    rcases PreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩; exact .lockId (hΓ.append hExt')
  | lockComp _ μ ν =>
    rcases PreContext.isExt_lock_iff.mp hExt with ⟨_, hExt'⟩
    rcases PreContext.isExt_lock_iff.mp hExt' with ⟨_, hExt''⟩
    exact .lockComp (hΓ.append hExt'') μ ν

end EqCx

end EqCxAndQuotient

section StrictEqCx

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- Context equality preserves `PreContext.locks`. -/
theorem EqCx.locks_eq {Γ₁ Γ₂ : PreContext M PropVar} {r m : M} (h : EqCx Γ₁ Γ₂ m)
    (h₁ : PreContext.IsExt r Γ₁ m) (h₂ : PreContext.IsExt r Γ₂ m) :
    Γ₁.locks h₁ = Γ₂.locks h₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih h₂ h₁).symm
  | trans h₁₂ _ ih₁ ih₂ =>
    have hmid := h₁₂.isExt_left_iff.mp h₁
    exact (ih₁ h₁ hmid).trans (ih₂ hmid h₂)
  | ext _ μ hφ ih =>
    rcases PreContext.isExt_ext_iff.mp h₁ with ⟨_, h₁', _⟩
    rcases PreContext.isExt_ext_iff.mp h₂ with ⟨_, h₂', _⟩
    exact ih h₁' h₂'
  | lock _ μ ih =>
    rcases PreContext.isExt_lock_iff.mp h₁ with ⟨_, h₁'⟩
    rcases PreContext.isExt_lock_iff.mp h₂ with ⟨_, h₂'⟩
    exact congrArg (μ ≫ ·) (ih h₁' h₂')
  | lockId _ =>
    rcases PreContext.isExt_lock_iff.mp h₁ with ⟨_, h₁'⟩
    simp [PreContext.locks_lock (hΔ := h₁') (𝟙 _)]
  | lockComp _ μ ν =>
    rw [PreContext.locks_lock_of, PreContext.locks_lock_of, PreContext.locks_lock_of,
      Category.assoc]

end StrictEqCx

/-- Setoid on well-formed contexts at mode `m` induced by `EqCx`. -/
def PreContext.eqCxSetoid (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') (m : M) :
    Setoid { Γ : PreContext M PropVar // Γ.IsCx m } where
  r x y := EqCx x.1 y.1 m
  iseqv :=
    { refl := fun x ↦ EqCx.refl x.2
      symm := fun h ↦ EqCx.symm h
      trans := fun h₁ h₂ ↦ EqCx.trans h₁ h₂ }

/-- Well-formed contexts at mode `m` quotiented by the lock laws `EqCx`. -/
def Ctx (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') (m : M) :
    Type (max u v u') :=
  Quotient (PreContext.eqCxSetoid M PropVar m)

namespace Ctx

section CtxBasic

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Quotient injection from a well-formed pre-context `Γ ctx @ m` into `Ctx M PropVar m`. -/
def mk {m : M} (Γ : PreContext M PropVar) (hΓ : Γ.IsCx m) : Ctx M PropVar m :=
  Quotient.mk _ ⟨Γ, hΓ⟩

/-- Induction principle on quotiented contexts `Ctx M PropVar m`. -/
theorem ind {m : M} {P : Ctx M PropVar m → Prop}
    (h : ∀ (Γ : PreContext M PropVar) (hΓ : Γ.IsCx m), P (mk Γ hΓ))
    (Γ : Ctx M PropVar m) : P Γ :=
  Quotient.ind (fun x ↦ h x.1 x.2) Γ

/-- Two representatives define equal quotient contexts iff they satisfy `EqCx`. -/
@[simp] theorem mk_eq_mk_iff {m : M} {Γ₁ Γ₂ : PreContext M PropVar}
    (h₁ : Γ₁.IsCx m) (h₂ : Γ₂.IsCx m) :
    mk Γ₁ h₁ = mk Γ₂ h₂ ↔ EqCx Γ₁ Γ₂ m := by exact Quotient.eq

/-- Rooted suffix predicate `Γ.IsExt r` lifted to quotiented contexts. -/
def IsExt {m : M} (Γ : Ctx M PropVar m) (r : M) : Prop :=
  Quotient.lift (fun x ↦ PreContext.IsExt r x.1 m)
    (fun _ _ h ↦ propext (EqCx.isExt_left_iff h)) Γ

/-- `IsExt` on a representative reduces to `PreContext.IsExt`. -/
@[simp] theorem isExt_mk_iff {r m : M} {Γ : PreContext M PropVar} (hΓ : Γ.IsCx m) :
    (mk Γ hΓ).IsExt r ↔ PreContext.IsExt r Γ m := by rfl

/-- Empty quotient context at mode `m`. -/
def emp (m : M) : Ctx M PropVar m := mk .emp .emp

/-- Extending a quotient context at `m` by a tagged well-formed formula `(μ | φ)`. -/
def ext {n m : M} (Γ : Ctx M PropVar m) (μ : n ⟶ m) {φ : PreFormula M PropVar}
    (hφ : φ.IsWff n) : Ctx M PropVar m :=
  Quotient.map (fun x ↦ ⟨x.1.ext μ φ, x.2.ext μ hφ⟩)
    (fun _ _ h ↦ by change EqCx _ _ _; exact EqCx.ext h μ hφ) Γ

/-- `ext` on a representative reduces to `PreContext.ext`. -/
@[simp] theorem ext_mk {n m : M} (Γ : PreContext M PropVar) (hΓ : Γ.IsCx m) (μ : n ⟶ m)
    {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    (mk Γ hΓ).ext μ hφ = mk (Γ.ext μ φ) (hΓ.ext μ hφ) := by rfl

/-- Locking a quotient context at `m` by `μ : n ⟶ m`. -/
def lock {n m : M} (Γ : Ctx M PropVar m) (μ : n ⟶ m) : Ctx M PropVar n :=
  Quotient.map (fun x ↦ ⟨x.1.lock μ, x.2.lock μ⟩)
    (fun _ _ h ↦ by change EqCx _ _ _; exact EqCx.lock h μ) Γ

/-- `lock` on a representative reduces to `PreContext.lock`. -/
@[simp] theorem lock_mk {n m : M} (Γ : PreContext M PropVar) (hΓ : Γ.IsCx m) (μ : n ⟶ m) :
    (mk Γ hΓ).lock μ = mk (Γ.lock μ) (hΓ.lock μ) := by rfl

/-- Appending a typed pre-context suffix `IsExt m Δ p` onto `Γ : Ctx M PropVar m`. -/
def append {m p : M} (Γ : Ctx M PropVar m) (Δ : PreContext M PropVar)
    (hΔ : PreContext.IsExt m Δ p) : Ctx M PropVar p :=
  Quotient.map (fun x ↦ ⟨x.1.append Δ, x.2.append hΔ⟩)
    (fun _ _ h ↦ by change EqCx _ _ _; exact EqCx.append_left h hΔ) Γ

/-- `append` on a representative reduces to `PreContext.append`. -/
@[simp] theorem append_mk {m p : M} (Γ : PreContext M PropVar) (hΓ : Γ.IsCx m)
    (Δ : PreContext M PropVar) (hΔ : PreContext.IsExt m Δ p) :
    (mk Γ hΓ).append Δ hΔ = mk (Γ.append Δ) (hΓ.append hΔ) := by rfl

/-- The empty context at `m` has root mode `m`. -/
@[simp] theorem isExt_emp (m : M) : (emp (PropVar := PropVar) m).IsExt m := by
  exact PreContext.IsExt.emp m

/-- Extension preserves the root mode of a quotient context. -/
theorem isExt_ext {r n m : M} {Γ : Ctx M PropVar m} (h : Γ.IsExt r)
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) : (Γ.ext μ hφ).IsExt r := by
  induction Γ using Ctx.ind with | h Γ₀ hΓ₀ => exact h.ext μ hφ

/-- Locking preserves the root mode of a quotient context. -/
theorem isExt_lock {r n m : M} {Γ : Ctx M PropVar m} (h : Γ.IsExt r) (μ : n ⟶ m) :
    (Γ.lock μ).IsExt r := by
  induction Γ using Ctx.ind with | h Γ₀ hΓ₀ => exact h.lock μ

/-- Appending a typed suffix preserves the root mode of a quotient context. -/
theorem isExt_append {r m p : M} {Γ : Ctx M PropVar m} {Δ : PreContext M PropVar}
    (hΓ : Γ.IsExt r) (hΔ : PreContext.IsExt m Δ p) : (Γ.append Δ hΔ).IsExt r := by
  induction Γ using Ctx.ind with | h Γ₀ hΓ₀ => exact hΓ.append hΔ

/-- Identity lock law on quotient contexts: `Γ, 🔒_{1_m} = Γ`. -/
@[simp] theorem lock_id {m : M} (Γ : Ctx M PropVar m) : Γ.lock (𝟙 m) = Γ := by
  induction Γ using Ctx.ind with | h Γ₀ hΓ₀ => exact Quotient.sound (EqCx.lockId hΓ₀)

/-- Composite lock law on quotient contexts: `(Γ, 🔒_μ), 🔒_ν = Γ, 🔒_{ν ≫ μ}`. -/
@[simp] theorem lock_comp {o n m : M} (Γ : Ctx M PropVar m) (μ : n ⟶ m) (ν : o ⟶ n) :
    (Γ.lock μ).lock ν = Γ.lock (ν ≫ μ) := by
  induction Γ using Ctx.ind with | h Γ₀ hΓ₀ => exact Quotient.sound (EqCx.lockComp hΓ₀ μ ν)

end CtxBasic

section StrictCtxLocks

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- Lock-composition morphism `locks(Γ) : m ⟶ r` on a quotient context `Γ : Ctx M PropVar m`
rooted at `r`. -/
def locks {m : M} (Γ : Ctx M PropVar m) {r : M} (h : Γ.IsExt r) : m ⟶ r :=
  let L : Ctx M PropVar m → Σ' (P : Prop), P → (m ⟶ r) :=
    Quotient.lift
      (fun x ↦ ⟨PreContext.IsExt r x.1 m, fun hx ↦ x.1.locks hx⟩)
      (fun _ _ hxy ↦ by
        have psigma_eq :
            ∀ {P Q : Prop} (hp : P = Q) {f : P → (m ⟶ r)} {g : Q → (m ⟶ r)},
              (∀ hx hy, f hx = g hy) → (⟨P, f⟩ : Σ' (R : Prop), R → (m ⟶ r)) = ⟨Q, g⟩ := by
          intro P Q hp f g hfg; cases hp; congr 1; funext hx; exact hfg hx hx
        exact psigma_eq (propext (EqCx.isExt_left_iff hxy))
          (fun hx hy ↦ EqCx.locks_eq hxy hx hy))
  have fst_eq : (L Γ).1 = Γ.IsExt r :=
    @Quotient.ind _ (PreContext.eqCxSetoid M PropVar m)
      (fun (q : Ctx M PropVar m) ↦ (L q).1 = q.IsExt r) (fun _ ↦ rfl) Γ
  (L Γ).2 (fst_eq.mpr h)

/-- Evaluating `Ctx.locks` on a representative yields `PreContext.locks`. -/
@[simp] theorem locks_mk {r m : M} {Γ : PreContext M PropVar} (hΓ : Γ.IsCx m)
    (h : (mk Γ hΓ).IsExt r) :
    (mk Γ hΓ).locks h = Γ.locks ((isExt_mk_iff hΓ).mp h) := by
  dsimp [locks]; rfl

/-- Equal quotient contexts yield equal `Ctx.locks` morphisms. -/
theorem locks_of_eq {m r : M} {Γ₁ Γ₂ : Ctx M PropVar m} (heq : Γ₁ = Γ₂)
    (h₁ : Γ₁.IsExt r) (h₂ : Γ₂.IsExt r) : Γ₁.locks h₁ = Γ₂.locks h₂ := by
  cases heq; rfl

/-- `Ctx.locks` on the empty context is the identity modality. -/
@[simp] theorem locks_emp (m : M) :
    (emp (PropVar := PropVar) m).locks (isExt_emp m) = 𝟙 m :=
  locks_mk (Γ := .emp) .emp (PreContext.IsExt.emp m)

/-- `Ctx.locks` ignores tagged assumption extensions. -/
@[simp] theorem locks_ext {r n m : M} {Γ : Ctx M PropVar m} (h : Γ.IsExt r)
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    (Γ.ext μ hφ).locks (isExt_ext h μ hφ) = Γ.locks h := by
  induction Γ using Ctx.ind with
  | h Γ₀ hΓ₀ =>
    exact (locks_of_eq (ext_mk Γ₀ hΓ₀ μ hφ) (isExt_ext h μ hφ) (h.ext μ hφ)).trans rfl

/-- `Ctx.locks` on a lock extension precomposes with the lock modality. -/
@[simp] theorem locks_lock {r n m : M} {Γ : Ctx M PropVar m} (h : Γ.IsExt r) (μ : n ⟶ m) :
    (Γ.lock μ).locks (isExt_lock h μ) = μ ≫ Γ.locks h := by
  induction Γ using Ctx.ind with
  | h Γ₀ hΓ₀ =>
    exact (locks_of_eq (lock_mk Γ₀ hΓ₀ μ) (isExt_lock h μ) (h.lock μ)).trans rfl

/-- `Ctx.locks` on a suffix concatenation composes `Δ.locks` before `Γ.locks`. -/
@[simp] theorem locks_append {r m p : M} {Γ : Ctx M PropVar m} {Δ : PreContext M PropVar}
    (hΓ : Γ.IsExt r) (hΔ : PreContext.IsExt m Δ p) :
    (Γ.append Δ hΔ).locks (isExt_append hΓ hΔ) = Δ.locks hΔ ≫ Γ.locks hΓ := by
  induction Γ using Ctx.ind with
  | h Γ₀ hΓ₀ =>
    exact (locks_of_eq (append_mk Γ₀ hΓ₀ Δ hΔ) (isExt_append hΓ hΔ) (hΓ.append hΔ)).trans
      (PreContext.locks_append hΓ hΔ)

end StrictCtxLocks

end Ctx

end MultimodalLogic

end Papers.arxiv_2211_06217

end
