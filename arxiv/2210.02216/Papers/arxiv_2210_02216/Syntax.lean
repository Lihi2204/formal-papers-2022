module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.List.Basic

/-!
# Basic and Expanded Modal Languages, Inequalities, Substitution, and Polarity

This module defines the basic intuitionistic modal language $\mathcal{L}$, the expanded modal
language $\mathcal{L}^{+}$ with nominals and $\Diamondblack$, inequalities, quasi-inequalities,
pure formulas, substitution, and syntactic polarity (positive / negative variable occurrences) for
`arXiv:2210.02216` (Sections 3.1, 5.1, 7, and 9).

## Main declarations

- `Papers.arxiv_2210_02216.BasicFormula`: basic modal language $\mathcal{L}$ (`prop`, `bot`,
  `top`, `and`, `or`, `imp`, `box`) and its canonical embedding `BasicFormula.toFormula` into
  $\mathcal{L}^{+}$.
- `Papers.arxiv_2210_02216.Formula`: expanded modal language $\mathcal{L}^{+}$ adding nominals
  `nom` and `blackDia` ($\Diamondblack$), together with `Formula.IsPure`, `Formula.HasProp`,
  `Formula.HasNom`, `Formula.propVars`, `Formula.nomVars`, `Formula.subst`, `Formula.IsPolarityIn`,
  `Formula.IsPosIn`, `Formula.IsNegIn`, `Formula.bigOr`, and `Formula.IsPositiveForm`.
- `Papers.arxiv_2210_02216.Inequality`, `Papers.arxiv_2210_02216.QuasiInequality`:
  inequalities $\varphi \le \psi$ and quasi-inequalities
  $\bigamp_{j=1}^{n} (\varphi_j \le \psi_j) \Rightarrow \varphi \le \psi$, with pureness,
  variable occurrence predicates, and substitution.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 3.1 (lines 227–233): `BasicFormula`, `Inequality`, `QuasiInequality`, `Formula.IsPure`.
- Section 5.1 (, lines 392–397): `Formula`.
- Section 7 (lines 570–578) & Section 9 (lines 762–777): right-handed Ackermann syntactic
  predicates (`Formula.subst`, `Formula.IsPosIn`, `Formula.IsNegIn`, `Formula.bigOr`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

universe u v

/-! ### Basic and expanded modal languages -/

/-- Basic intuitionistic modal language $\mathcal{L}$ over propositional variables `P`. -/
inductive BasicFormula (P : Type u) : Type u
  | prop : P → BasicFormula P
  | bot : BasicFormula P
  | top : BasicFormula P
  | and : BasicFormula P → BasicFormula P → BasicFormula P
  | or : BasicFormula P → BasicFormula P → BasicFormula P
  | imp : BasicFormula P → BasicFormula P → BasicFormula P
  | box : BasicFormula P → BasicFormula P
  deriving DecidableEq

/-- Expanded modal language $\mathcal{L}^{+}$ over propositional variables `P` and nominals `N`,
extending $\mathcal{L}$ with nominals $\nomi$ and the black diamond $\Diamondblack$. -/
inductive Formula (P : Type u) (N : Type v) : Type (max u v)
  | prop : P → Formula P N
  | bot : Formula P N
  | top : Formula P N
  | nom : N → Formula P N
  | and : Formula P N → Formula P N → Formula P N
  | or : Formula P N → Formula P N → Formula P N
  | imp : Formula P N → Formula P N → Formula P N
  | box : Formula P N → Formula P N
  | blackDia : Formula P N → Formula P N
  deriving DecidableEq

/-- Canonical embedding of the basic modal language $\mathcal{L}$ into $\mathcal{L}^{+}$. -/
@[expose] def BasicFormula.toFormula {P : Type u} {N : Type v} : BasicFormula P → Formula P N
  | .prop p => .prop p
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and φ.toFormula ψ.toFormula
  | .or φ ψ => .or φ.toFormula ψ.toFormula
  | .imp φ ψ => .imp φ.toFormula ψ.toFormula
  | .box φ => .box φ.toFormula

@[simp, grind =] lemma BasicFormula.toFormula_prop {P : Type u} {N : Type v} (p : P) :
    (BasicFormula.prop p).toFormula (N := N) = .prop p := rfl
@[simp, grind =] lemma BasicFormula.toFormula_bot {P : Type u} {N : Type v} :
    (BasicFormula.bot : BasicFormula P).toFormula (N := N) = .bot := rfl
@[simp, grind =] lemma BasicFormula.toFormula_top {P : Type u} {N : Type v} :
    (BasicFormula.top : BasicFormula P).toFormula (N := N) = .top := rfl
@[simp, grind =] lemma BasicFormula.toFormula_and {P : Type u} {N : Type v}
    (φ ψ : BasicFormula P) :
    (φ.and ψ).toFormula (N := N) = .and φ.toFormula ψ.toFormula := rfl
@[simp, grind =] lemma BasicFormula.toFormula_or {P : Type u} {N : Type v}
    (φ ψ : BasicFormula P) :
    (φ.or ψ).toFormula (N := N) = .or φ.toFormula ψ.toFormula := rfl
@[simp, grind =] lemma BasicFormula.toFormula_imp {P : Type u} {N : Type v}
    (φ ψ : BasicFormula P) :
    (φ.imp ψ).toFormula (N := N) = .imp φ.toFormula ψ.toFormula := rfl
@[simp, grind =] lemma BasicFormula.toFormula_box {P : Type u} {N : Type v} (φ : BasicFormula P) :
    φ.box.toFormula (N := N) = .box φ.toFormula := rfl

namespace Formula

variable {P : Type u} {N : Type v}

/-- Propositional variable `p` occurs in `φ`. -/
def HasProp (p : P) : Formula P N → Prop
  | .prop q => q = p
  | .bot => False
  | .top => False
  | .nom _ => False
  | .and φ ψ => φ.HasProp p ∨ ψ.HasProp p
  | .or φ ψ => φ.HasProp p ∨ ψ.HasProp p
  | .imp φ ψ => φ.HasProp p ∨ ψ.HasProp p
  | .box φ => φ.HasProp p
  | .blackDia φ => φ.HasProp p

/-- A formula is *pure* if it contains no occurrences of propositional variables. -/
def IsPure (φ : Formula P N) : Prop :=
  ∀ p : P, ¬ φ.HasProp p

/-- Definitional expansion of `Formula.IsPure`. -/
lemma isPure_def (φ : Formula P N) : φ.IsPure = (∀ p : P, ¬ φ.HasProp p) := by rfl

@[simp, grind =] lemma hasProp_prop (p q : P) :
    (Formula.prop q : Formula P N).HasProp p ↔ q = p := Iff.rfl
@[simp, grind =] lemma hasProp_bot (p : P) :
    (Formula.bot : Formula P N).HasProp p ↔ False := Iff.rfl
@[simp, grind =] lemma hasProp_top (p : P) :
    (Formula.top : Formula P N).HasProp p ↔ False := Iff.rfl
@[simp, grind =] lemma hasProp_nom (p : P) (i : N) :
    (Formula.nom i : Formula P N).HasProp p ↔ False := Iff.rfl
@[simp, grind =] lemma hasProp_and (p : P) (φ ψ : Formula P N) :
    (φ.and ψ).HasProp p ↔ φ.HasProp p ∨ ψ.HasProp p := Iff.rfl
@[simp, grind =] lemma hasProp_or (p : P) (φ ψ : Formula P N) :
    (φ.or ψ).HasProp p ↔ φ.HasProp p ∨ ψ.HasProp p := Iff.rfl
@[simp, grind =] lemma hasProp_imp (p : P) (φ ψ : Formula P N) :
    (φ.imp ψ).HasProp p ↔ φ.HasProp p ∨ ψ.HasProp p := Iff.rfl
@[simp, grind =] lemma hasProp_box (p : P) (φ : Formula P N) :
    φ.box.HasProp p ↔ φ.HasProp p := Iff.rfl
@[simp, grind =] lemma hasProp_blackDia (p : P) (φ : Formula P N) :
    φ.blackDia.HasProp p ↔ φ.HasProp p := Iff.rfl

/-- Nominal `i` occurs in `φ`. -/
def HasNom (i : N) : Formula P N → Prop
  | .prop _ => False
  | .bot => False
  | .top => False
  | .nom j => j = i
  | .and φ ψ => φ.HasNom i ∨ ψ.HasNom i
  | .or φ ψ => φ.HasNom i ∨ ψ.HasNom i
  | .imp φ ψ => φ.HasNom i ∨ ψ.HasNom i
  | .box φ => φ.HasNom i
  | .blackDia φ => φ.HasNom i

@[simp, grind =] lemma hasNom_prop (i : N) (p : P) :
    (Formula.prop p : Formula P N).HasNom i ↔ False := Iff.rfl
@[simp, grind =] lemma hasNom_bot (i : N) :
    (Formula.bot : Formula P N).HasNom i ↔ False := Iff.rfl
@[simp, grind =] lemma hasNom_top (i : N) :
    (Formula.top : Formula P N).HasNom i ↔ False := Iff.rfl
@[simp, grind =] lemma hasNom_nom (i j : N) :
    (Formula.nom j : Formula P N).HasNom i ↔ j = i := Iff.rfl
@[simp, grind =] lemma hasNom_and (i : N) (φ ψ : Formula P N) :
    (φ.and ψ).HasNom i ↔ φ.HasNom i ∨ ψ.HasNom i := Iff.rfl
@[simp, grind =] lemma hasNom_or (i : N) (φ ψ : Formula P N) :
    (φ.or ψ).HasNom i ↔ φ.HasNom i ∨ ψ.HasNom i := Iff.rfl
@[simp, grind =] lemma hasNom_imp (i : N) (φ ψ : Formula P N) :
    (φ.imp ψ).HasNom i ↔ φ.HasNom i ∨ ψ.HasNom i := Iff.rfl
@[simp, grind =] lemma hasNom_box (i : N) (φ : Formula P N) :
    φ.box.HasNom i ↔ φ.HasNom i := Iff.rfl
@[simp, grind =] lemma hasNom_blackDia (i : N) (φ : Formula P N) :
    φ.blackDia.HasNom i ↔ φ.HasNom i := Iff.rfl

/-- No nominal occurs in any formula embedded from the basic language $\mathcal{L}$. -/
lemma not_hasNom_toFormula (i : N) (φ : BasicFormula P) :
    ¬ (φ.toFormula (N := N)).HasNom i := by
  induction φ <;> simp [*]

/-- List of propositional variables occurring in a formula. -/
@[expose] def propVars : Formula P N → List P
  | .prop p => [p]
  | .bot => []
  | .top => []
  | .nom _ => []
  | .and φ ψ => φ.propVars ++ ψ.propVars
  | .or φ ψ => φ.propVars ++ ψ.propVars
  | .imp φ ψ => φ.propVars ++ ψ.propVars
  | .box φ => φ.propVars
  | .blackDia φ => φ.propVars

/-- Membership in `propVars` is equivalent to `HasProp`. -/
@[simp, grind =]
lemma mem_propVars {p : P} {φ : Formula P N} : p ∈ φ.propVars ↔ φ.HasProp p := by
  induction φ with
  | prop q => simp [propVars, eq_comm]
  | bot => simp [propVars]
  | top => simp [propVars]
  | nom _ => simp [propVars]
  | and φ ψ ihφ ihψ => simp [propVars, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [propVars, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [propVars, ihφ, ihψ]
  | box φ ih => simp [propVars, ih]
  | blackDia φ ih => simp [propVars, ih]

/-- List of nominals occurring in a formula. -/
@[expose] def nomVars : Formula P N → List N
  | .prop _ => []
  | .bot => []
  | .top => []
  | .nom i => [i]
  | .and φ ψ => φ.nomVars ++ ψ.nomVars
  | .or φ ψ => φ.nomVars ++ ψ.nomVars
  | .imp φ ψ => φ.nomVars ++ ψ.nomVars
  | .box φ => φ.nomVars
  | .blackDia φ => φ.nomVars

/-- Membership in `nomVars` is equivalent to `HasNom`. -/
@[simp, grind =]
lemma mem_nomVars {i : N} {φ : Formula P N} : i ∈ φ.nomVars ↔ φ.HasNom i := by
  induction φ with
  | prop _ => simp [nomVars]
  | bot => simp [nomVars]
  | top => simp [nomVars]
  | nom j => simp [nomVars, eq_comm]
  | and φ ψ ihφ ihψ => simp [nomVars, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [nomVars, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [nomVars, ihφ, ihψ]
  | box φ ih => simp [nomVars, ih]
  | blackDia φ ih => simp [nomVars, ih]

/-- Substitution $\varphi(\theta / p)$ replacing propositional variable $p$ by $\theta$. -/
@[expose] def subst [DecidableEq P] (φ : Formula P N) (p : P) (θ : Formula P N) :
    Formula P N :=
  match φ with
  | .prop q => if q = p then θ else .prop q
  | .bot => .bot
  | .top => .top
  | .nom i => .nom i
  | .and ψ₁ ψ₂ => .and (ψ₁.subst p θ) (ψ₂.subst p θ)
  | .or ψ₁ ψ₂ => .or (ψ₁.subst p θ) (ψ₂.subst p θ)
  | .imp ψ₁ ψ₂ => .imp (ψ₁.subst p θ) (ψ₂.subst p θ)
  | .box ψ => .box (ψ.subst p θ)
  | .blackDia ψ => .blackDia (ψ.subst p θ)

@[simp, grind =]
lemma subst_prop [DecidableEq P] (q p : P) (θ : Formula P N) :
    ((Formula.prop q : Formula P N).subst p θ) = if q = p then θ else .prop q := rfl
@[simp, grind =]
lemma subst_bot [DecidableEq P] (p : P) (θ : Formula P N) :
    ((Formula.bot : Formula P N).subst p θ) = .bot := rfl
@[simp, grind =]
lemma subst_top [DecidableEq P] (p : P) (θ : Formula P N) :
    ((Formula.top : Formula P N).subst p θ) = .top := rfl
@[simp, grind =]
lemma subst_nom [DecidableEq P] (i : N) (p : P) (θ : Formula P N) :
    ((Formula.nom i : Formula P N).subst p θ) = .nom i := rfl
@[simp, grind =]
lemma subst_and [DecidableEq P] (ψ₁ ψ₂ : Formula P N) (p : P) (θ : Formula P N) :
    ((ψ₁.and ψ₂).subst p θ) = .and (ψ₁.subst p θ) (ψ₂.subst p θ) := rfl
@[simp, grind =]
lemma subst_or [DecidableEq P] (ψ₁ ψ₂ : Formula P N) (p : P) (θ : Formula P N) :
    ((ψ₁.or ψ₂).subst p θ) = .or (ψ₁.subst p θ) (ψ₂.subst p θ) := rfl
@[simp, grind =]
lemma subst_imp [DecidableEq P] (ψ₁ ψ₂ : Formula P N) (p : P) (θ : Formula P N) :
    ((ψ₁.imp ψ₂).subst p θ) = .imp (ψ₁.subst p θ) (ψ₂.subst p θ) := rfl
@[simp, grind =]
lemma subst_box [DecidableEq P] (ψ : Formula P N) (p : P) (θ : Formula P N) :
    (ψ.box.subst p θ) = .box (ψ.subst p θ) := rfl
@[simp, grind =]
lemma subst_blackDia [DecidableEq P] (ψ : Formula P N) (p : P) (θ : Formula P N) :
    (ψ.blackDia.subst p θ) = .blackDia (ψ.subst p θ) := rfl

/-- Substituting for a variable that does not occur leaves the formula unchanged. -/
lemma subst_eq_self_of_not_hasProp [DecidableEq P] {p : P} {θ φ : Formula P N}
    (h : ¬ φ.HasProp p) : φ.subst p θ = φ := by
  induction φ with
  | prop q =>
    simp only [hasProp_prop] at h
    simp [subst, h]
  | bot => rfl
  | top => rfl
  | nom _ => rfl
  | and φ ψ ihφ ihψ =>
    simp only [hasProp_and, not_or] at h
    simp [subst, ihφ h.1, ihψ h.2]
  | or φ ψ ihφ ihψ =>
    simp only [hasProp_or, not_or] at h
    simp [subst, ihφ h.1, ihψ h.2]
  | imp φ ψ ihφ ihψ =>
    simp only [hasProp_imp, not_or] at h
    simp [subst, ihφ h.1, ihψ h.2]
  | box φ ih => simp [subst, ih h]
  | blackDia φ ih => simp [subst, ih h]

/-- Variable occurrence after substitution `φ.subst p θ`. -/
lemma hasProp_subst [DecidableEq P] {p q : P} {θ φ : Formula P N} :
    (φ.subst p θ).HasProp q → (φ.HasProp q ∧ q ≠ p) ∨ (φ.HasProp p ∧ θ.HasProp q) := by
  induction φ with
  | prop r =>
    simp only [subst]
    split_ifs with hr
    · subst hr
      intro hθ
      exact Or.inr ⟨rfl, hθ⟩
    · intro hq
      simp only [hasProp_prop] at hq
      subst hq
      exact Or.inl ⟨rfl, hr⟩
  | bot => simp [subst]
  | top => simp [subst]
  | nom _ => simp [subst]
  | and φ ψ ihφ ihψ =>
    simp only [subst, hasProp_and]
    rintro (h | h)
    · rcases ihφ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
    · rcases ihψ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
  | or φ ψ ihφ ihψ =>
    simp only [subst, hasProp_or]
    rintro (h | h)
    · rcases ihφ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
    · rcases ihψ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
  | imp φ ψ ihφ ihψ =>
    simp only [subst, hasProp_imp]
    rintro (h | h)
    · rcases ihφ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
    · rcases ihψ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
  | box φ ih =>
    simp only [subst, hasProp_box]
    exact ih
  | blackDia φ ih =>
    simp only [subst, hasProp_blackDia]
    exact ih

/-- If `p` does not occur in `θ`, then `p` does not occur in `φ.subst p θ`. -/
lemma not_hasProp_subst_self [DecidableEq P] {p : P} {θ φ : Formula P N}
    (hθ : ¬ θ.HasProp p) : ¬ (φ.subst p θ).HasProp p := by
  intro h
  rcases hasProp_subst h with ⟨_, hne⟩ | ⟨_, hθp⟩
  · exact hne rfl
  · exact hθ hθp

/-- Boolean-indexed syntactic polarity: `IsPolarityIn b p φ` means `φ` is positive in `p` when
`b = true` and negative in `p` when `b = false`. -/
def IsPolarityIn (b : Bool) (p : P) : Formula P N → Prop
  | .prop q => if b then True else q ≠ p
  | .bot => True
  | .top => True
  | .nom _ => True
  | .and φ ψ => IsPolarityIn b p φ ∧ IsPolarityIn b p ψ
  | .or φ ψ => IsPolarityIn b p φ ∧ IsPolarityIn b p ψ
  | .imp φ ψ => IsPolarityIn (!b) p φ ∧ IsPolarityIn b p ψ
  | .box φ => IsPolarityIn b p φ
  | .blackDia φ => IsPolarityIn b p φ

/-- Every occurrence of `p` in `φ` is positive (order-preserving). -/
def IsPosIn (φ : Formula P N) (p : P) : Prop :=
  IsPolarityIn true p φ

/-- Every occurrence of `p` in `φ` is negative (order-reversing). -/
def IsNegIn (φ : Formula P N) (p : P) : Prop :=
  IsPolarityIn false p φ

@[simp, grind =] lemma isPolarityIn_prop (b : Bool) (q p : P) :
    (Formula.prop q : Formula P N).IsPolarityIn b p ↔ if b then True else q ≠ p := Iff.rfl
@[simp, grind =] lemma isPolarityIn_bot (b : Bool) (p : P) :
    (Formula.bot : Formula P N).IsPolarityIn b p ↔ True := Iff.rfl
@[simp, grind =] lemma isPolarityIn_top (b : Bool) (p : P) :
    (Formula.top : Formula P N).IsPolarityIn b p ↔ True := Iff.rfl
@[simp, grind =] lemma isPolarityIn_nom (b : Bool) (i : N) (p : P) :
    (Formula.nom i : Formula P N).IsPolarityIn b p ↔ True := Iff.rfl
@[simp, grind =] lemma isPolarityIn_and (b : Bool) (φ ψ : Formula P N) (p : P) :
    (φ.and ψ).IsPolarityIn b p ↔ φ.IsPolarityIn b p ∧ ψ.IsPolarityIn b p := Iff.rfl
@[simp, grind =] lemma isPolarityIn_or (b : Bool) (φ ψ : Formula P N) (p : P) :
    (φ.or ψ).IsPolarityIn b p ↔ φ.IsPolarityIn b p ∧ ψ.IsPolarityIn b p := Iff.rfl
@[simp, grind =] lemma isPolarityIn_imp (b : Bool) (φ ψ : Formula P N) (p : P) :
    (φ.imp ψ).IsPolarityIn b p ↔ φ.IsPolarityIn (!b) p ∧ ψ.IsPolarityIn b p := Iff.rfl
@[simp, grind =] lemma isPolarityIn_box (b : Bool) (φ : Formula P N) (p : P) :
    φ.box.IsPolarityIn b p ↔ φ.IsPolarityIn b p := Iff.rfl
@[simp, grind =] lemma isPolarityIn_blackDia (b : Bool) (φ : Formula P N) (p : P) :
    φ.blackDia.IsPolarityIn b p ↔ φ.IsPolarityIn b p := Iff.rfl

@[simp, grind =] lemma isPosIn_prop (q p : P) :
    (Formula.prop q : Formula P N).IsPosIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isNegIn_prop (q p : P) :
    (Formula.prop q : Formula P N).IsNegIn p ↔ q ≠ p := Iff.rfl
@[simp, grind =] lemma isPosIn_bot (p : P) :
    (Formula.bot : Formula P N).IsPosIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isNegIn_bot (p : P) :
    (Formula.bot : Formula P N).IsNegIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isPosIn_top (p : P) :
    (Formula.top : Formula P N).IsPosIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isNegIn_top (p : P) :
    (Formula.top : Formula P N).IsNegIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isPosIn_nom (i : N) (p : P) :
    (Formula.nom i : Formula P N).IsPosIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isNegIn_nom (i : N) (p : P) :
    (Formula.nom i : Formula P N).IsNegIn p ↔ True := Iff.rfl
@[simp, grind =] lemma isPosIn_and (φ ψ : Formula P N) (p : P) :
    (φ.and ψ).IsPosIn p ↔ φ.IsPosIn p ∧ ψ.IsPosIn p := Iff.rfl
@[simp, grind =] lemma isNegIn_and (φ ψ : Formula P N) (p : P) :
    (φ.and ψ).IsNegIn p ↔ φ.IsNegIn p ∧ ψ.IsNegIn p := Iff.rfl
@[simp, grind =] lemma isPosIn_or (φ ψ : Formula P N) (p : P) :
    (φ.or ψ).IsPosIn p ↔ φ.IsPosIn p ∧ ψ.IsPosIn p := Iff.rfl
@[simp, grind =] lemma isNegIn_or (φ ψ : Formula P N) (p : P) :
    (φ.or ψ).IsNegIn p ↔ φ.IsNegIn p ∧ ψ.IsNegIn p := Iff.rfl
@[simp, grind =] lemma isPosIn_imp (φ ψ : Formula P N) (p : P) :
    (φ.imp ψ).IsPosIn p ↔ φ.IsNegIn p ∧ ψ.IsPosIn p := Iff.rfl
@[simp, grind =] lemma isNegIn_imp (φ ψ : Formula P N) (p : P) :
    (φ.imp ψ).IsNegIn p ↔ φ.IsPosIn p ∧ ψ.IsNegIn p := Iff.rfl
@[simp, grind =] lemma isPosIn_box (φ : Formula P N) (p : P) :
    φ.box.IsPosIn p ↔ φ.IsPosIn p := Iff.rfl
@[simp, grind =] lemma isNegIn_box (φ : Formula P N) (p : P) :
    φ.box.IsNegIn p ↔ φ.IsNegIn p := Iff.rfl
@[simp, grind =] lemma isPosIn_blackDia (φ : Formula P N) (p : P) :
    φ.blackDia.IsPosIn p ↔ φ.IsPosIn p := Iff.rfl
@[simp, grind =] lemma isNegIn_blackDia (φ : Formula P N) (p : P) :
    φ.blackDia.IsNegIn p ↔ φ.IsNegIn p := Iff.rfl

/-- A formula not containing `p` is both positive and negative in `p`. -/
theorem isPosIn_and_isNegIn_of_not_hasProp {p : P} {φ : Formula P N} (h : ¬ φ.HasProp p) :
    φ.IsPosIn p ∧ φ.IsNegIn p := by
  induction φ with
  | prop q =>
    simp only [hasProp_prop] at h
    exact ⟨trivial, h⟩
  | bot => exact ⟨trivial, trivial⟩
  | top => exact ⟨trivial, trivial⟩
  | nom _ => exact ⟨trivial, trivial⟩
  | and φ ψ ihφ ihψ =>
    simp only [hasProp_and, not_or] at h
    exact ⟨⟨(ihφ h.1).1, (ihψ h.2).1⟩, ⟨(ihφ h.1).2, (ihψ h.2).2⟩⟩
  | or φ ψ ihφ ihψ =>
    simp only [hasProp_or, not_or] at h
    exact ⟨⟨(ihφ h.1).1, (ihψ h.2).1⟩, ⟨(ihφ h.1).2, (ihψ h.2).2⟩⟩
  | imp φ ψ ihφ ihψ =>
    simp only [hasProp_imp, not_or] at h
    exact ⟨⟨(ihφ h.1).2, (ihψ h.2).1⟩, ⟨(ihφ h.1).1, (ihψ h.2).2⟩⟩
  | box φ ih => exact ih h
  | blackDia φ ih => exact ih h

/-- Disjunction of a list of formulas, defaulting to `⊥` for the empty list. -/
@[expose] def bigOr : List (Formula P N) → Formula P N
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (bigOr (ψ :: rest))

@[simp, grind =] lemma bigOr_nil : (bigOr ([] : List (Formula P N))) = .bot := rfl
@[simp, grind =] lemma bigOr_singleton (φ : Formula P N) : bigOr [φ] = φ := rfl
@[simp, grind =] lemma bigOr_cons_cons (φ ψ : Formula P N) (rest : List (Formula P N)) :
    bigOr (φ :: ψ :: rest) = .or φ (bigOr (ψ :: rest)) := rfl

/-- `p` does not occur in `bigOr l` if `p` occurs in no member of `l`. -/
lemma not_hasProp_bigOr {p : P} {l : List (Formula P N)} (h : ∀ θ ∈ l, ¬ θ.HasProp p) :
    ¬ (bigOr l).HasProp p := by
  match l with
  | [] => simp [bigOr]
  | [φ] => exact h φ (by simp)
  | φ :: ψ :: rest =>
    simp only [bigOr, hasProp_or, not_or]
    refine ⟨h φ (by simp), not_hasProp_bigOr fun θ hθ ↦ h θ (by simp [hθ])⟩

lemma isPure_iff {φ : Formula P N} : φ.IsPure ↔ ∀ p : P, ¬ φ.HasProp p :=
  Iff.rfl
@[simp] lemma isPure_bot : (Formula.bot : Formula P N).IsPure := fun _ h ↦ h
@[simp] lemma isPure_top : (Formula.top : Formula P N).IsPure := fun _ h ↦ h
@[simp] lemma isPure_nom (i : N) : (Formula.nom i : Formula P N).IsPure := fun _ h ↦ h
@[simp] lemma isPure_prop (p : P) : ¬ (Formula.prop p : Formula P N).IsPure :=
  fun h ↦ h p rfl
@[simp, grind =] lemma isPure_and {φ ψ : Formula P N} :
    (φ.and ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p)⟩
@[simp, grind =] lemma isPure_or {φ ψ : Formula P N} :
    (φ.or ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p)⟩
@[simp, grind =] lemma isPure_imp {φ ψ : Formula P N} :
    (φ.imp ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p)⟩
@[simp, grind =] lemma isPure_box {φ : Formula P N} : φ.box.IsPure ↔ φ.IsPure := Iff.rfl
@[simp, grind =] lemma isPure_blackDia {φ : Formula P N} :
    φ.blackDia.IsPure ↔ φ.IsPure := Iff.rfl

/-- `IsPure` is equivalent to `propVars = []`. -/
lemma isPure_iff_propVars_eq_nil {φ : Formula P N} : φ.IsPure ↔ φ.propVars = [] := by
  rw [isPure_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_propVars]

/-- A pure formula is both positive and negative in every propositional variable. -/
lemma isPosIn_and_isNegIn_of_isPure {φ : Formula P N} (h : φ.IsPure) (p : P) :
    φ.IsPosIn p ∧ φ.IsNegIn p :=
  isPosIn_and_isNegIn_of_not_hasProp (h p)

/-- If a formula has no `.imp`, it is monotone (positive) in every propositional variable. -/
def IsPositiveForm : Formula P N → Prop
  | .prop _ | .bot | .top | .nom _ => True
  | .and φ ψ | .or φ ψ => φ.IsPositiveForm ∧ ψ.IsPositiveForm
  | .imp _ _ => False
  | .box φ | .blackDia φ => φ.IsPositiveForm

@[simp] lemma isPositiveForm_prop (p : P) :
    (Formula.prop p : Formula P N).IsPositiveForm := trivial
@[simp] lemma isPositiveForm_bot :
    (Formula.bot : Formula P N).IsPositiveForm := trivial
@[simp] lemma isPositiveForm_top :
    (Formula.top : Formula P N).IsPositiveForm := trivial
@[simp] lemma isPositiveForm_nom (i : N) :
    (Formula.nom i : Formula P N).IsPositiveForm := trivial
@[simp, grind =] lemma isPositiveForm_and {φ ψ : Formula P N} :
    (φ.and ψ).IsPositiveForm ↔ φ.IsPositiveForm ∧ ψ.IsPositiveForm := Iff.rfl
@[simp, grind =] lemma isPositiveForm_or {φ ψ : Formula P N} :
    (φ.or ψ).IsPositiveForm ↔ φ.IsPositiveForm ∧ ψ.IsPositiveForm := Iff.rfl
@[simp] lemma isPositiveForm_imp {φ ψ : Formula P N} :
    ¬ (φ.imp ψ).IsPositiveForm := id
@[simp, grind =] lemma isPositiveForm_box {φ : Formula P N} :
    φ.box.IsPositiveForm ↔ φ.IsPositiveForm := Iff.rfl
@[simp, grind =] lemma isPositiveForm_blackDia {φ : Formula P N} :
    φ.blackDia.IsPositiveForm ↔ φ.IsPositiveForm := Iff.rfl

/-- Every `IsPositiveForm` formula is positive in every propositional variable `p`. -/
lemma IsPositiveForm.isPosIn {φ : Formula P N} (h : φ.IsPositiveForm) (p : P) :
    φ.IsPosIn p := by
  induction φ with
  | prop _ | bot | top | nom _ => trivial
  | and _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ => exact False.elim h
  | box _ ih => exact ih h
  | blackDia _ ih => exact ih h

/-- `bigOr l` is an `IsPositiveForm` whenever every formula in `l` is. -/
lemma isPositiveForm_bigOr {l : List (Formula P N)} (h : ∀ θ ∈ l, θ.IsPositiveForm) :
    (bigOr l).IsPositiveForm := by
  match l with
  | [] => simp [bigOr]
  | [φ] => exact h φ (by simp)
  | φ :: ψ :: rest =>
    simp only [bigOr, isPositiveForm_or]
    exact ⟨h φ (by simp), isPositiveForm_bigOr fun θ hθ ↦ h θ (by simp [hθ])⟩

/-- Substituting an `IsPositiveForm` formula into an `IsPositiveForm` formula preserves
`IsPositiveForm`. -/
lemma isPositiveForm_subst [DecidableEq P] {φ θ : Formula P N} (p : P)
    (hφ : φ.IsPositiveForm) (hθ : θ.IsPositiveForm) :
    (φ.subst p θ).IsPositiveForm := by
  induction φ with
  | prop q =>
    simp only [subst]
    split_ifs <;> simp [hθ]
  | bot | top | nom _ => trivial
  | and _ _ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | imp _ _ => exact False.elim hφ
  | box _ ih => exact ih hφ
  | blackDia _ ih => exact ih hφ

end Formula

/-! ### Inequalities and quasi-inequalities -/

/-- A modal inequality $\varphi \le \psi$ in $\mathcal{L}^{+}$. -/
@[ext]
structure Inequality (P : Type u) (N : Type v) : Type (max u v) where
  /-- Left-hand side formula $\varphi$. -/
  lhs : Formula P N
  /-- Right-hand side formula $\psi$. -/
  rhs : Formula P N
  deriving DecidableEq

/-- A modal quasi-inequality $\bigamp_{j=1}^{n} (\varphi_j \le \psi_j) \Rightarrow
(\varphi \le \psi)$ in $\mathcal{L}^{+}$. -/
@[ext]
structure QuasiInequality (P : Type u) (N : Type v) : Type (max u v) where
  /-- Antecedent meta-conjunction $\mathsf{S}$ of inequalities. -/
  premises : List (Inequality P N)
  /-- Consequent inequality $\varphi \le \psi$. -/
  concl : Inequality P N
  deriving DecidableEq

namespace Inequality

variable {P : Type u} {N : Type v}

/-- An inequality is pure if both sides are pure formulas. -/
def IsPure (ineq : Inequality P N) : Prop :=
  ineq.lhs.IsPure ∧ ineq.rhs.IsPure

/-- Propositional variable `p` occurs in `ineq`. -/
def HasProp (p : P) (ineq : Inequality P N) : Prop :=
  ineq.lhs.HasProp p ∨ ineq.rhs.HasProp p

/-- Nominal `i` occurs in `ineq`. -/
def HasNom (i : N) (ineq : Inequality P N) : Prop :=
  ineq.lhs.HasNom i ∨ ineq.rhs.HasNom i

/-- Substitute `θ` for `p` in an inequality. -/
@[expose] def subst [DecidableEq P] (p : P) (θ : Formula P N) (ineq : Inequality P N) :
    Inequality P N :=
  ⟨ineq.lhs.subst p θ, ineq.rhs.subst p θ⟩

/-- Propositional variables occurring in an inequality. -/
@[expose] def propVars (ineq : Inequality P N) : List P :=
  ineq.lhs.propVars ++ ineq.rhs.propVars

/-- Nominals occurring in an inequality. -/
@[expose] def nomVars (ineq : Inequality P N) : List N :=
  ineq.lhs.nomVars ++ ineq.rhs.nomVars

@[simp, grind =]
lemma mem_propVars {p : P} {ineq : Inequality P N} : p ∈ ineq.propVars ↔ ineq.HasProp p := by
  simp [propVars, HasProp]

@[simp, grind =]
lemma mem_nomVars {i : N} {ineq : Inequality P N} : i ∈ ineq.nomVars ↔ ineq.HasNom i := by
  simp [nomVars, HasNom]

@[simp, grind =]
lemma isPure_iff {ineq : Inequality P N} :
    ineq.IsPure ↔ ineq.lhs.IsPure ∧ ineq.rhs.IsPure := Iff.rfl

@[simp, grind =]
lemma hasNom_iff {i : N} {ineq : Inequality P N} :
    ineq.HasNom i ↔ ineq.lhs.HasNom i ∨ ineq.rhs.HasNom i := Iff.rfl

@[simp, grind =]
lemma hasProp_iff {p : P} {ineq : Inequality P N} :
    ineq.HasProp p ↔ ineq.lhs.HasProp p ∨ ineq.rhs.HasProp p := Iff.rfl

@[simp, grind =]
lemma subst_lhs [DecidableEq P] (p : P) (θ : Formula P N) (ineq : Inequality P N) :
    (ineq.subst p θ).lhs = ineq.lhs.subst p θ := rfl

@[simp, grind =]
lemma subst_rhs [DecidableEq P] (p : P) (θ : Formula P N) (ineq : Inequality P N) :
    (ineq.subst p θ).rhs = ineq.rhs.subst p θ := rfl

/-- If `p` does not occur in `θ`, then `p` does not occur in `ineq.subst p θ`. -/
lemma not_hasProp_subst_self [DecidableEq P] {p : P} {θ : Formula P N}
    (hθ : ¬ θ.HasProp p) (ineq : Inequality P N) : ¬ (ineq.subst p θ).HasProp p := by
  rintro (h | h)
  · exact Formula.not_hasProp_subst_self hθ h
  · exact Formula.not_hasProp_subst_self hθ h

end Inequality

namespace QuasiInequality

variable {P : Type u} {N : Type v}

/-- A quasi-inequality is pure if all its premises and its conclusion are pure. -/
def IsPure (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.premises, ineq.IsPure) ∧ q.concl.IsPure

/-- Nominal `i` occurs in `q`. -/
def HasNom (i : N) (q : QuasiInequality P N) : Prop :=
  (∃ ineq ∈ q.premises, ineq.HasNom i) ∨ q.concl.HasNom i

/-- Propositional variable `p` occurs in `q`. -/
def HasProp (p : P) (q : QuasiInequality P N) : Prop :=
  (∃ ineq ∈ q.premises, ineq.HasProp p) ∨ q.concl.HasProp p

/-- Propositional variables occurring in `q`. -/
@[expose] def propVars (q : QuasiInequality P N) : List P :=
  q.premises.flatMap Inequality.propVars ++ q.concl.propVars

/-- Nominals occurring in `q`. -/
@[expose] def nomVars (q : QuasiInequality P N) : List N :=
  q.premises.flatMap Inequality.nomVars ++ q.concl.nomVars

@[simp, grind =]
lemma mem_propVars {p : P} {q : QuasiInequality P N} : p ∈ q.propVars ↔ q.HasProp p := by
  simp [propVars, HasProp]

@[simp, grind =]
lemma mem_nomVars {i : N} {q : QuasiInequality P N} : i ∈ q.nomVars ↔ q.HasNom i := by
  simp [nomVars, HasNom]

@[simp, grind =]
lemma isPure_iff {q : QuasiInequality P N} :
    q.IsPure ↔ (∀ ineq ∈ q.premises, ineq.IsPure) ∧ q.concl.IsPure := Iff.rfl

@[simp, grind =]
lemma hasNom_iff {i : N} {q : QuasiInequality P N} :
    q.HasNom i ↔ (∃ ineq ∈ q.premises, ineq.HasNom i) ∨ q.concl.HasNom i := Iff.rfl

@[simp, grind =]
lemma hasProp_iff {p : P} {q : QuasiInequality P N} :
    q.HasProp p ↔ (∃ ineq ∈ q.premises, ineq.HasProp p) ∨ q.concl.HasProp p := Iff.rfl

/-- A quasi-inequality is pure iff `q.propVars = []`. -/
lemma isPure_iff_propVars_eq_nil {q : QuasiInequality P N} :
    q.IsPure ↔ q.propVars = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_propVars, HasProp, not_or, not_exists, not_and, isPure_iff,
    Inequality.isPure_iff, Formula.isPure_iff]
  constructor
  · rintro ⟨hp, hc1, hc2⟩ p
    refine ⟨fun ineq hi h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · exact (hp ineq hi).1 p h
      · exact (hp ineq hi).2 p h
    · rcases h with h | h
      · exact hc1 p h
      · exact hc2 p h
  · intro h
    refine ⟨fun ineq hi ↦ ⟨fun p hp ↦ (h p).1 ineq hi (Or.inl hp),
        fun p hp ↦ (h p).1 ineq hi (Or.inr hp)⟩,
      fun p hp ↦ (h p).2 (Or.inl hp), fun p hp ↦ (h p).2 (Or.inr hp)⟩

end QuasiInequality

end Papers.arxiv_2210_02216
