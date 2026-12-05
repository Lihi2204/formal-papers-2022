module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic

/-!
# Syntax and Sequent Calculi for the Lambek Calculus with Intersection and Constants

Formalizes under standard Lean axioms the formula languages, sequents, currying operations, and
Gentzen-style sequent calculi from Section 1 of Stepan L. Kuznetsov, *Relational Models for the
Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023).

## Main declarations

- `Formula`, `ConstFreeFormula`, `LambekFormula`, `ProdFreeFormula`, `ProdConstFreeFormula`:
  formula languages of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ and its elementary fragments.
- `Sequent`, `NonemptySequent`, `Sequent.curryLeft`, `Sequent.toEmptyAntecedent`: Gentzen sequents
  and iterated left-division currying.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 170–172): formula languages, sequents, and empty-antecedent
  currying.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Formulas, Fragments, Substitution, and Iterated Product -/

/-- Formulas of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ over variables `α`;
`rdiv B A` denotes $B / A$. -/
inductive Formula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : Formula α
  /-- Zero $\mathbf{0}$. -/ | zero : Formula α
  /-- Unit $\mathbf{1}$. -/ | one : Formula α
  /-- Product $A \cdot B$. -/ | mul (A B : Formula α) : Formula α
  /-- Left division $A \backslash B$. -/ | ldiv (A B : Formula α) : Formula α
  /-- Right division $B / A$. -/ | rdiv (B A : Formula α) : Formula α
  /-- Intersection $A \wedge B$. -/ | inter (A B : Formula α) : Formula α
  deriving DecidableEq

namespace Formula

/-- Formulas containing neither $\mathbf{0}$ nor $\mathbf{1}$. -/
@[simp] def IsConstFree {α : Type u} : Formula α → Prop
  | .var _ => True | .zero | .one => False
  | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.IsConstFree ∧ B.IsConstFree

lemma isConstFree_def {α : Type u} (F : Formula α) : F.IsConstFree ↔ match F with
    | .var _ => True | .zero | .one => False
    | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.IsConstFree ∧ B.IsConstFree := by
  cases F <;> rfl

/-- Product-free formulas. -/
@[simp] def IsProdFree {α : Type u} : Formula α → Prop
  | .var _ | .zero | .one => True | .mul _ _ => False
  | .ldiv A B | .rdiv A B | .inter A B => A.IsProdFree ∧ B.IsProdFree

lemma isProdFree_def {α : Type u} (F : Formula α) : F.IsProdFree ↔ match F with
    | .var _ | .zero | .one => True | .mul _ _ => False
    | .ldiv A B | .rdiv A B | .inter A B => A.IsProdFree ∧ B.IsProdFree := by
  cases F <;> rfl

/-- Intersection-free formulas. -/
@[simp] def IsMeetFree {α : Type u} : Formula α → Prop
  | .var _ | .zero | .one => True | .inter _ _ => False
  | .mul A B | .ldiv A B | .rdiv A B => A.IsMeetFree ∧ B.IsMeetFree

lemma isMeetFree_def {α : Type u} (F : Formula α) : F.IsMeetFree ↔ match F with
    | .var _ | .zero | .one => True | .inter _ _ => False
    | .mul A B | .ldiv A B | .rdiv A B => A.IsMeetFree ∧ B.IsMeetFree := by
  cases F <;> rfl

/-- Simultaneous substitution of formulas for variables. -/
@[simp] def subst {α : Type u} (σ : α → Formula α) : Formula α → Formula α
  | .var a => σ a | .zero => .zero | .one => .one
  | .mul A B => .mul (A.subst σ) (B.subst σ) | .ldiv A B => .ldiv (A.subst σ) (B.subst σ)
  | .rdiv B A => .rdiv (B.subst σ) (A.subst σ) | .inter A B => .inter (A.subst σ) (B.subst σ)

lemma subst_def {α : Type u} (σ : α → Formula α) (F : Formula α) : F.subst σ = match F with
    | .var a => σ a | .zero => .zero | .one => .one
    | .mul A B => .mul (A.subst σ) (B.subst σ) | .ldiv A B => .ldiv (A.subst σ) (B.subst σ)
    | .rdiv B A => .rdiv (B.subst σ) (A.subst σ)
    | .inter A B => .inter (A.subst σ) (B.subst σ) := by cases F <;> rfl

@[simp, grind =] lemma subst_id {α : Type u} (F : Formula α) : F.subst Formula.var = F := by
  induction F <;> simp_all

lemma subst_subst {α : Type u} (σ τ : α → Formula α) (F : Formula α) :
    (F.subst σ).subst τ = F.subst (fun a => (σ a).subst τ) := by
  induction F <;> simp_all

/-- Right-associated $n$-fold product $A^n$: $A^0 = \mathbf{1}$ and $A^{n+1} = A \cdot A^n$. -/
@[simp] def iterMul {α : Type u} (A : Formula α) : ℕ → Formula α
  | 0 => .one | n + 1 => .mul A (iterMul A n)

lemma iterMul_def {α : Type u} (A : Formula α) (n : ℕ) :
    A.iterMul n = match n with | 0 => .one | m + 1 => .mul A (A.iterMul m) := by
  cases n <;> rfl

@[simp, grind =] lemma subst_iterMul {α : Type u} (σ : α → Formula α) (A : Formula α) (n : ℕ) :
    (A.iterMul n).subst σ = (A.subst σ).iterMul n := by
  induction n with | zero => rfl | succ n ih => simp [ih]

end Formula

/-- Constant-free formulas (language of $\mathbf{L}^\Lambda\wedge$ and $\mathbf{L}\wedge$). -/
inductive ConstFreeFormula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : ConstFreeFormula α
  /-- Product. -/ | mul (A B : ConstFreeFormula α) : ConstFreeFormula α
  /-- Left division. -/ | ldiv (A B : ConstFreeFormula α) : ConstFreeFormula α
  /-- Right division. -/ | rdiv (B A : ConstFreeFormula α) : ConstFreeFormula α
  /-- Intersection. -/ | inter (A B : ConstFreeFormula α) : ConstFreeFormula α
  deriving DecidableEq

namespace ConstFreeFormula

/-- Canonical embedding into `Formula α`. -/
@[simp] def toFormula {α : Type u} : ConstFreeFormula α → Formula α
  | .var a => .var a | .mul A B => .mul A.toFormula B.toFormula
  | .ldiv A B => .ldiv A.toFormula B.toFormula
  | .rdiv B A => .rdiv B.toFormula A.toFormula | .inter A B => .inter A.toFormula B.toFormula

lemma toFormula_def {α : Type u} (F : ConstFreeFormula α) : F.toFormula = match F with
    | .var a => .var a | .mul A B => .mul A.toFormula B.toFormula
    | .ldiv A B => .ldiv A.toFormula B.toFormula
    | .rdiv B A => .rdiv B.toFormula A.toFormula
    | .inter A B => .inter A.toFormula B.toFormula := by cases F <;> rfl

/-- The embedding `ConstFreeFormula.toFormula` is injective. -/
theorem toFormula_injective {α : Type u} :
    Function.Injective (toFormula : ConstFreeFormula α → Formula α) := by
  intro A B h
  induction A generalizing B with
  | var a => cases B <;> simp only [toFormula, Formula.var.injEq, reduceCtorEq] at h; subst h; rfl
  | mul _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.mul.injEq, reduceCtorEq] at h
                     exact congrArg₂ mul (i₁ h.1) (i₂ h.2)
  | ldiv _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.ldiv.injEq, reduceCtorEq] at h
                      exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.rdiv.injEq, reduceCtorEq] at h
                      exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)
  | inter _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.inter.injEq, reduceCtorEq] at h
                       exact congrArg₂ inter (i₁ h.1) (i₂ h.2)

@[simp] lemma toFormula_inj {α : Type u} {A B : ConstFreeFormula α} :
    A.toFormula = B.toFormula ↔ A = B := toFormula_injective.eq_iff
@[simp] lemma isConstFree_toFormula {α : Type u} (A : ConstFreeFormula α) :
    A.toFormula.IsConstFree := by induction A <;> simp_all

/-- A `Formula α` is in the range of `ConstFreeFormula.toFormula` iff it is constant-free. -/
theorem exists_toFormula_iff {α : Type u} (F : Formula α) :
    (∃ A : ConstFreeFormula α, A.toFormula = F) ↔ F.IsConstFree := by
  refine ⟨fun ⟨A, h⟩ => h ▸ A.isConstFree_toFormula, ?_⟩
  induction F with
  | var a => exact fun _ => ⟨.var a, rfl⟩ | zero | one => intro h; exact False.elim h
  | mul _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.mul A₁ A₂, by simp [e₁, e₂]⟩
  | ldiv _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.ldiv A₁ A₂, by simp [e₁, e₂]⟩
  | rdiv _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.rdiv A₁ A₂, by simp [e₁, e₂]⟩
  | inter _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.inter A₁ A₂, by simp [e₁, e₂]⟩

end ConstFreeFormula

/-- Pure Lambek formulas (language of $\mathbf{L}^\Lambda$ and $\mathbf{L}$). -/
inductive LambekFormula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : LambekFormula α
  /-- Product. -/ | mul (A B : LambekFormula α) : LambekFormula α
  /-- Left division. -/ | ldiv (A B : LambekFormula α) : LambekFormula α
  /-- Right division. -/ | rdiv (B A : LambekFormula α) : LambekFormula α
  deriving DecidableEq

namespace LambekFormula

/-- Canonical embedding into `ConstFreeFormula α`. -/
@[simp] def toConstFreeFormula {α : Type u} : LambekFormula α → ConstFreeFormula α
  | .var a => .var a | .mul A B => .mul A.toConstFreeFormula B.toConstFreeFormula
  | .ldiv A B => .ldiv A.toConstFreeFormula B.toConstFreeFormula
  | .rdiv B A => .rdiv B.toConstFreeFormula A.toConstFreeFormula

/-- Canonical embedding into `Formula α`. -/
@[simp] def toFormula {α : Type u} : LambekFormula α → Formula α
  | .var a => .var a | .mul A B => .mul A.toFormula B.toFormula
  | .ldiv A B => .ldiv A.toFormula B.toFormula | .rdiv B A => .rdiv B.toFormula A.toFormula

@[simp, grind =] lemma toConstFreeFormula_toFormula {α : Type u} (A : LambekFormula α) :
    A.toConstFreeFormula.toFormula = A.toFormula := by induction A <;> simp_all

/-- The embedding `LambekFormula.toConstFreeFormula` is injective. -/
theorem toConstFreeFormula_injective {α : Type u} :
    Function.Injective (toConstFreeFormula : LambekFormula α → ConstFreeFormula α) := by
  intro A B h
  induction A generalizing B with
  | var a => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.var.injEq,
      reduceCtorEq] at h; subst h; rfl
  | mul _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.mul.injEq,
      reduceCtorEq] at h; exact congrArg₂ mul (i₁ h.1) (i₂ h.2)
  | ldiv _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.ldiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.rdiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)

/-- The embedding `LambekFormula.toFormula` is injective. -/
theorem toFormula_injective {α : Type u} :
    Function.Injective (toFormula : LambekFormula α → Formula α) := fun _ _ h =>
  toConstFreeFormula_injective (ConstFreeFormula.toFormula_injective (by simpa using h))

@[simp] lemma toConstFreeFormula_inj {α : Type u} {A B : LambekFormula α} :
    A.toConstFreeFormula = B.toConstFreeFormula ↔ A = B := toConstFreeFormula_injective.eq_iff
@[simp] lemma toFormula_inj {α : Type u} {A B : LambekFormula α} :
    A.toFormula = B.toFormula ↔ A = B := toFormula_injective.eq_iff
@[simp] lemma isConstFree_toFormula {α : Type u} (A : LambekFormula α) :
    A.toFormula.IsConstFree := by induction A <;> simp_all
@[simp] lemma isMeetFree_toFormula {α : Type u} (A : LambekFormula α) :
    A.toFormula.IsMeetFree := by induction A <;> simp_all

/-- A `Formula α` is in the range of `LambekFormula.toFormula` iff it is constant- and
intersection-free. -/
theorem exists_toFormula_iff {α : Type u} (F : Formula α) :
    (∃ A : LambekFormula α, A.toFormula = F) ↔ F.IsConstFree ∧ F.IsMeetFree := by
  refine ⟨fun ⟨A, h⟩ => h ▸ ⟨A.isConstFree_toFormula, A.isMeetFree_toFormula⟩, ?_⟩
  induction F with
  | var a => exact fun _ => ⟨.var a, rfl⟩ | zero | one => rintro ⟨h, _⟩; exact False.elim h
  | inter _ _ => rintro ⟨_, h⟩; exact False.elim h
  | mul _ _ i₁ i₂ => exact fun ⟨⟨hc₁, hc₂⟩, ⟨hm₁, hm₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hc₁, hm₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hc₂, hm₂⟩; ⟨.mul A₁ A₂, by simp [e₁, e₂]⟩
  | ldiv _ _ i₁ i₂ => exact fun ⟨⟨hc₁, hc₂⟩, ⟨hm₁, hm₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hc₁, hm₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hc₂, hm₂⟩; ⟨.ldiv A₁ A₂, by simp [e₁, e₂]⟩
  | rdiv _ _ i₁ i₂ => exact fun ⟨⟨hc₁, hc₂⟩, ⟨hm₁, hm₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hc₁, hm₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hc₂, hm₂⟩; ⟨.rdiv A₁ A₂, by simp [e₁, e₂]⟩

end LambekFormula

/-- Product-free formulas (language of
$\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$). -/
inductive ProdFreeFormula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : ProdFreeFormula α
  /-- Zero $\mathbf{0}$. -/ | zero : ProdFreeFormula α
  /-- Unit $\mathbf{1}$. -/ | one : ProdFreeFormula α
  /-- Left division. -/ | ldiv (A B : ProdFreeFormula α) : ProdFreeFormula α
  /-- Right division. -/ | rdiv (B A : ProdFreeFormula α) : ProdFreeFormula α
  /-- Intersection. -/ | inter (A B : ProdFreeFormula α) : ProdFreeFormula α
  deriving DecidableEq

namespace ProdFreeFormula

/-- Canonical embedding into `Formula α`. -/
@[simp] def toFormula {α : Type u} : ProdFreeFormula α → Formula α
  | .var a => .var a | .zero => .zero | .one => .one
  | .ldiv A B => .ldiv A.toFormula B.toFormula | .rdiv B A => .rdiv B.toFormula A.toFormula
  | .inter A B => .inter A.toFormula B.toFormula

/-- The embedding `ProdFreeFormula.toFormula` is injective. -/
theorem toFormula_injective {α : Type u} :
    Function.Injective (toFormula : ProdFreeFormula α → Formula α) := by
  intro A B h
  induction A generalizing B with
  | var a => cases B <;> simp only [toFormula, Formula.var.injEq, reduceCtorEq] at h; subst h; rfl
  | zero => cases B <;> simp only [toFormula, reduceCtorEq] at h; rfl
  | one => cases B <;> simp only [toFormula, reduceCtorEq] at h; rfl
  | ldiv _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.ldiv.injEq, reduceCtorEq] at h
                      exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.rdiv.injEq, reduceCtorEq] at h
                      exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)
  | inter _ _ i₁ i₂ => cases B <;> simp only [toFormula, Formula.inter.injEq, reduceCtorEq] at h
                       exact congrArg₂ inter (i₁ h.1) (i₂ h.2)

@[simp] lemma toFormula_inj {α : Type u} {A B : ProdFreeFormula α} :
    A.toFormula = B.toFormula ↔ A = B := toFormula_injective.eq_iff
@[simp] lemma isProdFree_toFormula {α : Type u} (A : ProdFreeFormula α) :
    A.toFormula.IsProdFree := by induction A <;> simp_all

/-- A `Formula α` is in the range of `ProdFreeFormula.toFormula` iff it is product-free. -/
theorem exists_toFormula_iff {α : Type u} (F : Formula α) :
    (∃ A : ProdFreeFormula α, A.toFormula = F) ↔ F.IsProdFree := by
  refine ⟨fun ⟨A, h⟩ => h ▸ A.isProdFree_toFormula, ?_⟩
  induction F with
  | var a => exact fun _ => ⟨.var a, rfl⟩
  | zero => exact fun _ => ⟨.zero, rfl⟩ | one => exact fun _ => ⟨.one, rfl⟩
  | mul _ _ => intro h; exact False.elim h
  | ldiv _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.ldiv A₁ A₂, by simp [e₁, e₂]⟩
  | rdiv _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.rdiv A₁ A₂, by simp [e₁, e₂]⟩
  | inter _ _ i₁ i₂ => exact fun ⟨h₁, h₂⟩ =>
      let ⟨A₁, e₁⟩ := i₁ h₁; let ⟨A₂, e₂⟩ := i₂ h₂; ⟨.inter A₁ A₂, by simp [e₁, e₂]⟩

end ProdFreeFormula

/-- Product-and-constant-free formulas (language of
$\mathbf{L}^\Lambda_{\backslash,/}\wedge$). -/
inductive ProdConstFreeFormula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : ProdConstFreeFormula α
  /-- Left division. -/ | ldiv (A B : ProdConstFreeFormula α) : ProdConstFreeFormula α
  /-- Right division. -/ | rdiv (B A : ProdConstFreeFormula α) : ProdConstFreeFormula α
  /-- Intersection. -/ | inter (A B : ProdConstFreeFormula α) : ProdConstFreeFormula α
  deriving DecidableEq

namespace ProdConstFreeFormula

/-- Canonical embedding into `ProdFreeFormula α`. -/
@[simp] def toProdFreeFormula {α : Type u} : ProdConstFreeFormula α → ProdFreeFormula α
  | .var a => .var a | .ldiv A B => .ldiv A.toProdFreeFormula B.toProdFreeFormula
  | .rdiv B A => .rdiv B.toProdFreeFormula A.toProdFreeFormula
  | .inter A B => .inter A.toProdFreeFormula B.toProdFreeFormula

/-- Canonical embedding into `ConstFreeFormula α`. -/
@[simp] def toConstFreeFormula {α : Type u} : ProdConstFreeFormula α → ConstFreeFormula α
  | .var a => .var a | .ldiv A B => .ldiv A.toConstFreeFormula B.toConstFreeFormula
  | .rdiv B A => .rdiv B.toConstFreeFormula A.toConstFreeFormula
  | .inter A B => .inter A.toConstFreeFormula B.toConstFreeFormula

/-- Canonical embedding into `Formula α`. -/
@[simp] def toFormula {α : Type u} : ProdConstFreeFormula α → Formula α
  | .var a => .var a | .ldiv A B => .ldiv A.toFormula B.toFormula
  | .rdiv B A => .rdiv B.toFormula A.toFormula | .inter A B => .inter A.toFormula B.toFormula

@[simp, grind =] lemma toProdFreeFormula_toFormula {α : Type u} (A : ProdConstFreeFormula α) :
    A.toProdFreeFormula.toFormula = A.toFormula := by induction A <;> simp_all
@[simp, grind =] lemma toConstFreeFormula_toFormula {α : Type u} (A : ProdConstFreeFormula α) :
    A.toConstFreeFormula.toFormula = A.toFormula := by induction A <;> simp_all

/-- The embedding `ProdConstFreeFormula.toProdFreeFormula` is injective. -/
theorem toProdFreeFormula_injective {α : Type u} :
    Function.Injective (toProdFreeFormula : ProdConstFreeFormula α → ProdFreeFormula α) := by
  intro A B h
  induction A generalizing B with
  | var a => cases B <;> simp only [toProdFreeFormula, ProdFreeFormula.var.injEq,
      reduceCtorEq] at h; subst h; rfl
  | ldiv _ _ i₁ i₂ => cases B <;> simp only [toProdFreeFormula, ProdFreeFormula.ldiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ => cases B <;> simp only [toProdFreeFormula, ProdFreeFormula.rdiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)
  | inter _ _ i₁ i₂ => cases B <;> simp only [toProdFreeFormula, ProdFreeFormula.inter.injEq,
      reduceCtorEq] at h; exact congrArg₂ inter (i₁ h.1) (i₂ h.2)

/-- The embedding `ProdConstFreeFormula.toConstFreeFormula` is injective. -/
theorem toConstFreeFormula_injective {α : Type u} :
    Function.Injective (toConstFreeFormula : ProdConstFreeFormula α → ConstFreeFormula α) := by
  intro A B h
  induction A generalizing B with
  | var a => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.var.injEq,
      reduceCtorEq] at h; subst h; rfl
  | ldiv _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.ldiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.rdiv.injEq,
      reduceCtorEq] at h; exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)
  | inter _ _ i₁ i₂ => cases B <;> simp only [toConstFreeFormula, ConstFreeFormula.inter.injEq,
      reduceCtorEq] at h; exact congrArg₂ inter (i₁ h.1) (i₂ h.2)

/-- The embedding `ProdConstFreeFormula.toFormula` is injective. -/
theorem toFormula_injective {α : Type u} :
    Function.Injective (toFormula : ProdConstFreeFormula α → Formula α) := fun _ _ h =>
  toProdFreeFormula_injective (ProdFreeFormula.toFormula_injective (by simpa using h))

@[simp] lemma toProdFreeFormula_inj {α : Type u} {A B : ProdConstFreeFormula α} :
    A.toProdFreeFormula = B.toProdFreeFormula ↔ A = B := toProdFreeFormula_injective.eq_iff
@[simp] lemma toConstFreeFormula_inj {α : Type u} {A B : ProdConstFreeFormula α} :
    A.toConstFreeFormula = B.toConstFreeFormula ↔ A = B := toConstFreeFormula_injective.eq_iff
@[simp] lemma toFormula_inj {α : Type u} {A B : ProdConstFreeFormula α} :
    A.toFormula = B.toFormula ↔ A = B := toFormula_injective.eq_iff
@[simp] lemma isProdFree_toFormula {α : Type u} (A : ProdConstFreeFormula α) :
    A.toFormula.IsProdFree := by induction A <;> simp_all
@[simp] lemma isConstFree_toFormula {α : Type u} (A : ProdConstFreeFormula α) :
    A.toFormula.IsConstFree := by induction A <;> simp_all

/-- A `Formula α` is in the range of `ProdConstFreeFormula.toFormula` iff it is product- and
constant-free. -/
theorem exists_toFormula_iff {α : Type u} (F : Formula α) :
    (∃ A : ProdConstFreeFormula α, A.toFormula = F) ↔ F.IsProdFree ∧ F.IsConstFree := by
  refine ⟨fun ⟨A, h⟩ => h ▸ ⟨A.isProdFree_toFormula, A.isConstFree_toFormula⟩, ?_⟩
  induction F with
  | var a => exact fun _ => ⟨.var a, rfl⟩
  | zero | one => rintro ⟨_, h⟩; exact False.elim h
  | mul _ _ => rintro ⟨h, _⟩; exact False.elim h
  | ldiv _ _ i₁ i₂ => exact fun ⟨⟨hp₁, hp₂⟩, ⟨hc₁, hc₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hp₁, hc₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hp₂, hc₂⟩; ⟨.ldiv A₁ A₂, by simp [e₁, e₂]⟩
  | rdiv _ _ i₁ i₂ => exact fun ⟨⟨hp₁, hp₂⟩, ⟨hc₁, hc₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hp₁, hc₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hp₂, hc₂⟩; ⟨.rdiv A₁ A₂, by simp [e₁, e₂]⟩
  | inter _ _ i₁ i₂ => exact fun ⟨⟨hp₁, hp₂⟩, ⟨hc₁, hc₂⟩⟩ =>
      let ⟨A₁, e₁⟩ := i₁ ⟨hp₁, hc₁⟩; let ⟨A₂, e₂⟩ := i₂ ⟨hp₂, hc₂⟩; ⟨.inter A₁ A₂, by simp [e₁, e₂]⟩

end ProdConstFreeFormula

/-! ### Sequents and Iterated Left-Division Currying -/

/-- A Gentzen sequent $\Phi \to B$ over a formula type `F`. -/
@[ext] structure Sequent (F : Type u) : Type u where
  /-- Ordered antecedent sequence. -/ antecedent : List F
  /-- Succedent formula. -/ succedent : F
  deriving DecidableEq

/-- Sequents $\Phi \to B$ with non-empty antecedent $\Phi \neq []$. -/
abbrev NonemptySequent (F : Type u) : Type u := { s : Sequent F // s.antecedent ≠ [] }

namespace Sequent

/-- Functorial action of `f : F₁ → F₂` on sequents. -/
def map {F₁ : Type u} {F₂ : Type v} (f : F₁ → F₂) (s : Sequent F₁) :
    Sequent F₂ :=
  ⟨s.antecedent.map f, f s.succedent⟩

lemma map_def {F₁ : Type u} {F₂ : Type v} (f : F₁ → F₂) (s : Sequent F₁) :
    s.map f = ⟨s.antecedent.map f, f s.succedent⟩ := rfl

@[simp, grind =] lemma map_antecedent {F₁ : Type u} {F₂ : Type v} (f : F₁ → F₂) (s : Sequent F₁) :
    (s.map f).antecedent = s.antecedent.map f := rfl

@[simp, grind =] lemma map_succedent {F₁ : Type u} {F₂ : Type v} (f : F₁ → F₂) (s : Sequent F₁) :
    (s.map f).succedent = f s.succedent := rfl

@[simp, grind =] lemma map_id {F : Type u} (s : Sequent F) : s.map id = s := by cases s; simp [map]

lemma map_comp {F₁ : Type u} {F₂ : Type v} {F₃ : Type w}
    (g : F₂ → F₃) (f : F₁ → F₂) (s : Sequent F₁) : (s.map f).map g = s.map (g ∘ f) := by
  cases s; simp [map]

/-- Iterated left-division currying $A_n \backslash (\cdots (A_1 \backslash B) \cdots)$. -/
@[simp] def curryLeft {α : Type u} : List (Formula α) → Formula α → Formula α
  | [], B => B | A :: Φ, B => curryLeft Φ (.ldiv A B)

lemma curryLeft_def {α : Type u} (Φ : List (Formula α)) (B : Formula α) :
    curryLeft Φ B = match Φ with | [] => B | A :: Ψ => curryLeft Ψ (.ldiv A B) := by
  cases Φ <;> rfl

@[simp, grind =] lemma curryLeft_nil {α : Type u} (B : Formula α) : curryLeft [] B = B := rfl

@[simp, grind =] lemma curryLeft_cons {α : Type u} (A : Formula α) (Φ : List (Formula α))
    (B : Formula α) : curryLeft (A :: Φ) B = curryLeft Φ (.ldiv A B) := rfl

@[simp, grind =] lemma curryLeft_append {α : Type u} (Φ₁ Φ₂ : List (Formula α)) (B : Formula α) :
    curryLeft (Φ₁ ++ Φ₂) B = curryLeft Φ₂ (curryLeft Φ₁ B) := by
  induction Φ₁ generalizing B with | nil => rfl | cons A Φ₁ ih => exact ih (.ldiv A B)

/-- Converts $\Phi \to B$ to $\Lambda \to \mathrm{curryLeft}(\Phi, B)$. -/
@[simp] def toEmptyAntecedent {α : Type u} (s : Sequent (Formula α)) :
    Sequent (Formula α) :=
  ⟨[], curryLeft s.antecedent s.succedent⟩

lemma toEmptyAntecedent_def {α : Type u} (s : Sequent (Formula α)) :
    s.toEmptyAntecedent = ⟨[], curryLeft s.antecedent s.succedent⟩ := rfl

end Sequent

/-- Iterated left-division currying on `ConstFreeFormula`. -/
@[simp] def ConstFreeFormula.curryLeft {α : Type u} :
    List (ConstFreeFormula α) → ConstFreeFormula α → ConstFreeFormula α
  | [], B => B | A :: Φ, B => curryLeft Φ (.ldiv A B)

@[simp, grind =] lemma ConstFreeFormula.curryLeft_nil {α : Type u} (B : ConstFreeFormula α) :
    curryLeft [] B = B := rfl

@[simp, grind =] lemma ConstFreeFormula.curryLeft_cons {α : Type u} (A : ConstFreeFormula α)
    (Φ : List (ConstFreeFormula α)) (B : ConstFreeFormula α) :
    curryLeft (A :: Φ) B = curryLeft Φ (.ldiv A B) := rfl

@[simp, grind =] lemma ConstFreeFormula.toFormula_curryLeft {α : Type u}
    (Φ : List (ConstFreeFormula α)) (B : ConstFreeFormula α) :
    (curryLeft Φ B).toFormula = Sequent.curryLeft (Φ.map toFormula) B.toFormula := by
  induction Φ generalizing B with | nil => rfl | cons A Φ ih => exact ih (.ldiv A B)

/-- Iterated left-division currying on `ProdFreeFormula`. -/
@[simp] def ProdFreeFormula.curryLeft {α : Type u} :
    List (ProdFreeFormula α) → ProdFreeFormula α → ProdFreeFormula α
  | [], B => B | A :: Φ, B => curryLeft Φ (.ldiv A B)

@[simp, grind =] lemma ProdFreeFormula.curryLeft_nil {α : Type u} (B : ProdFreeFormula α) :
    curryLeft [] B = B := rfl

@[simp, grind =] lemma ProdFreeFormula.curryLeft_cons {α : Type u} (A : ProdFreeFormula α)
    (Φ : List (ProdFreeFormula α)) (B : ProdFreeFormula α) :
    curryLeft (A :: Φ) B = curryLeft Φ (.ldiv A B) := rfl

@[simp, grind =] lemma ProdFreeFormula.toFormula_curryLeft {α : Type u}
    (Φ : List (ProdFreeFormula α)) (B : ProdFreeFormula α) :
    (curryLeft Φ B).toFormula = Sequent.curryLeft (Φ.map toFormula) B.toFormula := by
  induction Φ generalizing B with | nil => rfl | cons A Φ ih => exact ih (.ldiv A B)

/-- Iterated left-division currying on `ProdConstFreeFormula`. -/
@[simp] def ProdConstFreeFormula.curryLeft {α : Type u} :
    List (ProdConstFreeFormula α) → ProdConstFreeFormula α → ProdConstFreeFormula α
  | [], B => B | A :: Φ, B => curryLeft Φ (.ldiv A B)

@[simp, grind =] lemma ProdConstFreeFormula.curryLeft_nil {α : Type u}
    (B : ProdConstFreeFormula α) : curryLeft [] B = B := rfl

@[simp, grind =] lemma ProdConstFreeFormula.curryLeft_cons {α : Type u}
    (A : ProdConstFreeFormula α) (Φ : List (ProdConstFreeFormula α))
    (B : ProdConstFreeFormula α) : curryLeft (A :: Φ) B = curryLeft Φ (.ldiv A B) := rfl

@[simp, grind =] lemma ProdConstFreeFormula.toConstFreeFormula_curryLeft {α : Type u}
    (Φ : List (ProdConstFreeFormula α)) (B : ProdConstFreeFormula α) :
    (curryLeft Φ B).toConstFreeFormula =
      ConstFreeFormula.curryLeft (Φ.map toConstFreeFormula) B.toConstFreeFormula := by
  induction Φ generalizing B with | nil => rfl | cons A Φ ih => exact ih (.ldiv A B)

@[simp, grind =] lemma ProdConstFreeFormula.toFormula_curryLeft {α : Type u}
    (Φ : List (ProdConstFreeFormula α)) (B : ProdConstFreeFormula α) :
    (curryLeft Φ B).toFormula = Sequent.curryLeft (Φ.map toFormula) B.toFormula := by
  induction Φ generalizing B with | nil => rfl | cons A Φ ih => exact ih (.ldiv A B)

end Papers.arxiv_2210_00654
