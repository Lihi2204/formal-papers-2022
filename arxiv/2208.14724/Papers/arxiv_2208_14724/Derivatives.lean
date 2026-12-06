module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2208_14724.Supports

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Monadic Derivatives, Proposition 2, Theorem 1, and Examples 5–6

This module formalizes Section 5 (Monadic Derivatives, `main.tex:680-784`) and Example 6
(`main.tex:843-852`) of Attou, Mignot, Miklarz, and Nicart,
*Monadic Expressions and their Derivatives* (`arXiv:2208.14724`):

* Definition 5 (`derivChar`, `def der symb`, `main.tex:684-712`): derivative `d_a(E)` of a
  proper `M`-monadic expression `E` with respect to a symbol `a ∈ A`.
* **Proposition 2** (`weight_cons_eq_derivChar_bind`, `prop der and quot`, `main.tex:715-737`):
  `weight_{aw}(E) = d_a(E) >>= weight_w`.
* Definition 6 (`derivWord`, `main.tex:740-746`): derivative `d_w(E)` with respect to a word
  `w ∈ A*`, plus its Kleisli monoid-morphism law `derivWord_append` (`main.tex:747-750`).
* **Theorem 1** (`weight_eq_derivWord_bind_null`, `main.tex:753-759`):
  `weight_w(E) = d_w(E) >>= Null`.
* Bridge to classical `RegularExpression` derivatives (`main.tex:761-766`): embedding proper
  classical regular expressions into `ProperExpr Option A` with exact language agreement.
* Example 5 (`ex: calc der`, `main.tex:769-781`) and Example 6 (`main.tex:843-852`):
  explicit derivative calculations and weights for
  `E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` in `LinComb(ℕ)` (`weight_{aaa}(E) = 3`,
  `weight_{aab}(E) = 0`, `weight_{a^n}(E) = n` for `n ≥ 1`), and proof that the set of word
  derivatives `{ d_w(E) | w ∈ {a, b}* }` is infinite (`extDistExpr_derivWord_infinite`).
-/

public section

namespace Papers.arxiv_2208_14724

universe u

section Derivatives

variable {M : Type u → Type u} [Monad M] [LawfulMonad M] [Semiring (M PUnit.{u + 1})]
variable {A : Type u}

/-! ## Definition 5: Symbol Derivative `d_a(E)` (`main.tex:684-712`) -/

/-- Structural recursion defining `d_a(E)` on proper `M`-monadic expressions. -/
noncomputable def derivCharAux (S : ExpressiveSupport M A) (a : A) :
    (e : MonadicExpr M A) → e.IsProper → M (ProperExpr M A)
  | .eps, _ => S.zero
  | .empty, _ => S.zero
  | .char b, _ => by classical exact if a = b then pure ProperExpr.eps else S.zero
  | .add e₁ e₂, h =>
      let h' := (MonadicExpr.isProper_add_iff e₁ e₂).mp h
      S.add (derivCharAux S a e₁ h'.1) (derivCharAux S a e₂ h'.2)
  | .mul e₁ e₂, h =>
      let h' := (MonadicExpr.isProper_mul_iff e₁ e₂).mp h
      S.add
        (S.rmul (derivCharAux S a e₁ h'.1) ⟨e₂, h'.2⟩)
        (S.lsmul (⟨e₁, h'.1⟩ : ProperExpr M A).null (derivCharAux S a e₂ h'.2))
  | .star e₁, h =>
      let h₁ : e₁.IsProper :=
        (MonadicExpr.isProper_iff_exists_partNull e₁).mpr
          ⟨0, (MonadicExpr.isProper_star_iff e₁).mp h⟩
      S.rmul (derivCharAux S a e₁ h₁) ⟨.star e₁, h⟩
  | .lsmul α e₁, h =>
      S.lsmul α (derivCharAux S a e₁ ((MonadicExpr.isProper_lsmul_iff α e₁).mp h))
  | .rsmul e₁ α, h =>
      S.rsmul (derivCharAux S a e₁ ((MonadicExpr.isProper_rsmul_iff e₁ α).mp h)) α
  | .func f args, h =>
      let hargs := (MonadicExpr.isProper_func_iff f args).mp h
      S.opAct f (fun i ↦ derivCharAux S a (args i) (hargs i))

/-- The derivative `d_a(E) ∈ M(Exp(A))` of a proper `M`-monadic expression `E` with respect to
a symbol `a ∈ A` (Definition 5, `def der symb`, `main.tex:684-712`). -/
noncomputable def derivChar (S : ExpressiveSupport M A) (a : A) (E : ProperExpr M A) :
    M (ProperExpr M A) :=
  derivCharAux S a E.expr E.proper

@[simp]
theorem derivChar_eps (S : ExpressiveSupport M A) (a : A) :
    derivChar S a ProperExpr.eps = S.zero := by
  have h : (ProperExpr.eps : ProperExpr M A) = ⟨.eps, MonadicExpr.isProper_eps⟩ :=
    ProperExpr.ext ProperExpr.eps_expr
  rw [h]; rfl

@[simp]
theorem derivChar_empty (S : ExpressiveSupport M A) (a : A) :
    derivChar S a ProperExpr.empty = S.zero := by
  have h : (ProperExpr.empty : ProperExpr M A) = ⟨.empty, MonadicExpr.isProper_empty⟩ :=
    ProperExpr.ext ProperExpr.empty_expr
  rw [h]; rfl

theorem derivChar_char (S : ExpressiveSupport M A) (a b : A) :
    derivChar S a (ProperExpr.char b) =
      by classical exact if a = b then pure ProperExpr.eps else S.zero := by
  have h : (ProperExpr.char b : ProperExpr M A) = ⟨.char b, MonadicExpr.isProper_char b⟩ :=
    ProperExpr.ext (ProperExpr.char_expr b)
  rw [h]; rfl

@[simp]
theorem derivChar_add (S : ExpressiveSupport M A) (a : A) (E₁ E₂ : ProperExpr M A) :
    derivChar S a (ProperExpr.add E₁ E₂) = S.add (derivChar S a E₁) (derivChar S a E₂) := by
  have h : ProperExpr.add E₁ E₂ =
      ⟨.add E₁.expr E₂.expr, (MonadicExpr.isProper_add_iff _ _).mpr ⟨E₁.proper, E₂.proper⟩⟩ :=
    ProperExpr.ext (ProperExpr.add_expr E₁ E₂)
  rw [h]; rfl

@[simp]
theorem derivChar_mul (S : ExpressiveSupport M A) (a : A) (E₁ E₂ : ProperExpr M A) :
    derivChar S a (ProperExpr.mul E₁ E₂) =
      S.add (S.rmul (derivChar S a E₁) E₂) (S.lsmul E₁.null (derivChar S a E₂)) := by
  have h : ProperExpr.mul E₁ E₂ =
      ⟨.mul E₁.expr E₂.expr, (MonadicExpr.isProper_mul_iff _ _).mpr ⟨E₁.proper, E₂.proper⟩⟩ :=
    ProperExpr.ext (ProperExpr.mul_expr E₁ E₂)
  rw [h]; rfl

@[simp]
theorem derivChar_star (S : ExpressiveSupport M A) (a : A) (E₁ : ProperExpr M A)
    (h0 : E₁.null = 0) :
    derivChar S a (ProperExpr.star E₁ h0) =
      S.rmul (derivChar S a E₁) (ProperExpr.star E₁ h0) := by
  have h : ProperExpr.star E₁ h0 =
      ⟨.star E₁.expr,
        (MonadicExpr.isProper_star_iff _).mpr (by rw [E₁.partNull_eq_some_null, h0])⟩ :=
    ProperExpr.ext (ProperExpr.star_expr E₁ h0)
  rw [h]; rfl

@[simp]
theorem derivChar_lsmul (S : ExpressiveSupport M A) (a : A) (α : M PUnit.{u + 1})
    (E₁ : ProperExpr M A) :
    derivChar S a (ProperExpr.lsmul α E₁) = S.lsmul α (derivChar S a E₁) := by
  have h : ProperExpr.lsmul α E₁ =
      ⟨.lsmul α E₁.expr, (MonadicExpr.isProper_lsmul_iff _ _).mpr E₁.proper⟩ :=
    ProperExpr.ext (ProperExpr.lsmul_expr α E₁)
  rw [h]; rfl

@[simp]
theorem derivChar_rsmul (S : ExpressiveSupport M A) (a : A) (E₁ : ProperExpr M A)
    (α : M PUnit.{u + 1}) :
    derivChar S a (ProperExpr.rsmul E₁ α) = S.rsmul (derivChar S a E₁) α := by
  have h : ProperExpr.rsmul E₁ α =
      ⟨.rsmul E₁.expr α, (MonadicExpr.isProper_rsmul_iff _ _).mpr E₁.proper⟩ :=
    ProperExpr.ext (ProperExpr.rsmul_expr E₁ α)
  rw [h]; rfl

@[simp]
theorem derivChar_func (S : ExpressiveSupport M A) (a : A) {n : ℕ}
    (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1}) (args : Fin n → ProperExpr M A) :
    derivChar S a (ProperExpr.func f args) = S.opAct f (fun i ↦ derivChar S a (args i)) := by
  have h : ProperExpr.func f args =
      ⟨.func f (fun i ↦ (args i).expr),
        (MonadicExpr.isProper_func_iff _ _).mpr (fun i ↦ (args i).proper)⟩ :=
    ProperExpr.ext (ProperExpr.func_expr f args)
  rw [h]; rfl

/-! ## Proposition 2: Derivative and Quotient Identity (`main.tex:715-737`) -/

private theorem zero_bind_weight (S : ExpressiveSupport M A) (w : List A) :
    (S.zero >>= ProperExpr.weight w) = 0 := by
  rw [← S.weight_toExp w S.zero, ProperExpr.weight_eq_series_coeff, S.series_toExp_zero]
  rfl

/-- **Proposition 2** (`prop der and quot`, `main.tex:715-737`): For any expressive support `S`,
proper `M`-monadic expression `E`, symbol `a ∈ A`, and word `w ∈ A*`,
`weight_{aw}(E) = d_a(E) >>= weight_w`. -/
theorem weight_cons_eq_derivChar_bind (S : ExpressiveSupport M A) (E : ProperExpr M A)
    (a : A) (w : List A) :
    ProperExpr.weight (a :: w) E = (derivChar S a E >>= ProperExpr.weight w) := by
  cases E with | mk e h =>
  induction e generalizing w with
  | eps =>
    have hEq : (⟨MonadicExpr.eps, h⟩ : ProperExpr M A) = ProperExpr.eps :=
      ProperExpr.ext ProperExpr.eps_expr.symm
    rw [hEq, ProperExpr.weight_eps, derivChar_eps, zero_bind_weight]
    simp
  | empty =>
    have hEq : (⟨MonadicExpr.empty, h⟩ : ProperExpr M A) = ProperExpr.empty :=
      ProperExpr.ext ProperExpr.empty_expr.symm
    rw [hEq, ProperExpr.weight_empty, derivChar_empty, zero_bind_weight]
  | char b =>
    classical
    have hEq : (⟨MonadicExpr.char b, h⟩ : ProperExpr M A) = ProperExpr.char b :=
      ProperExpr.ext (ProperExpr.char_expr b).symm
    rw [hEq, ProperExpr.weight_char_cons, derivChar_char]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, true_and, pure_bind, ProperExpr.weight_eps]
    · simp only [hab, ↓reduceIte, false_and, zero_bind_weight]
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (MonadicExpr.isProper_add_iff e₁ e₂).mp h
    let E₁ : ProperExpr M A := ⟨e₁, h₁⟩
    let E₂ : ProperExpr M A := ⟨e₂, h₂⟩
    have hEq : (⟨MonadicExpr.add e₁ e₂, h⟩ : ProperExpr M A) = ProperExpr.add E₁ E₂ :=
      ProperExpr.ext (ProperExpr.add_expr E₁ E₂).symm
    rw [hEq, ProperExpr.weight_add, derivChar_add, ← S.weight_toExp]
    simp only [ProperExpr.weight_eq_series_coeff]
    rw [S.series_toExp_add, FormalSeries.add_coeff]
    simp only [← ProperExpr.weight_eq_series_coeff, S.weight_toExp]
    rw [ih₁ w h₁, ih₂ w h₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (MonadicExpr.isProper_mul_iff e₁ e₂).mp h
    let E₁ : ProperExpr M A := ⟨e₁, h₁⟩
    let E₂ : ProperExpr M A := ⟨e₂, h₂⟩
    have hEq : (⟨MonadicExpr.mul e₁ e₂, h⟩ : ProperExpr M A) = ProperExpr.mul E₁ E₂ :=
      ProperExpr.ext (ProperExpr.mul_expr E₁ E₂).symm
    rw [hEq, derivChar_mul, ← S.weight_toExp]
    simp only [ProperExpr.weight_eq_series_coeff]
    rw [S.series_toExp_add, FormalSeries.add_coeff, S.series_toExp_rmul, S.series_toExp_lsmul,
      FormalSeries.mul_coeff, FormalSeries.lsmul_coeff, ProperExpr.series_mul,
      FormalSeries.mul_coeff_reverse_split]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [← ProperExpr.weight_eq_series_coeff, S.weight_toExp]
      rw [← ih₁ (w.take i) h₁]
    · simp only [← ProperExpr.weight_eq_series_coeff, S.weight_toExp]
      rw [← ih₂ w h₂, ProperExpr.null_eq_weight_nil]
  | star e₁ ih₁ =>
    have h0' : MonadicExpr.partNull e₁ = some 0 := (MonadicExpr.isProper_star_iff e₁).mp h
    have h1 : e₁.IsProper := (MonadicExpr.isProper_iff_exists_partNull e₁).mpr ⟨0, h0'⟩
    let E₁ : ProperExpr M A := ⟨e₁, h1⟩
    have hnull0 : E₁.null = 0 := by
      apply Option.some.inj
      rw [← E₁.partNull_eq_some_null, h0']
    have hEq : (⟨MonadicExpr.star e₁, h⟩ : ProperExpr M A) = ProperExpr.star E₁ hnull0 :=
      ProperExpr.ext (ProperExpr.star_expr E₁ hnull0).symm
    rw [hEq, derivChar_star, ← S.weight_toExp]
    simp only [ProperExpr.weight_eq_series_coeff]
    rw [S.series_toExp_rmul, FormalSeries.mul_coeff, ProperExpr.series_star,
      FormalSeries.star_coeff_cons]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ProperExpr.weight_eq_series_coeff, ← ProperExpr.weight_eq_series_coeff, S.weight_toExp,
      ← ih₁ (w.take i) h1]
  | lsmul α e₁ ih₁ =>
    have h₁ : e₁.IsProper := (MonadicExpr.isProper_lsmul_iff α e₁).mp h
    let E₁ : ProperExpr M A := ⟨e₁, h₁⟩
    have hEq : (⟨MonadicExpr.lsmul α e₁, h⟩ : ProperExpr M A) = ProperExpr.lsmul α E₁ :=
      ProperExpr.ext (ProperExpr.lsmul_expr α E₁).symm
    rw [hEq, ProperExpr.weight_lsmul, derivChar_lsmul, ← S.weight_toExp]
    simp only [ProperExpr.weight_eq_series_coeff]
    rw [S.series_toExp_lsmul, FormalSeries.lsmul_coeff]
    simp only [← ProperExpr.weight_eq_series_coeff, S.weight_toExp]
    rw [ih₁ w h₁]
  | rsmul e₁ α ih₁ =>
    have h₁ : e₁.IsProper := (MonadicExpr.isProper_rsmul_iff e₁ α).mp h
    let E₁ : ProperExpr M A := ⟨e₁, h₁⟩
    have hEq : (⟨MonadicExpr.rsmul e₁ α, h⟩ : ProperExpr M A) = ProperExpr.rsmul E₁ α :=
      ProperExpr.ext (ProperExpr.rsmul_expr E₁ α).symm
    rw [hEq, ProperExpr.weight_rsmul, derivChar_rsmul, ← S.weight_toExp]
    simp only [ProperExpr.weight_eq_series_coeff]
    rw [S.series_toExp_rsmul, FormalSeries.rsmul_coeff]
    simp only [← ProperExpr.weight_eq_series_coeff, S.weight_toExp]
    rw [ih₁ w h₁]
  | func f args ih =>
    have hargs : ∀ i, (args i).IsProper := (MonadicExpr.isProper_func_iff f args).mp h
    let Es : Fin _ → ProperExpr M A := fun i ↦ ⟨args i, hargs i⟩
    have hEq : (⟨MonadicExpr.func f args, h⟩ : ProperExpr M A) = ProperExpr.func f Es :=
      ProperExpr.ext (ProperExpr.func_expr f Es).symm
    rw [hEq]
    calc
      ProperExpr.weight (a :: w) (ProperExpr.func f Es)
          = f (fun i ↦ ProperExpr.weight (a :: w) (Es i)) := ProperExpr.weight_func _ _ _
      _ = f (fun i ↦ derivChar S a (Es i) >>= ProperExpr.weight w) := by
          congr 1; funext i; exact ih i w (hargs i)
      _ = f (fun i ↦ ProperExpr.weight w (S.toExp (derivChar S a (Es i)))) := by
          congr 1; funext i; exact (S.weight_toExp w _).symm
      _ = ProperExpr.weight w (S.toExp (S.opAct f (fun i ↦ derivChar S a (Es i)))) := by
          rw [ProperExpr.weight_eq_series_coeff, S.series_toExp_opAct, FormalSeries.applyOp_coeff]
          congr 1; funext i; exact ProperExpr.weight_eq_series_coeff _ _
      _ = (derivChar S a (ProperExpr.func f Es) >>= ProperExpr.weight w) := by
          rw [derivChar_func, S.weight_toExp]

/-! ## Definition 6 and Theorem 1: Word Derivatives and Syntactic Weighting (`main.tex:740-759`) -/

/-- The derivative `d_w(E) ∈ M(Exp(A))` of a proper `M`-monadic expression `E` with respect to
a word `w ∈ A*` (Definition 6, `main.tex:740-746`). -/
noncomputable def derivWord (S : ExpressiveSupport M A) :
    List A → ProperExpr M A → M (ProperExpr M A)
  | [], E => pure E
  | a :: v, E => derivChar S a E >>= derivWord S v

@[simp]
theorem derivWord_nil (S : ExpressiveSupport M A) (E : ProperExpr M A) :
    derivWord S [] E = pure E := by rfl

@[simp]
theorem derivWord_cons (S : ExpressiveSupport M A) (a : A) (v : List A) (E : ProperExpr M A) :
    derivWord S (a :: v) E = (derivChar S a E >>= derivWord S v) := by rfl

/-- Monoid-morphism property of word derivation in the Kleisli monoid (`main.tex:747-750`):
`d_{u · v}(E) = d_u(E) >>= d_v`. -/
theorem derivWord_append (S : ExpressiveSupport M A) (u v : List A) (E : ProperExpr M A) :
    derivWord S (u ++ v) E = (derivWord S u E >>= derivWord S v) := by
  induction u generalizing E with
  | nil => simp [derivWord_nil S]
  | cons a u' ih =>
    rw [List.cons_append, derivWord_cons, derivWord_cons, bind_assoc]
    congr 1; funext E'
    exact ih E'

/-- **Theorem 1** (`main.tex:753-759`): For every expressive support `S`, proper `M`-monadic
expression `E` over `A`, and word `w ∈ A*`, `weight_w(E) = d_w(E) >>= Null`. -/
theorem weight_eq_derivWord_bind_null (S : ExpressiveSupport M A) (E : ProperExpr M A)
    (w : List A) :
    ProperExpr.weight w E = (derivWord S w E >>= ProperExpr.null) := by
  induction w generalizing E with
  | nil =>
    rw [derivWord_nil, pure_bind, ProperExpr.null_eq_weight_nil]
  | cons a v ih =>
    rw [derivWord_cons, bind_assoc]
    have hfun : (fun E' ↦ derivWord S v E' >>= ProperExpr.null) = ProperExpr.weight v := by
      funext E'; exact (ih E').symm
    rw [hfun]
    exact weight_cons_eq_derivChar_bind S E a v

/-- Corollary: `d_w(E) >>= weight_v = weight_{w · v}(E)`. -/
theorem weight_append_eq_derivWord_bind_weight (S : ExpressiveSupport M A) (E : ProperExpr M A)
    (u v : List A) :
    ProperExpr.weight (u ++ v) E = (derivWord S u E >>= ProperExpr.weight v) := by
  rw [weight_eq_derivWord_bind_null S E (u ++ v), derivWord_append, bind_assoc]
  congr 1; funext E'
  exact (weight_eq_derivWord_bind_null S E' v).symm

end Derivatives

/-! ## Classical Regular Expressions via `Maybe` Support (`main.tex:761-766`) -/

section ClassicalRegex

variable {A : Type u}

/-- Translation of a classical `RegularExpression A` into a raw `Option`-monadic expression. -/
def ofRegularExpression : RegularExpression A → MonadicExpr Option A
  | .zero => .empty
  | .epsilon => .eps
  | .char a => .char a
  | .plus r₁ r₂ => .add (ofRegularExpression r₁) (ofRegularExpression r₂)
  | .comp r₁ r₂ => .mul (ofRegularExpression r₁) (ofRegularExpression r₂)
  | .star r => .star (ofRegularExpression r)

/-- Predicate stating that a classical `RegularExpression` is proper (every starred subexpression
does not match `[]`). -/
def IsProperRegex : RegularExpression A → Prop
  | .zero => True
  | .epsilon => True
  | .char _ => True
  | .plus r₁ r₂ => IsProperRegex r₁ ∧ IsProperRegex r₂
  | .comp r₁ r₂ => IsProperRegex r₁ ∧ IsProperRegex r₂
  | .star r => IsProperRegex r ∧ r.matchEpsilon = false

private theorem option_sum_eq_some_iff {ι : Type*} (s : Finset ι)
    (f : ι → Option PUnit.{u + 1}) :
    (∑ i ∈ s, f i) = some PUnit.unit ↔ ∃ i ∈ s, f i = some PUnit.unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    rw [optionPUnit_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, optionPUnit_add_eq_some_iff, ih]
    simp

/-- A proper classical regular expression translates to a proper `Option`-monadic expression
whose `partNull` matches `RegularExpression.matchEpsilon`. -/
theorem ofRegularExpression_partNull {r : RegularExpression A} (hr : IsProperRegex r) :
    MonadicExpr.partNull (ofRegularExpression r) =
      some (if r.matchEpsilon then some PUnit.unit else none) := by
  induction r with
  | zero =>
    rw [ofRegularExpression, MonadicExpr.partNull_empty, optionPUnit_zero]
    rfl
  | epsilon =>
    rw [ofRegularExpression, MonadicExpr.partNull_eps, optionPUnit_one]
    rfl
  | char a =>
    rw [ofRegularExpression, MonadicExpr.partNull_char, optionPUnit_zero]
    rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    rw [ofRegularExpression, MonadicExpr.partNull_add, RegularExpression.matchEpsilon]
    have hms : (![MonadicExpr.partNull (ofRegularExpression r₁),
        MonadicExpr.partNull (ofRegularExpression r₂)] : Fin 2 → Option (Option PUnit.{u + 1})) =
        fun i ↦ some (![if r₁.matchEpsilon then some PUnit.unit else none,
          if r₂.matchEpsilon then some PUnit.unit else none] i) := by
      funext i; fin_cases i
      · exact ih₁ hr.1
      · exact ih₂ hr.2
    rw [hms, liftN_option_some]
    congr 1
    cases r₁.matchEpsilon <;> cases r₂.matchEpsilon <;>
      simp [optionPUnit_add_eq_some_iff, Option.eq_none_iff_forall_ne_some]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [ofRegularExpression, MonadicExpr.partNull_mul, RegularExpression.matchEpsilon]
    have hms : (![MonadicExpr.partNull (ofRegularExpression r₁),
        MonadicExpr.partNull (ofRegularExpression r₂)] : Fin 2 → Option (Option PUnit.{u + 1})) =
        fun i ↦ some (![if r₁.matchEpsilon then some PUnit.unit else none,
          if r₂.matchEpsilon then some PUnit.unit else none] i) := by
      funext i; fin_cases i
      · exact ih₁ hr.1
      · exact ih₂ hr.2
    rw [hms, liftN_option_some]
    congr 1
    cases r₁.matchEpsilon <;> cases r₂.matchEpsilon
    all_goals
      (have h0 : (0 : Option PUnit.{u + 1}) = none := optionPUnit_zero
       have h1 : (1 : Option PUnit.{u + 1}) = some PUnit.unit := optionPUnit_one
       simp [← h0, ← h1])
  | star r ih =>
    rw [ofRegularExpression, MonadicExpr.partNull_star, ih hr.1, hr.2]
    simp [RegularExpression.matchEpsilon, optionPUnit_zero, optionPUnit_one]

/-- Embedding of a proper classical regular expression into `ProperExpr Option A`. -/
noncomputable def ofProperRegex (r : RegularExpression A) (hr : IsProperRegex r) :
    ProperExpr Option A :=
  ⟨ofRegularExpression r,
    (MonadicExpr.isProper_iff_exists_partNull _).mpr ⟨_, ofRegularExpression_partNull hr⟩⟩

@[simp]
theorem ofProperRegex_expr (r : RegularExpression A) (hr : IsProperRegex r) :
    (ofProperRegex r hr).expr = ofRegularExpression r := by rfl

/-- For every proper classical regular expression `r`, the `Option`-monadic series agrees
with Mathlib's `RegularExpression.matches'` (`main.tex:763`), and hence by Theorem 1 the
`Maybe`-support word derivation decides `RegularExpression.rmatch`. -/
theorem ofProperRegex_weight_iff (r : RegularExpression A) (hr : IsProperRegex r) (w : List A) :
    ProperExpr.weight w (ofProperRegex r hr) = some PUnit.unit ↔ w ∈ r.matches' := by
  induction r generalizing w with
  | zero =>
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
      ofRegularExpression, MonadicExpr.series_empty, FormalSeries.zero_coeff, optionPUnit_zero]
    simp
  | epsilon =>
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
      ofRegularExpression, MonadicExpr.series_eps, FormalSeries.one_coeff, optionPUnit_zero,
      optionPUnit_one]
    change (if w = [] then some PUnit.unit else none) = some PUnit.unit ↔ w ∈ (1 : Language A)
    rw [Language.mem_one]
    split_ifs with h
    · simp [h]
    · simp [h]
  | char a =>
    cases w with
    | nil =>
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
        ofRegularExpression, MonadicExpr.series_char, FormalSeries.char_coeff_nil, optionPUnit_zero]
      change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ [] ∈ ({[a]} : Set (List A))
      simp
    | cons b v =>
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
        ofRegularExpression, MonadicExpr.series_char, FormalSeries.char_coeff_cons,
        optionPUnit_zero, optionPUnit_one]
      classical
      change (if b = a ∧ v = [] then some PUnit.unit else none) = some PUnit.unit ↔
        (b :: v) ∈ ({[a]} : Set (List A))
      split_ifs with h
      · simp [h.1, h.2]
      · simp [h]
  | plus r₁ r₂ ih₁ ih₂ =>
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
      ofRegularExpression, MonadicExpr.series_add, FormalSeries.add_coeff,
      optionPUnit_add_eq_some_iff]
    have h₁ := ih₁ hr.1 w
    have h₂ := ih₂ hr.2 w
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr] at h₁ h₂
    exact or_congr h₁ h₂
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
      ofRegularExpression, MonadicExpr.series_mul, FormalSeries.mul_coeff, option_sum_eq_some_iff]
    change _ ↔ w ∈ r₁.matches' * r₂.matches'
    rw [Language.mem_mul]
    constructor
    · rintro ⟨i, _, hmul⟩
      rw [optionPUnit_mul_eq_some_iff] at hmul
      have h₁ := ih₁ hr.1 (w.take i)
      have h₂ := ih₂ hr.2 (w.drop i)
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr] at h₁ h₂
      exact ⟨w.take i, h₁.mp hmul.1, w.drop i, h₂.mp hmul.2, List.take_append_drop i w⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      refine ⟨u.length, Finset.mem_range.mpr (by rw [← huv, List.length_append]; omega), ?_⟩
      rw [optionPUnit_mul_eq_some_iff]
      have htake : w.take u.length = u := by rw [← huv, List.take_left]
      have hdrop : w.drop u.length = v := by rw [← huv, List.drop_left]
      rw [htake, hdrop]
      have h₁ := ih₁ hr.1 u
      have h₂ := ih₂ hr.2 v
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr] at h₁ h₂
      exact ⟨h₁.mpr hu, h₂.mpr hv⟩
  | star r ih =>
    rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr,
      ofRegularExpression, MonadicExpr.series_star, FormalSeries.star_coeff_eq_factorization_sum]
    have hlist : ∀ L : List (Option PUnit.{u + 1}),
        L.sum = some PUnit.unit ↔ ∃ x ∈ L, x = some PUnit.unit := by
      intro L; induction L with
      | nil =>
        simp only [List.sum_nil, List.not_mem_nil, false_and, exists_false, iff_false]
        rw [optionPUnit_zero]; simp
      | cons x xs ihx =>
        rw [List.sum_cons, optionPUnit_add_eq_some_iff, ihx]
        simp [eq_comm]
    have hprod : ∀ L : List (Option PUnit.{u + 1}),
        L.prod = some PUnit.unit ↔ ∀ x ∈ L, x = some PUnit.unit := by
      intro L; induction L with
      | nil => rw [List.prod_nil, optionPUnit_one]; simp
      | cons x xs ihx =>
        rw [List.prod_cons, optionPUnit_mul_eq_some_iff, ihx]
        simp
    change _ ↔ w ∈ KStar.kstar r.matches'
    rw [hlist, Language.mem_kstar]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨us, hus, rfl⟩, hpr⟩
      rw [FormalSeries.mem_nonEmptyFactorizations_iff] at hus
      rw [hprod] at hpr
      refine ⟨us, hus.2.symm, fun u hu ↦ ?_⟩
      have h := ih hr.1 u
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr] at h
      exact h.mp (hpr _ (List.mem_map_of_mem hu))
    · rintro ⟨us, hflat, hus⟩
      let us' := us.filter (fun u ↦ u ≠ [])
      have hus'_mem : us' ∈ FormalSeries.nonEmptyFactorizations w := by
        rw [FormalSeries.mem_nonEmptyFactorizations_iff]
        refine ⟨fun u hu ↦ of_decide_eq_true (List.mem_filter.mp hu).2, ?_⟩
        rw [hflat]
        have hfilt : ∀ l : List (List A),
            (l.filter (fun u ↦ decide (u ≠ []))).flatten = l.flatten := by
          intro l; induction l with
          | nil => rfl
          | cons u rest ihr =>
            by_cases hu : u = []
            · subst hu; simpa using ihr
            · simpa [hu] using ihr
        exact hfilt us
      refine ⟨(us'.map (MonadicExpr.series (ofRegularExpression r)).coeff).prod,
        ⟨us', hus'_mem, rfl⟩, ?_⟩
      rw [hprod]
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hu_in : u ∈ us := (List.mem_filter.mp hu).1
      have h := ih hr.1 u
      rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_eq, ofProperRegex_expr] at h
      exact h.mpr (hus u hu_in)

/-- Brzozowski equivalence via Theorem 1 (`main.tex:763`): for any proper classical regular
expression `r` and word `w`,
`(derivWord (maybeSupport A) w (ofProperRegex r hr) >>= null) = some PUnit.unit` iff
`r.rmatch w = true`. -/
theorem ofProperRegex_derivWord_iff_rmatch [DecidableEq A] (r : RegularExpression A)
    (hr : IsProperRegex r) (w : List A) :
    (derivWord (maybeSupport A) w (ofProperRegex r hr) >>= ProperExpr.null) = some PUnit.unit ↔
      r.rmatch w = true := by
  rw [← weight_eq_derivWord_bind_null, ofProperRegex_weight_iff,
    RegularExpression.rmatch_iff_matches']

end ClassicalRegex

/-! ## Examples 5 and 6: `ExtDist` in `LinComb(ℕ)` and Infinitude (`main.tex:769-781, 843-852`) -/

/-- Two-letter alphabet `{a, b}` used in Examples 5, 6, and 7 (`main.tex:770, 843, 1020`). -/
inductive TwoChar : Type where
  /-- Letter `a`. -/
  | a : TwoChar
  /-- Letter `b`. -/
  | b : TwoChar
deriving DecidableEq

/-- `ExtDist` lifted to `(Fin 3 → LinComb ℕ PUnit.{1}) → LinComb ℕ PUnit.{1}`
(`main.tex:370, 770`). -/
noncomputable def extDistLC (v : Fin 3 → LinComb ℕ PUnit.{1}) : LinComb ℕ PUnit.{1} :=
  LinComb.ofScalar (extDist (fun i ↦ LinComb.toScalar (v i)))

/-- Star of a single letter `a*` in `ProperExpr (LinComb ℕ) TwoChar`. -/
noncomputable def starA : ProperExpr (LinComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.a) (ProperExpr.null_char TwoChar.a)

/-- Star of a single letter `b*` in `ProperExpr (LinComb ℕ) TwoChar`. -/
noncomputable def starB : ProperExpr (LinComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.b) (ProperExpr.null_char TwoChar.b)

/-- The `LinComb(ℕ)`-monadic expression
`E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` from Example 5 (`ex: calc der`, `main.tex:770`). -/
noncomputable def extDistExpr : ProperExpr (LinComb ℕ) TwoChar :=
  ProperExpr.func extDistLC
    ![ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA),
      ProperExpr.mul starB (ProperExpr.mul starA starB),
      ProperExpr.mul starA (ProperExpr.mul starB starA)]

theorem extDistExpr_weight_eq (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight w extDistExpr) =
      extDist
        ![LinComb.toScalar
            (ProperExpr.weight w
              (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))),
          LinComb.toScalar
            (ProperExpr.weight w (ProperExpr.mul starB (ProperExpr.mul starA starB))),
          LinComb.toScalar
            (ProperExpr.weight w (ProperExpr.mul starA (ProperExpr.mul starB starA)))] := by
  rw [extDistExpr, ProperExpr.weight_func, extDistLC, LinComb.toScalar_ofScalar]
  congr 1; funext i; fin_cases i <;> rfl

theorem toScalar_starA (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight w starA) = if ∀ c ∈ w, c = .a then 1 else 0 := by
  induction w with
  | nil =>
    rw [ProperExpr.weight_eq_series_coeff, starA, ProperExpr.series_star,
      FormalSeries.star_coeff_nil]
    simp
  | cons c v ih =>
    rw [ProperExpr.weight_eq_series_coeff, starA, ProperExpr.series_star,
      FormalSeries.star_coeff_cons]
    have hsum :
        LinComb.toScalar (∑ i ∈ Finset.range (v.length + 1),
          (ProperExpr.char (M := LinComb ℕ) TwoChar.a).series.coeff (c :: v.take i) *
            (FormalSeries.star (ProperExpr.char TwoChar.a).series).coeff (v.drop i)) =
        ∑ i ∈ Finset.range (v.length + 1),
          LinComb.toScalar
            ((ProperExpr.char (M := LinComb ℕ) TwoChar.a).series.coeff (c :: v.take i)) *
            LinComb.toScalar (ProperExpr.weight (v.drop i) starA) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → LinComb ℕ PUnit.{1}),
          LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ihs => simp [Finset.sum_insert hx, ihs]
      rw [hlin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinComb.toScalar_mul, ProperExpr.weight_eq_series_coeff, starA, ProperExpr.series_star]
    rw [hsum, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, ProperExpr.series_char]
      have hchar := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) c TwoChar.a []
      rw [hchar]
      cases c with
      | a => simp [ih]
      | b => simp
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

theorem toScalar_starB (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight w starB) = if ∀ c ∈ w, c = .b then 1 else 0 := by
  induction w with
  | nil =>
    rw [ProperExpr.weight_eq_series_coeff, starB, ProperExpr.series_star,
      FormalSeries.star_coeff_nil]
    simp
  | cons c v ih =>
    rw [ProperExpr.weight_eq_series_coeff, starB, ProperExpr.series_star,
      FormalSeries.star_coeff_cons]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → LinComb ℕ PUnit.{1}),
        LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ihs => simp [Finset.sum_insert hx, ihs]
    rw [hlin, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, LinComb.toScalar_mul, ProperExpr.series_char]
      have hchar := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) c TwoChar.b []
      rw [hchar]
      cases c with
      | a => simp
      | b =>
        rw [ProperExpr.weight_eq_series_coeff, starB, ProperExpr.series_star] at ih
        simpa using ih
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [LinComb.toScalar_mul, ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

private theorem toScalar_mul_weight (E₁ E₂ : ProperExpr (LinComb ℕ) TwoChar) (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul E₁ E₂)) =
      ∑ i ∈ Finset.range (w.length + 1),
        LinComb.toScalar (ProperExpr.weight (w.take i) E₁) *
          LinComb.toScalar (ProperExpr.weight (w.drop i) E₂) := by
  rw [ProperExpr.weight_mul]
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → LinComb ℕ PUnit.{1}),
      LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ihs => simp [Finset.sum_insert hx, ihs]
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ ↦ LinComb.toScalar_mul _ _

private theorem toScalar_starA_starB_aPow (n : ℕ) :
    LinComb.toScalar
      (ProperExpr.weight (List.replicate n .a) (ProperExpr.mul starA starB)) = 1 := by
  rw [toScalar_mul_weight, List.length_replicate, Finset.sum_eq_single n]
  · simp [toScalar_starA, toScalar_starB]
  · intro i hi hne
    have hlt : i < n := by have := Finset.mem_range.mp hi; omega
    have hdrop : (List.replicate n TwoChar.a).drop i = List.replicate (n - i) TwoChar.a := by
      simp [List.drop_replicate]
    rw [toScalar_starB, hdrop]
    have hsub : n - i ≠ 0 := by omega
    simp [hsub]
  · intro h; simp at h

private theorem toScalar_starB_starA_aPow (n : ℕ) :
    LinComb.toScalar
      (ProperExpr.weight (List.replicate n .a) (ProperExpr.mul starB starA)) = 1 := by
  rw [toScalar_mul_weight, List.length_replicate, Finset.sum_eq_single 0]
  · simp [toScalar_starA, toScalar_starB]
  · intro i hi hne
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htake : (List.replicate n TwoChar.a).take i = List.replicate i TwoChar.a := by
      simp [List.take_replicate, Nat.min_eq_left hle]
    rw [toScalar_starB, htake]
    simp [hne]
  · intro h; simp at h

private theorem toScalar_starB_starA_starB_aPow (n : ℕ) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a)
      (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 := by
  rw [toScalar_mul_weight, List.length_replicate, Finset.sum_eq_single 0]
  · simp [toScalar_starB, toScalar_starA_starB_aPow]
  · intro i hi hne
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htake : (List.replicate n TwoChar.a).take i = List.replicate i TwoChar.a := by
      simp [List.take_replicate, Nat.min_eq_left hle]
    rw [toScalar_starB, htake]
    simp [hne]
  · intro h; simp at h

private theorem toScalar_starA_starB_starA_aPow (n : ℕ) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a)
      (ProperExpr.mul starA (ProperExpr.mul starB starA))) = n + 1 := by
  rw [toScalar_mul_weight, List.length_replicate]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      LinComb.toScalar (ProperExpr.weight ((List.replicate n .a).take i) starA) *
        LinComb.toScalar (ProperExpr.weight ((List.replicate n .a).drop i)
          (ProperExpr.mul starB starA)) = 1 := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htake : (List.replicate n TwoChar.a).take i = List.replicate i TwoChar.a := by
      simp [List.take_replicate, Nat.min_eq_left hle]
    have hdrop : (List.replicate n TwoChar.a).drop i = List.replicate (n - i) TwoChar.a := by
      simp [List.drop_replicate]
    rw [htake, hdrop, toScalar_starA, toScalar_starB_starA_aPow]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Weight of `aⁿ` (`n ≥ 1`) in `extDistExpr` equals `n` (Example 5 & Example 6,
`main.tex:776-777, 847-849`). -/
theorem extDistExpr_weight_aPow (n : ℕ) (hn : 1 ≤ n) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a) extDistExpr) = n := by
  rw [extDistExpr, ProperExpr.weight_func, extDistLC, LinComb.toScalar_ofScalar, extDist_eq]
  have h0 : LinComb.toScalar (ProperExpr.weight (List.replicate n .a)
      (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))) = 2 := by
    rw [ProperExpr.weight_add, LinComb.toScalar_add,
      toScalar_starA_starB_aPow, toScalar_starB_starA_aPow]
  have h1 : LinComb.toScalar (ProperExpr.weight (List.replicate n .a)
      (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 :=
    toScalar_starB_starA_starB_aPow n
  have h2 : LinComb.toScalar (ProperExpr.weight (List.replicate n .a)
      (ProperExpr.mul starA (ProperExpr.mul starB starA))) = n + 1 :=
    toScalar_starA_starB_starA_aPow n
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, h0, h1, h2]
  omega

/-- **Example 5** (`ex: calc der`, `main.tex:776-777`): `weight_{aaa}(E) = 3`. -/
theorem extDistExpr_weight_aaa :
    LinComb.toScalar (ProperExpr.weight [.a, .a, .a] extDistExpr) = 3 :=
  extDistExpr_weight_aPow 3 (by omega)

/-- **Example 5** (`ex: calc der`, `main.tex:778-779`): `weight_{aab}(E) = 0`. -/
theorem extDistExpr_weight_aab :
    LinComb.toScalar (ProperExpr.weight [.a, .a, .b] extDistExpr) = 0 := by
  rw [extDistExpr, ProperExpr.weight_func, extDistLC, LinComb.toScalar_ofScalar, extDist_eq]
  have h_ab : LinComb.toScalar (ProperExpr.weight [.a, .a, .b]
      (ProperExpr.mul starA starB)) = 1 := by
    rw [toScalar_mul_weight]
    simp [Finset.sum_range_succ, toScalar_starA, toScalar_starB]
  have h_ba : LinComb.toScalar (ProperExpr.weight [.a, .a, .b]
      (ProperExpr.mul starB starA)) = 0 := by
    rw [toScalar_mul_weight]
    simp [Finset.sum_range_succ, toScalar_starA, toScalar_starB]
  have h_bab : LinComb.toScalar (ProperExpr.weight [.a, .a, .b]
      (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 := by
    rw [toScalar_mul_weight]
    simp [Finset.sum_range_succ, toScalar_starA, toScalar_starB, toScalar_mul_weight]
  have h_aba : LinComb.toScalar (ProperExpr.weight [.a, .a, .b]
      (ProperExpr.mul starA (ProperExpr.mul starB starA))) = 1 := by
    rw [toScalar_mul_weight]
    simp [Finset.sum_range_succ, toScalar_starA, toScalar_starB, toScalar_mul_weight]
  have h0 : LinComb.toScalar (ProperExpr.weight [.a, .a, .b]
      (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))) = 1 := by
    rw [ProperExpr.weight_add, LinComb.toScalar_add, h_ab, h_ba]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, h0, h_bab, h_aba]
  rfl

/-- **Example 6** (`main.tex:843-852`): For `E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` over
`LinComb(ℕ)`, the set of word derivatives `{ d_w(E) | w ∈ {a, b}* }` is infinite. -/
theorem extDistExpr_derivWord_infinite :
    Set.Infinite (Set.range fun w : List TwoChar ↦
      derivWord (linCombSupport ℕ TwoChar) w extDistExpr) := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦
      derivWord (linCombSupport ℕ TwoChar) (List.replicate (n + 1) .a) extDistExpr) ?_ ?_
  · intro m n hmn
    have hnull := congrArg (fun d ↦ LinComb.toScalar (d >>= ProperExpr.null)) hmn
    rw [← weight_eq_derivWord_bind_null, ← weight_eq_derivWord_bind_null,
      extDistExpr_weight_aPow (m + 1) (by omega),
      extDistExpr_weight_aPow (n + 1) (by omega)] at hnull
    omega
  · intro n
    exact ⟨List.replicate (n + 1) .a, rfl⟩

/-- Arguments `0, 1, 2` of the unique derivated term `d_{aⁿ}(E)` (`n : ℕ`) in `LinComb(ℕ)`
(`main.tex:847`). -/
noncomputable def extDistDerivArgs : ℕ → Fin 3 → ProperExpr (LinComb ℕ) TwoChar
  | 0 =>
      ![ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA),
        ProperExpr.mul starB (ProperExpr.mul starA starB),
        ProperExpr.mul starA (ProperExpr.mul starB starA)]
  | n + 1 =>
      fun i ↦ linCombToExp ℕ (derivChar (linCombSupport ℕ TwoChar) .a (extDistDerivArgs n i))

/-- The unique derivated term `Tₙ` such that `d_{aⁿ}(E) = pure Tₙ` for Example 6
(`main.tex:847`). -/
noncomputable def extDistDerivTerm (n : ℕ) : ProperExpr (LinComb ℕ) TwoChar :=
  ProperExpr.func extDistLC (extDistDerivArgs n)

/-- For every `n : ℕ`, `d_{aⁿ}(E) = pure (extDistDerivTerm n)` in `LinComb(ℕ)` (`main.tex:847`). -/
theorem extDistExpr_derivWord_aPow_eq (n : ℕ) :
    derivWord (linCombSupport ℕ TwoChar) (List.replicate n .a) extDistExpr =
      pure (extDistDerivTerm n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', derivWord_append, ih, pure_bind, derivWord_cons]
    have hnil : derivWord (linCombSupport ℕ TwoChar) [] = pure :=
      funext (derivWord_nil (linCombSupport ℕ TwoChar))
    rw [hnil, bind_pure, extDistDerivTerm, derivChar_func, linCombSupport_opAct]
    rfl

/-- Nullability of the `n`-th derivated term `extDistDerivTerm n` (`n ≥ 1`) equals `n`
(`main.tex:847`). -/
theorem extDistDerivTerm_null (n : ℕ) (hn : 1 ≤ n) :
    LinComb.toScalar (extDistDerivTerm n).null = n := by
  have h := weight_eq_derivWord_bind_null (linCombSupport ℕ TwoChar) extDistExpr
    (List.replicate n .a)
  rw [extDistExpr_derivWord_aPow_eq n, pure_bind] at h
  rw [← h, extDistExpr_weight_aPow n hn]

private theorem extDistDerivArgs_weight_eq (n : ℕ) (i : Fin 3) (w : List TwoChar) :
    ProperExpr.weight w (extDistDerivArgs n i) =
      ProperExpr.weight (List.replicate n .a ++ w) (extDistDerivArgs 0 i) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    dsimp only [extDistDerivArgs]
    rw [← linCombSupport_toExp (K := ℕ) (A := TwoChar),
      (linCombSupport ℕ TwoChar).weight_toExp, ← weight_cons_eq_derivChar_bind, ih (.a :: w),
      List.replicate_succ', List.append_assoc, List.singleton_append]
    rfl

private theorem mem_take_replicate_a {n i : ℕ} (hn : 1 ≤ n) (hi : i ≠ 0)
    (w : List TwoChar) : TwoChar.a ∈ (List.replicate n TwoChar.a ++ w).take i := by
  rcases le_or_gt i n with hin | hni
  · rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hin),
      List.take_replicate, Nat.min_eq_left hin]
    exact List.mem_replicate.mpr ⟨hi, rfl⟩
  · rw [List.take_append, List.length_replicate,
      List.take_of_length_le (by rw [List.length_replicate]; omega), List.mem_append]
    exact Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)

private theorem toScalar_starA_starB_aPow_append {n : ℕ} (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
      (ProperExpr.mul starA starB)) =
      LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul starA starB)) := by
  rw [toScalar_mul_weight, toScalar_mul_weight, List.length_append, List.length_replicate,
    show n + w.length + 1 = n + (w.length + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range n,
      LinComb.toScalar (ProperExpr.weight ((List.replicate n TwoChar.a ++ w).take i) starA) *
        LinComb.toScalar
          (ProperExpr.weight ((List.replicate n TwoChar.a ++ w).drop i) starB)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    have hmem : TwoChar.a ∈ (List.replicate n TwoChar.a ++ w).drop i := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate, List.mem_append]
      exact Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hnot : ¬ ∀ c ∈ (List.replicate n TwoChar.a ++ w).drop i, c = .b :=
      fun hall ↦ TwoChar.noConfusion (hall .a hmem)
    simp [toScalar_starB, hnot]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htake : (List.replicate n TwoChar.a ++ w).take (n + j) =
      List.replicate n TwoChar.a ++ w.take j := by
    rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
      Nat.add_sub_cancel_left]
  have hdrop : (List.replicate n TwoChar.a ++ w).drop (n + j) = w.drop j := by
    rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
      Nat.add_sub_cancel_left, List.nil_append]
  rw [htake, hdrop, toScalar_starA, toScalar_starA]
  have hiff : (∀ c ∈ List.replicate n TwoChar.a ++ w.take j, c = TwoChar.a) ↔
      ∀ c ∈ w.take j, c = TwoChar.a := by
    simp only [List.mem_append, List.mem_replicate]
    constructor
    · intro h c hc; exact h c (Or.inr hc)
    · rintro h c (⟨_, rfl⟩ | hc)
      · exact rfl
      · exact h c hc
  simp only [hiff]

private theorem toScalar_starB_starA_aPow_append {n : ℕ} (hn : 1 ≤ n) (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
      (ProperExpr.mul starB starA)) =
      LinComb.toScalar (ProperExpr.weight w starA) := by
  rw [toScalar_mul_weight, List.length_append, List.length_replicate, Finset.sum_eq_single 0]
  · simp only [List.take_zero, List.drop_zero, toScalar_starB, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, ↓reduceIte, one_mul, toScalar_starA]
    have hiff : (∀ c ∈ List.replicate n TwoChar.a ++ w, c = TwoChar.a) ↔
        ∀ c ∈ w, c = TwoChar.a := by
      simp only [List.mem_append, List.mem_replicate]
      constructor
      · intro h c hc; exact h c (Or.inr hc)
      · rintro h c (⟨_, rfl⟩ | hc)
        · exact rfl
        · exact h c hc
    simp only [hiff]
  · intro i hi hne
    have hmem : TwoChar.a ∈ (List.replicate n TwoChar.a ++ w).take i :=
      mem_take_replicate_a hn hne w
    have hnot : ¬ ∀ c ∈ (List.replicate n TwoChar.a ++ w).take i, c = TwoChar.b :=
      fun hall ↦ TwoChar.noConfusion (hall .a hmem)
    rw [toScalar_starB]
    simp [hnot]
  · intro h; simp at h

private theorem toScalar_starB_starA_starB_aPow_append {n : ℕ} (hn : 1 ≤ n) (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
      (ProperExpr.mul starB (ProperExpr.mul starA starB))) =
      LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul starA starB)) := by
  rw [toScalar_mul_weight, List.length_append, List.length_replicate, Finset.sum_eq_single 0]
  · simp [toScalar_starB, toScalar_starA_starB_aPow_append]
  · intro i hi hne
    have hmem : TwoChar.a ∈ (List.replicate n TwoChar.a ++ w).take i :=
      mem_take_replicate_a hn hne w
    have hnot : ¬ ∀ c ∈ (List.replicate n TwoChar.a ++ w).take i, c = TwoChar.b :=
      fun hall ↦ TwoChar.noConfusion (hall .a hmem)
    rw [toScalar_starB]
    simp [hnot]
  · intro h; simp at h

private theorem toScalar_starA_starB_starA_aPow_append {n : ℕ} (w : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
      (ProperExpr.mul starA (ProperExpr.mul starB starA))) =
      LinComb.toScalar (ProperExpr.weight w
        (ProperExpr.mul starA (ProperExpr.mul starB starA))) +
        n * LinComb.toScalar (ProperExpr.weight w starA) := by
  rw [toScalar_mul_weight, toScalar_mul_weight, List.length_append, List.length_replicate,
    show n + w.length + 1 = n + (w.length + 1) by omega, Finset.sum_range_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htake : (List.replicate n TwoChar.a ++ w).take (n + j) =
        List.replicate n TwoChar.a ++ w.take j := by
      rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
        Nat.add_sub_cancel_left]
    have hdrop : (List.replicate n TwoChar.a ++ w).drop (n + j) = w.drop j := by
      rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
        Nat.add_sub_cancel_left, List.nil_append]
    rw [htake, hdrop, toScalar_starA, toScalar_starA]
    have hiff : (∀ c ∈ List.replicate n TwoChar.a ++ w.take j, c = TwoChar.a) ↔
        ∀ c ∈ w.take j, c = TwoChar.a := by
      simp only [List.mem_append, List.mem_replicate]
      constructor
      · intro h c hc; exact h c (Or.inr hc)
      · rintro h c (⟨_, rfl⟩ | hc)
        · exact rfl
        · exact h c hc
    simp only [hiff]
  · have hterm : ∀ i ∈ Finset.range n,
        LinComb.toScalar (ProperExpr.weight ((List.replicate n TwoChar.a ++ w).take i) starA) *
          LinComb.toScalar (ProperExpr.weight ((List.replicate n TwoChar.a ++ w).drop i)
            (ProperExpr.mul starB starA)) =
          LinComb.toScalar (ProperExpr.weight w starA) := by
      intro i hi
      have hlt : i < n := Finset.mem_range.mp hi
      have htake : (List.replicate n TwoChar.a ++ w).take i = List.replicate i TwoChar.a := by
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
          Nat.min_eq_left (by omega)]
      have hdrop : (List.replicate n TwoChar.a ++ w).drop i =
          List.replicate (n - i) TwoChar.a ++ w := by
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      rw [htake, hdrop, toScalar_starA, toScalar_starB_starA_aPow_append (by omega)]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact series identity for `d_{aⁿ}(E)` (`n ≥ 1`) in Example 6 (`main.tex:847`):
`d_{aⁿ}(E) = pure (ExtDist(a*b* + a*, a*b*, a*b*a* + n ⊙ a*))` modulo series equivalence. -/
theorem extDistDerivTerm_series (n : ℕ) (hn : 1 ≤ n) :
    (extDistDerivTerm n).series =
      (ProperExpr.func extDistLC
        ![ProperExpr.add (ProperExpr.mul starA starB) starA,
          ProperExpr.mul starA starB,
          ProperExpr.add (ProperExpr.mul starA (ProperExpr.mul starB starA))
            (ProperExpr.lsmul (LinComb.ofScalar n) starA)]).series := by
  apply FormalSeries.ext; funext w
  rw [← ProperExpr.weight_eq_series_coeff, ← ProperExpr.weight_eq_series_coeff,
    extDistDerivTerm, ProperExpr.weight_func, ProperExpr.weight_func]
  congr 1; funext i; apply LinComb.ext_punit; fin_cases i
  · change LinComb.toScalar (ProperExpr.weight w (extDistDerivArgs n 0)) =
      LinComb.toScalar (ProperExpr.weight w (ProperExpr.add (ProperExpr.mul starA starB) starA))
    rw [extDistDerivArgs_weight_eq n 0 w]
    change LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
        (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))) =
      LinComb.toScalar (ProperExpr.weight w (ProperExpr.add (ProperExpr.mul starA starB) starA))
    simp only [ProperExpr.weight_add, LinComb.toScalar_add,
      toScalar_starA_starB_aPow_append, toScalar_starB_starA_aPow_append hn]
  · change LinComb.toScalar (ProperExpr.weight w (extDistDerivArgs n 1)) =
      LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul starA starB))
    rw [extDistDerivArgs_weight_eq n 1 w]
    exact toScalar_starB_starA_starB_aPow_append hn w
  · change LinComb.toScalar (ProperExpr.weight w (extDistDerivArgs n 2)) =
      LinComb.toScalar (ProperExpr.weight w
        (ProperExpr.add (ProperExpr.mul starA (ProperExpr.mul starB starA))
          (ProperExpr.lsmul (LinComb.ofScalar n) starA)))
    rw [extDistDerivArgs_weight_eq n 2 w]
    change LinComb.toScalar (ProperExpr.weight (List.replicate n .a ++ w)
        (ProperExpr.mul starA (ProperExpr.mul starB starA))) =
      LinComb.toScalar (ProperExpr.weight w
        (ProperExpr.add (ProperExpr.mul starA (ProperExpr.mul starB starA))
          (ProperExpr.lsmul (LinComb.ofScalar n) starA)))
    rw [ProperExpr.weight_add, ProperExpr.weight_lsmul, LinComb.toScalar_add,
      LinComb.toScalar_mul, LinComb.toScalar_ofScalar]
    exact toScalar_starA_starB_starA_aPow_append w

/-- **Example 6** (`main.tex:843-852`): the set of derivated terms (states) occurring in the
supports of `d_w(E)` for `w ∈ {a, b}*` is infinite. -/
theorem extDistExpr_derivTerms_infinite :
    Set.Infinite { T : ProperExpr (LinComb ℕ) TwoChar |
      ∃ w : List TwoChar,
        T ∈ (derivWord (linCombSupport ℕ TwoChar) w extDistExpr).toFinsupp.support } := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ extDistDerivTerm (n + 1)) ?_ ?_
  · intro m n hmn
    have hnull := congrArg (fun T ↦ LinComb.toScalar (ProperExpr.null T)) hmn
    rw [extDistDerivTerm_null (m + 1) (by omega),
      extDistDerivTerm_null (n + 1) (by omega)] at hnull
    omega
  · intro n
    refine ⟨List.replicate (n + 1) .a, ?_⟩
    rw [extDistExpr_derivWord_aPow_eq (n + 1), LinComb.pure_toFinsupp, Finsupp.mem_support_iff]
    simp

/-- **Example 6** (`main.tex:843-852`): even modulo series equivalence (`SeriesExpr`), the set
of accessible derivated-term states of `E` is infinite. -/
theorem extDistExpr_derivSeriesTerms_infinite :
    Set.Infinite { S : SeriesExpr (LinComb ℕ) TwoChar |
      ∃ w : List TwoChar,
        ∃ T ∈ (derivWord (linCombSupport ℕ TwoChar) w extDistExpr).toFinsupp.support,
          SeriesExpr.mk T = S } := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ SeriesExpr.mk (extDistDerivTerm (n + 1))) ?_ ?_
  · intro m n hmn
    have hcoeff := congrArg (fun S : SeriesExpr (LinComb ℕ) TwoChar ↦
      LinComb.toScalar (S.series.coeff [])) hmn
    simp only [SeriesExpr.series_mk, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.null_eq_weight_nil, extDistDerivTerm_null (m + 1) (by omega),
      extDistDerivTerm_null (n + 1) (by omega)] at hcoeff
    omega
  · intro n
    refine ⟨List.replicate (n + 1) .a, extDistDerivTerm (n + 1), ?_, rfl⟩
    rw [extDistExpr_derivWord_aPow_eq (n + 1), LinComb.pure_toFinsupp, Finsupp.mem_support_iff]
    simp

end Papers.arxiv_2208_14724
