module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Extensions and congruences of partial lattices",
arXiv:2201.06046 (v1), https://arxiv.org/abs/2201.06046. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Function
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Partial Algebras, Identities, Morphisms, and One-Point Extensions

General universal-algebraic foundations for partial algebras of an arbitrary similarity type
`arity : I → ℕ`, formalizing Section 1 of Ivan Chajda and Helmut Länger,
*Extensions and congruences of partial lattices* (`arXiv:2201.06046v1`).

Given an index type `I` and an arity assignment `arity : I → ℕ`, a partial algebra structure on a
carrier `A` assigns to each operation symbol `i : I` a partial `arity i`-ary operation
`(Fin (arity i) → A) → Option A`. First-order terms over a variable alphabet `V` are evaluated
strictly in `Option A`, giving rise to existence equality, weak identities, strong identities,
regular identities, homomorphisms, closed homomorphisms, isomorphisms, weak subalgebras,
subalgebras, and the one-point totalization $\bar{\mathbf{A}}$ of a partial algebra $\mathbf{A}$.

## Main declarations

- `PartialSignature.Ops`: typeclass equipping a carrier `A` with partial operations of similarity
  type `arity : I → ℕ`.
- `PartialSignature.Term`, `PartialSignature.Term.eval`, `PartialSignature.Term.binApp`: terms of
  similarity type `arity`, strict partial term evaluation, and binary operation application.
- `PartialSignature.Term.ExistsEq`, `PartialSignature.Term.SatisfiesWeak`,
  `PartialSignature.Term.SatisfiesStrong`: existence equality $p \stackrel{e}{=} q$, weak
  identities $p \stackrel{w}{\approx} q$, and strong identities $p \stackrel{s}{\approx} q$.
- `PartialSignature.Term.vars`, `PartialSignature.Term.IsRegularIdentity`,
  `PartialSignature.Term.eval_congr_of_eqOn_vars`: variable sets of terms, regular identities, and
  dependence of term evaluation solely on occurring variables.
- `PartialSignature.Hom`, `PartialSignature.Hom.IsClosed`, `PartialSignature.Hom.IsIso`,
  `PartialSignature.Iso`: homomorphisms, closed homomorphisms, bijective closed homomorphisms, and
  bundled isomorphisms of partial algebras.
- `PartialSignature.IsWeakSubalgebra`, `PartialSignature.IsSubalgebra`,
  `PartialSignature.isWeakSubalgebra_iff_exists_hom_subtypeVal`,
  `PartialSignature.isSubalgebra_iff_exists_closed_hom_subtypeVal`: weak subalgebras and
  subalgebras of partial algebras and their characterizations via the canonical inclusion map.
- `PartialSignature.IsTotalOps`, `PartialSignature.OnePointExt`,
  `PartialSignature.OnePointExt.totalOp`, `PartialSignature.OnePointExt.coeHom`,
  `PartialSignature.OnePointExt.isoSelf`,
  `PartialSignature.OnePointExt.satisfiesStrong_of_isRegularIdentity`: total partial algebras and
  the one-point extension $\bar{\mathbf{A}}$, its canonical homomorphism from $\mathbf{A}$, its
  isomorphism with $\mathbf{A}$ when $\mathbf{A}$ is total, and preservation of strong regular
  identities.

## Source correspondence

- Section 1 ("Introduction") of `arXiv:2201.06046v1`:
  - Similarity types, partial algebras, terms, and strict partial evaluation:
    `PartialSignature.Ops`, `PartialSignature.Term`, `PartialSignature.Term.eval`.
  - Existence equality, weak identities, strong identities, and regular identities:
    `PartialSignature.Term.ExistsEq`, `PartialSignature.Term.SatisfiesWeak`,
    `PartialSignature.Term.SatisfiesStrong`, `PartialSignature.Term.satisfiesStrong_iff_defined`,
    `PartialSignature.Term.vars`, `PartialSignature.Term.IsRegularIdentity`.
  - Weak subalgebras, subalgebras, homomorphisms, closed homomorphisms, and isomorphisms:
    `PartialSignature.Hom`, `PartialSignature.Hom.IsClosed`, `PartialSignature.Hom.IsIso`,
    `PartialSignature.Iso`, `PartialSignature.Hom.isIso_iff_exists_iso`,
    `PartialSignature.IsWeakSubalgebra`, `PartialSignature.IsSubalgebra`,
    `PartialSignature.isWeakSubalgebra_iff_exists_hom_subtypeVal`,
    `PartialSignature.isSubalgebra_iff_exists_closed_hom_subtypeVal`.
  - One-point extension $\bar{\mathbf{A}}$ (cases (i) and (ii)) and preservation of strong regular
    identities: `PartialSignature.IsTotalOps`, `PartialSignature.OnePointExt`,
    `PartialSignature.OnePointExt.totalOp`, `PartialSignature.OnePointExt.isTotalOps`,
    `PartialSignature.OnePointExt.coeHom`, `PartialSignature.OnePointExt.isoSelf`,
    `PartialSignature.OnePointExt.satisfiesStrong_of_isRegularIdentity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_06046

namespace PartialSignature

/-! ### 1. Partial operations, terms, and strict partial evaluation -/

/-- Partial operations of similarity type `arity : I → ℕ` on a carrier `A`, assigning to each
operation index `i : I` and argument tuple `Fin (arity i) → A` an optional value in `A`. -/
class Ops {I : Type*} (arity : I → ℕ) (A : Type*) where
  /-- The `i`-th partial operation of arity `arity i` on `A`, returning `some a` when defined with
  value `a` and `none` when undefined. -/
  op : (i : I) → (Fin (arity i) → A) → Option A

/-- First-order terms of similarity type `arity : I → ℕ` over a variable alphabet `V`. -/
inductive Term {I : Type*} (arity : I → ℕ) (V : Type*) : Type _
  /-- A variable term formed from `v : V`. -/
  | var (v : V) : Term arity V
  /-- Application of the `i`-th operation symbol to a tuple of `arity i` argument subterms. -/
  | app (i : I) (args : Fin (arity i) → Term arity V) : Term arity V

namespace Term

section Eval

variable {I : Type*} {arity : I → ℕ} {V : Type*}

/-- Strict partial evaluation of a term `p : Term arity V` in a partial algebra `A` under a
valuation `ν : V → A`: variables evaluate to `some (ν v)`, and an operation application evaluates
via `Ops.op i` when every argument subterm is defined and to `none` otherwise. -/
def eval {A : Type*} [Ops arity A] (ν : V → A) : Term arity V → Option A
  | .var v => some (ν v)
  | .app i args =>
    if h : ∀ j, (eval ν (args j)).isSome then
      Ops.op i (fun j ↦ (eval ν (args j)).get (h j))
    else
      none

/-- Unfolding equation for strict partial term evaluation `Term.eval`. -/
theorem eval_def {A : Type*} [Ops arity A] (ν : V → A) (p : Term arity V) :
    p.eval ν = match p with
      | .var v => some (ν v)
      | .app i args =>
        if h : ∀ j, ((args j).eval ν).isSome then
          Ops.op i (fun j ↦ ((args j).eval ν).get (h j))
        else
          none := by
  cases p <;> rfl

/-- Evaluating a variable term `.var v` under `ν` yields `some (ν v)`. -/
@[simp, grind =] theorem eval_var {A : Type*} [Ops arity A] (ν : V → A) (v : V) :
    (Term.var v : Term arity V).eval ν = some (ν v) := rfl

/-- Unfolding equation for `Term.eval` on an operation application `.app i args`. -/
theorem eval_app {A : Type*} [Ops arity A] (ν : V → A) (i : I)
    (args : Fin (arity i) → Term arity V) :
    (Term.app i args).eval ν =
      if h : ∀ j, ((args j).eval ν).isSome then
        Ops.op i (fun j ↦ ((args j).eval ν).get (h j))
      else
        none := rfl

/-- An operation application `.app i args` evaluates to `some a` under `ν` if and only if each
subterm `args j` evaluates to `some (vals j)` for a tuple `vals` with `Ops.op i vals = some a`. -/
theorem eval_app_eq_some_iff {A : Type*} [Ops arity A] {ν : V → A} {i : I}
    {args : Fin (arity i) → Term arity V} {a : A} :
    (Term.app i args).eval ν = some a ↔
      ∃ vals : Fin (arity i) → A,
        (∀ j, (args j).eval ν = some (vals j)) ∧ Ops.op i vals = some a := by
  rw [eval_app]
  split_ifs with h
  · constructor
    · exact fun hop ↦
        ⟨fun j ↦ ((args j).eval ν).get (h j), fun j ↦ (Option.some_get (h j)).symm, hop⟩
    · rintro ⟨vals, hvals, hop⟩
      have hget : (fun j ↦ ((args j).eval ν).get (h j)) = vals := by
        ext j; exact Option.some_injective A (by rw [Option.some_get, hvals j])
      rwa [hget]
  · constructor
    · intro hnone; cases hnone
    · rintro ⟨vals, hvals, -⟩
      exact (h fun j ↦ by rw [hvals j]; rfl).elim

/-- An operation application `.app i args` evaluates to `none` under `ν` if and only if either some
argument subterm evaluates to `none` or all argument subterms evaluate to values `vals` on which
`Ops.op i vals = none`. -/
theorem eval_app_eq_none_iff {A : Type*} [Ops arity A] {ν : V → A} {i : I}
    {args : Fin (arity i) → Term arity V} :
    (Term.app i args).eval ν = none ↔
      (∃ j, (args j).eval ν = none) ∨
        ∃ vals : Fin (arity i) → A,
          (∀ j, (args j).eval ν = some (vals j)) ∧ Ops.op i vals = none := by
  rw [eval_app]
  split_ifs with h
  · constructor
    · exact fun hop ↦ Or.inr
        ⟨fun j ↦ ((args j).eval ν).get (h j), fun j ↦ (Option.some_get (h j)).symm, hop⟩
    · rintro (⟨j, hj⟩ | ⟨vals, hvals, hop⟩)
      · have his := h j; rw [hj] at his; cases his
      · have hget : (fun j ↦ ((args j).eval ν).get (h j)) = vals := by
          ext j; exact Option.some_injective A (by rw [Option.some_get, hvals j])
        rwa [hget]
  · simp only [true_iff]
    by_contra! hall
    exact h fun j ↦ Option.ne_none_iff_isSome.mp (hall.1 j)

/-- For a binary operation symbol `i` (`arity i = 2`), strict evaluation of `.app i args` reduces
to monadic `Option.bind` over the evaluations of its first and second arguments. -/
theorem eval_app_eq_bind_of_arity_eq_two {A : Type*} [Ops arity A] (ν : V → A) (i : I)
    (hi : arity i = 2) (args : Fin (arity i) → Term arity V) :
    (Term.app i args).eval ν =
      ((args (Fin.cast hi.symm 0)).eval ν).bind fun a ↦
        ((args (Fin.cast hi.symm 1)).eval ν).bind fun b ↦
          Ops.op i (![a, b] ∘ Fin.cast hi) := by
  cases h0 : (args (Fin.cast hi.symm 0)).eval ν with
  | none =>
    simp only [Option.bind_none]
    exact eval_app_eq_none_iff.mpr (Or.inl ⟨Fin.cast hi.symm 0, h0⟩)
  | some a =>
    cases h1 : (args (Fin.cast hi.symm 1)).eval ν with
    | none =>
      simp only [Option.bind_some, Option.bind_none]
      exact eval_app_eq_none_iff.mpr (Or.inl ⟨Fin.cast hi.symm 1, h1⟩)
    | some b =>
      simp only [Option.bind_some]
      have hvals : ∀ j : Fin (arity i), (args j).eval ν = some ((![a, b] ∘ Fin.cast hi) j) := by
        intro j
        obtain ⟨k, rfl⟩ : ∃ k : Fin 2, j = Fin.cast hi.symm k := ⟨Fin.cast hi j, by simp⟩
        have hk : k = 0 ∨ k = 1 := by
          rcases k with ⟨_ | _ | n, hn⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · omega
        rcases hk with rfl | rfl
        · simpa using h0
        · simpa using h1
      cases hop : Ops.op i (![a, b] ∘ Fin.cast hi) with
      | none => exact eval_app_eq_none_iff.mpr (Or.inr ⟨![a, b] ∘ Fin.cast hi, hvals, hop⟩)
      | some c => exact eval_app_eq_some_iff.mpr ⟨![a, b] ∘ Fin.cast hi, hvals, hop⟩

/-- Binary term constructor applying an operation symbol `i` of arity `2` (`hi : arity i = 2`) to
two subterms `p` and `q`. -/
def binApp (i : I) (hi : arity i = 2) (p q : Term arity V) : Term arity V :=
  .app i (![p, q] ∘ Fin.cast hi)

/-- Unfolding equation for `Term.binApp`. -/
theorem binApp_def (i : I) (hi : arity i = 2) (p q : Term arity V) :
    binApp i hi p q = .app i (![p, q] ∘ Fin.cast hi) := rfl

/-- Evaluating a binary application `binApp i hi p q` sequences the evaluations of `p` and `q` via
`Option.bind`. -/
@[simp, grind =] theorem eval_binApp {A : Type*} [Ops arity A] (ν : V → A) (i : I)
    (hi : arity i = 2) (p q : Term arity V) :
    (binApp i hi p q).eval ν =
      (p.eval ν).bind fun a ↦ (q.eval ν).bind fun b ↦ Ops.op i (![a, b] ∘ Fin.cast hi) := by
  simpa [binApp_def] using eval_app_eq_bind_of_arity_eq_two ν i hi (![p, q] ∘ Fin.cast hi)

/-! ### 2. Existence equality and weak, strong, and regular identities -/

/-- Existence equality $p \stackrel{e}{=} q$ in a partial algebra `A` under a valuation
`ν : V → A`: both `p` and `q` are defined at `ν` and evaluate to the same element of `A`. -/
def ExistsEq (A : Type*) [Ops arity A] (ν : V → A) (p q : Term arity V) : Prop :=
  ∃ a : A, p.eval ν = some a ∧ q.eval ν = some a

/-- Unfolding characterization of `Term.ExistsEq`. -/
theorem existsEq_def (A : Type*) [Ops arity A] (ν : V → A) (p q : Term arity V) :
    ExistsEq A ν p q ↔ ∃ a : A, p.eval ν = some a ∧ q.eval ν = some a := Iff.rfl

@[simp, grind =] theorem existsEq_iff {A : Type*} [Ops arity A] {ν : V → A} {p q : Term arity V} :
    ExistsEq A ν p q ↔ ∃ a : A, p.eval ν = some a ∧ q.eval ν = some a := Iff.rfl

/-- Existence equality is symmetric in the two terms. -/
theorem ExistsEq.symm {A : Type*} [Ops arity A] {ν : V → A} {p q : Term arity V}
    (h : ExistsEq A ν p q) : ExistsEq A ν q p :=
  let ⟨a, hp, hq⟩ := h; ⟨a, hq, hp⟩

/-- Existence equality is transitive across shared valuations. -/
theorem ExistsEq.trans {A : Type*} [Ops arity A] {ν : V → A} {p q r : Term arity V}
    (hpq : ExistsEq A ν p q) (hqr : ExistsEq A ν q r) : ExistsEq A ν p r := by
  rcases hpq with ⟨a, hp, hq⟩
  rcases hqr with ⟨b, hq', hr⟩
  exact ⟨a, hp, Option.some_injective A (hq.symm.trans hq') ▸ hr⟩

/-- Satisfaction of the weak identity $p \stackrel{w}{\approx} q$ in a partial algebra `A`: for
every valuation `ν : V → A`, whenever both `p` and `q` are defined at `ν`, their values coincide. -/
def SatisfiesWeak (A : Type*) [Ops arity A] (p q : Term arity V) : Prop :=
  ∀ (ν : V → A) (a b : A), p.eval ν = some a → q.eval ν = some b → a = b

/-- Unfolding characterization of `Term.SatisfiesWeak`. -/
theorem satisfiesWeak_def (A : Type*) [Ops arity A] (p q : Term arity V) :
    SatisfiesWeak A p q ↔
      ∀ (ν : V → A) (a b : A), p.eval ν = some a → q.eval ν = some b → a = b := Iff.rfl

@[simp, grind =] theorem satisfiesWeak_iff {A : Type*} [Ops arity A] {p q : Term arity V} :
    SatisfiesWeak A p q ↔
      ∀ (ν : V → A) (a b : A), p.eval ν = some a → q.eval ν = some b → a = b := Iff.rfl

/-- Weak identity satisfaction is symmetric. -/
theorem SatisfiesWeak.symm {A : Type*} [Ops arity A] {p q : Term arity V}
    (h : SatisfiesWeak A p q) : SatisfiesWeak A q p :=
  fun ν a b hq hp ↦ (h ν b a hp hq).symm

/-- Satisfaction of the strong identity $p \stackrel{s}{\approx} q$ in a partial algebra `A`: for
every valuation `ν : V → A`, `p.eval ν = q.eval ν` as optional values in `Option A`. -/
def SatisfiesStrong (A : Type*) [Ops arity A] (p q : Term arity V) : Prop :=
  ∀ ν : V → A, p.eval ν = q.eval ν

/-- Unfolding characterization of `Term.SatisfiesStrong`. -/
theorem satisfiesStrong_def (A : Type*) [Ops arity A] (p q : Term arity V) :
    SatisfiesStrong A p q ↔ ∀ ν : V → A, p.eval ν = q.eval ν := Iff.rfl

/-- A partial algebra `A` satisfies the strong identity $p \stackrel{s}{\approx} q$ if and only if,
for every valuation `ν : V → A`, `p` is defined at `ν` exactly when `q` is defined at `ν` and in
that case they evaluate to the same element of `A`. -/
theorem satisfiesStrong_iff_defined {A : Type*} [Ops arity A] {p q : Term arity V} :
    SatisfiesStrong A p q ↔
      ∀ ν : V → A,
        ((p.eval ν).isSome ↔ (q.eval ν).isSome) ∧
          ∀ a b : A, p.eval ν = some a → q.eval ν = some b → a = b := by
  rw [satisfiesStrong_def]
  constructor
  · intro h ν
    refine ⟨by rw [h ν], fun a b hp hq ↦ Option.some_injective A ?_⟩
    rw [← hp, ← hq, h ν]
  · intro h ν
    obtain ⟨hdef, heq⟩ := h ν
    cases hp : p.eval ν with
    | none =>
      cases hq : q.eval ν with
      | none => rfl
      | some b =>
        have his : (p.eval ν).isSome := hdef.mpr (by rw [hq]; rfl)
        rw [hp] at his; cases his
    | some a =>
      obtain ⟨b, hq⟩ := Option.isSome_iff_exists.mp (hdef.mp (by rw [hp]; rfl))
      rw [hq, heq a b hp hq]

/-- Every strong identity satisfied by a partial algebra `A` is also satisfied as a weak identity
by `A`. -/
theorem SatisfiesStrong.satisfiesWeak {A : Type*} [Ops arity A] {p q : Term arity V}
    (h : SatisfiesStrong A p q) : SatisfiesWeak A p q :=
  fun ν _ _ hp hq ↦ ((satisfiesStrong_iff_defined.mp h) ν).2 _ _ hp hq

/-- Strong identity satisfaction is reflexive. -/
@[simp] theorem satisfiesStrong_refl (A : Type*) [Ops arity A] (p : Term arity V) :
    SatisfiesStrong A p p := fun _ ↦ rfl

/-- Strong identity satisfaction is symmetric. -/
theorem SatisfiesStrong.symm {A : Type*} [Ops arity A] {p q : Term arity V}
    (h : SatisfiesStrong A p q) : SatisfiesStrong A q p := fun ν ↦ (h ν).symm

/-- Strong identity satisfaction is transitive. -/
theorem SatisfiesStrong.trans {A : Type*} [Ops arity A] {p q r : Term arity V}
    (hpq : SatisfiesStrong A p q) (hqr : SatisfiesStrong A q r) : SatisfiesStrong A p r :=
  fun ν ↦ (hpq ν).trans (hqr ν)

/-- The set of variables occurring in a term `p : Term arity V`. -/
def vars : Term arity V → Set V
  | .var v => {v}
  | .app _ args => ⋃ j, (args j).vars

@[simp, grind =] theorem vars_var (v : V) : (Term.var v : Term arity V).vars = {v} := rfl

@[simp, grind =] theorem vars_app (i : I) (args : Fin (arity i) → Term arity V) :
    (Term.app i args).vars = ⋃ j, (args j).vars := rfl

@[simp, grind =] theorem vars_binApp (i : I) (hi : arity i = 2) (p q : Term arity V) :
    (binApp i hi p q).vars = p.vars ∪ q.vars := by
  ext v
  simp only [binApp_def, vars_app, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 2, j = Fin.cast hi.symm k := ⟨Fin.cast hi j, by simp⟩
    have hk : k = 0 ∨ k = 1 := by
      rcases k with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hk with rfl | rfl
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (by simpa using hj)
  · rintro (hp | hq)
    · exact ⟨Fin.cast hi.symm 0, by simpa using hp⟩
    · exact ⟨Fin.cast hi.symm 1, by simpa using hq⟩

/-- An identity $p \approx q$ between terms `p, q : Term arity V` is *regular* if `p` and `q`
contain the exact same set of variables. -/
def IsRegularIdentity (p q : Term arity V) : Prop := p.vars = q.vars

/-- Unfolding characterization of `Term.IsRegularIdentity`. -/
theorem isRegularIdentity_def (p q : Term arity V) :
    IsRegularIdentity p q ↔ p.vars = q.vars := Iff.rfl

@[simp, grind =] theorem isRegularIdentity_iff {p q : Term arity V} :
    IsRegularIdentity p q ↔ p.vars = q.vars := Iff.rfl

/-- Strict partial evaluation of a term `p` depends only on the values of the valuation on
`p.vars`. -/
theorem eval_congr_of_eqOn_vars {A : Type*} [Ops arity A] {ν₁ ν₂ : V → A}
    {p : Term arity V} (h : Set.EqOn ν₁ ν₂ p.vars) :
    p.eval ν₁ = p.eval ν₂ := by
  induction p with
  | var v => simp only [eval_var, Option.some.injEq]; exact h (by simp)
  | app i args ih =>
    have hargs : ∀ j, (args j).eval ν₁ = (args j).eval ν₂ := fun j ↦
      ih j (h.mono (Set.subset_iUnion (fun k ↦ (args k).vars) j))
    simp only [eval_app, hargs]

end Eval

end Term

/-! ### 3. Homomorphisms, closed homomorphisms, isomorphisms, and subalgebras -/

/-- A homomorphism between partial algebras `A` and `B` of similarity type `arity : I → ℕ`: a
mapping `toFun : A → B` such that whenever `Ops.op i args = some a` in `A`,
`Ops.op i (toFun ∘ args) = some (toFun a)` in `B`. -/
structure Hom {I : Type*} (arity : I → ℕ) (A B : Type*) [Ops arity A] [Ops arity B] where
  /-- The underlying function `A → B` of a partial algebra homomorphism. -/
  toFun : A → B
  /-- Preservation of definedness and values of partial operations under `toFun`. -/
  map_op' : ∀ {i : I} {args : Fin (arity i) → A} {a : A},
    Ops.op i args = some a → Ops.op i (toFun ∘ args) = some (toFun a)

namespace Hom

section Id

variable {I : Type*}

/-- The identity homomorphism on a partial algebra `A` of similarity type `arity`. -/
def id (arity : I → ℕ) (A : Type*) [Ops arity A] : Hom arity A A where
  toFun := _root_.id
  map_op' ha := ha

end Id

section Basic

variable {I : Type*} {arity : I → ℕ} {A B C D : Type*}
variable [Ops arity A] [Ops arity B] [Ops arity C] [Ops arity D]

/-- `FunLike` instance viewing a partial algebra homomorphism `Hom arity A B` as a function
`A → B`. -/
instance instFunLike : FunLike (Hom arity A B) A B where
  coe h := h.toFun
  coe_injective f g hfg := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (h : Hom arity A B) : h.toFun = h := rfl

@[simp, grind =] theorem coe_mk (f : A → B)
    (hf : ∀ {i : I} {args : Fin (arity i) → A} {a : A},
      Ops.op i args = some a → Ops.op i (f ∘ args) = some (f a)) :
    ((⟨f, hf⟩ : Hom arity A B) : A → B) = f := rfl

/-- Two partial algebra homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : Hom arity A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- If the `i`-th partial operation is defined on `args` with value `a` in `A`, then a
homomorphism `h : Hom arity A B` carries it to the defined value `h a` on `h ∘ args` in `B`. -/
theorem map_op (h : Hom arity A B) {i : I} {args : Fin (arity i) → A} {a : A}
    (ha : Ops.op i args = some a) :
    Ops.op i (h ∘ args) = some (h a) := h.map_op' ha

/-- A homomorphism preserves definedness of partial operations. -/
theorem isSome_op_comp (h : Hom arity A B) {i : I} {args : Fin (arity i) → A}
    (ha : (Ops.op i args).isSome) :
    (Ops.op i (h ∘ args)).isSome := by
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp ha
  rw [h.map_op ha']; rfl

/-- Composition of partial algebra homomorphisms `g : Hom arity B C` and `f : Hom arity A B`. -/
def comp (g : Hom arity B C) (f : Hom arity A B) : Hom arity A C where
  toFun := g ∘ f
  map_op' ha := g.map_op (f.map_op ha)

@[simp, grind =] theorem coe_comp (g : Hom arity B C) (f : Hom arity A B) :
    ((g.comp f : Hom arity A C) : A → C) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : Hom arity B C) (f : Hom arity A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

@[simp] theorem comp_id (f : Hom arity A B) : f.comp (Hom.id arity A) = f := by ext; rfl

@[simp] theorem id_comp (f : Hom arity A B) : (Hom.id arity B).comp f = f := by ext; rfl

/-- Composition of partial algebra homomorphisms is associative. -/
theorem comp_assoc (h : Hom arity C D) (g : Hom arity B C) (f : Hom arity A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Homomorphisms preserve defined term evaluations: if `p.eval ν = some a` in `A`, then
`p.eval (h ∘ ν) = some (h a)` in `B`. -/
theorem map_eval (h : Hom arity A B) {V : Type*} {ν : V → A} {p : Term arity V} {a : A}
    (hp : p.eval ν = some a) :
    p.eval (h ∘ ν) = some (h a) := by
  induction p generalizing a with
  | var v =>
    simp only [Term.eval_var, Option.some.injEq] at hp ⊢
    rw [Function.comp_apply, hp]
  | app i args ih =>
    obtain ⟨vals, hvals, hop⟩ := Term.eval_app_eq_some_iff.mp hp
    exact Term.eval_app_eq_some_iff.mpr ⟨h ∘ vals, fun j ↦ ih j (hvals j), h.map_op hop⟩

/-- A homomorphism `h : Hom arity A B` is *closed* if it reflects definedness of every partial
operation: whenever `Ops.op i (h ∘ args)` is defined in `B`, `Ops.op i args` is defined in `A`. -/
def IsClosed (h : Hom arity A B) : Prop :=
  ∀ (i : I) (args : Fin (arity i) → A), (Ops.op i (h ∘ args)).isSome → (Ops.op i args).isSome

/-- Unfolding characterization of `Hom.IsClosed`. -/
theorem isClosed_def (h : Hom arity A B) :
    h.IsClosed ↔
      ∀ (i : I) (args : Fin (arity i) → A),
        (Ops.op i (h ∘ args)).isSome → (Ops.op i args).isSome := Iff.rfl

@[simp, grind =] theorem isClosed_iff {h : Hom arity A B} :
    h.IsClosed ↔
      ∀ (i : I) (args : Fin (arity i) → A),
        (Ops.op i (h ∘ args)).isSome → (Ops.op i args).isSome := Iff.rfl

/-- A closed homomorphism `h` intertwines every partial operation via `Option.map`:
`Ops.op i (h ∘ args) = (Ops.op i args).map h`. -/
theorem IsClosed.op_comp_eq_map {h : Hom arity A B} (hh : h.IsClosed) (i : I)
    (args : Fin (arity i) → A) :
    Ops.op i (h ∘ args) = (Ops.op i args).map h := by
  cases hoa : Ops.op i args with
  | some a => simpa using h.map_op hoa
  | none =>
    simp only [Option.map_none]
    cases hob : Ops.op i (h ∘ args) with
    | none => rfl
    | some b =>
      have his : (Ops.op i args).isSome := hh i args (by rw [hob]; rfl)
      rw [hoa] at his; cases his

/-- A closed homomorphism `h` commutes with strict term evaluation via `Option.map`:
`p.eval (h ∘ ν) = (p.eval ν).map h` for every term `p` and valuation `ν`. -/
theorem IsClosed.eval_comp_eq_map {h : Hom arity A B} (hh : h.IsClosed) {V : Type*}
    (ν : V → A) (p : Term arity V) :
    p.eval (h ∘ ν) = (p.eval ν).map h := by
  induction p with
  | var v => rfl
  | app i args ih =>
    by_cases hall : ∀ j, ((args j).eval ν).isSome
    · let vals : Fin (arity i) → A := fun j ↦ ((args j).eval ν).get (hall j)
      have hvals : ∀ j, (args j).eval ν = some (vals j) :=
        fun j ↦ (Option.some_get (hall j)).symm
      have hvals' : ∀ j, (args j).eval (h ∘ ν) = some ((h ∘ vals) j) := fun j ↦ by
        rw [ih j, hvals j]; rfl
      cases hop : Ops.op i vals with
      | some a =>
        rw [Term.eval_app_eq_some_iff.mpr ⟨h ∘ vals, hvals', h.map_op hop⟩,
          Term.eval_app_eq_some_iff.mpr ⟨vals, hvals, hop⟩]; rfl
      | none =>
        have hop' : Ops.op i (h ∘ vals) = none := by rw [hh.op_comp_eq_map i vals, hop]; rfl
        rw [Term.eval_app_eq_none_iff.mpr (Or.inr ⟨h ∘ vals, hvals', hop'⟩),
          Term.eval_app_eq_none_iff.mpr (Or.inr ⟨vals, hvals, hop⟩)]; rfl
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hj_none : (args j).eval ν = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun a ha ↦ by rw [ha] at hj; exact hj rfl
      have hj'_none : (args j).eval (h ∘ ν) = none := by rw [ih j, hj_none]; rfl
      rw [Term.eval_app_eq_none_iff.mpr (Or.inl ⟨j, hj'_none⟩),
        Term.eval_app_eq_none_iff.mpr (Or.inl ⟨j, hj_none⟩)]; rfl

/-- The composition of two closed homomorphisms is closed. -/
theorem IsClosed.comp {g : Hom arity B C} {f : Hom arity A B}
    (hg : g.IsClosed) (hf : f.IsClosed) : (g.comp f).IsClosed :=
  fun i args h ↦ hf i args (hg i (f ∘ args) h)

/-- A homomorphism `h : Hom arity A B` is an *isomorphism* if it is bijective and closed. -/
def IsIso (h : Hom arity A B) : Prop := Function.Bijective h ∧ h.IsClosed

/-- Unfolding characterization of `Hom.IsIso`. -/
theorem isIso_def (h : Hom arity A B) :
    h.IsIso ↔ Function.Bijective h ∧ h.IsClosed := Iff.rfl

@[simp, grind =] theorem isIso_iff {h : Hom arity A B} :
    h.IsIso ↔ Function.Bijective h ∧ h.IsClosed := Iff.rfl

end Basic

section IdSimp

variable {I : Type*} (arity : I → ℕ) (A : Type*) [Ops arity A]

@[simp, grind =] theorem coe_id : ((Hom.id arity A : Hom arity A A) : A → A) = _root_.id := rfl

@[simp, grind =] theorem id_apply (a : A) : Hom.id arity A a = a := rfl

/-- The identity homomorphism on any partial algebra is closed. -/
theorem isClosed_id : (Hom.id arity A).IsClosed := fun _ _ h ↦ h

end IdSimp

end Hom

/-- A bundled isomorphism between partial algebras `A` and `B` of similarity type `arity : I → ℕ`:
an equivalence `A ≃ B` that commutes with every partial operation via `Option.map`. -/
structure Iso {I : Type*} (arity : I → ℕ) (A B : Type*) [Ops arity A] [Ops arity B]
    extends A ≃ B where
  /-- Exact preservation and reflection of each partial operation under `toFun`. -/
  map_op' : ∀ (i : I) (args : Fin (arity i) → A),
    Ops.op i (toFun ∘ args) = (Ops.op i args).map toFun

namespace Iso

section Refl

variable {I : Type*}

/-- The identity isomorphism on a partial algebra `A` of similarity type `arity`. -/
def refl (arity : I → ℕ) (A : Type*) [Ops arity A] : Iso arity A A where
  toEquiv := Equiv.refl A
  map_op' _ _ := by simp

end Refl

section Basic

variable {I : Type*} {arity : I → ℕ} {A B C : Type*}
variable [Ops arity A] [Ops arity B] [Ops arity C]

/-- `EquivLike` instance viewing a partial algebra isomorphism `Iso arity A B` as a bijection
between `A` and `B`. -/
instance instEquivLike : EquivLike (Iso arity A B) A B where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

@[simp, grind =] theorem coe_toEquiv (e : Iso arity A B) : (e.toEquiv : A → B) = e := rfl

/-- Two partial algebra isomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Iso arity A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A bundled isomorphism commutes with every partial operation via `Option.map`. -/
theorem map_op (e : Iso arity A B) (i : I) (args : Fin (arity i) → A) :
    Ops.op i (e ∘ args) = (Ops.op i args).map e := e.map_op' i args

/-- The inverse of a partial algebra isomorphism `e : Iso arity A B`. -/
def symm (e : Iso arity A B) : Iso arity B A where
  toEquiv := e.toEquiv.symm
  map_op' i args := by
    have hcomp : (e.toEquiv : A → B) ∘ (e.toEquiv.symm ∘ args) = args :=
      funext fun j ↦ e.toEquiv.apply_symm_apply (args j)
    have hop := e.map_op' i (e.toEquiv.symm ∘ args)
    change Ops.op i ((e.toEquiv : A → B) ∘ (e.toEquiv.symm ∘ args)) =
      (Ops.op i (e.toEquiv.symm ∘ args)).map e.toEquiv at hop
    rw [hcomp] at hop
    have hmap := congrArg (Option.map e.toEquiv.symm) hop
    rw [Option.map_map] at hmap
    have hid : (e.toEquiv.symm : B → A) ∘ e.toEquiv = _root_.id :=
      funext e.toEquiv.symm_apply_apply
    rw [hid, Option.map_id] at hmap
    exact hmap.symm

@[simp, grind =] theorem symm_apply_apply (e : Iso arity A B) (a : A) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

@[simp, grind =] theorem apply_symm_apply (e : Iso arity A B) (b : B) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

@[simp] theorem symm_symm (e : Iso arity A B) : e.symm.symm = e := by ext; rfl

/-- Composition of partial algebra isomorphisms `e₁ : Iso arity A B` and `e₂ : Iso arity B C`. -/
def trans (e₁ : Iso arity A B) (e₂ : Iso arity B C) : Iso arity A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' i args := by
    change Ops.op i (e₂ ∘ (e₁ ∘ args)) = (Ops.op i args).map (e₂ ∘ e₁)
    rw [e₂.map_op i (e₁ ∘ args), e₁.map_op i args, Option.map_map]

@[simp, grind =] theorem trans_apply (e₁ : Iso arity A B) (e₂ : Iso arity B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Underlying partial algebra homomorphism of an isomorphism `e : Iso arity A B`. -/
def toHom (e : Iso arity A B) : Hom arity A B where
  toFun := e
  map_op' ha := by rw [e.map_op, ha]; rfl

@[simp, grind =] theorem coe_toHom (e : Iso arity A B) :
    ((e.toHom : Hom arity A B) : A → B) = e := rfl

@[simp, grind =] theorem toHom_apply (e : Iso arity A B) (a : A) : e.toHom a = e a := rfl

/-- The underlying homomorphism of any partial algebra isomorphism is closed. -/
theorem isClosed_toHom (e : Iso arity A B) : e.toHom.IsClosed := by
  intro i args h
  rw [coe_toHom, e.map_op i args, Option.isSome_map] at h
  exact h

/-- The underlying homomorphism of any partial algebra isomorphism satisfies `Hom.IsIso`. -/
theorem isIso_toHom (e : Iso arity A B) : e.toHom.IsIso :=
  ⟨e.toEquiv.bijective, e.isClosed_toHom⟩

/-- Construct a bundled isomorphism `Iso arity A B` from a bijective closed homomorphism
`h : Hom arity A B`. -/
noncomputable def ofBijectiveClosed (h : Hom arity A B) (hh : h.IsIso) : Iso arity A B where
  toEquiv := Equiv.ofBijective h hh.1
  map_op' i args := hh.2.op_comp_eq_map i args

@[simp, grind =] theorem coe_ofBijectiveClosed (h : Hom arity A B) (hh : h.IsIso) :
    ((ofBijectiveClosed h hh : Iso arity A B) : A → B) = h := rfl

@[simp, grind =] theorem ofBijectiveClosed_apply (h : Hom arity A B) (hh : h.IsIso) (a : A) :
    ofBijectiveClosed h hh a = h a := rfl

end Basic

section ReflSimp

variable {I : Type*} (arity : I → ℕ) (A : Type*) [Ops arity A]

@[simp, grind =] theorem refl_apply (a : A) : Iso.refl arity A a = a := rfl

end ReflSimp

end Iso

/-- A partial algebra homomorphism `h : Hom arity A B` is an isomorphism (bijective and closed) if
and only if it is the underlying map of a bundled isomorphism `e : Iso arity A B`. -/
theorem Hom.isIso_iff_exists_iso {I : Type*} {arity : I → ℕ} {A B : Type*}
    [Ops arity A] [Ops arity B] (h : Hom arity A B) :
    h.IsIso ↔ ∃ e : Iso arity A B, (e : A → B) = h :=
  ⟨fun hh ↦ ⟨Iso.ofBijectiveClosed h hh, rfl⟩, fun ⟨e, he⟩ ↦
    (Hom.ext fun x ↦ (congrFun he x).symm : h = e.toHom) ▸ e.isIso_toHom⟩

section Subalgebras

variable {I : Type*}

/-- A subset `S : Set B` equipped with its own partial operations `[Ops arity S]` is a *weak
subalgebra* of `B` if every partial operation defined in `S` is also defined in `B` with the same
value. -/
def IsWeakSubalgebra (arity : I → ℕ) {B : Type*} [Ops arity B] (S : Set B) [Ops arity S] : Prop :=
  ∀ (i : I) (args : Fin (arity i) → S) (a : S),
    Ops.op i args = some a → Ops.op i (Subtype.val ∘ args) = some a.1

/-- Unfolding characterization of `IsWeakSubalgebra`. -/
theorem isWeakSubalgebra_def (arity : I → ℕ) {B : Type*} [Ops arity B] (S : Set B) [Ops arity S] :
    IsWeakSubalgebra arity S ↔
      ∀ (i : I) (args : Fin (arity i) → S) (a : S),
        Ops.op i args = some a → Ops.op i (Subtype.val ∘ args) = some a.1 := Iff.rfl

@[simp, grind =] theorem isWeakSubalgebra_iff {arity : I → ℕ} {B : Type*} [Ops arity B]
    (S : Set B) [Ops arity S] :
    IsWeakSubalgebra arity S ↔
      ∀ (i : I) (args : Fin (arity i) → S) (a : S),
        Ops.op i args = some a → Ops.op i (Subtype.val ∘ args) = some a.1 := Iff.rfl

/-- A subset `S : Set B` equipped with `[Ops arity S]` is a *subalgebra* of `B` if it is a weak
subalgebra of `B` and every partial operation on elements of `S` that is defined in `B` is already
defined in `S`. -/
def IsSubalgebra (arity : I → ℕ) {B : Type*} [Ops arity B] (S : Set B) [Ops arity S] : Prop :=
  IsWeakSubalgebra arity S ∧
    ∀ (i : I) (args : Fin (arity i) → S),
      (Ops.op i (Subtype.val ∘ args)).isSome → (Ops.op i args).isSome

/-- Unfolding characterization of `IsSubalgebra`. -/
theorem isSubalgebra_def (arity : I → ℕ) {B : Type*} [Ops arity B] (S : Set B) [Ops arity S] :
    IsSubalgebra arity S ↔
      IsWeakSubalgebra arity S ∧
        ∀ (i : I) (args : Fin (arity i) → S),
          (Ops.op i (Subtype.val ∘ args)).isSome → (Ops.op i args).isSome := Iff.rfl

@[simp, grind =] theorem isSubalgebra_iff {arity : I → ℕ} {B : Type*} [Ops arity B]
    (S : Set B) [Ops arity S] :
    IsSubalgebra arity S ↔
      IsWeakSubalgebra arity S ∧
        ∀ (i : I) (args : Fin (arity i) → S),
          (Ops.op i (Subtype.val ∘ args)).isSome → (Ops.op i args).isSome := Iff.rfl

/-- Every subalgebra of a partial algebra `B` is in particular a weak subalgebra of `B`. -/
theorem IsSubalgebra.isWeakSubalgebra {arity : I → ℕ} {B : Type*} [Ops arity B] (S : Set B)
    [Ops arity S] (hS : IsSubalgebra arity S) : IsWeakSubalgebra arity S := hS.1

/-- A subset `S : Set B` carrying `[Ops arity S]` is a weak subalgebra of `B` if and only if the
canonical inclusion `Subtype.val : S → B` is a partial algebra homomorphism from `S` to `B`. -/
theorem isWeakSubalgebra_iff_exists_hom_subtypeVal {arity : I → ℕ} {B : Type*} [Ops arity B]
    (S : Set B) [Ops arity S] :
    IsWeakSubalgebra arity S ↔ ∃ h : Hom arity S B, (h : S → B) = Subtype.val := by
  refine ⟨fun hS ↦ ⟨⟨Subtype.val, fun ha ↦ hS _ _ _ ha⟩, rfl⟩, ?_⟩
  rintro ⟨h, hh⟩ i args a ha
  have hop := h.map_op ha
  rwa [hh] at hop

/-- A subset `S : Set B` carrying `[Ops arity S]` is a subalgebra of `B` if and only if the
canonical inclusion `Subtype.val : S → B` is a closed partial algebra homomorphism from `S` to
`B`. -/
theorem isSubalgebra_iff_exists_closed_hom_subtypeVal {arity : I → ℕ} {B : Type*} [Ops arity B]
    (S : Set B) [Ops arity S] :
    IsSubalgebra arity S ↔ ∃ h : Hom arity S B, (h : S → B) = Subtype.val ∧ h.IsClosed := by
  refine ⟨fun ⟨hweak, hclosed⟩ ↦ ⟨⟨Subtype.val, fun ha ↦ hweak _ _ _ ha⟩, rfl, hclosed⟩, ?_⟩
  rintro ⟨h, hh, hclosed⟩
  refine ⟨(isWeakSubalgebra_iff_exists_hom_subtypeVal S).mpr ⟨h, hh⟩, fun i args his ↦ ?_⟩
  rw [← hh] at his
  exact hclosed i args his

end Subalgebras

/-! ### 4. Total partial algebras and the one-point extension -/

/-- A partial algebra `A` of similarity type `arity : I → ℕ` is *total* if every operation
`Ops.op i` is defined on all argument tuples in `A`. -/
def IsTotalOps {I : Type*} (arity : I → ℕ) (A : Type*) [Ops arity A] : Prop :=
  ∀ (i : I) (args : Fin (arity i) → A), (Ops.op i args).isSome

/-- Unfolding characterization of `IsTotalOps`. -/
theorem isTotalOps_def {I : Type*} (arity : I → ℕ) (A : Type*) [Ops arity A] :
    IsTotalOps arity A ↔ ∀ (i : I) (args : Fin (arity i) → A), (Ops.op i args).isSome := Iff.rfl

@[simp, grind =] theorem isTotalOps_iff {I : Type*} {arity : I → ℕ} {A : Type*} [Ops arity A] :
    IsTotalOps arity A ↔ ∀ (i : I) (args : Fin (arity i) → A), (Ops.op i args).isSome := Iff.rfl

/-- An undefined partial operation witnesses that `A` is not total. -/
theorem not_isTotalOps_of_op_eq_none {I : Type*} {arity : I → ℕ} {A : Type*} [Ops arity A]
    {i : I} {args : Fin (arity i) → A} (hn : Ops.op i args = none) :
    ¬ IsTotalOps arity A := by
  intro htot
  have his := htot i args
  rw [hn] at his; cases his

/-- Carrier of the *one-point extension* $\bar{\mathbf{A}}$ of a partial algebra `A` of similarity
type `arity`: when `A` is already total, only `coe a` (`a : A`) is inhabited; when `A` has at least
one undefined operation (`¬ IsTotalOps arity A`), a single fresh absorbing element `extra h` is
adjoined to `A`. -/
inductive OnePointExt {I : Type*} (arity : I → ℕ) (A : Type*) [Ops arity A] : Type _
  /-- Canonical inclusion of an element `a : A` into the one-point extension. -/
  | coe (a : A) : OnePointExt arity A
  /-- Fresh adjoined element $c \notin A$ present exclusively when `¬ IsTotalOps arity A`. -/
  | extra (h : ¬ IsTotalOps arity A) : OnePointExt arity A

namespace OnePointExt

section Extension

variable {I : Type*} {arity : I → ℕ} {A : Type*} [Ops arity A]

/-- Partial projection viewing `coe a` as `some a` and `extra _` as `none`. -/
def toOption : OnePointExt arity A → Option A
  | .coe a => some a
  | .extra _ => none

@[simp, grind =] theorem toOption_coe (a : A) :
    (coe a : OnePointExt arity A).toOption = some a := rfl

@[simp, grind =] theorem toOption_extra (h : ¬ IsTotalOps arity A) :
    (extra h : OnePointExt arity A).toOption = none := rfl

/-- Totalized `i`-th operation on the one-point extension `OnePointExt arity A`: returns `coe b`
when every argument has the form `coe (a j)` and `Ops.op i a = some b` in `A`, and returns the
adjoined element `extra _` otherwise. -/
def totalOp (i : I) (args : Fin (arity i) → OnePointExt arity A) : OnePointExt arity A :=
  if hall : ∀ j, ((args j).toOption).isSome then
    match hop : Ops.op i (fun j ↦ ((args j).toOption).get (hall j)) with
    | some b => .coe b
    | none => .extra (not_isTotalOps_of_op_eq_none hop)
  else
    .extra fun htot ↦ hnall_elim hall htot
where
  /-- Helper eliminating `IsTotalOps arity A` when not all arguments lie in `coe`. -/
  hnall_elim {i : I} {args : Fin (arity i) → OnePointExt arity A}
      (hnall : ¬ ∀ j, ((args j).toOption).isSome) (htot : IsTotalOps arity A) : False :=
    hnall fun j ↦ by
      cases args j with
      | coe _ => rfl
      | extra h => exact (h htot).elim

/-- Partial algebra operations on `OnePointExt arity A`, given everywhere by `some ∘ totalOp`. -/
instance instOps : Ops arity (OnePointExt arity A) where
  op i args := some (totalOp i args)

@[simp, grind =] theorem op_eq_some_totalOp (i : I) (args : Fin (arity i) → OnePointExt arity A) :
    Ops.op i args = some (totalOp i args) := rfl

/-- Every partial operation on the one-point extension `OnePointExt arity A` is everywhere
defined. -/
theorem isTotalOps : IsTotalOps arity (OnePointExt arity A) := fun _ _ ↦ rfl

/-- When `Ops.op i args = some b` in `A`, `totalOp i` on `coe ∘ args` evaluates to `coe b`. -/
theorem totalOp_coe_of_eq_some {i : I} {args : Fin (arity i) → A} {b : A}
    (hb : Ops.op i args = some b) :
    totalOp i (coe ∘ args) = coe b := by
  rw [totalOp]
  split_ifs with hall
  · have hget :
        (fun j ↦ (((coe ∘ args) j : OnePointExt arity A).toOption).get (hall j)) = args := rfl
    split
    next b' hb' =>
      rw [hget, hb] at hb'
      exact congrArg coe (Option.some_injective A hb'.symm)
    next hn => rw [hget, hb] at hn; cases hn
  · exact (hall fun _ ↦ rfl).elim

/-- When `Ops.op i args = none` in `A`, `totalOp i` on `coe ∘ args` evaluates to the adjoined
element `extra h`. -/
theorem totalOp_coe_of_eq_none {i : I} {args : Fin (arity i) → A}
    (hn : Ops.op i args = none)
    (h : ¬ IsTotalOps arity A := not_isTotalOps_of_op_eq_none hn) :
    totalOp i (coe ∘ args) = extra h := by
  rw [totalOp]
  split_ifs with hall
  · have hget :
        (fun j ↦ (((coe ∘ args) j : OnePointExt arity A).toOption).get (hall j)) = args := rfl
    split
    next b hb => rw [hget, hn] at hb; cases hb
    next => rfl
  · exact (hall fun _ ↦ rfl).elim

/-- Whenever at least one argument equals `extra h`, `totalOp i args` evaluates to `extra h`. -/
theorem totalOp_of_exists_extra {i : I} {args : Fin (arity i) → OnePointExt arity A}
    {h : ¬ IsTotalOps arity A} (hex : ∃ j, args j = extra h) :
    totalOp i args = extra h := by
  rw [totalOp]
  split_ifs with hall
  · obtain ⟨j, hj⟩ := hex
    have his := hall j
    rw [hj, toOption_extra] at his; cases his
  · rfl

/-- Canonical partial algebra homomorphism `A → OnePointExt arity A` embedding `A` into its
one-point extension via `OnePointExt.coe`. -/
def coeHom : Hom arity A (OnePointExt arity A) where
  toFun := coe
  map_op' ha := by simp [totalOp_coe_of_eq_some ha]

@[simp, grind =] theorem coe_coeHom :
    ((coeHom : Hom arity A (OnePointExt arity A)) : A → OnePointExt arity A) = coe := rfl

@[simp, grind =] theorem coeHom_apply (a : A) :
    (coeHom : Hom arity A (OnePointExt arity A)) a = coe a := rfl

/-- When `A` is already total (`IsTotalOps arity A`), the one-point extension
`OnePointExt arity A` is canonically isomorphic to `A`. -/
def isoSelf (h : IsTotalOps arity A) : Iso arity (OnePointExt arity A) A where
  toFun
    | .coe a => a
    | .extra hnot => (hnot h).elim
  invFun := coe
  left_inv
    | .coe _ => rfl
    | .extra hnot => (hnot h).elim
  right_inv _ := rfl
  map_op' i args := by
    let f : OnePointExt arity A → A := fun x ↦ match x with
      | .coe a => a
      | .extra hnot => (hnot h).elim
    have hargs : args = coe ∘ (f ∘ args) := by
      ext j
      cases hj : args j with
      | coe a => simp [f, hj]
      | extra hnot => exact (hnot h).elim
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i (f ∘ args))
    change Ops.op i (f ∘ args) = (Ops.op i args).map f
    have hrhs : (Ops.op i args).map f = some b := by
      rw [hargs, op_eq_some_totalOp, totalOp_coe_of_eq_some hb]; rfl
    exact hb.trans hrhs.symm

@[simp, grind =] theorem isoSelf_apply_coe (h : IsTotalOps arity A) (a : A) :
    isoSelf h (coe a) = a := rfl

@[simp, grind =] theorem isoSelf_symm_apply (h : IsTotalOps arity A) (a : A) :
    (isoSelf h).symm a = coe a := rfl

/-- Every term `p : Term arity V` is defined under every valuation in `OnePointExt arity A`. -/
private lemma eval_isSome {V : Type*} (ν : V → OnePointExt arity A) (p : Term arity V) :
    (p.eval ν).isSome := by
  induction p with
  | var _ => rfl
  | app i args ih => rw [Term.eval_app]; split_ifs; rw [op_eq_some_totalOp]; rfl

private lemma eval_app_eq_some_extra_of_exists {V : Type*} {ν : V → OnePointExt arity A}
    {i : I} {args : Fin (arity i) → Term arity V} {h : ¬ IsTotalOps arity A}
    (hj : ∃ j, (args j).eval ν = some (extra h)) :
    (Term.app i args).eval ν = some (extra h) := by
  obtain ⟨j, hj⟩ := hj
  have hall : ∀ k, ((args k).eval ν).isSome := fun k ↦ eval_isSome ν (args k)
  let vals : Fin (arity i) → OnePointExt arity A := fun k ↦ ((args k).eval ν).get (hall k)
  have hvals : ∀ k, (args k).eval ν = some (vals k) := fun k ↦ (Option.some_get (hall k)).symm
  have hval_j : vals j = extra h := Option.some_injective _ ((hvals j).symm.trans hj)
  exact Term.eval_app_eq_some_iff.mpr
    ⟨vals, hvals, by rw [op_eq_some_totalOp, totalOp_of_exists_extra ⟨j, hval_j⟩]⟩

/-- If `ν` sends some variable occurring in `p` to `extra h`, then `p` evaluates to
`some (extra h)` in `OnePointExt arity A`. -/
private lemma eval_eq_some_extra_of_mem_vars {V : Type*} {ν : V → OnePointExt arity A}
    {p : Term arity V} {h : ¬ IsTotalOps arity A} (hv : ∃ v ∈ p.vars, ν v = extra h) :
    p.eval ν = some (extra h) := by
  induction p with
  | var v =>
    obtain ⟨w, hw, hnw⟩ := hv
    rw [Term.vars_var, Set.mem_singleton_iff] at hw
    subst hw; simp [hnw]
  | app i args ih =>
    obtain ⟨v, hv_mem, hnv⟩ := hv
    rw [Term.vars_app, Set.mem_iUnion] at hv_mem
    obtain ⟨j, hj⟩ := hv_mem
    exact eval_app_eq_some_extra_of_exists ⟨j, ih j ⟨v, hj, hnv⟩⟩

/-- Evaluating a term `p` along `coe ∘ ν` in `OnePointExt arity A` yields `some (coe a)` when
`p.eval ν = some a` in `A`, and `some (extra h)` when `p.eval ν = none`. -/
private lemma eval_coe_comp {V : Type*} (ν : V → A) (h : ¬ IsTotalOps arity A)
    (p : Term arity V) :
    p.eval (coe ∘ ν) = match p.eval ν with
      | some a => some (coe a)
      | none => some (extra h) := by
  induction p with
  | var _ => rfl
  | app i args ih =>
    cases hp : (Term.app i args).eval ν with
    | some a => exact coeHom.map_eval hp
    | none =>
      rcases Term.eval_app_eq_none_iff.mp hp with ⟨j, hj⟩ | ⟨vals, hvals, hop⟩
      · exact eval_app_eq_some_extra_of_exists ⟨j, by simpa [hj] using ih j⟩
      · have hvals' : ∀ k, (args k).eval (coe ∘ ν) = some ((coe (arity := arity) ∘ vals) k) :=
          fun k ↦ by simpa [hvals k] using ih k
        exact Term.eval_app_eq_some_iff.mpr
          ⟨coe (arity := arity) ∘ vals, hvals',
            by rw [op_eq_some_totalOp, totalOp_coe_of_eq_none hop h]⟩

/-- When `A` is empty, every variable-free term evaluates to `some (extra h)` in
`OnePointExt arity A`. -/
private lemma eval_eq_some_extra_of_isEmpty_of_vars_eq_empty {V : Type*} (hA : IsEmpty A)
    (ν : V → OnePointExt arity A) (h : ¬ IsTotalOps arity A) {p : Term arity V}
    (hp : p.vars = ∅) :
    p.eval ν = some (extra h) := by
  induction p with
  | var _ => simp at hp
  | app i args ih =>
    by_cases hn : arity i = 0
    · have hall : ∀ k, ((args k).eval ν).isSome := fun k ↦ eval_isSome ν (args k)
      let vals : Fin (arity i) → OnePointExt arity A := fun k ↦ ((args k).eval ν).get (hall k)
      have hvals : ∀ k, (args k).eval ν = some (vals k) :=
        fun k ↦ (Option.some_get (hall k)).symm
      let emptyArgs : Fin (arity i) → A := fun k ↦ (Fin.cast hn k).elim0
      have hop_none : Ops.op (arity := arity) i emptyArgs = none := by
        cases hop : Ops.op (arity := arity) i emptyArgs with
        | none => rfl
        | some a => exact hA.elim a
      have hvals_coe : vals = coe ∘ emptyArgs := funext fun k ↦ (Fin.cast hn k).elim0
      exact Term.eval_app_eq_some_iff.mpr
        ⟨vals, hvals, by rw [hvals_coe, op_eq_some_totalOp, totalOp_coe_of_eq_none hop_none h]⟩
    · let j₀ : Fin (arity i) := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hj₀ : (args j₀).vars = ∅ :=
        Set.eq_empty_of_subset (Set.subset_iUnion (fun k ↦ (args k).vars) j₀) hp
      exact eval_app_eq_some_extra_of_exists ⟨j₀, ih j₀ hj₀⟩

/-- The one-point extension `OnePointExt arity A` preserves every strong and regular identity
satisfied by `A`. -/
theorem satisfiesStrong_of_isRegularIdentity {V : Type*} {p q : Term arity V}
    (hstrong : p.SatisfiesStrong A q) (hreg : p.IsRegularIdentity q) :
    p.SatisfiesStrong (OnePointExt arity A) q := by
  classical
  intro ν
  by_cases htot : IsTotalOps arity A
  · let e := isoSelf htot
    have heval : p.eval (e.toHom ∘ ν) = q.eval (e.toHom ∘ ν) := hstrong (e.toHom ∘ ν)
    rw [e.isClosed_toHom.eval_comp_eq_map ν p, e.isClosed_toHom.eval_comp_eq_map ν q] at heval
    exact Option.map_injective e.toEquiv.injective heval
  · by_cases hex : ∃ v ∈ p.vars, ν v = extra htot
    · have hex_q : ∃ v ∈ q.vars, ν v = extra htot := by rwa [← hreg]
      rw [eval_eq_some_extra_of_mem_vars hex, eval_eq_some_extra_of_mem_vars hex_q]
    · by_cases hne : Nonempty A
      · obtain ⟨a₀⟩ := hne
        let νA : V → A := fun v ↦ ((ν v).toOption).getD a₀
        have heq_p : Set.EqOn ν (coe ∘ νA) p.vars := fun v hv ↦ by
          cases hnv : ν v with
          | coe a => simp [νA, hnv]
          | extra _ => exact (hex ⟨v, hv, hnv⟩).elim
        have heq_q : Set.EqOn ν (coe ∘ νA) q.vars := by rwa [← hreg]
        rw [Term.eval_congr_of_eqOn_vars heq_p, Term.eval_congr_of_eqOn_vars heq_q,
          eval_coe_comp νA htot p, eval_coe_comp νA htot q, hstrong νA]
      · have hA : IsEmpty A := not_nonempty_iff.mp hne
        have hp_empty : p.vars = ∅ := by
          ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
          cases hnv : ν v with
          | coe a => exact hA.elim a
          | extra _ => exact hex ⟨v, hv, hnv⟩
        rw [eval_eq_some_extra_of_isEmpty_of_vars_eq_empty hA ν htot hp_empty,
          eval_eq_some_extra_of_isEmpty_of_vars_eq_empty hA ν htot (hreg.symm.trans hp_empty)]

end Extension

end OnePointExt

end PartialSignature

end Papers.arxiv_2201_06046
