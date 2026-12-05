module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.Constructions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# First-Order BCK Terms, Equations, Isomorphisms, and Product Multiplicativity

This module formalizes the first-order equational language of (bounded) BCK-algebras, isomorphism
invariance of degree of satisfiability, and Lemma 3.1 from Section 3 of C. Matthew Evans,
*Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`), using standard Lean axioms:

- First-order BCK and bounded BCK terms and equations (`BCKTerm`, `BCKEq`, `BoundedBCKTerm`,
  `BoundedBCKEq`) and componentwise evaluation in binary and finite indexed direct products.
- Isomorphisms of (bounded) subtractive BCK-algebras (`BCKEquiv`, `BoundedBCKEquiv`) and
  isomorphism invariance of `satDeg` (`BCKEquiv.satDeg_eq`, `BoundedBCKEquiv.satDeg_eq`).
- Lemma 3.1 (`satDeg_prod`, `satDeg_bckEq_prod`, `satDeg_boundedBCKEq_prod`, `satDeg_pi`,
  `satDeg_bckEq_pi`, `satDeg_boundedBCKEq_pi`): multiplicativity of degree of satisfiability over
  finite direct products.

## Main declarations

- `Papers.arxiv_2209_13704.BCKTerm`, `Papers.arxiv_2209_13704.BCKEq`,
  `Papers.arxiv_2209_13704.BoundedBCKTerm`, `Papers.arxiv_2209_13704.BoundedBCKEq`:
  first-order terms and equations in the languages of (bounded) BCK-algebras.
- `Papers.arxiv_2209_13704.BCKEquiv`, `Papers.arxiv_2209_13704.BoundedBCKEquiv`: isomorphisms
  of (bounded) subtractive BCK-algebras and invariance of `satDeg`.
- `Papers.arxiv_2209_13704.satDeg_prod`, `Papers.arxiv_2209_13704.satDeg_bckEq_prod`,
  `Papers.arxiv_2209_13704.satDeg_boundedBCKEq_prod`, `Papers.arxiv_2209_13704.satDeg_pi`,
  `Papers.arxiv_2209_13704.satDeg_bckEq_pi`, `Papers.arxiv_2209_13704.satDeg_boundedBCKEq_pi`:
  Lemma 3.1 product multiplicativity.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:227-228`: `BCKTerm`, `BCKEq`, `BoundedBCKTerm`, `BoundedBCKEq`,
  `BCKEquiv`, `BoundedBCKEquiv`.
- `Sat_deg_for_BCK_algs.tex:229-242` (Lemma `\label{ds is mult}`): `satDeg_prod`,
  `satDeg_bckEq_prod`, `satDeg_boundedBCKEq_prod`, `satDeg_pi`, `satDeg_bckEq_pi`,
  `satDeg_boundedBCKEq_pi`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### Section 1: First-Order BCK Terms, Equations, and Isomorphisms -/

/-- First-order terms in $k$ variables in the language $(\cdot, 0)$ of BCK-algebras. -/
inductive BCKTerm (k : ℕ) : Type
  | var (i : Fin k) : BCKTerm k
  | zero : BCKTerm k
  | sub (t₁ t₂ : BCKTerm k) : BCKTerm k
  deriving DecidableEq

namespace BCKTerm

/-- Evaluation of a BCK term in a subtractive BCK-algebra under a valuation `v : Fin k → A`. -/
def eval {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] : BCKTerm k → (Fin k → A) → A
  | .var i, v => v i
  | .zero, _ => 0
  | .sub t₁ t₂, v => bckSub (t₁.eval v) (t₂.eval v)

@[simp]
theorem eval_var {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] (i : Fin k) (v : Fin k → A) :
    (BCKTerm.var i).eval v = v i := by rfl

@[simp]
theorem eval_zero {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] (v : Fin k → A) :
    (BCKTerm.zero : BCKTerm k).eval v = 0 := by rfl

@[simp]
theorem eval_sub {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] (t₁ t₂ : BCKTerm k)
    (v : Fin k → A) : (BCKTerm.sub t₁ t₂).eval v = bckSub (t₁.eval v) (t₂.eval v) := by rfl

/-- Evaluation of a BCK term in a binary direct product is componentwise. -/
theorem eval_prod {k : ℕ} {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (t : BCKTerm k) (v : Fin k → A × B) :
    t.eval v = (t.eval (Prod.fst ∘ v), t.eval (Prod.snd ∘ v)) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | sub _ _ ih₁ ih₂ => simp only [eval_sub, ih₁, ih₂]; rfl

/-- Evaluation of a BCK term in an indexed direct product is coordinatewise. -/
theorem eval_pi {k : ℕ} {ι : Type*} {A : ι → Type*} [∀ i, SubtractiveBCKAlgebra (A i)]
    (t : BCKTerm k) (v : Fin k → ∀ i, A i) (i : ι) :
    t.eval v i = t.eval (fun j ↦ v j i) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [eval_sub]
    change bckSub (t₁.eval v i) (t₂.eval v i) = bckSub _ _
    rw [ih₁, ih₂]

end BCKTerm

/-- A $k$-variable equation $t_1 = t_2$ in the language of BCK-algebras. -/
structure BCKEq (k : ℕ) : Type where
  /-- Left-hand side term. -/
  lhs : BCKTerm k
  /-- Right-hand side term. -/
  rhs : BCKTerm k
  deriving DecidableEq

namespace BCKEq

/-- Satisfaction of a BCK equation `e` at a tuple `v : Fin k → A`. -/
def holds {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] (e : BCKEq k) (v : Fin k → A) : Prop :=
  e.lhs.eval v = e.rhs.eval v

@[simp]
theorem holds_iff {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] (e : BCKEq k) (v : Fin k → A) :
    e.holds v ↔ e.lhs.eval v = e.rhs.eval v := by rfl

instance instDecidableHolds {k : ℕ} {A : Type*} [SubtractiveBCKAlgebra A] [DecidableEq A]
    (e : BCKEq k) (v : Fin k → A) : Decidable (e.holds v) :=
  inferInstanceAs (Decidable (e.lhs.eval v = e.rhs.eval v))

/-- A BCK equation holds in a binary direct product iff it holds in both factors. -/
theorem holds_prod_iff {k : ℕ} {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (e : BCKEq k) (v : Fin k → A × B) :
    e.holds v ↔ e.holds (Prod.fst ∘ v) ∧ e.holds (Prod.snd ∘ v) := by
  simp only [holds_iff, BCKTerm.eval_prod, Prod.mk.injEq]

/-- A BCK equation holds in an indexed direct product iff it holds in every coordinate. -/
theorem holds_pi_iff {k : ℕ} {ι : Type*} {A : ι → Type*} [∀ i, SubtractiveBCKAlgebra (A i)]
    (e : BCKEq k) (v : Fin k → ∀ i, A i) :
    e.holds v ↔ ∀ i : ι, e.holds (fun j ↦ v j i) := by
  simp only [holds_iff, funext_iff, BCKTerm.eval_pi]

end BCKEq

/-- First-order terms in $k$ variables in the language $(\cdot, 0, 1)$ of bounded BCK-algebras. -/
inductive BoundedBCKTerm (k : ℕ) : Type
  | var (i : Fin k) : BoundedBCKTerm k
  | zero : BoundedBCKTerm k
  | one : BoundedBCKTerm k
  | sub (t₁ t₂ : BoundedBCKTerm k) : BoundedBCKTerm k
  deriving DecidableEq

namespace BoundedBCKTerm

/-- Evaluation of a bounded BCK term in a bounded subtractive BCK-algebra. -/
def eval {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] :
    BoundedBCKTerm k → (Fin k → A) → A
  | .var i, v => v i
  | .zero, _ => 0
  | .one, _ => 1
  | .sub t₁ t₂, v => bckSub (t₁.eval v) (t₂.eval v)

@[simp]
theorem eval_var {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (i : Fin k)
    (v : Fin k → A) : (BoundedBCKTerm.var i).eval v = v i := by rfl

@[simp]
theorem eval_zero {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (v : Fin k → A) :
    (BoundedBCKTerm.zero : BoundedBCKTerm k).eval v = 0 := by rfl

@[simp]
theorem eval_one {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (v : Fin k → A) :
    (BoundedBCKTerm.one : BoundedBCKTerm k).eval v = 1 := by rfl

@[simp]
theorem eval_sub {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (t₁ t₂ : BoundedBCKTerm k)
    (v : Fin k → A) : (BoundedBCKTerm.sub t₁ t₂).eval v = bckSub (t₁.eval v) (t₂.eval v) := by rfl

/-- Derived negation term $\neg t := 1 \cdot t$. -/
def neg {k : ℕ} (t : BoundedBCKTerm k) : BoundedBCKTerm k := .sub .one t

/-- Derived meet term $t_1 \wedge t_2 := t_2 \cdot (t_2 \cdot t_1)$. -/
def meet {k : ℕ} (t₁ t₂ : BoundedBCKTerm k) : BoundedBCKTerm k := .sub t₂ (.sub t₂ t₁)

/-- Derived join term $t_1 \vee t_2 := \neg(\neg t_1 \wedge \neg t_2)$. -/
def join {k : ℕ} (t₁ t₂ : BoundedBCKTerm k) : BoundedBCKTerm k := neg (meet (neg t₁) (neg t₂))

@[simp]
theorem eval_neg {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (t : BoundedBCKTerm k)
    (v : Fin k → A) : (neg t).eval v = bckNeg (t.eval v) := by
  rw [neg, eval_sub, eval_one, bckNeg_def]

@[simp]
theorem eval_meet {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (t₁ t₂ : BoundedBCKTerm k)
    (v : Fin k → A) : (meet t₁ t₂).eval v = bckMeet (t₁.eval v) (t₂.eval v) := by
  rw [meet, eval_sub, eval_sub, bckMeet_def]

@[simp]
theorem eval_join {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (t₁ t₂ : BoundedBCKTerm k)
    (v : Fin k → A) : (join t₁ t₂).eval v = bckJoin (t₁.eval v) (t₂.eval v) := by
  rw [join, eval_neg, eval_meet, eval_neg, eval_neg, bckJoin_def]

/-- Inclusion of an unbounded BCK term into the language of bounded BCK-algebras. -/
def ofBCKTerm {k : ℕ} : BCKTerm k → BoundedBCKTerm k
  | .var i => .var i
  | .zero => .zero
  | .sub t₁ t₂ => .sub (ofBCKTerm t₁) (ofBCKTerm t₂)

@[simp]
theorem eval_ofBCKTerm {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (t : BCKTerm k)
    (v : Fin k → A) : (ofBCKTerm t).eval v = t.eval v := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | sub _ _ ih₁ ih₂ => simp [ofBCKTerm, ih₁, ih₂]

/-- Evaluation of a bounded BCK term in a binary direct product is componentwise. -/
theorem eval_prod {k : ℕ} {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (t : BoundedBCKTerm k) (v : Fin k → A × B) :
    t.eval v = (t.eval (Prod.fst ∘ v), t.eval (Prod.snd ∘ v)) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | sub _ _ ih₁ ih₂ => simp only [eval_sub, ih₁, ih₂]; rfl

/-- Evaluation of a bounded BCK term in an indexed direct product is coordinatewise. -/
theorem eval_pi {k : ℕ} {ι : Type*} {A : ι → Type*} [∀ i, BoundedSubtractiveBCKAlgebra (A i)]
    (t : BoundedBCKTerm k) (v : Fin k → ∀ i, A i) (i : ι) :
    t.eval v i = t.eval (fun j ↦ v j i) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [eval_sub]
    change bckSub (t₁.eval v i) (t₂.eval v i) = bckSub _ _
    rw [ih₁, ih₂]

end BoundedBCKTerm

/-- A $k$-variable equation $t_1 = t_2$ in the language of bounded BCK-algebras. -/
structure BoundedBCKEq (k : ℕ) : Type where
  /-- Left-hand side term. -/
  lhs : BoundedBCKTerm k
  /-- Right-hand side term. -/
  rhs : BoundedBCKTerm k
  deriving DecidableEq

namespace BoundedBCKEq

/-- Satisfaction of a bounded BCK equation `e` at a tuple `v : Fin k → A`. -/
def holds {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (e : BoundedBCKEq k)
    (v : Fin k → A) : Prop :=
  e.lhs.eval v = e.rhs.eval v

@[simp]
theorem holds_iff {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (e : BoundedBCKEq k)
    (v : Fin k → A) : e.holds v ↔ e.lhs.eval v = e.rhs.eval v := by rfl

instance instDecidableHolds {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] [DecidableEq A]
    (e : BoundedBCKEq k) (v : Fin k → A) : Decidable (e.holds v) :=
  inferInstanceAs (Decidable (e.lhs.eval v = e.rhs.eval v))

/-- Inclusion of an unbounded BCK equation into the language of bounded BCK-algebras. -/
def ofBCKEq {k : ℕ} (e : BCKEq k) : BoundedBCKEq k :=
  ⟨.ofBCKTerm e.lhs, .ofBCKTerm e.rhs⟩

/-- Satisfaction of `ofBCKEq e` agrees with satisfaction of `e`. -/
theorem holds_ofBCKEq {k : ℕ} {A : Type*} [BoundedSubtractiveBCKAlgebra A] (e : BCKEq k)
    (v : Fin k → A) : (ofBCKEq e).holds v ↔ e.holds v := by
  simp [ofBCKEq]

/-- A bounded BCK equation holds in a binary direct product iff it holds in both factors. -/
theorem holds_prod_iff {k : ℕ} {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (e : BoundedBCKEq k) (v : Fin k → A × B) :
    e.holds v ↔ e.holds (Prod.fst ∘ v) ∧ e.holds (Prod.snd ∘ v) := by
  simp only [holds_iff, BoundedBCKTerm.eval_prod, Prod.mk.injEq]

/-- A bounded BCK equation holds in an indexed direct product iff it holds in every coordinate. -/
theorem holds_pi_iff {k : ℕ} {ι : Type*} {A : ι → Type*}
    [∀ i, BoundedSubtractiveBCKAlgebra (A i)] (e : BoundedBCKEq k) (v : Fin k → ∀ i, A i) :
    e.holds v ↔ ∀ i : ι, e.holds (fun j ↦ v j i) := by
  simp only [holds_iff, funext_iff, BoundedBCKTerm.eval_pi]

end BoundedBCKEq

/-- Equivalent predicates have equal degrees of satisfiability. -/
theorem satDeg_congr {k : ℕ} {M : Type*} [Fintype M] {φ ψ : (Fin k → M) → Prop}
    [DecidablePred φ] [DecidablePred ψ] (h : ∀ v, φ v ↔ ψ v) :
    satDeg M φ = satDeg M ψ := by
  rw [satDeg_def, satDeg_def]
  have hset : satSet M φ = satSet M ψ := by ext v; simp [h v]
  rw [hset]

/-- An isomorphism of subtractive BCK-algebras. -/
structure BCKEquiv (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    extends A ≃ B where
  /-- Preservation of $0$. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of BCK subtraction. -/
  map_bckSub' (x y : A) : toFun (bckSub x y) = bckSub (toFun x) (toFun y)

namespace BCKEquiv

/-- Identity BCK isomorphism. -/
def refl (A : Type*) [SubtractiveBCKAlgebra A] : BCKEquiv A A where
  toEquiv := Equiv.refl A
  map_zero' := rfl
  map_bckSub' _ _ := rfl

section Operations

variable {A B C : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
  [SubtractiveBCKAlgebra C]

instance instFunLike : FunLike (BCKEquiv A B) A B where
  coe f := f.toEquiv
  coe_injective f g h := by
    cases f; cases g
    congr
    exact Equiv.coe_fn_injective h

@[simp]
theorem coe_toEquiv (f : BCKEquiv A B) : (f.toEquiv : A → B) = f := by rfl

@[simp]
theorem map_zero (f : BCKEquiv A B) : f 0 = 0 := f.map_zero'

@[simp]
theorem map_bckSub (f : BCKEquiv A B) (x y : A) : f (bckSub x y) = bckSub (f x) (f y) :=
  f.map_bckSub' x y

/-- Inverse of a BCK isomorphism. -/
def symm (f : BCKEquiv A B) : BCKEquiv B A where
  toEquiv := f.toEquiv.symm
  map_zero' := by
    apply f.toEquiv.injective
    change f (f.toEquiv.symm 0) = f 0
    rw [f.map_zero, ← coe_toEquiv, f.toEquiv.apply_symm_apply]
  map_bckSub' x y := by
    apply f.toEquiv.injective
    change f (f.toEquiv.symm (bckSub x y)) = f (bckSub (f.toEquiv.symm x) (f.toEquiv.symm y))
    rw [f.map_bckSub, ← coe_toEquiv, f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply,
      f.toEquiv.apply_symm_apply]

/-- Composition of BCK isomorphisms. -/
def trans (f : BCKEquiv A B) (g : BCKEquiv B C) : BCKEquiv A C where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_zero' := by change g (f 0) = 0; rw [f.map_zero, g.map_zero]
  map_bckSub' x y := by change g (f (bckSub x y)) = bckSub (g (f x)) (g (f y)); simp

@[simp]
theorem apply_symm_apply (f : BCKEquiv A B) (y : B) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (f : BCKEquiv A B) (x : A) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

theorem injective (f : BCKEquiv A B) : Function.Injective f := f.toEquiv.injective

/-- A BCK isomorphism preserves and reflects the BCK partial order. -/
theorem map_le_iff (f : BCKEquiv A B) (x y : A) : f x ≤ f y ↔ x ≤ y := by
  rw [le_iff_bckSub_eq_zero, le_iff_bckSub_eq_zero, ← f.map_bckSub, ← f.map_zero]
  exact f.injective.eq_iff

/-- A BCK isomorphism commutes with term evaluation. -/
theorem eval_bckTerm {k : ℕ} (f : BCKEquiv A B) (t : BCKTerm k) (v : Fin k → A) :
    f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl
  | zero => exact f.map_zero
  | sub _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A BCK isomorphism preserves satisfaction of BCK equations. -/
theorem holds_bckEq_iff {k : ℕ} (f : BCKEquiv A B) (e : BCKEq k) (v : Fin k → A) :
    e.holds (f ∘ v) ↔ e.holds v := by
  simp only [BCKEq.holds_iff, ← f.eval_bckTerm]
  exact f.injective.eq_iff

/-- Isomorphic finite BCK-algebras have equal degrees of satisfiability for any `BCKEq`. -/
theorem satDeg_eq {k : ℕ} [Fintype A] [Fintype B] (f : BCKEquiv A B) (e : BCKEq k)
    [DecidablePred fun v : Fin k → A ↦ e.holds v]
    [DecidablePred fun v : Fin k → B ↦ e.holds v] :
    satDeg A (fun v ↦ e.holds v) = satDeg B (fun v ↦ e.holds v) := by
  rw [satDeg_def, satDeg_def, Fintype.card_congr f.toEquiv]
  congr 1; norm_cast
  refine Finset.card_bij (fun v _ ↦ (f ∘ v)) ?_ ?_ ?_
  · intro v hv; rw [mem_satSet] at hv ⊢; exact (f.holds_bckEq_iff e v).mpr hv
  · intro v₁ _ v₂ _ h; funext i; exact f.injective (congrFun h i)
  · intro w hw
    refine ⟨f.symm ∘ w, ?_, funext fun i ↦ f.apply_symm_apply (w i)⟩
    rw [mem_satSet] at hw ⊢
    have heq : f ∘ (f.symm ∘ w) = w := funext fun i ↦ f.apply_symm_apply (w i)
    exact (f.holds_bckEq_iff e (f.symm ∘ w)).mp (heq.symm ▸ hw)

end Operations

/-- Any BCK isomorphism between bounded BCK-algebras automatically preserves $1$. -/
@[simp]
theorem map_one {X Y : Type*} [BoundedSubtractiveBCKAlgebra X] [BoundedSubtractiveBCKAlgebra Y]
    (f : BCKEquiv X Y) : f 1 = 1 := by
  apply SubtractiveBCKAlgebra.le_antisymm (le_one (f 1))
  have h2 := (f.map_le_iff (f.symm 1) 1).mpr (le_one _)
  rwa [f.apply_symm_apply] at h2

end BCKEquiv

/-- An isomorphism of bounded subtractive BCK-algebras. -/
structure BoundedBCKEquiv (A B : Type*) [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] extends BCKEquiv A B where
  /-- Preservation of $1$. -/
  map_one' : toFun 1 = 1

/-- Promote a `BCKEquiv` between bounded BCK-algebras to a `BoundedBCKEquiv`. -/
def BCKEquiv.toBoundedBCKEquiv {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (f : BCKEquiv A B) : BoundedBCKEquiv A B where
  toBCKEquiv := f
  map_one' := f.map_one

namespace BoundedBCKEquiv

/-- Identity bounded BCK isomorphism. -/
def refl (A : Type*) [BoundedSubtractiveBCKAlgebra A] : BoundedBCKEquiv A A :=
  (BCKEquiv.refl A).toBoundedBCKEquiv

section Operations

variable {A B C : Type*} [BoundedSubtractiveBCKAlgebra A] [BoundedSubtractiveBCKAlgebra B]
  [BoundedSubtractiveBCKAlgebra C]

instance instFunLike : FunLike (BoundedBCKEquiv A B) A B where
  coe f := f.toBCKEquiv
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toBCKEquiv (f : BoundedBCKEquiv A B) : (f.toBCKEquiv : A → B) = f := by rfl

@[simp]
theorem map_zero (f : BoundedBCKEquiv A B) : f 0 = 0 := f.toBCKEquiv.map_zero

@[simp]
theorem map_one (f : BoundedBCKEquiv A B) : f 1 = 1 := f.map_one'

@[simp]
theorem map_bckSub (f : BoundedBCKEquiv A B) (x y : A) :
    f (bckSub x y) = bckSub (f x) (f y) := f.toBCKEquiv.map_bckSub x y

/-- Inverse of a bounded BCK isomorphism. -/
def symm (f : BoundedBCKEquiv A B) : BoundedBCKEquiv B A :=
  f.toBCKEquiv.symm.toBoundedBCKEquiv

/-- Composition of bounded BCK isomorphisms. -/
def trans (f : BoundedBCKEquiv A B) (g : BoundedBCKEquiv B C) : BoundedBCKEquiv A C :=
  (f.toBCKEquiv.trans g.toBCKEquiv).toBoundedBCKEquiv

@[simp]
theorem apply_symm_apply (f : BoundedBCKEquiv A B) (y : B) : f (f.symm y) = y :=
  f.toBCKEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (f : BoundedBCKEquiv A B) (x : A) : f.symm (f x) = x :=
  f.toBCKEquiv.symm_apply_apply x

theorem injective (f : BoundedBCKEquiv A B) : Function.Injective f := f.toBCKEquiv.injective

/-- A bounded BCK isomorphism commutes with bounded term evaluation. -/
theorem eval_boundedBCKTerm {k : ℕ} (f : BoundedBCKEquiv A B) (t : BoundedBCKTerm k)
    (v : Fin k → A) : f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl
  | zero => exact f.map_zero
  | one => exact f.map_one
  | sub _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A bounded BCK isomorphism preserves satisfaction of bounded BCK equations. -/
theorem holds_boundedBCKEq_iff {k : ℕ} (f : BoundedBCKEquiv A B) (e : BoundedBCKEq k)
    (v : Fin k → A) : e.holds (f ∘ v) ↔ e.holds v := by
  simp only [BoundedBCKEq.holds_iff, ← f.eval_boundedBCKTerm]
  exact f.injective.eq_iff

/-- Isomorphic finite bounded BCK-algebras have equal degrees of satisfiability for any
`BoundedBCKEq`. -/
theorem satDeg_eq {k : ℕ} [Fintype A] [Fintype B] (f : BoundedBCKEquiv A B) (e : BoundedBCKEq k)
    [DecidablePred fun v : Fin k → A ↦ e.holds v]
    [DecidablePred fun v : Fin k → B ↦ e.holds v] :
    satDeg A (fun v ↦ e.holds v) = satDeg B (fun v ↦ e.holds v) := by
  rw [satDeg_def, satDeg_def, Fintype.card_congr f.toEquiv]
  congr 1; norm_cast
  refine Finset.card_bij (fun v _ ↦ (f ∘ v)) ?_ ?_ ?_
  · intro v hv; rw [mem_satSet] at hv ⊢; exact (f.holds_boundedBCKEq_iff e v).mpr hv
  · intro v₁ _ v₂ _ h; funext i; exact f.injective (congrFun h i)
  · intro w hw
    refine ⟨f.symm ∘ w, ?_, funext fun i ↦ f.apply_symm_apply (w i)⟩
    rw [mem_satSet] at hw ⊢
    have heq : f ∘ (f.symm ∘ w) = w := funext fun i ↦ f.apply_symm_apply (w i)
    exact (f.holds_boundedBCKEq_iff e (f.symm ∘ w)).mp (heq.symm ▸ hw)

end Operations

/-- Product of two bounded BCK isomorphisms. -/
def prodCongr {A₁ A₂ B₁ B₂ : Type*} [BoundedSubtractiveBCKAlgebra A₁]
    [BoundedSubtractiveBCKAlgebra A₂] [BoundedSubtractiveBCKAlgebra B₁]
    [BoundedSubtractiveBCKAlgebra B₂]
    (f : BoundedBCKEquiv A₁ B₁) (g : BoundedBCKEquiv A₂ B₂) :
    BoundedBCKEquiv (A₁ × A₂) (B₁ × B₂) where
  toEquiv := Equiv.prodCongr f.toEquiv g.toEquiv
  map_zero' := Prod.ext f.map_zero g.map_zero
  map_bckSub' p q := Prod.ext (f.map_bckSub p.1 q.1) (g.map_bckSub p.2 q.2)
  map_one' := Prod.ext f.map_one g.map_one

end BoundedBCKEquiv

/-! ### Section 2: Lemma 3.1 — Product Multiplicativity of `satDeg` -/

/-- Lemma 3.1 (general form): if a $k$-ary predicate on $A \times B$ splits componentwise, then
$\mathrm{ds}(\varphi_{A \times B}, A \times B) = \mathrm{ds}(\varphi_A, A) \cdot
\mathrm{ds}(\varphi_B, B)$. -/
theorem satDeg_prod {k : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (φA : (Fin k → A) → Prop) (φB : (Fin k → B) → Prop) (φAB : (Fin k → A × B) → Prop)
    [DecidablePred φA] [DecidablePred φB] [DecidablePred φAB]
    (hsplit : ∀ v : Fin k → A × B, φAB v ↔ φA (Prod.fst ∘ v) ∧ φB (Prod.snd ∘ v)) :
    satDeg (A × B) φAB = satDeg A φA * satDeg B φB := by
  rw [satDeg_def, satDeg_def, satDeg_def]
  have hcard : (satSet (A × B) φAB).card = (satSet A φA).card * (satSet B φB).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun v _ ↦ (Prod.fst ∘ v, Prod.snd ∘ v)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_product, mem_satSet, mem_satSet]
      rw [mem_satSet, hsplit] at hv
      exact hv
    · intro v₁ _ v₂ _ h
      rw [Prod.mk.injEq] at h
      funext i; exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)
    · rintro ⟨va, vb⟩ hmem
      rw [Finset.mem_product, mem_satSet, mem_satSet] at hmem
      refine ⟨fun i ↦ (va i, vb i), ?_, rfl⟩
      rw [mem_satSet, hsplit]; exact hmem
  rw [hcard, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

/-- Lemma 3.1 for unbounded BCK equations on binary direct products. -/
theorem satDeg_bckEq_prod {k : ℕ} {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] (e : BCKEq k)
    [DecidablePred fun v : Fin k → A ↦ e.holds v]
    [DecidablePred fun v : Fin k → B ↦ e.holds v]
    [DecidablePred fun v : Fin k → A × B ↦ e.holds v] :
    satDeg (A × B) (fun v ↦ e.holds v) =
      satDeg A (fun v ↦ e.holds v) * satDeg B (fun v ↦ e.holds v) :=
  satDeg_prod _ _ _ (fun v ↦ e.holds_prod_iff v)

/-- Lemma 3.1 for bounded BCK equations on binary direct products. -/
theorem satDeg_boundedBCKEq_prod {k : ℕ} {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] [Fintype A] [Fintype B] (e : BoundedBCKEq k)
    [DecidablePred fun v : Fin k → A ↦ e.holds v]
    [DecidablePred fun v : Fin k → B ↦ e.holds v]
    [DecidablePred fun v : Fin k → A × B ↦ e.holds v] :
    satDeg (A × B) (fun v ↦ e.holds v) =
      satDeg A (fun v ↦ e.holds v) * satDeg B (fun v ↦ e.holds v) :=
  satDeg_prod _ _ _ (fun v ↦ e.holds_prod_iff v)

private lemma rat_cast_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∏ i ∈ s, f i : ℕ) : ℚ) = ∏ i ∈ s, (f i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, ih]

/-- Finite indexed product version of Lemma 3.1 for coordinatewise predicates. -/
theorem satDeg_pi {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (φ : ∀ i, (Fin k → A i) → Prop)
    (φPi : (Fin k → ∀ i, A i) → Prop) [∀ i, DecidablePred (φ i)] [DecidablePred φPi]
    (hsplit : ∀ v : Fin k → ∀ i, A i, φPi v ↔ ∀ i : ι, φ i (fun j ↦ v j i)) :
    satDeg (∀ i, A i) φPi = ∏ i : ι, satDeg (A i) (φ i) := by
  simp only [satDeg_def, Finset.prod_div_distrib]
  have hcard : (satSet (∀ i, A i) φPi).card = ∏ i : ι, (satSet (A i) (φ i)).card := by
    rw [← Fintype.card_piFinset]
    refine Finset.card_bij (fun v _ i j ↦ v j i) ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset]; rw [mem_satSet, hsplit] at hv
      intro i; rw [mem_satSet]; exact hv i
    · intro v₁ _ v₂ _ h; funext j i; exact congrFun (congrFun h i) j
    · intro w hw
      rw [Fintype.mem_piFinset] at hw
      refine ⟨fun j i ↦ w i j, ?_, rfl⟩
      rw [mem_satSet, hsplit]
      intro i; simpa [mem_satSet] using hw i
  rw [hcard, Fintype.card_pi, rat_cast_prod, rat_cast_prod, Finset.prod_pow]

/-- Finite indexed product version of Lemma 3.1 for unbounded BCK equations. -/
theorem satDeg_bckEq_pi {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, SubtractiveBCKAlgebra (A i)] [∀ i, Fintype (A i)] (e : BCKEq k)
    [∀ i, DecidablePred fun v : Fin k → A i ↦ e.holds v]
    [DecidablePred fun v : Fin k → ∀ i, A i ↦ e.holds v] :
    satDeg (∀ i, A i) (fun v ↦ e.holds v) = ∏ i : ι, satDeg (A i) (fun v ↦ e.holds v) :=
  satDeg_pi _ _ (fun v ↦ e.holds_pi_iff v)

/-- Finite indexed product version of Lemma 3.1 for bounded BCK equations. -/
theorem satDeg_boundedBCKEq_pi {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, BoundedSubtractiveBCKAlgebra (A i)] [∀ i, Fintype (A i)] (e : BoundedBCKEq k)
    [∀ i, DecidablePred fun v : Fin k → A i ↦ e.holds v]
    [DecidablePred fun v : Fin k → ∀ i, A i ↦ e.holds v] :
    satDeg (∀ i, A i) (fun v ↦ e.holds v) = ∏ i : ι, satDeg (A i) (fun v ↦ e.holds v) :=
  satDeg_pi _ _ (fun v ↦ e.holds_pi_iff v)

end Papers.arxiv_2209_13704
