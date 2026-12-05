module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.CombinatoryLogic.PartialCombinatoryAlgebra
public import Mathlib.Data.Fin.VecNotation

/-!
# Combinatory Completeness Toolkit for Partial Combinatory Algebras

This module builds standard combinatory-algebra primitives on top of
`Cslib.PartialCombinatoryAlgebra` (`CslibFrontier`), used by the realizability and synthetic
domain theory models in Section 4 of `arXiv:2210.00758`:

- Basic partial-application helpers (`ap_some_left`, `mem_ap_iff`, `ap_eq_app_get`, `ap_eq_of_mem`,
  `mem_ap_of_mem`).
- Constant combinator `const`, composition combinator `comp`, and pairing/projections
  `pair`, `fst`, `snd`.
- One-, two-, and three-variable closed abstraction constructors `lam₁`, `lam₂`, `lam₃`.
- Call-by-value fixed-point combinator (`fix`, `fixVal`) and Kleene's diagonal fixed-point
  lemma (`exists_diag_fixed_point`).
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra

universe u

namespace PCA

variable {A : Type u} (P : PartialCombinatoryAlgebra A)

/-! ### Basic application helpers -/

/-- Monotonicity/reduction of `ap` when the left argument is `Part.some`. -/
@[simp]
public theorem ap_some_left (a : A) (y : Part A) :
    ap P.app (Part.some a) y = y.bind (P.app a) := by
  simp only [ap, Part.bind_some]

/-- Membership characterization for `ap P.app x y`. -/
public theorem mem_ap_iff {x y : Part A} {c : A} :
    c ∈ ap P.app x y ↔ ∃ a b : A, a ∈ x ∧ b ∈ y ∧ c ∈ P.app a b := by
  simp only [ap, Part.mem_bind_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hc⟩
    exact ⟨a, b, ha, hb, hc⟩
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨a, ha, b, hb, hc⟩

/-- Applying a defined `x : Part A` to a defined `y : Part A`. -/
public theorem ap_eq_app_get {x y : Part A} (hx : x.Dom) (hy : y.Dom) :
    ap P.app x y = P.app (x.get hx) (y.get hy) := by
  conv_lhs => rw [← Part.some_get hx, ← Part.some_get hy, ap_some_some]

/-- If `a ∈ x` and `b ∈ y`, then `ap P.app x y = P.app a b`. -/
public theorem ap_eq_of_mem {x y : Part A} {a b : A} (ha : a ∈ x) (hb : b ∈ y) :
    ap P.app x y = P.app a b := by
  rw [Part.eq_some_iff.mpr ha, Part.eq_some_iff.mpr hb, ap_some_some]

/-- Forward introduction rule for membership in `ap P.app x y`. -/
public theorem mem_ap_of_mem {x y : Part A} {a b c : A}
    (ha : a ∈ x) (hb : b ∈ y) (hc : c ∈ P.app a b) : c ∈ ap P.app x y := by
  rw [ap_eq_of_mem P ha hb]
  exact hc

/-! ### Multi-variable closed abstractions -/

/-- Closed 1-argument abstraction `λ x. t(x)` for `t : Term A 1`. -/
public noncomputable def lam₁ (t : Term A 1) : A :=
  (P.eval (P.abs t) ![]).get (P.dom_eval_abs t ![])

/-- Evaluation of `lam₁ t` on an argument `a`. -/
public theorem app_lam₁ (t : Term A 1) (a : A) :
    P.app (lam₁ P t) a = P.eval t ![a] := by
  rw [lam₁, app_get_eq_ap P.app, P.ap_eval_abs]
  congr 1
  funext j
  match j with
  | ⟨0, _⟩ => rfl

/-- Closed 2-argument abstraction `λ x y. t(x, y)` for `t : Term A 2`. -/
public noncomputable def lam₂ (t : Term A 2) : A :=
  (P.eval (P.abs (P.abs t)) ![]).get (P.dom_eval_abs (P.abs t) ![])

/-- `lam₂ t` applied to a first argument `a` is always defined. -/
public theorem dom_app_lam₂ (t : Term A 2) (a : A) :
    (P.app (lam₂ P t) a).Dom := by
  rw [lam₂, app_get_eq_ap P.app, P.ap_eval_abs]
  exact P.dom_eval_abs t (Fin.snoc ![] a)

/-- Curried value `(lam₂ t) ⬝ a`. -/
public noncomputable def lam₂App (t : Term A 2) (a : A) : A :=
  (P.app (lam₂ P t) a).get (dom_app_lam₂ P t a)

/-- `P.app (lam₂ t) a = Part.some (lam₂App t a)`. -/
public theorem app_lam₂_eq_some (t : Term A 2) (a : A) :
    P.app (lam₂ P t) a = Part.some (lam₂App P t a) :=
  (Part.some_get (dom_app_lam₂ P t a)).symm

/-- Applying `lam₂ t` to `a` and then `b` evaluates `t` at `![a, b]`. -/
public theorem app_lam₂App (t : Term A 2) (a b : A) :
    P.app (lam₂App P t a) b = P.eval t ![a, b] := by
  rw [lam₂App, app_get_eq_ap P.app, lam₂, app_get_eq_ap P.app, P.ap_eval_abs, P.ap_eval_abs]
  congr 1
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Closed 3-argument abstraction `λ x y z. t(x, y, z)` for `t : Term A 3`. -/
public noncomputable def lam₃ (t : Term A 3) : A :=
  (P.eval (P.abs (P.abs (P.abs t))) ![]).get (P.dom_eval_abs (P.abs (P.abs t)) ![])

/-- `lam₃ t` applied to `a` is always defined. -/
public theorem dom_app_lam₃ (t : Term A 3) (a : A) :
    (P.app (lam₃ P t) a).Dom := by
  rw [lam₃, app_get_eq_ap P.app, P.ap_eval_abs]
  exact P.dom_eval_abs (P.abs t) (Fin.snoc ![] a)

/-- `lam₃ t` applied to `a` and `b` is always defined. -/
public theorem dom_app_lam₃₂ (t : Term A 3) (a b : A) :
    (ap P.app (P.app (lam₃ P t) a) (Part.some b)).Dom := by
  rw [lam₃, app_get_eq_ap P.app, P.ap_eval_abs, P.ap_eval_abs]
  exact P.dom_eval_abs t (Fin.snoc (Fin.snoc ![] a) b)

/-- Applying `lam₃ t` to `a`, `b`, `c` evaluates `t` at `![a, b, c]`. -/
public theorem ap_lam₃ (t : Term A 3) (a b c : A) :
    ap P.app (ap P.app (P.app (lam₃ P t) a) (Part.some b)) (Part.some c) =
      P.eval t ![a, b, c] := by
  rw [lam₃, app_get_eq_ap P.app, P.ap_eval_abs, P.ap_eval_abs, P.ap_eval_abs]
  congr 1
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Closed 4-argument abstraction `λ x y z w. t(x, y, z, w)` for `t : Term A 4`. -/
public noncomputable def lam₄ (t : Term A 4) : A :=
  (P.eval (P.abs (P.abs (P.abs (P.abs t)))) ![]).get
    (P.dom_eval_abs (P.abs (P.abs (P.abs t))) ![])

/-- `lam₄ t` applied to `a`, `b`, `c` is always defined. -/
public theorem dom_app_lam₄₃ (t : Term A 4) (a b c : A) :
    (ap P.app (ap P.app (P.app (lam₄ P t) a) (Part.some b)) (Part.some c)).Dom := by
  rw [lam₄, app_get_eq_ap P.app, P.ap_eval_abs, P.ap_eval_abs, P.ap_eval_abs]
  exact P.dom_eval_abs t (Fin.snoc (Fin.snoc (Fin.snoc ![] a) b) c)

/-- Applying `lam₄ t` to `a`, `b`, `c`, `d` evaluates `t` at `![a, b, c, d]`. -/
public theorem ap_lam₄ (t : Term A 4) (a b c d : A) :
    ap P.app (ap P.app (ap P.app (P.app (lam₄ P t) a) (Part.some b)) (Part.some c))
      (Part.some d) = P.eval t ![a, b, c, d] := by
  rw [lam₄, app_get_eq_ap P.app, P.ap_eval_abs, P.ap_eval_abs, P.ap_eval_abs, P.ap_eval_abs]
  congr 1
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-! ### Standard Combinators: Constant, Composition, Pairing, Projections -/

/-- The constant-function combinator `const a := k ⬝ a`. -/
public noncomputable def const (a : A) : A :=
  (P.app P.k a).get (P.dom_app_k a)

/-- `const a ⬝ b = a`. -/
@[simp]
public theorem app_const (a b : A) : P.app (const P a) b = Part.some a := by
  rw [const, app_get_eq_ap P.app, P.ap_ap_k]

/-- Composition combinator `comp f g := λ x. f ⬝ (g ⬝ x)`. -/
public noncomputable def comp (f g : A) : A :=
  lam₁ P (.app (.const f) (.app (.const g) (.var 0)))

/-- `comp f g ⬝ x = f ⬝ (g ⬝ x)`. -/
public theorem app_comp (f g x : A) :
    P.app (comp P f g) x = ap P.app (Part.some f) (P.app g x) := by
  rw [comp, app_lam₁]
  simp only [eval, Matrix.cons_val_zero, ap_some_some]

/-- Curried composition combinator `compComb := λ f g x. f ⬝ (g ⬝ x)`. -/
public noncomputable def compComb : A :=
  lam₃ P (.app (.var 0) (.app (.var 1) (.var 2)))

/-- `compComb ⬝ f ⬝ g` is always defined. -/
public theorem dom_ap_compComb (f g : A) :
    (ap P.app (P.app (compComb P) f) (Part.some g)).Dom := by
  simpa only [compComb] using dom_app_lam₃₂ P _ f g

/-- Value `compVal f g := compComb ⬝ f ⬝ g`. -/
public noncomputable def compVal (f g : A) : A :=
  (ap P.app (P.app (compComb P) f) (Part.some g)).get (dom_ap_compComb P f g)

/-- `compComb ⬝ f ⬝ g = Part.some (compVal f g)`. -/
public theorem ap_compComb (f g : A) :
    ap P.app (P.app (compComb P) f) (Part.some g) = Part.some (compVal P f g) :=
  (Part.some_get (dom_ap_compComb P f g)).symm

/-- `compVal f g ⬝ x = f ⬝ (g ⬝ x)`. -/
public theorem app_compVal (f g x : A) :
    P.app (compVal P f g) x = ap P.app (Part.some f) (P.app g x) := by
  rw [compVal, app_get_eq_ap P.app, compComb, ap_lam₃]
  simp only [eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ap_some_some]

/-- `compComb ⬝ f ⬝ g` equals `Part.some (compVal f g)` as a `mem` statement. -/
public theorem mem_ap_compComb (f g : A) {x y : Part A} (hf : f ∈ x) (hg : g ∈ y) :
    compVal P f g ∈ ap P.app (ap P.app (Part.some (compComb P)) x) y := by
  rw [ap_eq_of_mem P (Part.mem_some _) hf, Part.eq_some_iff.mpr hg, ap_compComb]
  exact Part.mem_some _

/-- Curried pairing combinator `pairComb := λ x y f. f ⬝ x ⬝ y`. -/
public noncomputable def pairComb : A :=
  lam₃ P (.app (.app (.var 2) (.var 0)) (.var 1))

/-- Pairing operation `pair a b := pairComb ⬝ a ⬝ b` (always defined). -/
public noncomputable def pair (a b : A) : A :=
  (ap P.app (P.app (pairComb P) a) (Part.some b)).get
    (by simpa only [pairComb] using dom_app_lam₃₂ P _ a b)

/-- `pairComb ⬝ a ⬝ b = Part.some (pair a b)`. -/
public theorem ap_pairComb (a b : A) :
    ap P.app (P.app (pairComb P) a) (Part.some b) = Part.some (pair P a b) :=
  (Part.some_get (by simpa only [pairComb] using dom_app_lam₃₂ P _ a b)).symm

/-- `pairComb ⬝ a ⬝ b` equals `Part.some (pair a b)` as a `mem` statement. -/
public theorem mem_ap_pairComb (a b : A) {x y : Part A} (ha : a ∈ x) (hb : b ∈ y) :
    pair P a b ∈ ap P.app (ap P.app (Part.some (pairComb P)) x) y := by
  rw [ap_eq_of_mem P (Part.mem_some _) ha, Part.eq_some_iff.mpr hb, ap_pairComb]
  exact Part.mem_some _

/-- `pair a b ⬝ f = f ⬝ a ⬝ b`. -/
public theorem app_pair (a b f : A) :
    P.app (pair P a b) f = ap P.app (P.app f a) (Part.some b) := by
  rw [pair, app_get_eq_ap P.app, pairComb, ap_lam₃]
  simp only [eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ap_some_some]

/-- First projection combinator `fst := λ p. p ⬝ k`. -/
public noncomputable def fst : A :=
  lam₁ P (.app (.var 0) (.const P.k))

/-- Second projection combinator `snd := λ p. p ⬝ (const i)`. -/
public noncomputable def snd : A :=
  lam₁ P (.app (.var 0) (.const (const P P.i)))

/-- `fst ⬝ (pair a b) = Part.some a`. -/
@[simp]
public theorem app_fst_pair (a b : A) :
    P.app (fst P) (pair P a b) = Part.some a := by
  rw [fst, app_lam₁]
  simp only [eval, Matrix.cons_val_zero, ap_some_some, app_pair, P.ap_ap_k]

/-- `snd ⬝ (pair a b) = Part.some b`. -/
@[simp]
public theorem app_snd_pair (a b : A) :
    P.app (snd P) (pair P a b) = Part.some b := by
  rw [snd, app_lam₁]
  simp only [eval, Matrix.cons_val_zero, ap_some_some, app_pair, app_const, ap_some_some, P.app_i]

/-! ### Call-by-Value Fixed-Point Combinator and Diagonal Lemma -/

/-- Auxiliary self-application helper for the call-by-value `Z`-combinator:
`zStep f := λ x y. (f ⬝ (x ⬝ x)) ⬝ y`. -/
private noncomputable def zStep (f : A) : A :=
  lam₂ P (.app (.app (.const f) (.app (.var 0) (.var 0))) (.var 1))

/-- Call-by-value fixed point `fixVal f := zStep f ⬝ zStep f` (always defined). -/
public noncomputable def fixVal (f : A) : A :=
  lam₂App P (.app (.app (.const f) (.app (.var 0) (.var 0))) (.var 1)) (zStep P f)

/-- Fixed-point equation: `fixVal f ⬝ a = (f ⬝ fixVal f) ⬝ a`. -/
public theorem app_fixVal (f a : A) :
    P.app (fixVal P f) a = ap P.app (P.app f (fixVal P f)) (Part.some a) := by
  have hzz : P.app (zStep P f) (zStep P f) = Part.some (fixVal P f) :=
    app_lam₂_eq_some P _ (zStep P f)
  rw [fixVal, app_lam₂App]
  simp only [eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some, hzz]
  rfl

/-- **Kleene Diagonal Fixed-Point Lemma**: for every `e : A`, there exists `c : A` such that
`c ⬝ a = (e ⬝ c) ⬝ a` for all `a : A`. -/
public theorem exists_diag_fixed_point (e : A) :
    ∃ c : A, ∀ a : A, P.app c a = ap P.app (P.app e c) (Part.some a) :=
  ⟨fixVal P e, app_fixVal P e⟩

end PCA

end Papers.arxiv_2210_00758
