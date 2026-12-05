module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Kadantsev, Aleksandra Shutova, "On
   Schreier varieties of racks", arXiv:2210.04274 (arXiv:2210.04274v1),
   https://arxiv.org/abs/2210.04274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.Group

/-!
# Right-Action Racks, Associated Groups, and Fenn–Rourke Free Racks

Foundational rack and quandle conventions, integer self-powers $r^n$ and left-associated signed word
evaluation, the right-conjugation quandle and associated-group adjunction $\mathrm{Adconj} \dashv
\mathrm{Conj}$, and the Fenn–Rourke free rack $\mathrm{FR}(X) = X \times F(X)$ from Georgii
Kadantsev and Aleksandra Shutova, *On Schreier varieties of racks* (`arXiv:2210.04274v1`),
formalized under standard Lean axioms.

## Main declarations
- `rightAct`, `rightInvAct`, `rightActEquiv`, `selfApplyZPow`, `rightSignedAct`, `evalSignedWord`,
  `selfApplyZPow_eq_evalSignedWord_replicate`, `selfApplyZPow_evalSignedWord`: right-action rack and
  quandle conventions, integer self-powers $r^n$ proved equal to left-associated signed power words
  $r \triangleright^\varepsilon \cdots \triangleright^\varepsilon r$, and commutation
  $(r \triangleright^\varepsilon t)^k = r^k \triangleright^\varepsilon t$.
- `RightConj`, `RightConj.equivConjOp`, `RightConj.equivConj`, `RightConj.map`,
  `toRightConjEnvelGroup`, `adconjAdjunction`, `existsUnique_adconj_hom`: right-conjugation quandle
  and left-adjoint universal property of $\mathrm{Adconj}(R)$.
- `FreeRack`, `FreeRack.lift`, `FreeRack.existsUnique_hom`, `FreeRackBasis`, `IsFreeRack`,
  `isFreeRack_iff_exists_universal`: Fenn–Rourke free rack $X \times F(X)$, universal property, and
  basis characterization.

## Source correspondence
`main.tex` (`arXiv:2210.04274v1`):
- *Introduction* (lines 56–75): `rightAct_self_distrib`, `rightInvAct_self_distrib`,
  `rightInvAct_rightAct`, `rightAct_rightInvAct`, `rightActEquiv`, `rightAct_self_eq_iff_quandle`,
  `isInvolutory_iff_rightAct_eq_rightInvAct`, `RightConj`, `adconjAdjunction`,
  `existsUnique_adconj_hom`.
- *Algebraic representation of racks and quandles* (lines 97–108): `FreeRack`, `FreeRack.of`,
  `FreeRack.lift`, `FreeRack.existsUnique_hom`, `FreeRackBasis`, `IsFreeRack`,
  `isFreeRack_iff_exists_universal`.
- *Proof* (lines 117–119, 144–146): `rightSignedAct`, `evalSignedWord`, `selfApplyZPow`,
  `selfApplyZPow_eq_evalSignedWord_replicate`, `selfApplyZPow_rightSignedAct`,
  `selfApplyZPow_evalSignedWord`.

## Formalization notes
In *Introduction* (`main.tex`, line 59), the second equation of R1
is printed as $(x \triangleright^{-1} y) \triangleright^{-1} z =
  (x \triangleright^{-1} z) \triangleright^{-1} (y \triangleright z)$ rather than
$y \triangleright^{-1} z$ in the last factor; see `not_forall_literal_r1_inv_freeRack_bool`,
`not_forall_literal_r1_inv_rightConj_perm_fin4`, and `rightInvAct_self_distrib`.
-/

public section
open scoped Quandles
universe u v
namespace Papers.arxiv_2210_04274

/-! ### 1. Right-Action Rack and Quandle Conventions -/

section RightAction
variable {S S₁ S₂ R R₁ R₂ Q : Type*} [Shelf S] [Shelf S₁] [Shelf S₂] [Rack R] [Rack R₁] [Rack R₂]
  [Quandle Q]

/-- Right shelf action $x \triangleright y$, defined from left action by $y \triangleleft x$. -/
def rightAct (x y : S) : S := y ◃ x
theorem rightAct_def (x y : S) : rightAct x y = y ◃ x := by rfl

/-- Right inverse rack action $x \triangleright^{-1} y$, defined by $y \triangleleft^{-1} x$. -/
def rightInvAct (x y : R) : R := y ◃⁻¹ x
theorem rightInvAct_def (x y : R) : rightInvAct x y = y ◃⁻¹ x := by rfl

@[simp, grind =] theorem ShelfHom.map_rightAct (f : S₁ →◃ S₂) (x y : S₁) :
    f (rightAct x y) = rightAct (f x) (f y) := f.map_act
@[simp, grind =] theorem ShelfHom.map_rightInvAct (f : R₁ →◃ R₂) (x y : R₁) :
    f (rightInvAct x y) = rightInvAct (f x) (f y) := f.map_invAct y x
@[simp, grind =] theorem ShelfEquiv.map_rightAct (e : S₁ ≃◃ S₂) (x y : S₁) :
    e (rightAct x y) = rightAct (e x) (e y) := e.map_act y x
@[simp, grind =] theorem ShelfEquiv.map_rightInvAct (e : R₁ ≃◃ R₂) (x y : R₁) :
    e (rightInvAct x y) = rightInvAct (e x) (e y) := e.map_invAct y x

/-- Closure of a subrack under `rightAct`. -/
theorem Subrack.rightAct_mem (U : Subrack R) {x y : R} (hx : x ∈ U) (hy : y ∈ U) :
    rightAct x y ∈ U := U.act_mem hy hx

/-- Closure of a subrack under `rightInvAct`. -/
theorem Subrack.rightInvAct_mem (U : Subrack R) {x y : R} (hx : x ∈ U) (hy : y ∈ U) :
    rightInvAct x y ∈ U := U.invAct_mem hy hx

@[simp, grind =] theorem Subrack.coe_rightAct (U : Subrack R) (x y : U) :
    ((rightAct x y : U) : R) = rightAct (x : R) (y : R) := by rfl
@[simp, grind =] theorem Subrack.coe_rightInvAct (U : Subrack R) (x y : U) :
    ((rightInvAct x y : U) : R) = rightInvAct (x : R) (y : R) := by rfl

/-- Right self-distributivity $(x \triangleright y) \triangleright z =
(x \triangleright z) \triangleright (y \triangleright z)$ in a shelf. -/
theorem rightAct_self_distrib (x y z : S) :
    rightAct (rightAct x y) z = rightAct (rightAct x z) (rightAct y z) := Shelf.self_distrib

/-- Right cancellation $(x \triangleright y) \triangleright^{-1} y = x$. -/
@[simp, grind =] theorem rightInvAct_rightAct (x y : R) : rightInvAct (rightAct x y) y = x :=
  Rack.invAct_act_eq y x

/-- Right cancellation $(x \triangleright^{-1} y) \triangleright y = x$. -/
@[simp, grind =] theorem rightAct_rightInvAct (x y : R) : rightAct (rightInvAct x y) y = x :=
  Rack.act_invAct_eq y x

/-- Injectivity of right translation `x ↦ rightAct x y` in a rack. -/
theorem rightAct_left_inj (y : R) {x₁ x₂ : R} : rightAct x₁ y = rightAct x₂ y ↔ x₁ = x₂ :=
  Rack.left_cancel y

/-- Injectivity of inverse right translation `x ↦ rightInvAct x y` in a rack. -/
theorem rightInvAct_left_inj (y : R) {x₁ x₂ : R} :
    rightInvAct x₁ y = rightInvAct x₂ y ↔ x₁ = x₂ := Rack.left_cancel_inv y

/-- Inverse right self-distributivity $(x \triangleright^{-1} y) \triangleright^{-1} z =
(x \triangleright^{-1} z) \triangleright^{-1} (y \triangleright^{-1} z)$ in a rack. -/
theorem rightInvAct_self_distrib (x y z : R) :
    rightInvAct (rightInvAct x y) z = rightInvAct (rightInvAct x z) (rightInvAct y z) :=
  Rack.self_distrib_inv

/-- Mixed right distributivity of `rightAct` over `rightInvAct`. -/
theorem rightAct_rightInvAct_distrib (x y z : R) :
    rightAct (rightInvAct x y) z = rightInvAct (rightAct x z) (rightAct y z) :=
  (Rack.innerAut z).map_invAct y x

/-- Rack automorphism `x ↦ rightAct x y` induced by right action of `y : R`. -/
def rightActEquiv (y : R) : R ≃◃ R := Rack.innerAut y
theorem rightActEquiv_def (y : R) : rightActEquiv y = Rack.innerAut y := by rfl
@[simp, grind =] theorem rightActEquiv_apply (y x : R) : rightActEquiv y x = rightAct x y := by rfl
@[simp, grind =] theorem rightActEquiv_symm_apply (y x : R) :
    (rightActEquiv y).symm x = rightInvAct x y := by rfl

/-- Right action by `y ▷ y` coincides with right action by `y` in every rack. -/
theorem rightAct_rightAct_self (x y : R) : rightAct x (rightAct y y) = rightAct x y := by
  calc rightAct x (rightAct y y)
      = rightAct (rightAct (rightInvAct x y) y) (rightAct y y) := by rw [rightAct_rightInvAct]
    _ = rightAct (rightAct (rightInvAct x y) y) y := (rightAct_self_distrib _ y y).symm
    _ = rightAct x y := by rw [rightAct_rightInvAct]

/-- The inner rack automorphism of `y ▷ y` equals that of `y`. -/
theorem rightActEquiv_rightAct_self (y : R) :
    rightActEquiv (rightAct y y) = rightActEquiv y :=
  ShelfEquiv.ext fun x ↦ rightAct_rightAct_self x y

@[simp, grind =] theorem Quandle.rightAct_self (x : Q) : rightAct x x = x := Quandle.fix
@[simp, grind =] theorem Quandle.rightInvAct_self (x : Q) : rightInvAct x x = x := Quandle.fix_inv

/-- A rack satisfies $x \triangleright x = x$ for all $x$ iff it extends to a `Quandle`. -/
theorem rightAct_self_eq_iff_quandle {T : Type*} [inst : Rack T] :
    (∀ x : T, rightAct x x = x) ↔ ∃ q : Quandle T, q.toRack = inst :=
  ⟨fun h ↦ ⟨{ toRack := inst, fix := fun {x} ↦ h x }, rfl⟩,
    fun ⟨q, hq⟩ x ↦ by subst hq; exact @Quandle.fix T q x⟩

/-- A rack is involutory iff its forward and inverse right actions coincide as binary operations. -/
theorem isInvolutory_iff_rightAct_eq_rightInvAct :
    Rack.IsInvolutory R ↔ (@rightAct R _) = (@rightInvAct R _) :=
  Rack.isInvolutory_iff_invAct_eq_act.trans ⟨fun h ↦ funext fun x ↦ funext fun y ↦ (h y x).symm,
    fun h x y ↦ (congr_fun (congr_fun h y) x).symm⟩

/-- Integer-iterated self-action $r^n$ ($n \in \mathbb{Z}$) on a rack `R`. -/
def selfApplyZPow (r : R) (n : ℤ) : R := ((Rack.selfApplyEquiv R : Equiv.Perm R) ^ n) r
theorem selfApplyZPow_def (r : R) (n : ℤ) :
    selfApplyZPow r n = ((Rack.selfApplyEquiv R : Equiv.Perm R) ^ n) r := by rfl
@[simp, grind =] theorem selfApplyZPow_zero (r : R) : selfApplyZPow r 0 = r := by rfl
@[simp, grind =] theorem selfApplyZPow_one (r : R) : selfApplyZPow r 1 = rightAct r r := by
  simp [selfApplyZPow, Rack.selfApplyEquiv, rightAct]
@[simp, grind =] theorem selfApplyZPow_neg_one (r : R) : selfApplyZPow r (-1) = rightInvAct r r :=
  by simp [selfApplyZPow, Rack.selfApplyEquiv, rightInvAct]

/-- Addition law $r^{m + n} = (r^m)^n$ for integer-iterated self-actions in a rack. -/
theorem selfApplyZPow_add (r : R) (m n : ℤ) :
    selfApplyZPow r (m + n) = selfApplyZPow (selfApplyZPow r m) n := by
  rw [selfApplyZPow_def, add_comm, zpow_add, Equiv.Perm.mul_apply, ← selfApplyZPow_def,
    ← selfApplyZPow_def]

@[simp, grind =] theorem selfApplyZPow_selfApplyZPow (r : R) (m n : ℤ) :
    selfApplyZPow (selfApplyZPow r m) n = selfApplyZPow r (m + n) := (selfApplyZPow_add r m n).symm

/-- Step recurrence $r^{k + 1} = r^k \triangleright r^k$. -/
theorem selfApplyZPow_add_one (r : R) (k : ℤ) :
    selfApplyZPow r (k + 1) = rightAct (selfApplyZPow r k) (selfApplyZPow r k) := by
  rw [selfApplyZPow_add, selfApplyZPow_one]

/-- Inverse step recurrence $r^{k - 1} = r^k \triangleright^{-1} r^k$. -/
theorem selfApplyZPow_sub_one (r : R) (k : ℤ) :
    selfApplyZPow r (k - 1) = rightInvAct (selfApplyZPow r k) (selfApplyZPow r k) := by
  rw [sub_eq_add_neg, selfApplyZPow_add, selfApplyZPow_neg_one]

/-- Every integer self-power `selfApplyZPow r k` induces the same right-action automorphism as `r`.
-/
theorem rightActEquiv_selfApplyZPow (r : R) (k : ℤ) :
    rightActEquiv (selfApplyZPow r k) = rightActEquiv r := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [selfApplyZPow_add_one, rightActEquiv_rightAct_self, ih]
  | pred m ih =>
    have h := rightActEquiv_rightAct_self (selfApplyZPow r (-(m : ℤ) - 1))
    rwa [← selfApplyZPow_add_one, sub_add_cancel, ih, eq_comm] at h

/-- Acting on the right by `selfApplyZPow r k` equals acting on the right by `r`. -/
theorem rightAct_selfApplyZPow_right (x r : R) (k : ℤ) :
    rightAct x (selfApplyZPow r k) = rightAct x r :=
  DFunLike.congr_fun (rightActEquiv_selfApplyZPow r k) x

/-- Inverse right action by `selfApplyZPow r k` equals inverse right action by `r`. -/
theorem rightInvAct_selfApplyZPow_right (x r : R) (k : ℤ) :
    rightInvAct x (selfApplyZPow r k) = rightInvAct x r :=
  DFunLike.congr_fun (congrArg ShelfEquiv.symm (rightActEquiv_selfApplyZPow r k)) x

/-- Step recurrence $r^{k + 1} = r^k \triangleright r$ with fixed right-hand factor `r`. -/
theorem selfApplyZPow_add_one_eq_rightAct (r : R) (k : ℤ) :
    selfApplyZPow r (k + 1) = rightAct (selfApplyZPow r k) r := by
  rw [selfApplyZPow_add_one, rightAct_selfApplyZPow_right]

/-- Inverse step recurrence $r^{k - 1} = r^k \triangleright^{-1} r$ with fixed right factor `r`. -/
theorem selfApplyZPow_sub_one_eq_rightInvAct (r : R) (k : ℤ) :
    selfApplyZPow r (k - 1) = rightInvAct (selfApplyZPow r k) r := by
  rw [selfApplyZPow_sub_one, rightInvAct_selfApplyZPow_right]

@[simp, grind =] theorem ShelfHom.map_selfApplyZPow (f : R₁ →◃ R₂) (r : R₁) (n : ℤ) :
    f (selfApplyZPow r n) = selfApplyZPow (f r) n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [selfApplyZPow_add_one, selfApplyZPow_add_one, ShelfHom.map_rightAct, ih]
  | pred k ih => rw [selfApplyZPow_sub_one, selfApplyZPow_sub_one, ShelfHom.map_rightInvAct, ih]

@[simp, grind =] theorem ShelfEquiv.map_selfApplyZPow (e : R₁ ≃◃ R₂) (r : R₁) (n : ℤ) :
    e (selfApplyZPow r n) = selfApplyZPow (e r) n := ShelfHom.map_selfApplyZPow e.toShelfHom r n

/-- Closure of a subrack under integer-iterated self-actions `selfApplyZPow`. -/
theorem Subrack.selfApplyZPow_mem (U : Subrack R) {r : R} (hr : r ∈ U) (n : ℤ) :
    selfApplyZPow r n ∈ U := by
  induction n using Int.induction_on with
  | zero => exact hr
  | succ k ih => rw [selfApplyZPow_add_one]; exact Subrack.rightAct_mem U ih ih
  | pred k ih => rw [selfApplyZPow_sub_one]; exact Subrack.rightInvAct_mem U ih ih

@[simp, grind =] theorem Subrack.coe_selfApplyZPow (U : Subrack R) (u : U) (n : ℤ) :
    ((selfApplyZPow u n : U) : R) = selfApplyZPow (u : R) n :=
  ShelfHom.map_selfApplyZPow U.subtype u n

@[simp, grind =] theorem Quandle.selfApplyZPow_eq (q : Q) (n : ℤ) : selfApplyZPow q n = q := by
  have h : (Rack.selfApplyEquiv Q : Equiv.Perm Q) = 1 := by ext x; exact Quandle.fix
  rw [selfApplyZPow_def, h, one_zpow]; rfl

/-- Commutation $(r \triangleright t)^k = r^k \triangleright t$ in any rack. -/
theorem selfApplyZPow_rightAct (r t : R) (k : ℤ) :
    selfApplyZPow (rightAct r t) k = rightAct (selfApplyZPow r k) t :=
  (ShelfEquiv.map_selfApplyZPow (rightActEquiv t) r k).symm

/-- Commutation $(r \triangleright^{-1} t)^k = r^k \triangleright^{-1} t$ in any rack. -/
theorem selfApplyZPow_rightInvAct (r t : R) (k : ℤ) :
    selfApplyZPow (rightInvAct r t) k = rightInvAct (selfApplyZPow r k) t :=
  (ShelfEquiv.map_selfApplyZPow (rightActEquiv t).symm r k).symm

/-- Signed right rack action $x \triangleright^\varepsilon y$. -/
def rightSignedAct (x y : R) (ε : Bool) : R := if ε then rightAct x y else rightInvAct x y
theorem rightSignedAct_def (x y : R) (ε : Bool) :
    rightSignedAct x y ε = if ε then rightAct x y else rightInvAct x y := by rfl
@[simp, grind =] theorem rightSignedAct_true (x y : R) : rightSignedAct x y true = rightAct x y :=
  by rfl
@[simp, grind =] theorem rightSignedAct_false (x y : R) :
    rightSignedAct x y false = rightInvAct x y := by rfl
@[simp, grind =] theorem rightSignedAct_not_cancel (x y : R) (ε : Bool) :
    rightSignedAct (rightSignedAct x y ε) y (!ε) = x := by cases ε <;> simp

/-- Left cancellation for `rightSignedAct`. -/
theorem rightSignedAct_left_inj (y : R) (ε : Bool) {x₁ x₂ : R} :
    rightSignedAct x₁ y ε = rightSignedAct x₂ y ε ↔ x₁ = x₂ := by
  cases ε <;> simp [rightAct_left_inj, rightInvAct_left_inj]

@[simp, grind =] theorem ShelfHom.map_rightSignedAct (f : R₁ →◃ R₂) (x y : R₁) (ε : Bool) :
    f (rightSignedAct x y ε) = rightSignedAct (f x) (f y) ε := by cases ε <;> simp

@[simp, grind =] theorem ShelfEquiv.map_rightSignedAct (e : R₁ ≃◃ R₂) (x y : R₁) (ε : Bool) :
    e (rightSignedAct x y ε) = rightSignedAct (e x) (e y) ε :=
  ShelfHom.map_rightSignedAct e.toShelfHom x y ε

/-- Closure of a subrack under `rightSignedAct`. -/
theorem Subrack.rightSignedAct_mem (U : Subrack R) {x y : R} (hx : x ∈ U) (hy : y ∈ U) (ε : Bool) :
    rightSignedAct x y ε ∈ U :=
  Bool.casesOn ε (Subrack.rightInvAct_mem U hx hy) (Subrack.rightAct_mem U hx hy)

@[simp, grind =] theorem Subrack.coe_rightSignedAct (U : Subrack R) (x y : U) (ε : Bool) :
    ((rightSignedAct x y ε : U) : R) = rightSignedAct (x : R) (y : R) ε := by cases ε <;> rfl

/-- Commutation $(r \triangleright^\varepsilon t)^k = r^k \triangleright^\varepsilon t$. -/
theorem selfApplyZPow_rightSignedAct (r t : R) (ε : Bool) (k : ℤ) :
    selfApplyZPow (rightSignedAct r t ε) k = rightSignedAct (selfApplyZPow r k) t ε := by
  cases ε <;> simp [selfApplyZPow_rightAct, selfApplyZPow_rightInvAct]

/-- Left-associated signed rack word evaluation
$((r_0 \triangleright^{\varepsilon_1} r_1) \triangleright^{\varepsilon_2} \cdots)
\triangleright^{\varepsilon_n} r_n$. -/
def evalSignedWord (r₀ : R) (w : List (R × Bool)) : R :=
  w.foldl (fun acc p ↦ rightSignedAct acc p.1 p.2) r₀
theorem evalSignedWord_def (r₀ : R) (w : List (R × Bool)) :
    evalSignedWord r₀ w = w.foldl (fun acc p ↦ rightSignedAct acc p.1 p.2) r₀ := by rfl
@[simp, grind =] theorem evalSignedWord_nil (r₀ : R) : evalSignedWord r₀ [] = r₀ := by rfl
@[simp, grind =] theorem evalSignedWord_cons (r₀ : R) (p : R × Bool) (w : List (R × Bool)) :
    evalSignedWord r₀ (p :: w) = evalSignedWord (rightSignedAct r₀ p.1 p.2) w := by rfl
@[simp, grind =] theorem evalSignedWord_append (r₀ : R) (w₁ w₂ : List (R × Bool)) :
    evalSignedWord r₀ (w₁ ++ w₂) = evalSignedWord (evalSignedWord r₀ w₁) w₂ := List.foldl_append

/-- Left cancellation of `evalSignedWord` in the starting element `r₀`. -/
theorem evalSignedWord_left_inj (w : List (R × Bool)) {r₁ r₂ : R} :
    evalSignedWord r₁ w = evalSignedWord r₂ w ↔ r₁ = r₂ := by
  induction w generalizing r₁ r₂ with
  | nil => rfl
  | cons p tl ih => rw [evalSignedWord_cons, evalSignedWord_cons, ih, rightSignedAct_left_inj]

@[simp, grind =] theorem ShelfHom.map_evalSignedWord (f : R₁ →◃ R₂) (r₀ : R₁)
    (w : List (R₁ × Bool)) :
    f (evalSignedWord r₀ w) = evalSignedWord (f r₀) (w.map fun p ↦ (f p.1, p.2)) := by
  induction w generalizing r₀ with | nil => rfl | cons p tl ih => simp [ih]

@[simp, grind =] theorem ShelfEquiv.map_evalSignedWord (e : R₁ ≃◃ R₂) (r₀ : R₁)
    (w : List (R₁ × Bool)) :
    e (evalSignedWord r₀ w) = evalSignedWord (e r₀) (w.map fun p ↦ (e p.1, p.2)) :=
  ShelfHom.map_evalSignedWord e.toShelfHom r₀ w

/-- Closure of a subrack under `evalSignedWord`. -/
theorem Subrack.evalSignedWord_mem (U : Subrack R) {r₀ : R} {w : List (R × Bool)} (hr₀ : r₀ ∈ U)
    (hw : ∀ p ∈ w, p.1 ∈ U) : evalSignedWord r₀ w ∈ U := by
  induction w generalizing r₀ with
  | nil => exact hr₀
  | cons p tl ih =>
    exact ih (Subrack.rightSignedAct_mem U hr₀ (hw p List.mem_cons_self) p.2)
      fun q hq ↦ hw q (List.mem_cons_of_mem p hq)

private theorem evalSignedWord_replicate_true (r : R) :
    ∀ k : ℕ, evalSignedWord r (List.replicate k (r, true)) = selfApplyZPow r k
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ', evalSignedWord_append, evalSignedWord_cons, evalSignedWord_nil,
      rightSignedAct_true, evalSignedWord_replicate_true r k, Nat.cast_succ,
      selfApplyZPow_add_one_eq_rightAct]

private theorem evalSignedWord_replicate_false (r : R) :
    ∀ k : ℕ, evalSignedWord r (List.replicate k (r, false)) = selfApplyZPow r (-(k : ℤ))
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ', evalSignedWord_append, evalSignedWord_cons, evalSignedWord_nil,
      rightSignedAct_false, evalSignedWord_replicate_false r k, Nat.cast_succ, neg_add,
      ← sub_eq_add_neg, selfApplyZPow_sub_one_eq_rightInvAct]

/-- Equivalence of `selfApplyZPow r n` with the left-associated signed word
$r \triangleright^\varepsilon r \triangleright^\varepsilon \cdots \triangleright^\varepsilon r$
(`|n|` signed actions by `r` with sign `decide (0 ≤ n)`). -/
theorem selfApplyZPow_eq_evalSignedWord_replicate (r : R) (n : ℤ) :
    selfApplyZPow r n = evalSignedWord r (List.replicate n.natAbs (r, decide (0 ≤ n))) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    have hdec : decide (0 ≤ (k : ℤ)) = true := decide_eq_true (Int.natCast_nonneg k)
    rw [hdec, Int.natAbs_natCast, evalSignedWord_replicate_true]
  | negSucc k =>
    have hdec : decide (0 ≤ Int.negSucc k) = false := decide_eq_false (by omega)
    have habs : (Int.negSucc k).natAbs = k + 1 := rfl
    have heq : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
    rw [hdec, habs, evalSignedWord_replicate_false, heq]

/-- Commutation of integer self-powers with `evalSignedWord`. -/
theorem selfApplyZPow_evalSignedWord (r₀ : R) (w : List (R × Bool)) (k : ℤ) :
    selfApplyZPow (evalSignedWord r₀ w) k = evalSignedWord (selfApplyZPow r₀ k) w := by
  induction w generalizing r₀ with
  | nil => rfl
  | cons p tl ih => rw [evalSignedWord_cons, evalSignedWord_cons, ih, selfApplyZPow_rightSignedAct]
end RightAction

/-! ### 2. Right-Conjugation Quandle and Associated Group Adjunction -/

/-- Type wrapper equipping a group `G` with right conjugation $x \triangleright y = y^{-1} x y$. -/
@[ext] structure RightConj (G : Type*) where
  /-- Wraps an element of `G` into `RightConj G`. -/
  ofGrp ::
  /-- Underlying group element of `RightConj G`. -/
  val : G

namespace RightConj
/-- Canonical equivalence of types between `RightConj G` and `G`. -/
def equivGrp (G : Type*) : RightConj G ≃ G := ⟨val, ofGrp, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem val_ofGrp {G : Type*} (g : G) : (ofGrp g).val = g := by rfl
@[simp] theorem ofGrp_val {G : Type*} (x : RightConj G) : ofGrp x.val = x := by rfl

/-- Right-conjugation quandle structure on `RightConj G`. -/
instance instQuandle {G : Type*} [Group G] : Quandle (RightConj G) where
  act y x := ⟨y.val⁻¹ * x.val * y.val⟩; invAct y x := ⟨y.val * x.val * y.val⁻¹⟩
  self_distrib := by intro x y z; exact RightConj.ext (by group)
  left_inv x y := RightConj.ext (by group); right_inv x y := RightConj.ext (by group)
  fix := by intro x; exact RightConj.ext (by group)

@[simp, grind =] theorem val_act {G : Type*} [Group G] (x y : RightConj G) :
    (x ◃ y).val = x.val⁻¹ * y.val * x.val := by rfl
@[simp, grind =] theorem val_invAct {G : Type*} [Group G] (x y : RightConj G) :
    (x ◃⁻¹ y).val = x.val * y.val * x.val⁻¹ := by rfl
@[simp, grind =] theorem val_rightAct {G : Type*} [Group G] (x y : RightConj G) :
    (rightAct x y).val = y.val⁻¹ * x.val * y.val := by rfl
@[simp, grind =] theorem val_rightInvAct {G : Type*} [Group G] (x y : RightConj G) :
    (rightInvAct x y).val = y.val * x.val * y.val⁻¹ := by rfl

/-- Quandle isomorphism `RightConj G ≃◃ (Quandle.Conj G)ᵐᵒᵖ` sending `⟨g⟩ ↦ op g`. -/
def equivConjOp (G : Type*) [Group G] : RightConj G ≃◃ (Quandle.Conj G)ᵐᵒᵖ where
  toFun x := MulOpposite.op (x.val : Quandle.Conj G); invFun y := ⟨MulOpposite.unop y⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_act' {x y} := by
    change MulOpposite.op (x.val⁻¹ * y.val * x.val : Quandle.Conj G) =
      MulOpposite.op ((x.val : Quandle.Conj G) ◃⁻¹ (y.val : Quandle.Conj G))
    rw [Quandle.conj_invAct_eq]

@[simp, grind =] theorem equivConjOp_apply {G : Type*} [Group G] (x : RightConj G) :
    equivConjOp G x = MulOpposite.op (x.val : Quandle.Conj G) := by rfl
@[simp, grind =] theorem equivConjOp_symm_apply {G : Type*} [Group G] (y : (Quandle.Conj G)ᵐᵒᵖ) :
    (equivConjOp G).symm y = ⟨MulOpposite.unop y⟩ := by rfl

/-- Quandle isomorphism `RightConj G ≃◃ Quandle.Conj G` given by group inversion `⟨g⟩ ↦ g⁻¹`. -/
def equivConj (G : Type*) [Group G] : RightConj G ≃◃ Quandle.Conj G where
  toFun x := (x.val⁻¹ : G); invFun g := ⟨(g : G)⁻¹⟩
  left_inv x := RightConj.ext (inv_inv x.val); right_inv g := inv_inv (g : G)
  map_act' {x y} := by change (x.val⁻¹ * y.val * x.val)⁻¹ = x.val⁻¹ * y.val⁻¹ * (x.val⁻¹)⁻¹; group

@[simp, grind =] theorem equivConj_apply {G : Type*} [Group G] (x : RightConj G) :
    (equivConj G x : G) = x.val⁻¹ := by rfl
@[simp, grind =] theorem equivConj_symm_apply {G : Type*} [Group G] (g : Quandle.Conj G) :
    (equivConj G).symm g = ⟨(g : G)⁻¹⟩ := by rfl

/-- Functoriality of `RightConj` along a group homomorphism `f : G →* H`. -/
def map {G H : Type*} [Group G] [Group H] (f : G →* H) : RightConj G →◃ RightConj H :=
  ⟨fun x ↦ ⟨f x.val⟩, by intro x y; ext; simp⟩
@[simp, grind =] theorem map_apply {G H : Type*} [Group G] [Group H] (f : G →* H)
    (x : RightConj G) : map f x = ⟨f x.val⟩ := by rfl
@[simp] theorem map_id (G : Type*) [Group G] :
    map (MonoidHom.id G) = ShelfHom.id (RightConj G) := by ext x; rfl

/-- Functoriality of `RightConj.map` under composition of group homomorphisms. -/
theorem map_comp {G H K : Type*} [Group G] [Group H] [Group K] (g : H →* K) (f : G →* H) :
    map (g.comp f) = (map g).comp (map f) := by ext x; rfl
end RightConj

/-- Canonical unit rack homomorphism `R →◃ RightConj (Rack.EnvelGroup R)`. -/
def toRightConjEnvelGroup {R : Type*} [Rack R] : R →◃ RightConj (Rack.EnvelGroup R) :=
  (RightConj.equivConj (Rack.EnvelGroup R)).symm.toShelfHom.comp (Rack.toEnvelGroup R)
@[simp, grind =] theorem val_toRightConjEnvelGroup {R : Type*} [Rack R] (r : R) :
    (toRightConjEnvelGroup r).val = (Rack.toEnvelGroup R r)⁻¹ := by rfl

/-- Left-adjoint universal property of `Rack.EnvelGroup R` (`Adconj R`) for `RightConj`. -/
def adconjAdjunction {R G : Type*} [Rack R] [Group G] :
    (R →◃ RightConj G) ≃ (Rack.EnvelGroup R →* G) where
  toFun f := Rack.toEnvelGroup.map ((RightConj.equivConj G).toShelfHom.comp f)
  invFun ψ := (RightConj.map ψ).comp toRightConjEnvelGroup
  left_inv f := by ext r; simp [toRightConjEnvelGroup]
  right_inv ψ := by ext r; simp [toRightConjEnvelGroup]

@[simp, grind =] theorem adconjAdjunction_comp_toRightConjEnvelGroup {R G : Type*} [Rack R]
    [Group G] (f : R →◃ RightConj G) :
    (RightConj.map (adconjAdjunction f)).comp toRightConjEnvelGroup = f :=
  adconjAdjunction.symm_apply_apply f
@[simp, grind =] theorem adconjAdjunction_symm_apply {R G : Type*} [Rack R] [Group G]
    (ψ : Rack.EnvelGroup R →* G) :
    adconjAdjunction.symm ψ = (RightConj.map ψ).comp toRightConjEnvelGroup := by rfl

/-- Uniqueness of the group homomorphism extending `f : R →◃ RightConj G`. -/
theorem adconjAdjunction_unique {R G : Type*} [Rack R] [Group G] {f : R →◃ RightConj G}
    {ψ : Rack.EnvelGroup R →* G} (h : (RightConj.map ψ).comp toRightConjEnvelGroup = f) :
    ψ = adconjAdjunction f := adconjAdjunction.symm_apply_eq.mp h

/-- Existence and uniqueness of the group homomorphism factoring `f : R →◃ RightConj G`. -/
theorem existsUnique_adconj_hom {R G : Type*} [Rack R] [Group G] (f : R →◃ RightConj G) :
    ∃! ψ : Rack.EnvelGroup R →* G, (RightConj.map ψ).comp toRightConjEnvelGroup = f :=
  adconjAdjunction.symm.bijective.existsUnique f

/-! ### 3. Fenn–Rourke Free Rack, Universal Property, and `IsFreeRack` -/

/-- The Fenn–Rourke free rack $\mathrm{FR}(X) = X \times F(X)$ on a generating type `X`. -/
@[ext] structure FreeRack (X : Type u) : Type u where
  /-- Underlying generator coordinate in `X`. -/
  gen : X
  /-- Underlying conjugating word in `FreeGroup X`. -/
  word : FreeGroup X

namespace FreeRack
/-- Canonical equivalence between `FreeRack X` and `X × FreeGroup X`. -/
def equivProd (X : Type u) : FreeRack X ≃ X × FreeGroup X :=
  ⟨fun r ↦ (r.gen, r.word), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivProd_apply {X : Type u} (r : FreeRack X) :
    equivProd X r = (r.gen, r.word) := by rfl
@[simp, grind =] theorem equivProd_symm_apply {X : Type u} (p : X × FreeGroup X) :
    (equivProd X).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Fenn–Rourke rack structure on `FreeRack X`. -/
instance instRack (X : Type u) : Rack (FreeRack X) where
  act y x := ⟨x.gen, x.word * y.word⁻¹ * FreeGroup.of y.gen * y.word⟩
  self_distrib := by intro x y z; exact FreeRack.ext rfl (by group)
  invAct y x := ⟨x.gen, x.word * y.word⁻¹ * (FreeGroup.of y.gen)⁻¹ * y.word⟩
  left_inv x y := FreeRack.ext rfl (by group); right_inv x y := FreeRack.ext rfl (by group)

@[simp, grind =] theorem gen_act {X : Type u} (y x : FreeRack X) : (y ◃ x).gen = x.gen := by rfl
@[simp, grind =] theorem word_act {X : Type u} (y x : FreeRack X) :
    (y ◃ x).word = x.word * y.word⁻¹ * FreeGroup.of y.gen * y.word := by rfl
@[simp, grind =] theorem gen_invAct {X : Type u} (y x : FreeRack X) : (y ◃⁻¹ x).gen = x.gen :=
  by rfl
@[simp, grind =] theorem word_invAct {X : Type u} (y x : FreeRack X) :
    (y ◃⁻¹ x).word = x.word * y.word⁻¹ * (FreeGroup.of y.gen)⁻¹ * y.word := by rfl
@[simp, grind =] theorem gen_rightAct {X : Type u} (x y : FreeRack X) :
    (rightAct x y).gen = x.gen := by rfl
@[simp, grind =] theorem word_rightAct {X : Type u} (x y : FreeRack X) :
    (rightAct x y).word = x.word * y.word⁻¹ * FreeGroup.of y.gen * y.word := by rfl
@[simp, grind =] theorem gen_rightInvAct {X : Type u} (x y : FreeRack X) :
    (rightInvAct x y).gen = x.gen := by rfl
@[simp, grind =] theorem word_rightInvAct {X : Type u} (x y : FreeRack X) :
    (rightInvAct x y).word = x.word * y.word⁻¹ * (FreeGroup.of y.gen)⁻¹ * y.word := by rfl

/-- Explicit formula $(a, u)^n = (a, a^n u)$ for integer-iterated self-actions in `FreeRack X`. -/
@[simp, grind =] theorem selfApplyZPow_mk {X : Type u} (a : X) (u : FreeGroup X) (n : ℤ) :
    selfApplyZPow (⟨a, u⟩ : FreeRack X) n = ⟨a, (FreeGroup.of a) ^ n * u⟩ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [selfApplyZPow_add_one, ih]; refine FreeRack.ext rfl ?_; rw [word_rightAct]
    have h : (FreeGroup.of a ^ (k : ℤ) * u) * (FreeGroup.of a ^ (k : ℤ) * u)⁻¹ * FreeGroup.of a *
        (FreeGroup.of a ^ (k : ℤ) * u) = FreeGroup.of a * FreeGroup.of a ^ (k : ℤ) * u := by group
    rw [h, ← zpow_one_add, add_comm]
  | pred k ih =>
    rw [selfApplyZPow_sub_one, ih]; refine FreeRack.ext rfl ?_; rw [word_rightInvAct]
    have h : (FreeGroup.of a ^ (-(k : ℤ)) * u) * (FreeGroup.of a ^ (-(k : ℤ)) * u)⁻¹ *
        (FreeGroup.of a)⁻¹ * (FreeGroup.of a ^ (-(k : ℤ)) * u) =
        (FreeGroup.of a)⁻¹ * FreeGroup.of a ^ (-(k : ℤ)) * u := by group
    rw [h, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub]

/-- Canonical embedding `x ↦ (x, 1)` of generators into `FreeRack X`. -/
def of {X : Type u} (x : X) : FreeRack X := ⟨x, 1⟩
theorem of_def {X : Type u} (x : X) : of x = ⟨x, 1⟩ := by rfl
@[simp, grind =] theorem gen_of {X : Type u} (x : X) : (of x).gen = x := by rfl
@[simp, grind =] theorem word_of {X : Type u} (x : X) : (of x).word = 1 := by rfl

/-- The canonical generator map `FreeRack.of` is injective. -/
theorem of_injective {X : Type u} : Function.Injective (of (X := X)) := fun _ _ h ↦ congrArg gen h

private theorem evalSignedWord_mk_aux {X : Type u} (a : X) (u : FreeGroup X) (L : List (X × Bool)) :
    evalSignedWord (⟨a, u⟩ : FreeRack X) (L.map fun p ↦ (of p.1, p.2)) =
      ⟨a, u * FreeGroup.mk L⟩ := by
  induction L generalizing u with
  | nil => have hone : FreeGroup.mk ([] : List (X × Bool)) = 1 := rfl; simp [hone]
  | cons p tl ih =>
    have hstep : rightSignedAct (⟨a, u⟩ : FreeRack X) (of p.1) p.2 =
        ⟨a, u * FreeGroup.mk [p]⟩ := by
      rcases p with ⟨b, _ | _⟩
      · have hinv : (FreeGroup.of b)⁻¹ = FreeGroup.mk [(b, false)] := rfl
        exact FreeRack.ext rfl (by simp [hinv])
      · have hof : FreeGroup.of b = FreeGroup.mk [(b, true)] := rfl
        exact FreeRack.ext rfl (by simp [hof])
    rw [List.map_cons, evalSignedWord_cons, hstep, ih]
    exact FreeRack.ext rfl (by rw [mul_assoc, FreeGroup.mul_mk, List.singleton_append])

/-- Evaluating `L : List (X × Bool)` on `FreeRack.of a` produces `⟨a, FreeGroup.mk L⟩`. -/
theorem evalSignedWord_mk {X : Type u} (a : X) (L : List (X × Bool)) :
    evalSignedWord (of a) (L.map fun p ↦ (of p.1, p.2)) = ⟨a, FreeGroup.mk L⟩ := by
  rw [of_def, evalSignedWord_mk_aux, one_mul]

/-- Every element `r : FreeRack X` is generated from `FreeRack.of` via `r.word.toWord`. -/
theorem evalSignedWord_of {X : Type u} [DecidableEq X] (r : FreeRack X) :
    evalSignedWord (of r.gen) (r.word.toWord.map fun p ↦ (of p.1, p.2)) = r := by
  rw [evalSignedWord_mk, FreeGroup.mk_toWord]

/-- Two rack homomorphisms out of `FreeRack X` are equal if they agree on `FreeRack.of`. -/
@[ext] theorem hom_ext {X : Type*} {R : Type*} [Rack R] {f₁ f₂ : FreeRack X →◃ R}
    (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ := by
  ext ⟨a, u⟩; refine Quot.inductionOn u fun L ↦ ?_
  change f₁ ⟨a, FreeGroup.mk L⟩ = f₂ ⟨a, FreeGroup.mk L⟩
  rw [← evalSignedWord_mk, ShelfHom.map_evalSignedWord, ShelfHom.map_evalSignedWord,
    List.map_map, List.map_map]
  exact congrArg₂ evalSignedWord (h a) (List.map_congr_left fun p _ ↦ Prod.ext (h p.1) rfl)

/-- Universal lift equivalence `(X → R) ≃ (FreeRack X →◃ R)` for `FreeRack X`. -/
def lift {X : Type*} {R : Type*} [Rack R] : (X → R) ≃ (FreeRack X →◃ R) where
  toFun ρ :=
    let ψ : FreeGroup X →* (R ≃◃ R)ᵐᵒᵖ := FreeGroup.lift fun x ↦ .op (Rack.innerAut (ρ x))
    { toFun := fun r ↦ (MulOpposite.unop (ψ r.word)) (ρ r.gen)
      map_act' := fun {y x} ↦ by
        rw [gen_act, word_act, map_mul, map_mul, map_mul, map_inv, FreeGroup.lift_apply_of]
        change ((MulOpposite.unop (ψ y.word) * Rack.innerAut (ρ y.gen) *
            (MulOpposite.unop (ψ y.word))⁻¹) * MulOpposite.unop (ψ x.word)) (ρ x.gen) = _
        rw [Rack.conj_innerAut, ShelfEquiv.mul_apply, Rack.innerAut_apply] }
  invFun f := f ∘ of
  left_inv ρ := funext fun x ↦ by
    change (MulOpposite.unop ((FreeGroup.lift fun y ↦ MulOpposite.op (Rack.innerAut (ρ y))) 1))
      (ρ x) = ρ x; simp
  right_inv f := hom_ext fun x ↦ by
    change (MulOpposite.unop ((FreeGroup.lift fun y ↦ MulOpposite.op (Rack.innerAut (f (of y)))) 1))
      (f (of x)) = f (of x); simp

@[simp, grind =] theorem lift_of {X : Type*} {R : Type*} [Rack R] (ρ : X → R) (x : X) :
    lift ρ (of x) = ρ x := congr_fun (lift.symm_apply_apply ρ) x
@[simp, grind =] theorem lift_symm_apply {X : Type*} {R : Type*} [Rack R] (f : FreeRack X →◃ R)
    (x : X) : lift.symm f x = f (of x) := by rfl

/-- Universal property of `FreeRack X`: every `ρ : X → R` extends uniquely to `FreeRack X →◃ R`. -/
theorem existsUnique_hom {X : Type*} {R : Type*} [Rack R] (ρ : X → R) :
    ∃! f : FreeRack X →◃ R, f ∘ of = ρ := lift.symm.bijective.existsUnique ρ

/-- Functoriality of `FreeRack` along `f : X → Y`. -/
def map {X Y : Type*} (f : X → Y) : FreeRack X →◃ FreeRack Y :=
  ⟨fun r ↦ ⟨f r.gen, FreeGroup.map f r.word⟩, by intro y x; ext <;> simp⟩
@[simp, grind =] theorem map_mk {X Y : Type*} (f : X → Y) (a : X) (u : FreeGroup X) :
    map f ⟨a, u⟩ = ⟨f a, FreeGroup.map f u⟩ := by rfl
@[simp, grind =] theorem map_of {X Y : Type*} (f : X → Y) (x : X) : map f (of x) = of (f x) := by
  simp [of_def]

/-- Functorial rack isomorphism `FreeRack X ≃◃ FreeRack Y` induced by `e : X ≃ Y`. -/
def congr {X Y : Type*} (e : X ≃ Y) : FreeRack X ≃◃ FreeRack Y where
  toFun := map e; invFun := map e.symm; map_act' := (map e).map_act
  left_inv r := FreeRack.ext (e.symm_apply_apply r.gen) (by
    change FreeGroup.map e.symm (FreeGroup.map e r.word) = r.word
    rw [FreeGroup.map.comp, Equiv.symm_comp_self, FreeGroup.map.id])
  right_inv r := FreeRack.ext (e.apply_symm_apply r.gen) (by
    change FreeGroup.map e (FreeGroup.map e.symm r.word) = r.word
    rw [FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id])
@[simp, grind =] theorem congr_apply {X Y : Type*} (e : X ≃ Y) (r : FreeRack X) :
    congr e r = map e r := by rfl
@[simp, grind =] theorem congr_symm {X Y : Type*} (e : X ≃ Y) : (congr e).symm = congr e.symm :=
  by rfl
end FreeRack

/-- Counterexample in `FreeRack Bool` refuting the literal equation in line 59 of `main.tex`. -/
theorem not_forall_literal_r1_inv_freeRack_bool : ¬ ∀ x y z : FreeRack Bool,
    rightInvAct (rightInvAct x y) z = rightInvAct (rightInvAct x z) (rightAct y z) := by
  intro h
  have hword : (rightInvAct (rightInvAct (⟨false, 1⟩ : FreeRack Bool) ⟨false, 1⟩) ⟨true, 1⟩).word =
      (rightInvAct (rightInvAct (⟨false, 1⟩ : FreeRack Bool) ⟨true, 1⟩)
        (rightAct ⟨false, 1⟩ ⟨true, 1⟩)).word :=
    congrArg FreeRack.word (h ⟨false, 1⟩ ⟨false, 1⟩ ⟨true, 1⟩)
  simp only [FreeRack.word_rightInvAct, FreeRack.word_rightAct] at hword
  have htw := congrArg FreeGroup.toWord hword
  revert htw; decide

/-- Counterexample in `RightConj (Equiv.Perm (Fin 4))` refuting literal R1b on finite quandles. -/
theorem not_forall_literal_r1_inv_rightConj_perm_fin4 :
    ¬ ∀ x y z : RightConj (Equiv.Perm (Fin 4)),
      rightInvAct (rightInvAct x y) z = rightInvAct (rightInvAct x z) (rightAct y z) := by
  intro h
  have hval := congrArg RightConj.val
    (h ⟨Equiv.swap 0 1⟩ ⟨Equiv.swap 1 2⟩ ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩)
  simp only [RightConj.val_rightInvAct, RightConj.val_rightAct] at hval
  have h0 := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) hval
  revert h0; decide

/-- A free rack basis of `R` indexed by `ι`, given by a rack isomorphism `R ≃◃ FreeRack ι`. -/
structure FreeRackBasis (ι : Type*) (R : Type*) [Rack R] where
  /-- Constructs a `FreeRackBasis` from a rack isomorphism `R ≃◃ FreeRack ι`. -/
  ofRepr ::
  /-- Underlying rack isomorphism `R ≃◃ FreeRack ι`. -/
  repr : R ≃◃ FreeRack ι

/-- Typeclass asserting that a rack `R : Type u` admits a `FreeRackBasis` indexed in `Type u`. -/
class IsFreeRack (R : Type u) [Rack R] : Prop where
  /-- Existence of a free rack basis of `R` indexed in `Type u`. -/
  nonempty_basis : ∃ (ι : Type u), Nonempty (FreeRackBasis ι R)

namespace FreeRackBasis
section BasisAPI
variable {ι ι' R R' : Type*} [Rack R] [Rack R']

/-- Coercion of a `FreeRackBasis ι R` to its generator embedding `ι → R`. -/
instance instFunLike : FunLike (FreeRackBasis ι R) ι R where
  coe b i := b.repr.symm (FreeRack.of i)
  coe_injective := by
    rintro ⟨b⟩ ⟨b'⟩ hbb'
    have hhom : b.symm.toShelfHom = b'.symm.toShelfHom := FreeRack.hom_ext (congr_fun hbb')
    have hsymm : b.symm = b'.symm := ShelfEquiv.ext fun x ↦ DFunLike.congr_fun hhom x
    rw [ofRepr.injEq, ← ShelfEquiv.symm_symm b, ← ShelfEquiv.symm_symm b', hsymm]

@[simp, grind =] theorem repr_apply_coe (b : FreeRackBasis ι R) (i : ι) :
    b.repr (b i) = FreeRack.of i := b.repr.apply_symm_apply (FreeRack.of i)

/-- Canonical basis of `FreeRack X` indexed by `X`. -/
def ofFreeRack (X : Type*) : FreeRackBasis X (FreeRack X) := ofRepr (ShelfEquiv.refl (FreeRack X))
@[simp, grind =] theorem ofFreeRack_apply {X : Type*} (x : X) :
    ofFreeRack X x = FreeRack.of x := by rfl

/-- Reindexes a `FreeRackBasis` along `e : ι ≃ ι'`. -/
protected def reindex (b : FreeRackBasis ι R) (e : ι ≃ ι') : FreeRackBasis ι' R :=
  ofRepr (b.repr.trans (FreeRack.congr e))
@[simp, grind =] theorem reindex_apply (b : FreeRackBasis ι R) (e : ι ≃ ι') (i' : ι') :
    b.reindex e i' = b (e.symm i') := by rfl

/-- Transports a `FreeRackBasis` along `e : R ≃◃ R'`. -/
protected def map (b : FreeRackBasis ι R) (e : R ≃◃ R') : FreeRackBasis ι R' :=
  ofRepr (e.symm.trans b.repr)
@[simp, grind =] theorem map_apply (b : FreeRackBasis ι R) (e : R ≃◃ R') (i : ι) :
    b.map e i = e (b i) := by rfl

/-- Every `FreeRackBasis` is injective. -/
protected theorem injective (b : FreeRackBasis ι R) : Function.Injective b :=
  b.repr.symm.injective.comp FreeRack.of_injective

/-- Universal lift equivalence `(ι → T) ≃ (R →◃ T)` associated to `b : FreeRackBasis ι R`. -/
def lift (b : FreeRackBasis ι R) {T : Type*} [Rack T] : (ι → T) ≃ (R →◃ T) :=
  FreeRack.lift.trans ⟨fun f ↦ f.comp b.repr.toShelfHom, fun f ↦ f.comp b.repr.symm.toShelfHom,
    fun f ↦ by ext r; simp, fun f ↦ by ext r; simp⟩
@[simp, grind =] theorem lift_apply_coe (b : FreeRackBasis ι R) {T : Type*} [Rack T] (ρ : ι → T)
    (i : ι) : b.lift ρ (b i) = ρ i := by simp [lift]
@[simp, grind =] theorem lift_symm_apply (b : FreeRackBasis ι R) {T : Type*} [Rack T] (f : R →◃ T)
    (i : ι) : b.lift.symm f i = f (b i) := by rfl
end BasisAPI

/-- Constructs a `FreeRackBasis X R` from the universal property of a free rack in `Type u`. -/
noncomputable def ofUniqueLift {R : Type u} [Rack R] (X : Type u) (φ : X → R)
    (h : ∀ {T : Type u} [Rack T] (ρ : X → T), ∃! f : R →◃ T, f ∘ φ = ρ) : FreeRackBasis X R :=
  let g : R →◃ FreeRack X := (h FreeRack.of).choose; let f : FreeRack X →◃ R := FreeRack.lift φ
  ofRepr { toFun := g, invFun := f, map_act' := g.map_act
           left_inv := fun r ↦ by
             have hg : ∀ x, g (φ x) = FreeRack.of x := congr_fun (h FreeRack.of).choose_spec.1
             have hu := (h φ).choose_spec.2
             have hc : (f.comp g : R →◃ R) ∘ φ = φ := funext fun x ↦ by
               change f (g (φ x)) = φ x; rw [hg x, FreeRack.lift_of]
             exact DFunLike.congr_fun ((hu (f.comp g) hc).trans (hu (.id R) rfl).symm) r
           right_inv := fun w ↦ by
             have hg : ∀ x, g (φ x) = FreeRack.of x := congr_fun (h FreeRack.of).choose_spec.1
             have hgf : g.comp f = .id (FreeRack X) := FreeRack.hom_ext fun x ↦ by
               change g (f (FreeRack.of x)) = FreeRack.of x; rw [FreeRack.lift_of, hg x]
             exact DFunLike.congr_fun hgf w }

/-- Any rack admitting a `FreeRackBasis` (over any universe) satisfies `IsFreeRack`. -/
theorem isFreeRack {ι : Type*} {R : Type u} [Rack R] (b : FreeRackBasis ι R) : IsFreeRack R :=
  ⟨Set.range b, ⟨b.reindex (Equiv.ofInjective b b.injective)⟩⟩
end FreeRackBasis

/-- Every `FreeRack X` is a free rack. -/
instance FreeRack.instIsFreeRack (X : Type u) : IsFreeRack (FreeRack X) :=
  (FreeRackBasis.ofFreeRack X).isFreeRack

/-- Freeness of racks is preserved across rack isomorphisms. -/
theorem IsFreeRack.ofShelfEquiv {R₁ : Type*} {R₂ : Type u} [Rack R₁] [Rack R₂] [IsFreeRack R₁]
    (e : R₁ ≃◃ R₂) : IsFreeRack R₂ :=
  let ⟨_, ⟨b⟩⟩ := IsFreeRack.nonempty_basis (R := R₁); (b.map e).isFreeRack

/-- Universal-property characterization of `IsFreeRack`. -/
theorem isFreeRack_iff_exists_universal {R : Type u} [Rack R] :
    IsFreeRack R ↔ ∃ (X : Type u) (φ : X → R), Function.Injective φ ∧
      ∀ {T : Type u} [Rack T] (ρ : X → T), ∃! f : R →◃ T, f ∘ φ = ρ :=
  ⟨fun ⟨X, ⟨b⟩⟩ ↦ ⟨X, b, b.injective, fun ρ ↦ b.lift.symm.bijective.existsUnique ρ⟩,
    fun ⟨X, φ, _, h⟩ ↦ (FreeRackBasis.ofUniqueLift X φ @h).isFreeRack⟩

end Papers.arxiv_2210_04274
end
