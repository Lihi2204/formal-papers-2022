module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Tactic.FieldSimp

/-!
# Function-Space and Laurent $q$-Difference Operators for Pastro Polynomials

Formalization of the base triplet of $q$-difference operators $(X, Y, Z)$ acting on function
spaces (`K → K`) and Laurent polynomials (`LaurentPolynomial K`) over a field `K` under standard
Lean axioms, together with pointwise Laurent evaluation and intertwining identities, following
Section 2 of V. V. Chea, L. Vinet, M. Zaimi, and A. Zhedanov, *An algebraic treatment of the
Pastro polynomials on the real line* (`main.tex`,
`arXiv:2210.15260v1`).

Notice that the explicit formulas for $X^{(a,b)}$ and $Z^{(a,b)}$ are independent of $a$; the
parameter lists of `opX*` and `opZ*` therefore take `(b q : K)`, while `opY*` takes `(a b q : K)`.

## Main declarations

* **Function-space $q$-difference operators (`K → K`)**:
  `Papers.arxiv_2210_15260.qShiftPlus`, `Papers.arxiv_2210_15260.qShiftMinus`,
  `Papers.arxiv_2210_15260.opXFun`, `Papers.arxiv_2210_15260.opYFun`,
  `Papers.arxiv_2210_15260.opZFun`,
  `Papers.arxiv_2210_15260.opZFun_apply_eq_inv_mul_opXFun`,
  `Papers.arxiv_2210_15260.mul_opZFun_apply_eq_opXFun`.
* **Laurent polynomial evaluation and operators (`LaurentPolynomial K`)**:
  `Papers.arxiv_2210_15260.evalLaurent`, `Papers.arxiv_2210_15260.evalLaurent_eq_eval₂`,
  `Papers.arxiv_2210_15260.evalLaurent_mul`, `Papers.arxiv_2210_15260.evalLaurent_toLaurent`,
  `Papers.arxiv_2210_15260.evalLaurent_invert`,
  `Papers.arxiv_2210_15260.qShiftPlusLaurent`,
  `Papers.arxiv_2210_15260.qShiftMinusLaurent`, `Papers.arxiv_2210_15260.opXLaurent`,
  `Papers.arxiv_2210_15260.opYLaurent`, `Papers.arxiv_2210_15260.opZLaurent`,
  `Papers.arxiv_2210_15260.opZLaurent_apply_eq_T_neg_one_mul_opXLaurent`,
  `Papers.arxiv_2210_15260.evalLaurent_opXLaurent`,
  `Papers.arxiv_2210_15260.evalLaurent_opYLaurent`,
  `Papers.arxiv_2210_15260.evalLaurent_opZLaurent`.

## Source correspondence

* `main.tex`:
  - `\label{def X}`: `Papers.arxiv_2210_15260.opXFun`,
    `Papers.arxiv_2210_15260.opXLaurent`.
  - `\label{def Y}`: `Papers.arxiv_2210_15260.opYFun`,
    `Papers.arxiv_2210_15260.opYLaurent`.
  - `\label{def Z}`: `Papers.arxiv_2210_15260.opZFun`,
    `Papers.arxiv_2210_15260.opZLaurent`.
  - `\label{ZX}`: `Papers.arxiv_2210_15260.opZFun_apply_eq_inv_mul_opXFun`,
    `Papers.arxiv_2210_15260.mul_opZFun_apply_eq_opXFun`,
    `Papers.arxiv_2210_15260.opZLaurent_apply_eq_T_neg_one_mul_opXLaurent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

noncomputable section

variable {K : Type*} [Field K]

/-! ### Function-space $q$-difference operators on `K → K` -/

/-- The forward $q$-shift linear operator $T^+$ on `K → K`, mapping $f(x) \mapsto f(q x)$. -/
def qShiftPlus (q : K) : Module.End K (K → K) where
  toFun f x := f (q * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise function definition of `qShiftPlus`. -/
theorem qShiftPlus_def (q : K) (f : K → K) : qShiftPlus q f = fun x ↦ f (q * x) :=
  rfl

/-- Evaluation of `qShiftPlus` at a point `x : K`. -/
@[simp, grind =]
theorem qShiftPlus_apply (q : K) (f : K → K) (x : K) : qShiftPlus q f x = f (q * x) :=
  rfl

/-- The backward $q$-shift linear operator $T^-$ on `K → K`, mapping
$f(x) \mapsto f(q^{-1} x)$. -/
def qShiftMinus (q : K) : Module.End K (K → K) where
  toFun f x := f (q⁻¹ * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise function definition of `qShiftMinus`. -/
theorem qShiftMinus_def (q : K) (f : K → K) : qShiftMinus q f = fun x ↦ f (q⁻¹ * x) :=
  rfl

/-- Evaluation of `qShiftMinus` at a point `x : K`. -/
@[simp, grind =]
theorem qShiftMinus_apply (q : K) (f : K → K) (x : K) : qShiftMinus q f x = f (q⁻¹ * x) :=
  rfl

/-- The $q$-difference operator $X = (x - q) T^- + (q - b x) \mathcal{I}$ acting linearly on
`K → K`. -/
def opXFun (b q : K) : Module.End K (K → K) where
  toFun f x := (x - q) * f (q⁻¹ * x) + (q - b * x) * f x
  map_add' f g := by ext x; simp [mul_add, add_add_add_comm]
  map_smul' c f := by ext x; simp [mul_left_comm, mul_add]

/-- Pointwise function definition of `opXFun`. -/
theorem opXFun_def (b q : K) (f : K → K) :
    opXFun b q f = fun x ↦ (x - q) * f (q⁻¹ * x) + (q - b * x) * f x :=
  rfl

/-- Evaluation of `opXFun` at a point `x : K`. -/
@[simp, grind =]
theorem opXFun_apply (b q : K) (f : K → K) (x : K) :
    opXFun b q f x = (x - q) * f (q⁻¹ * x) + (q - b * x) * f x :=
  rfl

/-- Expression of `opXFun` in terms of `qShiftMinus`. -/
theorem opXFun_apply_eq_qShiftMinus (b q : K) (f : K → K) (x : K) :
    opXFun b q f x = (x - q) * qShiftMinus q f x + (q - b * x) * f x :=
  rfl

/-- The $q$-difference operator $Y = (x - a^{-1} q) T^+ + (a^{-1} q - b^{-1} x) \mathcal{I}$
acting linearly on `K → K`. -/
def opYFun (a b q : K) : Module.End K (K → K) where
  toFun f x := (x - a⁻¹ * q) * f (q * x) + (a⁻¹ * q - b⁻¹ * x) * f x
  map_add' f g := by ext x; simp [mul_add, add_add_add_comm]
  map_smul' c f := by ext x; simp [mul_left_comm, mul_add]

/-- Pointwise function definition of `opYFun`. -/
theorem opYFun_def (a b q : K) (f : K → K) :
    opYFun a b q f = fun x ↦ (x - a⁻¹ * q) * f (q * x) + (a⁻¹ * q - b⁻¹ * x) * f x :=
  rfl

/-- Evaluation of `opYFun` at a point `x : K`. -/
@[simp, grind =]
theorem opYFun_apply (a b q : K) (f : K → K) (x : K) :
    opYFun a b q f x = (x - a⁻¹ * q) * f (q * x) + (a⁻¹ * q - b⁻¹ * x) * f x :=
  rfl

/-- Expression of `opYFun` in terms of `qShiftPlus`. -/
theorem opYFun_apply_eq_qShiftPlus (a b q : K) (f : K → K) (x : K) :
    opYFun a b q f x = (x - a⁻¹ * q) * qShiftPlus q f x + (a⁻¹ * q - b⁻¹ * x) * f x :=
  rfl

/-- The $q$-difference operator $Z = (1 - q x^{-1}) T^- + (q x^{-1} - b) \mathcal{I}$ acting
linearly on `K → K`. -/
def opZFun (b q : K) : Module.End K (K → K) where
  toFun f x := (1 - q * x⁻¹) * f (q⁻¹ * x) + (q * x⁻¹ - b) * f x
  map_add' f g := by ext x; simp [mul_add, add_add_add_comm]
  map_smul' c f := by ext x; simp [mul_left_comm, mul_add]

/-- Pointwise function definition of `opZFun`. -/
theorem opZFun_def (b q : K) (f : K → K) :
    opZFun b q f = fun x ↦ (1 - q * x⁻¹) * f (q⁻¹ * x) + (q * x⁻¹ - b) * f x :=
  rfl

/-- Evaluation of `opZFun` at a point `x : K`. -/
@[simp, grind =]
theorem opZFun_apply (b q : K) (f : K → K) (x : K) :
    opZFun b q f x = (1 - q * x⁻¹) * f (q⁻¹ * x) + (q * x⁻¹ - b) * f x :=
  rfl

/-- Expression of `opZFun` in terms of `qShiftMinus`. -/
theorem opZFun_apply_eq_qShiftMinus (b q : K) (f : K → K) (x : K) :
    opZFun b q f x = (1 - q * x⁻¹) * qShiftMinus q f x + (q * x⁻¹ - b) * f x :=
  rfl

/-- At any nonzero point `x : K`, the operator `opZFun` satisfies $Z f(x) = x^{-1} X f(x)$. -/
theorem opZFun_apply_eq_inv_mul_opXFun (b q : K) (f : K → K) {x : K} (hx : x ≠ 0) :
    opZFun b q f x = x⁻¹ * opXFun b q f x := by
  simp only [opZFun_apply, opXFun_apply]
  field_simp [hx]

/-- At any nonzero point `x : K`, multiplying $Z f(x)$ by `x` recovers $X f(x)$. -/
theorem mul_opZFun_apply_eq_opXFun (b q : K) (f : K → K) {x : K} (hx : x ≠ 0) :
    x * opZFun b q f x = opXFun b q f x := by
  rw [opZFun_apply_eq_inv_mul_opXFun b q f hx, mul_inv_cancel_left₀ hx]

/-! ### Laurent polynomial evaluation and operators on `LaurentPolynomial K` -/

/-- Pointwise evaluation of a Laurent polynomial $f(T) = \sum_{n \in \mathbb{Z}} c_n T^n$ at
`x : K`, defined by the finitely supported sum $\sum_{n \in \mathbb{Z}} c_n x^n$. -/
def evalLaurent (x : K) (f : LaurentPolynomial K) : K :=
  f.coeff.sum fun n r ↦ r * x ^ n

/-- Unfolding identity for `evalLaurent`. -/
theorem evalLaurent_def (x : K) (f : LaurentPolynomial K) :
    evalLaurent x f = f.coeff.sum fun n r ↦ r * x ^ n :=
  rfl

/-- Evaluating the zero Laurent polynomial yields `0`. -/
@[simp, grind =]
theorem evalLaurent_zero (x : K) : evalLaurent x (0 : LaurentPolynomial K) = 0 := by
  simp [evalLaurent_def]

/-- Evaluating a Laurent monomial `C r * T n` at `x` yields `r * x ^ n`. -/
@[simp, grind =]
theorem evalLaurent_C_mul_T (x r : K) (n : ℤ) :
    evalLaurent x (LaurentPolynomial.C r * LaurentPolynomial.T n) = r * x ^ n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, evalLaurent_def]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

/-- Evaluating a constant Laurent polynomial `C r` at `x` yields `r`. -/
@[simp, grind =]
theorem evalLaurent_C (x r : K) : evalLaurent x (LaurentPolynomial.C r) = r := by
  simpa using evalLaurent_C_mul_T x r 0

/-- Evaluating the Laurent generator power `T n` at `x` yields `x ^ n`. -/
@[simp, grind =]
theorem evalLaurent_T (x : K) (n : ℤ) :
    evalLaurent x (LaurentPolynomial.T n : LaurentPolynomial K) = x ^ n := by
  simpa using evalLaurent_C_mul_T x 1 n

/-- Evaluating the unit Laurent polynomial `1` at `x` yields `1`. -/
@[simp, grind =]
theorem evalLaurent_one (x : K) : evalLaurent x (1 : LaurentPolynomial K) = 1 := by
  rw [← LaurentPolynomial.T_zero, evalLaurent_T, zpow_zero]

/-- Pointwise Laurent evaluation is additive. -/
@[simp, grind =]
theorem evalLaurent_add (x : K) (f g : LaurentPolynomial K) :
    evalLaurent x (f + g) = evalLaurent x f + evalLaurent x g := by
  rw [evalLaurent_def, evalLaurent_def, evalLaurent_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Pointwise Laurent evaluation is `K`-homogeneous. -/
@[simp, grind =]
theorem evalLaurent_smul (x c : K) (f : LaurentPolynomial K) :
    evalLaurent x (c • f) = c * evalLaurent x f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [smul_add, evalLaurent_add, evalLaurent_add, hp₁, hp₂, mul_add]
  | C_mul_T n r =>
    rw [LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, evalLaurent_C_mul_T,
      evalLaurent_C_mul_T, mul_assoc]

/-- Pointwise Laurent evaluation commutes with negation. -/
@[simp, grind =]
theorem evalLaurent_neg (x : K) (f : LaurentPolynomial K) :
    evalLaurent x (-f) = -evalLaurent x f := by
  rw [← neg_one_smul K f, evalLaurent_smul, neg_one_mul]

/-- Pointwise Laurent evaluation commutes with subtraction. -/
@[simp, grind =]
theorem evalLaurent_sub (x : K) (f g : LaurentPolynomial K) :
    evalLaurent x (f - g) = evalLaurent x f - evalLaurent x g := by
  rw [sub_eq_add_neg, evalLaurent_add, evalLaurent_neg, sub_eq_add_neg]

/-- At any nonzero `x : K`, `evalLaurent x` agrees with the localization evaluation ring
homomorphism `LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x hx)`. -/
theorem evalLaurent_eq_eval₂ {x : K} (hx : x ≠ 0) (f : LaurentPolynomial K) :
    evalLaurent x f = LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x hx) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | C_mul_T n r => simp

/-- At any nonzero `x : K`, `evalLaurent x` is multiplicative on `LaurentPolynomial K`. -/
theorem evalLaurent_mul {x : K} (hx : x ≠ 0) (f g : LaurentPolynomial K) :
    evalLaurent x (f * g) = evalLaurent x f * evalLaurent x g := by
  rw [evalLaurent_eq_eval₂ hx, evalLaurent_eq_eval₂ hx, evalLaurent_eq_eval₂ hx, map_mul]

/-- Evaluating an embedded ordinary polynomial `p.toLaurent` via `evalLaurent` agrees with
`Polynomial.eval` at every `x : K`. -/
@[simp, grind =]
theorem evalLaurent_toLaurent (x : K) (p : Polynomial K) :
    evalLaurent x p.toLaurent = p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, evalLaurent_add, Polynomial.eval_add, hp₁, hp₂]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, evalLaurent_C_mul_T, zpow_natCast, Polynomial.eval_monomial]

/-- At any nonzero `x : K`, evaluating `LaurentPolynomial.invert f` at `x` equals evaluating `f`
at `x⁻¹`. -/
theorem evalLaurent_invert {x : K} (hx : x ≠ 0) (f : LaurentPolynomial K) :
    evalLaurent x (LaurentPolynomial.invert f) = evalLaurent x⁻¹ f := by
  rw [evalLaurent_eq_eval₂ hx, evalLaurent_eq_eval₂ (inv_ne_zero hx)]
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | C_mul_T n r => simp [inv_zpow']

/-- The forward $q$-shift `K`-linear endomorphism on `LaurentPolynomial K`, mapping
$C(r) T^n \mapsto C(r q^n) T^n$. -/
def qShiftPlusLaurent (q : K) : Module.End K (LaurentPolynomial K) where
  toFun f := f.coeff.sum fun n r ↦ LaurentPolynomial.C (r * q ^ n) * LaurentPolynomial.T n
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun n r₁ r₂ ↦ by simp [add_mul])
  map_smul' c f := by
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.sum_smul_index' (g := f.coeff) (by simp), LaurentPolynomial.smul_eq_C_mul,
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun n r ↦ ?_
    rw [smul_eq_mul, ← mul_assoc, ← map_mul, mul_assoc]

/-- Finitely supported sum formula for `qShiftPlusLaurent`. -/
theorem qShiftPlusLaurent_def (q : K) (f : LaurentPolynomial K) :
    qShiftPlusLaurent q f =
      f.coeff.sum fun n r ↦ LaurentPolynomial.C (r * q ^ n) * LaurentPolynomial.T n :=
  rfl

/-- Evaluation formula for `qShiftPlusLaurent` on `f : LaurentPolynomial K`. -/
theorem qShiftPlusLaurent_apply (q : K) (f : LaurentPolynomial K) :
    qShiftPlusLaurent q f =
      f.coeff.sum fun n r ↦ LaurentPolynomial.C (r * q ^ n) * LaurentPolynomial.T n :=
  rfl

/-- Action of `qShiftPlusLaurent` on a Laurent monomial `C r * T n`. -/
@[simp, grind =]
theorem qShiftPlusLaurent_C_mul_T (q r : K) (n : ℤ) :
    qShiftPlusLaurent q (LaurentPolynomial.C r * LaurentPolynomial.T n) =
      LaurentPolynomial.C (r * q ^ n) * LaurentPolynomial.T n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, qShiftPlusLaurent_def]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

/-- Action of `qShiftPlusLaurent` on a constant Laurent polynomial `C r`. -/
@[simp, grind =]
theorem qShiftPlusLaurent_C (q r : K) :
    qShiftPlusLaurent q (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  simpa using qShiftPlusLaurent_C_mul_T q r 0

/-- Action of `qShiftPlusLaurent` on a Laurent generator power `T n`. -/
@[simp, grind =]
theorem qShiftPlusLaurent_T (q : K) (n : ℤ) :
    qShiftPlusLaurent q (LaurentPolynomial.T n) =
      LaurentPolynomial.C (q ^ n) * LaurentPolynomial.T n := by
  simpa using qShiftPlusLaurent_C_mul_T q 1 n

/-- Action of `qShiftPlusLaurent` on the embedded image `p.toLaurent` of a polynomial. -/
@[simp, grind =]
theorem qShiftPlusLaurent_toLaurent (q : K) (p : Polynomial K) :
    qShiftPlusLaurent q p.toLaurent = (p.comp (Polynomial.C q * Polynomial.X)).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.add_comp, map_add, hp₁, hp₂]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, qShiftPlusLaurent_C_mul_T, zpow_natCast,
      Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.toLaurent_C_mul_X_pow]

/-- Pointwise Laurent evaluation intertwines `qShiftPlusLaurent q` with multiplication of the
evaluation point by `q`. -/
@[simp, grind =]
theorem evalLaurent_qShiftPlusLaurent (q x : K) (f : LaurentPolynomial K) :
    evalLaurent x (qShiftPlusLaurent q f) = evalLaurent (q * x) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | C_mul_T n r =>
    rw [qShiftPlusLaurent_C_mul_T, evalLaurent_C_mul_T, evalLaurent_C_mul_T, mul_zpow, mul_assoc]

/-- The backward $q$-shift `K`-linear endomorphism on `LaurentPolynomial K`, defined as
`qShiftPlusLaurent q⁻¹`. -/
def qShiftMinusLaurent (q : K) : Module.End K (LaurentPolynomial K) :=
  qShiftPlusLaurent q⁻¹

/-- Unfolding identity for `qShiftMinusLaurent` in terms of `qShiftPlusLaurent`. -/
theorem qShiftMinusLaurent_def (q : K) : qShiftMinusLaurent q = qShiftPlusLaurent q⁻¹ :=
  rfl

/-- Evaluation formula for `qShiftMinusLaurent` on `f : LaurentPolynomial K`. -/
theorem qShiftMinusLaurent_apply (q : K) (f : LaurentPolynomial K) :
    qShiftMinusLaurent q f = qShiftPlusLaurent q⁻¹ f :=
  rfl

/-- Action of `qShiftMinusLaurent` on a Laurent monomial `C r * T n`. -/
@[simp, grind =]
theorem qShiftMinusLaurent_C_mul_T (q r : K) (n : ℤ) :
    qShiftMinusLaurent q (LaurentPolynomial.C r * LaurentPolynomial.T n) =
      LaurentPolynomial.C (r * (q ^ n)⁻¹) * LaurentPolynomial.T n := by
  rw [qShiftMinusLaurent_apply, qShiftPlusLaurent_C_mul_T, inv_zpow]

/-- Action of `qShiftMinusLaurent` on a constant Laurent polynomial `C r`. -/
@[simp, grind =]
theorem qShiftMinusLaurent_C (q r : K) :
    qShiftMinusLaurent q (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [qShiftMinusLaurent_apply, qShiftPlusLaurent_C]

/-- Action of `qShiftMinusLaurent` on a Laurent generator power `T n`. -/
@[simp, grind =]
theorem qShiftMinusLaurent_T (q : K) (n : ℤ) :
    qShiftMinusLaurent q (LaurentPolynomial.T n) =
      LaurentPolynomial.C ((q ^ n)⁻¹) * LaurentPolynomial.T n := by
  rw [qShiftMinusLaurent_apply, qShiftPlusLaurent_T, inv_zpow]

/-- Action of `qShiftMinusLaurent` on the embedded image `p.toLaurent` of a polynomial. -/
@[simp, grind =]
theorem qShiftMinusLaurent_toLaurent (q : K) (p : Polynomial K) :
    qShiftMinusLaurent q p.toLaurent = (p.comp (Polynomial.C q⁻¹ * Polynomial.X)).toLaurent := by
  rw [qShiftMinusLaurent_apply, qShiftPlusLaurent_toLaurent]

/-- Pointwise Laurent evaluation intertwines `qShiftMinusLaurent q` with multiplication of the
evaluation point by `q⁻¹`. -/
@[simp, grind =]
theorem evalLaurent_qShiftMinusLaurent (q x : K) (f : LaurentPolynomial K) :
    evalLaurent x (qShiftMinusLaurent q f) = evalLaurent (q⁻¹ * x) f := by
  rw [qShiftMinusLaurent_apply, evalLaurent_qShiftPlusLaurent]

/-- The $q$-difference operator $X = (T - q) T^- + (q - b T) \mathcal{I}$ as a `K`-linear
endomorphism of `LaurentPolynomial K`. -/
def opXLaurent (b q : K) : Module.End K (LaurentPolynomial K) where
  toFun f :=
    (LaurentPolynomial.T 1 - LaurentPolynomial.C q) * qShiftMinusLaurent q f +
      (LaurentPolynomial.C q - LaurentPolynomial.C b * LaurentPolynomial.T 1) * f
  map_add' f g := by simp only [map_add, mul_add, add_add_add_comm]
  map_smul' c f := by
    rw [RingHom.id_apply, map_smul]
    simp only [LaurentPolynomial.smul_eq_C_mul]
    ring

/-- Endomorphism-level definition of `opXLaurent`. -/
theorem opXLaurent_def (b q : K) (f : LaurentPolynomial K) :
    opXLaurent b q f =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C q) * qShiftMinusLaurent q f +
        (LaurentPolynomial.C q - LaurentPolynomial.C b * LaurentPolynomial.T 1) * f :=
  rfl

/-- Evaluation formula for `opXLaurent` on a Laurent polynomial `f`. -/
@[grind =]
theorem opXLaurent_apply (b q : K) (f : LaurentPolynomial K) :
    opXLaurent b q f =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C q) * qShiftMinusLaurent q f +
        (LaurentPolynomial.C q - LaurentPolynomial.C b * LaurentPolynomial.T 1) * f :=
  rfl

/-- The $q$-difference operator
$Y = (T - a^{-1} q) T^+ + (a^{-1} q - b^{-1} T) \mathcal{I}$ as a `K`-linear endomorphism of
`LaurentPolynomial K`. -/
def opYLaurent (a b q : K) : Module.End K (LaurentPolynomial K) where
  toFun f :=
    (LaurentPolynomial.T 1 - LaurentPolynomial.C (a⁻¹ * q)) * qShiftPlusLaurent q f +
      (LaurentPolynomial.C (a⁻¹ * q) - LaurentPolynomial.C b⁻¹ * LaurentPolynomial.T 1) * f
  map_add' f g := by simp only [map_add, mul_add, add_add_add_comm]
  map_smul' c f := by
    rw [RingHom.id_apply, map_smul]
    simp only [LaurentPolynomial.smul_eq_C_mul]
    ring

/-- Endomorphism-level definition of `opYLaurent`. -/
theorem opYLaurent_def (a b q : K) (f : LaurentPolynomial K) :
    opYLaurent a b q f =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (a⁻¹ * q)) * qShiftPlusLaurent q f +
        (LaurentPolynomial.C (a⁻¹ * q) - LaurentPolynomial.C b⁻¹ * LaurentPolynomial.T 1) * f :=
  rfl

/-- Evaluation formula for `opYLaurent` on a Laurent polynomial `f`. -/
@[grind =]
theorem opYLaurent_apply (a b q : K) (f : LaurentPolynomial K) :
    opYLaurent a b q f =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (a⁻¹ * q)) * qShiftPlusLaurent q f +
        (LaurentPolynomial.C (a⁻¹ * q) - LaurentPolynomial.C b⁻¹ * LaurentPolynomial.T 1) * f :=
  rfl

/-- The $q$-difference operator $Z = (1 - q T^{-1}) T^- + (q T^{-1} - b) \mathcal{I}$ as a
`K`-linear endomorphism of `LaurentPolynomial K`. -/
def opZLaurent (b q : K) : Module.End K (LaurentPolynomial K) where
  toFun f :=
    (1 - LaurentPolynomial.C q * LaurentPolynomial.T (-1)) * qShiftMinusLaurent q f +
      (LaurentPolynomial.C q * LaurentPolynomial.T (-1) - LaurentPolynomial.C b) * f
  map_add' f g := by simp only [map_add, mul_add, add_add_add_comm]
  map_smul' c f := by
    rw [RingHom.id_apply, map_smul]
    simp only [LaurentPolynomial.smul_eq_C_mul]
    ring

/-- Endomorphism-level definition of `opZLaurent`. -/
theorem opZLaurent_def (b q : K) (f : LaurentPolynomial K) :
    opZLaurent b q f =
      (1 - LaurentPolynomial.C q * LaurentPolynomial.T (-1)) * qShiftMinusLaurent q f +
        (LaurentPolynomial.C q * LaurentPolynomial.T (-1) - LaurentPolynomial.C b) * f :=
  rfl

/-- Evaluation formula for `opZLaurent` on a Laurent polynomial `f`. -/
@[grind =]
theorem opZLaurent_apply (b q : K) (f : LaurentPolynomial K) :
    opZLaurent b q f =
      (1 - LaurentPolynomial.C q * LaurentPolynomial.T (-1)) * qShiftMinusLaurent q f +
        (LaurentPolynomial.C q * LaurentPolynomial.T (-1) - LaurentPolynomial.C b) * f :=
  rfl

/-- On `LaurentPolynomial K`, the operator `opZLaurent` factors as $Z f = T^{-1} X f$. -/
theorem opZLaurent_apply_eq_T_neg_one_mul_opXLaurent (b q : K) (f : LaurentPolynomial K) :
    opZLaurent b q f = LaurentPolynomial.T (-1) * opXLaurent b q f := by
  rw [opZLaurent_apply, opXLaurent_apply, mul_add, ← mul_assoc, ← mul_assoc]
  have h1 :
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) *
          (LaurentPolynomial.T 1 - LaurentPolynomial.C q) =
        1 - LaurentPolynomial.C q * LaurentPolynomial.T (-1) := by
    rw [mul_sub, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      LaurentPolynomial.T_mul]
  have h2 :
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) *
          (LaurentPolynomial.C q - LaurentPolynomial.C b * LaurentPolynomial.T 1) =
        LaurentPolynomial.C q * LaurentPolynomial.T (-1) - LaurentPolynomial.C b := by
    rw [mul_sub, LaurentPolynomial.T_mul, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc,
      add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [h1, h2]

/-- At any nonzero `x : K`, `evalLaurent x` intertwines `opXLaurent` with `opXFun`. -/
theorem evalLaurent_opXLaurent (b q : K) (f : LaurentPolynomial K) {x : K} (hx : x ≠ 0) :
    evalLaurent x (opXLaurent b q f) = opXFun b q (fun y ↦ evalLaurent y f) x := by
  rw [opXLaurent_apply, evalLaurent_add, evalLaurent_mul hx, evalLaurent_mul hx]
  simp [evalLaurent_mul hx]

/-- At any nonzero `x : K`, `evalLaurent x` intertwines `opYLaurent` with `opYFun`. -/
theorem evalLaurent_opYLaurent (a b q : K) (f : LaurentPolynomial K) {x : K} (hx : x ≠ 0) :
    evalLaurent x (opYLaurent a b q f) = opYFun a b q (fun y ↦ evalLaurent y f) x := by
  rw [opYLaurent_apply, evalLaurent_add, evalLaurent_mul hx, evalLaurent_mul hx]
  simp [evalLaurent_mul hx]

/-- At any nonzero `x : K`, `evalLaurent x` intertwines `opZLaurent` with `opZFun`. -/
theorem evalLaurent_opZLaurent (b q : K) (f : LaurentPolynomial K) {x : K} (hx : x ≠ 0) :
    evalLaurent x (opZLaurent b q f) = opZFun b q (fun y ↦ evalLaurent y f) x := by
  rw [opZLaurent_apply, evalLaurent_add, evalLaurent_mul hx, evalLaurent_mul hx]
  simp [evalLaurent_mul hx]

end

end Papers.arxiv_2210_15260
