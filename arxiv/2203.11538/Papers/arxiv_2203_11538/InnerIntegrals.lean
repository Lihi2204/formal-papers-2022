module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_11538.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Inner Integral Formulae and Recurrences (Appendix A.2, Part 1)

Formalization of Remark 8, Lemma 14, Lemma 15, and the general inner-integral recurrence
from Kanduč's isoparametric 3D BEM paper (`arXiv:2203.11538`), using standard Lean axioms.

## Main declarations

- `hasDerivAt_quadR2`, `hasDerivAt_quadR2_zpow`, `hasDerivAt_exchange`,
  `intervalIntegral_exchange`: Derivatives of `R(x, y)^p` and `formSwap Q` symmetries (Remark 8).
- `innerPoly`, `innerCoeffRec`, `innerAntiderivNegOneZero`, `innerAntiderivNegOne`,
  `hasDerivAt_innerAntiderivNegOne`, `integral_quadR2_inv_mul_pow`, `outerAntiderivNegOne`:
  Homogeneous polynomials `P_k`, coefficients `C_k`, and antiderivatives for `p = -1` (Lemma 14).
- `coeffD`, `coeffE`, `innerAntiderivOddNegZero`, `innerAntiderivOddNegOne`,
  `hasDerivAt_innerAntiderivOddNegZero`, `hasDerivAt_innerAntiderivOddNegOne`: Closed-form
  antiderivatives for odd `p ≤ -3`, `q ∈ {0, 1}` and `y`-variable counterparts (Lemma 15).
- `innerAntideriv`, `innerAntideriv_recurrence`, `hasDerivAt_innerAntideriv`,
  `integral_quadR2_pow_mul_pow`, `integral_quadR2_pow_recurrence`, `outerAntideriv`,
  `hasDerivAt_outerAntideriv`: General recursive antiderivatives and integral recurrence.
-/

public section

namespace Papers.arxiv_2203_11538

/-! ### Derivatives of `quadR2` and Remark 8 (Variable Exchange Symmetry) -/

/-- Derivative of `t ↦ Q.eval t y` equals `2 a x + b y`. -/
lemma hasDerivAt_quad_eval (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ Q.eval t y) (2 * Q.a * x + Q.b * y) x := by
  rw [show (fun t ↦ Q.eval t y) = fun t ↦ Q.a * t ^ 2 + Q.b * t * y + Q.c * y ^ 2 from
    funext fun t ↦ TauCeti.BinaryQuadraticForm.eval_def Q t y]
  have h1 := (hasDerivAt_pow 2 x).const_mul Q.a
  have h2 := ((hasDerivAt_id' x).const_mul Q.b).mul_const y
  convert (h1.fun_add h2).fun_add (hasDerivAt_const x (Q.c * y ^ 2)) using 1
  ring

/-- Derivative of `t ↦ quadR2 Q t y` at `(x, y) ≠ (0, 0)` equals `(2 a x + b y) / (2 R)`. -/
lemma hasDerivAt_quadR2 {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ quadR2 Q t y) ((2 * Q.a * x + Q.b * y) / (2 * quadR2 Q x y)) x := by
  rw [show (fun t ↦ quadR2 Q t y) = fun t ↦ Real.sqrt (Q.eval t y) from
    funext fun t ↦ quadR2_def Q t y]
  have hcomp : HasDerivAt (fun t ↦ Real.sqrt (Q.eval t y))
      (1 / (2 * Real.sqrt (Q.eval x y)) * (2 * Q.a * x + Q.b * y)) x :=
    (Real.hasDerivAt_sqrt (hQ.eval_pos hxy).ne').comp x (hasDerivAt_quad_eval Q x y)
  convert hcomp using 1; rw [quadR2_def]; ring

/-- Derivative of `t ↦ (quadR2 Q t y) ^ p` at `(x, y) ≠ (0, 0)` equals
`(p / 2) R^{p - 2} (2 a x + b y)`. -/
lemma hasDerivAt_quadR2_zpow {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) (p : ℤ)
    {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ quadR2 Q t y ^ p)
      ((p : ℝ) / 2 * quadR2 Q x y ^ (p - 2) * (2 * Q.a * x + Q.b * y)) x := by
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero hxy
  have hz : HasDerivAt (fun r : ℝ ↦ r ^ p) ((p : ℝ) * quadR2 Q x y ^ (p - 1)) (quadR2 Q x y) :=
    hasDerivAt_zpow p _ (Or.inl hR)
  have hcomp := hz.comp x (hasDerivAt_quadR2 hQ hxy)
  change HasDerivAt (fun t ↦ quadR2 Q t y ^ p) _ x at hcomp
  convert hcomp using 1
  have hsub : quadR2 Q x y ^ (p - 1) / quadR2 Q x y = quadR2 Q x y ^ (p - 2) := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ hR (p - 1)]; congr 1; omega
  rw [← hsub]; ring

/-- Continuity of `x ↦ quadR2 Q x y ^ p * x ^ q` for fixed `y ≠ 0`. -/
lemma continuous_quadR2_zpow_mul_pow {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q : ℕ) {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x ↦ quadR2 Q x y ^ p * x ^ q) := by
  have hRcont : Continuous (fun x ↦ quadR2 Q x y) := by
    rw [show (fun x ↦ quadR2 Q x y) =
      fun x ↦ Real.sqrt (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) from
      funext fun x ↦ by rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]]
    fun_prop
  exact (hRcont.zpow₀ p fun _ ↦ Or.inl (hQ.quadR2_ne_zero (Or.inr hy))).mul (continuous_pow q)

/-- Exchange symmetry for antiderivatives (Remark 8): any `x`-antiderivative `F` constructed for
the swapped quadratic form `formSwap Q` yields a `y`-antiderivative for `Q` upon exchanging
`x` and `y`. -/
theorem hasDerivAt_exchange {Q : TauCeti.BinaryQuadraticForm ℝ} {p : ℤ} {r : ℕ}
    {F : ℝ → ℝ → ℝ} {x y : ℝ}
    (hF : HasDerivAt (fun t ↦ F t x) (quadR2 (formSwap Q) y x ^ p * y ^ r) y) :
    HasDerivAt (fun t ↦ F t x) (quadR2 Q x y ^ p * y ^ r) y := by
  simpa [formSwap_quadR2] using hF

/-- Definite-integral exchange symmetry between `Q` and `formSwap Q` (Remark 8). -/
theorem intervalIntegral_exchange (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (r : ℕ)
    (x y₀ y₁ : ℝ) :
    ∫ y in y₀..y₁, quadR2 Q x y ^ p * y ^ r =
      ∫ y in y₀..y₁, quadR2 (formSwap Q) y x ^ p * y ^ r := by
  congr 1; exact funext fun y ↦ by rw [formSwap_quadR2]

/-! ### Lemma 14: Border Case `p = -1` -/

/-- Recursive family of bivariate homogeneous polynomials for Lemma 14, shifted in index so that
`innerPoly Q 0 = P_{-1} = 0`, `innerPoly Q 1 = P_0 = 1 / a`, and `innerPoly Q (k + 1) = P_k`. -/
noncomputable def innerPoly (Q : TauCeti.BinaryQuadraticForm ℝ) : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 0
  | 1 => MvPolynomial.C (1 / Q.a)
  | q + 2 =>
      MvPolynomial.C (1 / (Q.a * ((q + 2 : ℕ) : ℝ))) *
        (MvPolynomial.X (0 : Fin 2) ^ (q + 1) -
          MvPolynomial.C (Q.b * (2 * ((q + 1 : ℕ) : ℝ) + 1) / 2) *
            MvPolynomial.X (1 : Fin 2) * innerPoly Q (q + 1) -
          MvPolynomial.C (Q.c * ((q + 1 : ℕ) : ℝ)) *
            MvPolynomial.X (1 : Fin 2) ^ 2 * innerPoly Q q)

@[simp]
lemma innerPoly_zero (Q : TauCeti.BinaryQuadraticForm ℝ) : innerPoly Q 0 = 0 := by rfl

@[simp]
lemma innerPoly_one (Q : TauCeti.BinaryQuadraticForm ℝ) :
    innerPoly Q 1 = MvPolynomial.C (1 / Q.a) := by rfl

lemma innerPoly_add_two (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) :
    innerPoly Q (q + 2) =
      MvPolynomial.C (1 / (Q.a * ((q + 2 : ℕ) : ℝ))) *
        (MvPolynomial.X (0 : Fin 2) ^ (q + 1) -
          MvPolynomial.C (Q.b * (2 * ((q + 1 : ℕ) : ℝ) + 1) / 2) *
            MvPolynomial.X (1 : Fin 2) * innerPoly Q (q + 1) -
          MvPolynomial.C (Q.c * ((q + 1 : ℕ) : ℝ)) *
            MvPolynomial.X (1 : Fin 2) ^ 2 * innerPoly Q q) := by rfl

/-- Each polynomial `P_k = innerPoly Q (k + 1)` (`k : ℕ`) is homogeneous of degree `k`. -/
theorem isHomogeneous_innerPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (k : ℕ) :
    (innerPoly Q (k + 1)).IsHomogeneous k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [innerPoly_one]; exact MvPolynomial.isHomogeneous_C (Fin 2) (1 / Q.a)
    | m + 1 =>
      rw [innerPoly_add_two]
      have hX0 : (MvPolynomial.X (0 : Fin 2) ^ (m + 1) :
          MvPolynomial (Fin 2) ℝ).IsHomogeneous (m + 1) := by
        simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 2)).pow (m + 1)
      have hterm1 :
          (MvPolynomial.C (Q.b * (2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) *
            MvPolynomial.X (1 : Fin 2) * innerPoly Q (m + 1)).IsHomogeneous (m + 1) := by
        rw [mul_assoc]
        have h := (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).mul (ih m (by omega))
        rw [show 1 + m = m + 1 by omega] at h
        exact MvPolynomial.IsHomogeneous.C_mul h _
      have hterm2 :
          (MvPolynomial.C (Q.c * ((m + 1 : ℕ) : ℝ)) *
            MvPolynomial.X (1 : Fin 2) ^ 2 * innerPoly Q m).IsHomogeneous (m + 1) := by
        cases m with
        | zero => simpa [innerPoly_zero] using MvPolynomial.isHomogeneous_zero (Fin 2) ℝ 1
        | succ m' =>
          rw [mul_assoc]
          have h := ((MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow 2).mul
            (ih m' (by omega))
          rw [show 1 * 2 + m' = m' + 1 + 1 by omega] at h
          exact MvPolynomial.IsHomogeneous.C_mul h _
      exact MvPolynomial.IsHomogeneous.C_mul ((hX0.sub hterm1).sub hterm2) _

/-- Recursive family of scalar coefficients for Lemma 14, shifted in index so that
`innerCoeffRec Q 0 = C_{-1} = 1`, `innerCoeffRec Q 1 = C_0 = -b / (2a)`, and
`innerCoeffRec Q (k + 1) = C_k`. -/
noncomputable def innerCoeffRec (Q : TauCeti.BinaryQuadraticForm ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -Q.b / (2 * Q.a)
  | q + 2 =>
      (1 / (Q.a * ((q + 2 : ℕ) : ℝ))) *
        (-(Q.b * (2 * ((q + 1 : ℕ) : ℝ) + 1) / 2) * innerCoeffRec Q (q + 1) -
          Q.c * ((q + 1 : ℕ) : ℝ) * innerCoeffRec Q q)

@[simp]
lemma innerCoeffRec_zero (Q : TauCeti.BinaryQuadraticForm ℝ) : innerCoeffRec Q 0 = 1 := by rfl

@[simp]
lemma innerCoeffRec_one (Q : TauCeti.BinaryQuadraticForm ℝ) :
    innerCoeffRec Q 1 = -Q.b / (2 * Q.a) := by rfl

lemma innerCoeffRec_add_two (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) :
    innerCoeffRec Q (q + 2) =
      (1 / (Q.a * ((q + 2 : ℕ) : ℝ))) *
        (-(Q.b * (2 * ((q + 1 : ℕ) : ℝ) + 1) / 2) * innerCoeffRec Q (q + 1) -
          Q.c * ((q + 1 : ℕ) : ℝ) * innerCoeffRec Q q) := by rfl

/-- Logarithmic antiderivative `I_{-1,0}^{(1)} = (1 / √a) log(2 √a R + 2 a x + b y)` for
`R^{-1}` (Lemma 14). -/
noncomputable def innerAntiderivNegOneZero (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) : ℝ :=
  (1 / Real.sqrt Q.a) * Real.log (2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y)

lemma innerAntiderivNegOneZero_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    innerAntiderivNegOneZero Q x y =
      (1 / Real.sqrt Q.a) *
        Real.log (2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y) := by rfl

/-- Antiderivative `I_{-1,q}^{(1)} = R P_{q-1}(x, y) + C_{q-1} y^q I_{-1,0}^{(1)}` for
`R^{-1} x^q` (Lemma 14). -/
noncomputable def innerAntiderivNegOne (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) (x y : ℝ) : ℝ :=
  quadR2 Q x y * MvPolynomial.eval ![x, y] (innerPoly Q q) +
    innerCoeffRec Q q * y ^ q * innerAntiderivNegOneZero Q x y

lemma innerAntiderivNegOne_def (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) (x y : ℝ) :
    innerAntiderivNegOne Q q x y =
      quadR2 Q x y * MvPolynomial.eval ![x, y] (innerPoly Q q) +
        innerCoeffRec Q q * y ^ q * innerAntiderivNegOneZero Q x y := by rfl

@[simp]
lemma innerAntiderivNegOne_zero (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    innerAntiderivNegOne Q 0 x y = innerAntiderivNegOneZero Q x y := by
  rw [innerAntiderivNegOne_def, innerPoly_zero, innerCoeffRec_zero]; simp

lemma innerAntiderivNegOne_one (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    innerAntiderivNegOne Q 1 x y =
      (1 / Q.a) * quadR2 Q x y - (Q.b / (2 * Q.a)) * y * innerAntiderivNegOneZero Q x y := by
  rw [innerAntiderivNegOne_def, innerPoly_one, innerCoeffRec_one]
  simp only [MvPolynomial.eval_C, pow_one]; ring

/-- Recurrence relation satisfied by `innerAntiderivNegOne` for `q + 2`. -/
lemma innerAntiderivNegOne_add_two (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) (x y : ℝ) :
    innerAntiderivNegOne Q (q + 2) x y =
      (1 / (Q.a * ((q + 2 : ℕ) : ℝ))) *
        (quadR2 Q x y * x ^ (q + 1) -
          (Q.b * (2 * ((q + 1 : ℕ) : ℝ) + 1) / 2) * y * innerAntiderivNegOne Q (q + 1) x y -
          Q.c * ((q + 1 : ℕ) : ℝ) * y ^ 2 * innerAntiderivNegOne Q q x y) := by
  rw [innerAntiderivNegOne_def, innerAntiderivNegOne_def, innerAntiderivNegOne_def,
    innerPoly_add_two, innerCoeffRec_add_two]
  simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Strict positivity of the logarithm argument `2 √a R + 2 a x + b y` whenever `y ≠ 0 ∨ 0 < x`. -/
theorem two_sqrt_a_quadR2_add_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x y : ℝ} (hxy : y ≠ 0 ∨ 0 < x) :
    0 < 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y := by
  have ha : 0 < Q.a := hQ.a_pos
  have hRnn : 0 ≤ quadR2 Q x y := quadR2_nonneg Q x y
  have hterm_nn : 0 ≤ 2 * Real.sqrt Q.a * quadR2 Q x y := by positivity
  by_cases hy : y = 0
  · subst hy
    have hx : 0 < x := hxy.resolve_left (by simp)
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hx]
  · have h1 : (2 * Real.sqrt Q.a * quadR2 Q x y) ^ 2 = 4 * Q.a * Q.eval x y := by
      calc (2 * Real.sqrt Q.a * quadR2 Q x y) ^ 2
          = 4 * (Real.sqrt Q.a ^ 2) * (quadR2 Q x y ^ 2) := by ring
        _ = 4 * Q.a * Q.eval x y := by rw [Real.sq_sqrt ha.le, hQ.quadR2_sq]
    have hsq_gt : (2 * Q.a * x + Q.b * y) ^ 2 < (2 * Real.sqrt Q.a * quadR2 Q x y) ^ 2 := by
      rw [h1, quad_four_a_mul]
      linarith [mul_pos hQ.four_a_c_sub_b_sq_pos (sq_pos_of_ne_zero hy)]
    nlinarith [sq_nonneg (2 * Real.sqrt Q.a * quadR2 Q x y + (2 * Q.a * x + Q.b * y))]

/-- Derivative of `I_{-1,0}^{(1)}` with respect to `x` equals `R^{-1}` (Lemma 14, base case). -/
theorem hasDerivAt_innerAntiderivNegOneZero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {x y : ℝ} (hxy : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ innerAntiderivNegOneZero Q t y) (quadR2 Q x y ^ (-1 : ℤ)) x := by
  have hnz : x ≠ 0 ∨ y ≠ 0 := hxy.elim Or.inr (fun hx ↦ Or.inl hx.ne')
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero hnz
  have hsqa_ne : Real.sqrt Q.a ≠ 0 := (Real.sqrt_pos.mpr hQ.a_pos).ne'
  have hsqa : Real.sqrt Q.a ^ 2 = Q.a := Real.sq_sqrt hQ.a_pos.le
  set arg : ℝ := 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y
  have harg_ne : arg ≠ 0 := (two_sqrt_a_quadR2_add_pos hQ hxy).ne'
  have harg := (((hasDerivAt_quadR2 hQ hnz).const_mul (2 * Real.sqrt Q.a)).fun_add
    ((hasDerivAt_id' x).const_mul (2 * Q.a))).fun_add (hasDerivAt_const x (Q.b * y))
  have hmul := (harg.log harg_ne).const_mul (1 / Real.sqrt Q.a)
  rw [show (fun t ↦ innerAntiderivNegOneZero Q t y) =
    fun t ↦ (1 / Real.sqrt Q.a) *
      Real.log (2 * Real.sqrt Q.a * quadR2 Q t y + 2 * Q.a * t + Q.b * y) from
    funext fun t ↦ innerAntiderivNegOneZero_def Q t y]
  convert hmul using 1
  have hderiv :
      2 * Real.sqrt Q.a * ((2 * Q.a * x + Q.b * y) / (2 * quadR2 Q x y)) + 2 * Q.a * 1 + 0 =
        Real.sqrt Q.a * arg / quadR2 Q x y := by
    field_simp [hR]
    simp only [arg]
    have hmul_sq : Real.sqrt Q.a * (2 * Real.sqrt Q.a * quadR2 Q x y) = 2 * Q.a * quadR2 Q x y := by
      calc Real.sqrt Q.a * (2 * Real.sqrt Q.a * quadR2 Q x y)
          = 2 * Real.sqrt Q.a ^ 2 * quadR2 Q x y := by ring
        _ = 2 * Q.a * quadR2 Q x y := by rw [hsqa]
    linarith
  rw [zpow_neg_one, hderiv, show 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y =
    arg from rfl]
  field_simp [hR, hsqa_ne, harg_ne]

/-- Derivative of `I_{-1,q}^{(1)}` with respect to `x` equals `R^{-1} x^q` (Lemma 14). -/
theorem hasDerivAt_innerAntiderivNegOne {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (q : ℕ) {x y : ℝ} (hxy : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ innerAntiderivNegOne Q q t y) (quadR2 Q x y ^ (-1 : ℤ) * x ^ q) x := by
  have hnz : x ≠ 0 ∨ y ≠ 0 := hxy.elim Or.inr (fun hx ↦ Or.inl hx.ne')
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero hnz
  have ha : Q.a ≠ 0 := hQ.a_pos.ne'
  have hRsq : quadR2 Q x y ^ 2 = Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2 := by
    rw [hQ.quadR2_sq, TauCeti.BinaryQuadraticForm.eval_def]
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    match q with
    | 0 =>
      rw [show (fun t ↦ innerAntiderivNegOne Q 0 t y) = fun t ↦ innerAntiderivNegOneZero Q t y from
        funext fun t ↦ innerAntiderivNegOne_zero Q t y, pow_zero, mul_one]
      exact hasDerivAt_innerAntiderivNegOneZero hQ hxy
    | 1 =>
      rw [show (fun t ↦ innerAntiderivNegOne Q 1 t y) = fun t ↦ (1 / Q.a) * quadR2 Q t y -
        (Q.b / (2 * Q.a)) * y * innerAntiderivNegOneZero Q t y from
        funext fun t ↦ innerAntiderivNegOne_one Q t y, pow_one]
      have h1 := (hasDerivAt_quadR2 hQ hnz).const_mul (1 / Q.a)
      have h2 := (hasDerivAt_innerAntiderivNegOneZero hQ hxy).const_mul ((Q.b / (2 * Q.a)) * y)
      convert h1.fun_sub h2 using 1
      rw [zpow_neg_one]; field_simp [ha, hR]; ring
    | m + 2 =>
      rw [show (fun t ↦ innerAntiderivNegOne Q (m + 2) t y) =
        fun t ↦ (1 / (Q.a * ((m + 2 : ℕ) : ℝ))) *
          (quadR2 Q t y * t ^ (m + 1) -
            (Q.b * (2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) * y * innerAntiderivNegOne Q (m + 1) t y -
            Q.c * ((m + 1 : ℕ) : ℝ) * y ^ 2 * innerAntiderivNegOne Q m t y) from
        funext fun t ↦ innerAntiderivNegOne_add_two Q m t y]
      have hRx := (hasDerivAt_quadR2 hQ hnz).fun_mul (hasDerivAt_pow (m + 1) x)
      have hIm1 := (ih (m + 1) (by omega)).const_mul
        ((Q.b * (2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) * y)
      have hIm := (ih m (by omega)).const_mul (Q.c * ((m + 1 : ℕ) : ℝ) * y ^ 2)
      convert ((hRx.fun_sub hIm1).fun_sub hIm).const_mul (1 / (Q.a * ((m + 2 : ℕ) : ℝ))) using 1
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [zpow_neg_one]
      field_simp [ha, hR, hm2_ne]
      rw [hRsq]
      push_cast
      ring

/-- Definite-integral FTC evaluation of `∫ x in x₀..x₁, R^{-1} x^q` (Lemma 14). -/
theorem integral_quadR2_inv_mul_pow {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (q : ℕ) {y : ℝ} (hy : y ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, quadR2 Q x y ^ (-1 : ℤ) * x ^ q =
      innerAntiderivNegOne Q q x₁ y - innerAntiderivNegOne Q q x₀ y :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ _ ↦ hasDerivAt_innerAntiderivNegOne hQ q (Or.inl hy))
    ((continuous_quadR2_zpow_mul_pow hQ (-1) q hy).intervalIntegrable x₀ x₁)

/-- Outer (`y`-variable) logarithmic antiderivative `I_{-1,0}^{(2)}` via `formSwap Q`. -/
noncomputable def outerAntiderivNegOneZero (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) : ℝ :=
  innerAntiderivNegOneZero (formSwap Q) y x

lemma outerAntiderivNegOneZero_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    outerAntiderivNegOneZero Q x y = innerAntiderivNegOneZero (formSwap Q) y x := by rfl

/-- Outer (`y`-variable) antiderivative `I_{-1,r}^{(2)}` via `formSwap Q`. -/
noncomputable def outerAntiderivNegOne (Q : TauCeti.BinaryQuadraticForm ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  innerAntiderivNegOne (formSwap Q) r y x

lemma outerAntiderivNegOne_def (Q : TauCeti.BinaryQuadraticForm ℝ) (r : ℕ) (x y : ℝ) :
    outerAntiderivNegOne Q r x y = innerAntiderivNegOne (formSwap Q) r y x := by rfl

theorem hasDerivAt_outerAntiderivNegOneZero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {x y : ℝ} (hxy : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ outerAntiderivNegOneZero Q x t) (quadR2 Q x y ^ (-1 : ℤ)) y := by
  rw [show (fun t ↦ outerAntiderivNegOneZero Q x t) =
    fun t ↦ innerAntiderivNegOneZero (formSwap Q) t x from
    funext fun t ↦ outerAntiderivNegOneZero_def Q x t]
  simpa [formSwap_quadR2] using hasDerivAt_innerAntiderivNegOneZero hQ.swap hxy

theorem hasDerivAt_outerAntiderivNegOne {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (r : ℕ) {x y : ℝ} (hxy : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ outerAntiderivNegOne Q r x t) (quadR2 Q x y ^ (-1 : ℤ) * y ^ r) y := by
  rw [show (fun t ↦ outerAntiderivNegOne Q r x t) =
    fun t ↦ innerAntiderivNegOne (formSwap Q) r t x from
    funext fun t ↦ outerAntiderivNegOne_def Q r x t]
  exact hasDerivAt_exchange (hasDerivAt_innerAntiderivNegOne hQ.swap r hxy)

/-! ### Lemma 15: Border Case `p ≤ -3`, `q = 0, 1` -/

/-- Coefficient `D_ℓ = -a (2ℓ + 6)` from Lemma 15. -/
def coeffD (Q : TauCeti.BinaryQuadraticForm ℝ) (ℓ : ℤ) : ℝ := -Q.a * (2 * (ℓ : ℝ) + 6)

lemma coeffD_def (Q : TauCeti.BinaryQuadraticForm ℝ) (ℓ : ℤ) :
    coeffD Q ℓ = -Q.a * (2 * (ℓ : ℝ) + 6) := by rfl

@[simp]
lemma coeffD_neg_three (Q : TauCeti.BinaryQuadraticForm ℝ) : coeffD Q (-3) = 0 := by
  rw [coeffD_def]; norm_num

/-- Coefficient `E_ℓ = -2 / ((4 a c - b²) (ℓ + 2))` from Lemma 15. -/
noncomputable def coeffE (Q : TauCeti.BinaryQuadraticForm ℝ) (ℓ : ℤ) : ℝ :=
  -2 / ((4 * Q.a * Q.c - Q.b ^ 2) * ((ℓ : ℝ) + 2))

lemma coeffE_def (Q : TauCeti.BinaryQuadraticForm ℝ) (ℓ : ℤ) :
    coeffE Q ℓ = -2 / ((4 * Q.a * Q.c - Q.b ^ 2) * ((ℓ : ℝ) + 2)) := by rfl

/-- Closed-form antiderivative `I_{p,0}^{(1)}` for odd `p ≤ -3` (Lemma 15). -/
noncomputable def innerAntiderivOddNegZero (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ((-p - 1).toNat / 2),
    (∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
      (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ))) *
      quadR2 Q x y ^ (p + 2 + 2 * (k : ℤ)) * (2 * Q.a * x + Q.b * y) *
      y ^ (p - (p + 2 + 2 * (k : ℤ)))

lemma innerAntiderivOddNegZero_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (x y : ℝ) :
    innerAntiderivOddNegZero Q p x y =
      ∑ k ∈ Finset.range ((-p - 1).toNat / 2),
        (∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
          (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ))) *
          quadR2 Q x y ^ (p + 2 + 2 * (k : ℤ)) * (2 * Q.a * x + Q.b * y) *
          y ^ (p - (p + 2 + 2 * (k : ℤ))) := by rfl

/-- One-step recurrence for `innerAntiderivOddNegZero` from `p` to `p + 2` (odd `p ≤ -3`). -/
lemma innerAntiderivOddNegZero_step (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≤ -3)
    (hodd : Odd p) {x y : ℝ} (hy : y ≠ 0) :
    innerAntiderivOddNegZero Q p x y =
      coeffE Q p * quadR2 Q x y ^ (p + 2) * (2 * Q.a * x + Q.b * y) * y ^ (-2 : ℤ) +
        coeffD Q p * coeffE Q p * y ^ (-2 : ℤ) * innerAntiderivOddNegZero Q (p + 2) x y := by
  obtain ⟨r, rfl⟩ := hodd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -r - 2 := ⟨(-r - 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hlen1 : (-(2 * r + 1) - 1).toNat / 2 = m + 1 := by
    rw [show -(2 * r + 1) - 1 = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; omega, Int.toNat_natCast]
    omega
  have hlen2 : (-(2 * r + 1 + 2) - 1).toNat / 2 = m := by
    rw [show -(2 * r + 1 + 2) - 1 = ((2 * m : ℕ) : ℤ) by push_cast; omega, Int.toNat_natCast]
    omega
  rw [innerAntiderivOddNegZero_def, innerAntiderivOddNegZero_def, hlen1, hlen2,
    Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
      one_mul]
    rw [show 2 * r + 1 - (2 * r + 1 + 2) = (-2 : ℤ) by omega]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hD : (∏ j ∈ Finset.range k, coeffD Q (2 * r + 1 + 2 * ((j + 1 : ℕ) : ℤ))) =
        ∏ j ∈ Finset.range k, coeffD Q (2 * r + 1 + 2 + 2 * (j : ℤ)) :=
      Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    have hE : (∏ j ∈ Finset.range (k + 1), coeffE Q (2 * r + 1 + 2 * ((j + 1 : ℕ) : ℤ))) =
        ∏ j ∈ Finset.range (k + 1), coeffE Q (2 * r + 1 + 2 + 2 * (j : ℤ)) :=
      Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    rw [hD, hE, show 2 * r + 1 + 2 + 2 * ((k + 1 : ℕ) : ℤ) =
        2 * r + 1 + 2 + 2 + 2 * (k : ℤ) by push_cast; ring]
    have hyexp : y ^ (2 * r + 1 - (2 * r + 1 + 2 + 2 + 2 * (k : ℤ))) =
        y ^ (-2 : ℤ) * y ^ (2 * r + 1 + 2 - (2 * r + 1 + 2 + 2 + 2 * (k : ℤ))) := by
      rw [← zpow_add₀ hy]; congr 1; omega
    rw [hyexp]; simp only [Nat.cast_zero, mul_zero, add_zero]; ring

/-- Closed-form antiderivative `I_{p,1}^{(1)}` for odd `p ≤ -3` (Lemma 15). -/
noncomputable def innerAntiderivOddNegOne (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (x y : ℝ) : ℝ :=
  (1 / (Q.a * ((p : ℝ) + 2))) * quadR2 Q x y ^ (p + 2) -
    (Q.b / (2 * Q.a)) * y * innerAntiderivOddNegZero Q p x y

lemma innerAntiderivOddNegOne_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (x y : ℝ) :
    innerAntiderivOddNegOne Q p x y =
      (1 / (Q.a * ((p : ℝ) + 2))) * quadR2 Q x y ^ (p + 2) -
        (Q.b / (2 * Q.a)) * y * innerAntiderivOddNegZero Q p x y := by rfl

/-- Core differentiation identity for `R^{p+2} (2 a x + b y)` used in Lemma 15. -/
private lemma hasDerivAt_quadR2_zpow_mul_lin {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) (p : ℤ) {x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ quadR2 Q t y ^ (p + 2) * (2 * Q.a * t + Q.b * y))
      (-coeffD Q p * quadR2 Q x y ^ (p + 2) -
        ((p : ℝ) + 2) / 2 * (4 * Q.a * Q.c - Q.b ^ 2) * y ^ 2 * quadR2 Q x y ^ p) x := by
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero (Or.inr hy)
  have hRp := hasDerivAt_quadR2_zpow hQ (p + 2) (x := x) (Or.inr hy)
  have hlin : HasDerivAt (fun t ↦ 2 * Q.a * t + Q.b * y) (2 * Q.a) x := by
    convert ((hasDerivAt_id' x).const_mul (2 * Q.a)).fun_add (hasDerivAt_const x (Q.b * y)) using 1
    ring
  convert hRp.fun_mul hlin using 1
  have hR2 : quadR2 Q x y ^ (p + 2) = quadR2 Q x y ^ p * Q.eval x y := by
    rw [zpow_add₀ hR, show quadR2 Q x y ^ (2 : ℤ) = quadR2 Q x y ^ (2 : ℕ) from rfl, hQ.quadR2_sq]
  rw [show (p + 2 : ℤ) - 2 = p by omega, coeffD_def, hR2]
  push_cast
  have hq4 := quad_four_a_mul Q x y
  linear_combination ((p : ℝ) + 2) / 2 * quadR2 Q x y ^ p * hq4

/-- Derivative of `I_{p,0}^{(1)}` with respect to `x` equals `R^p` for odd `p ≤ -3` (Lemma 15). -/
theorem hasDerivAt_innerAntiderivOddNegZero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -3) (hodd : Odd p) {x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ innerAntiderivOddNegZero Q p t y) (quadR2 Q x y ^ p) x := by
  have hdisc : 4 * Q.a * Q.c - Q.b ^ 2 ≠ 0 := hQ.four_a_c_sub_b_sq_pos.ne'
  have hy2 : y ^ (-2 : ℤ) * y ^ 2 = 1 := by
    rw [show y ^ (2 : ℕ) = y ^ (2 : ℤ) from rfl, ← zpow_add₀ hy]; norm_num
  have hstep : ∀ k : ℕ,
      (k = 0 ∨ HasDerivAt (fun t ↦ innerAntiderivOddNegZero Q (-(2 * (k : ℤ) + 3) + 2) t y)
        (quadR2 Q x y ^ (-(2 * (k : ℤ) + 3) + 2)) x) →
      HasDerivAt (fun t ↦ innerAntiderivOddNegZero Q (-(2 * (k : ℤ) + 3)) t y)
        (quadR2 Q x y ^ (-(2 * (k : ℤ) + 3))) x := by
    intro k hk
    set q : ℤ := -(2 * (k : ℤ) + 3)
    have hq3 : q ≤ -3 := by omega
    have hodd_q : Odd q := ⟨-(k : ℤ) - 2, by omega⟩
    rw [show (fun t ↦ innerAntiderivOddNegZero Q q t y) =
      fun t ↦ (coeffE Q q * y ^ (-2 : ℤ)) *
          (quadR2 Q t y ^ (q + 2) * (2 * Q.a * t + Q.b * y)) +
        (coeffD Q q * coeffE Q q * y ^ (-2 : ℤ)) *
          innerAntiderivOddNegZero Q (q + 2) t y from
      funext fun t ↦ by rw [innerAntiderivOddNegZero_step Q hq3 hodd_q hy]; ring]
    have h1 := (hasDerivAt_quadR2_zpow_mul_lin hQ q (x := x) hy).const_mul
      (coeffE Q q * y ^ (-2 : ℤ))
    have h2 : HasDerivAt
        (fun t ↦ coeffD Q q * coeffE Q q * y ^ (-2 : ℤ) * innerAntiderivOddNegZero Q (q + 2) t y)
        (coeffD Q q * coeffE Q q * y ^ (-2 : ℤ) * quadR2 Q x y ^ (q + 2)) x := by
      rcases hk with rfl | hih
      · simpa [q, coeffD_neg_three] using hasDerivAt_const x (0 : ℝ)
      · exact hih.const_mul (coeffD Q q * coeffE Q q * y ^ (-2 : ℤ))
    convert h1.fun_add h2 using 1
    have hq2_ne : (q : ℝ) + 2 ≠ 0 := by
      have : (q : ℝ) ≤ -3 := by exact_mod_cast hq3
      linarith
    have hE_cancel : coeffE Q q * (((q : ℝ) + 2) / 2 * (4 * Q.a * Q.c - Q.b ^ 2)) = -1 := by
      rw [coeffE_def]; field_simp [hdisc, hq2_ne]
    calc quadR2 Q x y ^ q
        = -(-1) * (y ^ (-2 : ℤ) * y ^ 2) * quadR2 Q x y ^ q := by rw [hy2]; ring
      _ = -(coeffE Q q * (((q : ℝ) + 2) / 2 * (4 * Q.a * Q.c - Q.b ^ 2))) *
            (y ^ (-2 : ℤ) * y ^ 2) * quadR2 Q x y ^ q := by rw [hE_cancel]
      _ = coeffE Q q * y ^ (-2 : ℤ) *
            (-coeffD Q q * quadR2 Q x y ^ (q + 2) -
              ((q : ℝ) + 2) / 2 * (4 * Q.a * Q.c - Q.b ^ 2) * y ^ 2 * quadR2 Q x y ^ q) +
            coeffD Q q * coeffE Q q * y ^ (-2 : ℤ) * quadR2 Q x y ^ (q + 2) := by ring
  obtain ⟨r, rfl⟩ := hodd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * r + 1 = -(2 * (m : ℤ) + 3) := ⟨(-r - 2).toNat, by omega⟩
  rw [hm]; clear hp hm r
  induction m with
  | zero => exact hstep 0 (Or.inl rfl)
  | succ m ih =>
    refine hstep (m + 1) (Or.inr ?_)
    rw [show -(2 * ((m + 1 : ℕ) : ℤ) + 3) + 2 = -(2 * (m : ℤ) + 3) by push_cast; ring]
    exact ih

/-- Derivative of `I_{p,1}^{(1)}` with respect to `x` equals `R^p x` for odd `p ≤ -3`
(Lemma 15). -/
theorem hasDerivAt_innerAntiderivOddNegOne {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -3) (hodd : Odd p) {x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ innerAntiderivOddNegOne Q p t y) (quadR2 Q x y ^ p * x) x := by
  rw [show (fun t ↦ innerAntiderivOddNegOne Q p t y) =
    fun t ↦ (1 / (Q.a * ((p : ℝ) + 2))) * quadR2 Q t y ^ (p + 2) -
      (Q.b / (2 * Q.a)) * y * innerAntiderivOddNegZero Q p t y from
    funext fun t ↦ innerAntiderivOddNegOne_def Q p t y]
  have h1 := (hasDerivAt_quadR2_zpow hQ (p + 2) (x := x) (Or.inr hy)).const_mul
    (1 / (Q.a * ((p : ℝ) + 2)))
  have h2 := (hasDerivAt_innerAntiderivOddNegZero hQ hp hodd (x := x) hy).const_mul
    ((Q.b / (2 * Q.a)) * y)
  convert h1.fun_sub h2 using 1
  have ha : Q.a ≠ 0 := hQ.a_pos.ne'
  have hp2_ne : (p : ℝ) + 2 ≠ 0 := by
    have : (p : ℝ) ≤ -3 := by exact_mod_cast hp
    linarith
  rw [show (p + 2 : ℤ) - 2 = p by omega]; push_cast; field_simp [ha, hp2_ne]; ring

/-- Outer (`y`-variable) closed-form antiderivative `I_{p,0}^{(2)}` via `formSwap Q`. -/
noncomputable def outerAntiderivOddNegZero (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (x y : ℝ) : ℝ := innerAntiderivOddNegZero (formSwap Q) p y x

lemma outerAntiderivOddNegZero_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (x y : ℝ) :
    outerAntiderivOddNegZero Q p x y = innerAntiderivOddNegZero (formSwap Q) p y x := by rfl

/-- Outer (`y`-variable) closed-form antiderivative `I_{p,1}^{(2)}` via `formSwap Q`. -/
noncomputable def outerAntiderivOddNegOne (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (x y : ℝ) : ℝ := innerAntiderivOddNegOne (formSwap Q) p y x

lemma outerAntiderivOddNegOne_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (x y : ℝ) :
    outerAntiderivOddNegOne Q p x y = innerAntiderivOddNegOne (formSwap Q) p y x := by rfl

theorem hasDerivAt_outerAntiderivOddNegZero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -3) (hodd : Odd p) {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ outerAntiderivOddNegZero Q p x t) (quadR2 Q x y ^ p) y := by
  rw [show (fun t ↦ outerAntiderivOddNegZero Q p x t) =
    fun t ↦ innerAntiderivOddNegZero (formSwap Q) p t x from
    funext fun t ↦ outerAntiderivOddNegZero_def Q p x t]
  simpa [formSwap_quadR2] using hasDerivAt_innerAntiderivOddNegZero hQ.swap hp hodd hx

theorem hasDerivAt_outerAntiderivOddNegOne {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -3) (hodd : Odd p) {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ outerAntiderivOddNegOne Q p x t) (quadR2 Q x y ^ p * y) y := by
  rw [show (fun t ↦ outerAntiderivOddNegOne Q p x t) =
    fun t ↦ innerAntiderivOddNegOne (formSwap Q) p t x from
    funext fun t ↦ outerAntiderivOddNegOne_def Q p x t]
  simpa [formSwap_quadR2] using hasDerivAt_innerAntiderivOddNegOne hQ.swap hp hodd hx

/-! ### General Inner/Outer Antiderivative Recurrence -/

/-- General recursive inner antiderivative `I_{p,q}^{(1)}` for odd `p ≤ -1` and `q : ℕ`,
terminating at `p = -1` (Lemma 14) and `p ≤ -3, q ∈ {0, 1}` (Lemma 15). -/
noncomputable def innerAntideriv (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q : ℕ)
    (x y : ℝ) : ℝ :=
  match q with
  | 0 => if p = -1 then innerAntiderivNegOne Q 0 x y else innerAntiderivOddNegZero Q p x y
  | 1 => if p = -1 then innerAntiderivNegOne Q 1 x y else innerAntiderivOddNegOne Q p x y
  | q' + 2 =>
      if p = -1 then innerAntiderivNegOne Q (q' + 2) x y
      else
        (1 / Q.a) * innerAntideriv Q (p + 2) q' x y -
          (Q.b / Q.a) * y * innerAntideriv Q p (q' + 1) x y -
          (Q.c / Q.a) * y ^ 2 * innerAntideriv Q p q' x y
termination_by q

lemma innerAntideriv_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) (q : ℕ) (x y : ℝ) :
    innerAntideriv Q (-1) q x y = innerAntiderivNegOne Q q x y := by
  match q with | 0 | 1 | _ + 2 => simp [innerAntideriv]

lemma innerAntideriv_zero_of_ne_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ}
    (hp : p ≠ -1) (x y : ℝ) : innerAntideriv Q p 0 x y = innerAntiderivOddNegZero Q p x y := by
  simp [innerAntideriv, hp]

lemma innerAntideriv_one_of_ne_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ}
    (hp : p ≠ -1) (x y : ℝ) : innerAntideriv Q p 1 x y = innerAntiderivOddNegOne Q p x y := by
  simp [innerAntideriv, hp]

/-- Recurrence relation for `I_{p, q + 2}^{(1)}` when `p ≤ -3`. -/
theorem innerAntideriv_recurrence (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≤ -3)
    (q : ℕ) (x y : ℝ) :
    innerAntideriv Q p (q + 2) x y =
      (1 / Q.a) * innerAntideriv Q (p + 2) q x y -
        (Q.b / Q.a) * y * innerAntideriv Q p (q + 1) x y -
        (Q.c / Q.a) * y ^ 2 * innerAntideriv Q p q x y := by
  have hne : p ≠ -1 := by omega
  conv_lhs => rw [innerAntideriv]
  simp [hne]

/-- Algebraic integrand identity underlying the inner-integral recurrence. -/
private lemma quadR2_pow_mul_pow_add_two {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q : ℕ) {x y : ℝ} (hy : y ≠ 0) :
    quadR2 Q x y ^ p * x ^ (q + 2) =
      (1 / Q.a) * (quadR2 Q x y ^ (p + 2) * x ^ q) -
        (Q.b / Q.a) * y * (quadR2 Q x y ^ p * x ^ (q + 1)) -
        (Q.c / Q.a) * y ^ 2 * (quadR2 Q x y ^ p * x ^ q) := by
  have ha : Q.a ≠ 0 := hQ.a_pos.ne'
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero (Or.inr hy)
  have hR2 : quadR2 Q x y ^ (p + 2) =
      quadR2 Q x y ^ p * (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) := by
    rw [zpow_add₀ hR, show quadR2 Q x y ^ (2 : ℤ) = quadR2 Q x y ^ (2 : ℕ) from rfl,
      hQ.quadR2_sq, TauCeti.BinaryQuadraticForm.eval_def]
  rw [hR2]; field_simp [ha]; ring

/-- Derivative of the general recursive antiderivative `I_{p,q}^{(1)}` equals `R^p x^q`
for all odd `p ≤ -1`, `q : ℕ`, and `y ≠ 0`. -/
theorem hasDerivAt_innerAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q : ℕ) {x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ innerAntideriv Q p q t y) (quadR2 Q x y ^ p * x ^ q) x := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    by_cases hp1 : p = -1
    · subst hp1
      rw [show (fun t ↦ innerAntideriv Q (-1) q t y) = fun t ↦ innerAntiderivNegOne Q q t y from
        funext fun t ↦ innerAntideriv_neg_one Q q t y]
      exact hasDerivAt_innerAntiderivNegOne hQ q (Or.inl hy)
    · have hp3 : p ≤ -3 := by obtain ⟨r, rfl⟩ := hodd; omega
      match q with
      | 0 =>
        rw [show (fun t ↦ innerAntideriv Q p 0 t y) = fun t ↦ innerAntiderivOddNegZero Q p t y from
          funext fun t ↦ innerAntideriv_zero_of_ne_neg_one Q hp1 t y, pow_zero, mul_one]
        exact hasDerivAt_innerAntiderivOddNegZero hQ hp3 hodd hy
      | 1 =>
        rw [show (fun t ↦ innerAntideriv Q p 1 t y) = fun t ↦ innerAntiderivOddNegOne Q p t y from
          funext fun t ↦ innerAntideriv_one_of_ne_neg_one Q hp1 t y, pow_one]
        exact hasDerivAt_innerAntiderivOddNegOne hQ hp3 hodd hy
      | m + 2 =>
        rw [show (fun t ↦ innerAntideriv Q p (m + 2) t y) =
          fun t ↦ (1 / Q.a) * innerAntideriv Q (p + 2) m t y -
            (Q.b / Q.a) * y * innerAntideriv Q p (m + 1) t y -
            (Q.c / Q.a) * y ^ 2 * innerAntideriv Q p m t y from
          funext fun t ↦ innerAntideriv_recurrence Q hp3 m t y]
        have hp2_odd : Odd (p + 2) := by obtain ⟨r, rfl⟩ := hodd; exact ⟨r + 1, by ring⟩
        have h1 := (ih m (by omega) (by omega) hp2_odd).const_mul (1 / Q.a)
        have h2 := (ih (m + 1) (by omega) hp hodd).const_mul ((Q.b / Q.a) * y)
        have h3 := (ih m (by omega) hp hodd).const_mul ((Q.c / Q.a) * y ^ 2)
        convert (h1.fun_sub h2).fun_sub h3 using 1
        exact quadR2_pow_mul_pow_add_two hQ p m hy

/-- Definite-integral FTC evaluation of `∫ x in x₀..x₁, R^p x^q` via `innerAntideriv`. -/
theorem integral_quadR2_pow_mul_pow {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q : ℕ) {y : ℝ} (hy : y ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q =
      innerAntideriv Q p q x₁ y - innerAntideriv Q p q x₀ y :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ _ ↦ hasDerivAt_innerAntideriv hQ hp hodd q hy)
    ((continuous_quadR2_zpow_mul_pow hQ p q hy).intervalIntegrable x₀ x₁)

/-- Definite-integral recurrence for `∫ x in x₀..x₁, R^p x^{q+2}`. -/
theorem integral_quadR2_pow_recurrence {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q : ℕ) {y : ℝ} (hy : y ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ (q + 2) =
      (1 / Q.a) * (∫ x in x₀..x₁, quadR2 Q x y ^ (p + 2) * x ^ q) -
        (Q.b / Q.a) * y * (∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ (q + 1)) -
        (Q.c / Q.a) * y ^ 2 * (∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q) := by
  have hi (p' : ℤ) (q' : ℕ) : IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p' * x ^ q')
      MeasureTheory.volume x₀ x₁ :=
    (continuous_quadR2_zpow_mul_pow hQ p' q' hy).intervalIntegrable x₀ x₁
  have hpoint : (fun x ↦ quadR2 Q x y ^ p * x ^ (q + 2)) =
      fun x ↦ (1 / Q.a) * (quadR2 Q x y ^ (p + 2) * x ^ q) -
        (Q.b / Q.a) * y * (quadR2 Q x y ^ p * x ^ (q + 1)) -
        (Q.c / Q.a) * y ^ 2 * (quadR2 Q x y ^ p * x ^ q) :=
    funext fun _ ↦ quadR2_pow_mul_pow_add_two hQ p q hy
  rw [hpoint, intervalIntegral.integral_sub (((hi _ _).const_mul _).sub ((hi _ _).const_mul _))
    ((hi _ _).const_mul _), intervalIntegral.integral_sub ((hi _ _).const_mul _)
    ((hi _ _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- General recursive outer (`y`-variable) antiderivative `I_{p,r}^{(2)}` via `formSwap Q`. -/
noncomputable def outerAntideriv (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (r : ℕ)
    (x y : ℝ) : ℝ := innerAntideriv (formSwap Q) p r y x

lemma outerAntideriv_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (r : ℕ) (x y : ℝ) :
    outerAntideriv Q p r x y = innerAntideriv (formSwap Q) p r y x := by rfl

theorem outerAntideriv_recurrence (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≤ -3)
    (r : ℕ) (x y : ℝ) :
    outerAntideriv Q p (r + 2) x y =
      (1 / Q.c) * outerAntideriv Q (p + 2) r x y -
        (Q.b / Q.c) * x * outerAntideriv Q p (r + 1) x y -
        (Q.a / Q.c) * x ^ 2 * outerAntideriv Q p r x y := by
  rw [outerAntideriv_def, outerAntideriv_def, outerAntideriv_def, outerAntideriv_def,
    innerAntideriv_recurrence (formSwap Q) hp r y x, formSwap_a, formSwap_b, formSwap_c]

theorem hasDerivAt_outerAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (r : ℕ) {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ outerAntideriv Q p r x t) (quadR2 Q x y ^ p * y ^ r) y := by
  rw [show (fun t ↦ outerAntideriv Q p r x t) = fun t ↦ innerAntideriv (formSwap Q) p r t x from
    funext fun t ↦ outerAntideriv_def Q p r x t]
  exact hasDerivAt_exchange (hasDerivAt_innerAntideriv hQ.swap hp hodd r hx)

/-- Definite-integral FTC evaluation of `∫ y in y₀..y₁, R^p y^r` via `outerAntideriv`. -/
theorem integral_quadR2_pow_mul_pow_outer {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (r : ℕ) {x : ℝ} (hx : x ≠ 0) (y₀ y₁ : ℝ) :
    ∫ y in y₀..y₁, quadR2 Q x y ^ p * y ^ r =
      outerAntideriv Q p r x y₁ - outerAntideriv Q p r x y₀ := by
  rw [intervalIntegral_exchange, integral_quadR2_pow_mul_pow hQ.swap hp hodd r hx y₀ y₁,
    outerAntideriv_def, outerAntideriv_def]

end Papers.arxiv_2203_11538

end
