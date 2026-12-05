module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.HypergeometricSeries
public import Papers.arxiv_2211_04858.Laguerre
public import Papers.arxiv_2211_04858.Weights

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Type II Multiple Orthogonal Polynomials: Reduction, Differentiation Formula, and Uniqueness

This module formalizes Section 3.1 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal
polynomials associated with the exponential integral"* (`arXiv:2211.04858`):

1. **Core definitions & differential step operators**: defines `IsTypeIIMOP`, the polynomial step
   and iterated differential operators `typeIIStepOp` and `typeIIDiffOp`, the unnormalized type II
   polynomial `typeIIPoly`, the normalization factor `typeIINormConst`, and the monic type II
   polynomial `typeIIMonicPoly`, together with coefficient, degree, monicity, and `iteratedDeriv`
   identities.
2. **Reduction property (`\label{II_red}`)**: proves the integration-by-parts step mapping
   `IsTypeIIMOP α ν n m P` to `IsTypeIIMOP α (ν - 1) (n - 1) (m + 1) (typeIIStepOp (α + ν - 1) P)`
   and the proportionality statement with nonzero scalar for `P ≠ 0`.
3. **Differentiation formula (`\eqref{II_diff}`), existence, and uniqueness**: expresses
   `typeIIPoly` via the `m`-th derivative of `t ^ (m + α + ν) * L_{n + m}^{(α)}(t)`, establishes
   type II orthogonality for `m ≤ n + 1`, and proves uniqueness up to a scalar multiple (and exact
   equality for monic polynomials of degree `n + m`) via Lagrange interpolation modulo
   `(X + α + ν + 1)_m` and Laguerre `L²` orthogonality.
4. **Canonical `MultipleOrthogonal` bridges**: connects `IsTypeIIMOP` and `typeIIMonicPoly` to
   `Polynomial.IsTypeIIMultipleOrthogonalOn` and `Polynomial.IsMonicTypeIIOn` on `(0, ∞)` with
   weights `(gammaWeight α, expIntWeight α ν)`.

## Main declarations

* `IsTypeIIMOP`, `typeIIStepOp`, `typeIIDiffOp`, `typeIIPoly`, `typeIINormConst`,
  `typeIIMonicPoly`, `coeff_typeIIStepOp`, `coeff_typeIIDiffOp`,
  `eval_typeIIDiffOp_eq_iteratedDeriv`, `coeff_typeIIPoly`, `natDegree_typeIIPoly`,
  `leadingCoeff_typeIIPoly`, `natDegree_typeIIMonicPoly`, `typeIIMonicPoly_monic`,
  `coeff_typeIIMonicPoly`.
* `isTypeIIMOP_typeIIStepOp`, `hasDerivAt_rpow_mul_poly`, `typeII_reduction_proportional`,
  `eval_typeIIPoly_eq_iteratedDeriv`, `eval_typeIIPoly_rodrigues`, `isTypeIIMOP_typeIIPoly`,
  `isTypeIIMOP_typeIIMonicPoly`, `eq_const_mul_typeIIPoly_of_isTypeIIMOP`,
  `eq_typeIIMonicPoly_of_isTypeIIMOP`.
* `isTypeIIMultipleOrthogonalOn_iff_isTypeIIMOP`, `isMonicTypeIIOn_iff_isTypeIIMOP`,
  `IsTypeIIMOP.isTypeIIMultipleOrthogonalOn`, `IsTypeIIMOP.isMonicTypeIIOn`,
  `isMonicTypeIIOn_typeIIMonicPoly`, `eq_typeIIMonicPoly_of_isMonicTypeIIOn`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3 (lines 443–451): `IsTypeIIMOP`, `typeIIMonicPoly`.
  - Section 3.1, Lemma `\label{II_red}` (lines 458–486): `isTypeIIMOP_typeIIStepOp`,
    `typeII_reduction_proportional`.
  - Section 3.1, Theorem `\eqref{II_diff}` and Rodrigues remark (lines 490–506): `typeIIPoly`,
    `typeIINormConst`, `eval_typeIIPoly_eq_iteratedDeriv`, `eval_typeIIPoly_rodrigues`,
    `isTypeIIMOP_typeIIPoly`, `isTypeIIMOP_typeIIMonicPoly`, `eq_typeIIMonicPoly_of_isTypeIIMOP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Core Definitions and Differential Operators -/

section CoreDefs

/-- Type II multiple orthogonality condition for a polynomial `P : ℝ[X]` at multi-index
`(n, m)` with weights `(x^α e^{-x}, x^α E_{ν + 1}(x))`: `P.natDegree ≤ n + m`, `P` is orthogonal
to `e^{-x} x^{k + α}` for `k < n`, and `P` is orthogonal to `E_{ν + 1}(x) x^{k + α}` for
`k < m`. -/
def IsTypeIIMOP (α ν : ℝ) (n m : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree ≤ n + m ∧
    (∀ k < n, ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + α) = 0) ∧
    (∀ k < m, ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (ν + 1) x * x ^ ((k : ℝ) + α) = 0)

/-- Definitional unfolding of `IsTypeIIMOP`. -/
theorem IsTypeIIMOP_def (α ν : ℝ) (n m : ℕ) (P : ℝ[X]) :
    IsTypeIIMOP α ν n m P ↔
      P.natDegree ≤ n + m ∧
        (∀ k < n, ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + α) = 0) ∧
        (∀ k < m,
          ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (ν + 1) x * x ^ ((k : ℝ) + α) = 0) := by
  rfl

/-- Algebraic differential step operator `P ↦ (γ + 1) P + X P'`, realizing
`x^{-γ} d/dx [x^{γ + 1} P(x)]` on `(0, ∞)`. -/
def typeIIStepOp (γ : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (γ + 1) * P + X * P.derivative

/-- Definitional unfolding of `typeIIStepOp`. -/
theorem typeIIStepOp_def (γ : ℝ) (P : ℝ[X]) :
    typeIIStepOp γ P = C (γ + 1) * P + X * P.derivative := by
  rfl

/-- Coefficient formula `(typeIIStepOp γ P).coeff r = (r + γ + 1) * P.coeff r`. -/
@[simp]
theorem coeff_typeIIStepOp (γ : ℝ) (P : ℝ[X]) (r : ℕ) :
    (typeIIStepOp γ P).coeff r = ((r : ℝ) + γ + 1) * P.coeff r := by
  rw [typeIIStepOp_def, coeff_add, coeff_C_mul]
  cases r with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast; ring

/-- Iterated polynomial differential operator `typeIIDiffOp γ m P`, realizing
`x^{-γ} d^m/dx^m [x^{m + γ} P(x)]` on `(0, ∞)`. -/
def typeIIDiffOp (γ : ℝ) : ℕ → ℝ[X] → ℝ[X]
  | 0, P => P
  | m + 1, P => typeIIStepOp γ (typeIIDiffOp (γ + 1) m P)

/-- Zero-step evaluation `typeIIDiffOp γ 0 P = P`. -/
@[simp, grind =]
theorem typeIIDiffOp_zero (γ : ℝ) (P : ℝ[X]) : typeIIDiffOp γ 0 P = P := by
  rw [typeIIDiffOp]

/-- Step recursion for `typeIIDiffOp` at `m + 1`. -/
@[simp, grind =]
theorem typeIIDiffOp_succ (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    typeIIDiffOp γ (m + 1) P = typeIIStepOp γ (typeIIDiffOp (γ + 1) m P) := by
  rw [typeIIDiffOp]

/-- Coefficient formula `(typeIIDiffOp γ m P).coeff r = (r + γ + 1)_m * P.coeff r`. -/
@[simp]
theorem coeff_typeIIDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) (r : ℕ) :
    (typeIIDiffOp γ m P).coeff r = (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r := by
  induction m generalizing γ with
  | zero => simp
  | succ m ih =>
    rw [typeIIDiffOp_succ, coeff_typeIIStepOp, ih (γ + 1), ascPochhammer_succ_left, eval_mul,
      eval_X, eval_comp, eval_add, eval_X, eval_one]
    have harg1 : (r : ℝ) + (γ + 1) + 1 = (r : ℝ) + γ + 1 + 1 := by ring
    rw [harg1]; ring

/-- `typeIIDiffOp` commutes with scalar multiplication. -/
theorem typeIIDiffOp_smul (γ : ℝ) (m : ℕ) (c : ℝ) (P : ℝ[X]) :
    typeIIDiffOp γ m (c • P) = c • typeIIDiffOp γ m P := by
  ext r; simp only [smul_eq_C_mul, coeff_typeIIDiffOp, coeff_C_mul]; ring

/-- `typeIIDiffOp` maps `0` to `0`. -/
@[simp, grind =]
theorem typeIIDiffOp_zero_poly (γ : ℝ) (m : ℕ) : typeIIDiffOp γ m 0 = 0 := by
  ext r; simp

/-- `typeIIDiffOp` does not increase polynomial degree. -/
theorem degree_typeIIDiffOp_le (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    (typeIIDiffOp γ m P).degree ≤ P.degree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [degree_eq_natDegree hP]
    refine (degree_le_iff_coeff_zero _ _).mpr fun r hr ↦ ?_
    rw [coeff_typeIIDiffOp,
      coeff_eq_zero_of_natDegree_lt (WithBot.coe_lt_coe.mp (by exact_mod_cast hr)), mul_zero]

/-- Unnormalized type II multiple orthogonal polynomial
`P_{n,m}(x) = x^{-(α + ν)} d^m/dx^m [x^{m + α + ν} L_{n + m}^{(α)}(x)]`. -/
def typeIIPoly (α ν : ℝ) (n m : ℕ) : ℝ[X] :=
  typeIIDiffOp (α + ν) m (genLaguerre ℝ α (n + m))

/-- Definitional unfolding of `typeIIPoly`. -/
theorem typeIIPoly_def (α ν : ℝ) (n m : ℕ) :
    typeIIPoly α ν n m = typeIIDiffOp (α + ν) m (genLaguerre ℝ α (n + m)) := by
  rfl

/-- Normalization constant `\mathcal{P}_{n,m}` making `\mathcal{P}_{n,m} P_{n,m}` monic:
$$\mathcal{P}_{n,m} = (-1)^{n + m} (n + m)!
  \frac{(\alpha + \nu + 1)_{n + m}}{(\alpha + \nu + 1)_{n + 2m}}.$$ -/
def typeIINormConst (α ν : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + m) * ((n + m)! : ℝ) * (ascPochhammer ℝ (n + m)).eval (α + ν + 1) /
    (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1)

/-- Definitional unfolding of `typeIINormConst`. -/
theorem typeIINormConst_def (α ν : ℝ) (n m : ℕ) :
    typeIINormConst α ν n m =
      (-1 : ℝ) ^ (n + m) * ((n + m)! : ℝ) * (ascPochhammer ℝ (n + m)).eval (α + ν + 1) /
        (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) := by
  rfl

/-- Monic type II multiple orthogonal polynomial `P_{n,m}^{(II)} = \mathcal{P}_{n,m} P_{n,m}`. -/
def typeIIMonicPoly (α ν : ℝ) (n m : ℕ) : ℝ[X] :=
  C (typeIINormConst α ν n m) * typeIIPoly α ν n m

/-- Definitional unfolding of `typeIIMonicPoly`. -/
theorem typeIIMonicPoly_def (α ν : ℝ) (n m : ℕ) :
    typeIIMonicPoly α ν n m = C (typeIINormConst α ν n m) * typeIIPoly α ν n m := by
  rfl

end CoreDefs

/-! ### 2. Private Algebraic & Analytic Helpers and Degree / Coefficient API -/

section HelpersAndAPI

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_add_nat (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + (a : ℝ)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma hasDerivAt_rpow_mul_poly_aux (γ : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (γ + 1) * P.eval t)
      (x ^ γ * (typeIIStepOp γ P).eval x) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (γ + 1)) ((γ + 1) * x ^ γ) x := by
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hx.ne')
  refine (hd_pow.mul (P.hasDerivAt x)).congr_deriv ?_
  have hpow : x ^ (γ + 1) = x ^ γ * x := by rw [Real.rpow_add hx, Real.rpow_one]
  rw [typeIIStepOp_def, eval_add, eval_mul, eval_C, eval_mul, eval_X, hpow]
  ring

/-- Derivative identity on `(0, ∞)`: `d/dx [x^γ P(x)] = x^{γ - 1} (typeIIStepOp (γ - 1) P)(x)`. -/
theorem hasDerivAt_rpow_mul_poly (γ : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ γ * P.eval t)
      (x ^ (γ - 1) * (typeIIStepOp (γ - 1) P).eval x) x := by
  simpa only [sub_add_cancel] using hasDerivAt_rpow_mul_poly_aux (γ - 1) P hx

/-- Analytic realization of `typeIIDiffOp` via `iteratedDeriv` on `(0, ∞)`:
`(typeIIDiffOp γ m P).eval x = x^{-γ} * d^m/dx^m [x^{m + γ} P(x)]`. -/
theorem eval_typeIIDiffOp_eq_iteratedDeriv (γ : ℝ) (m : ℕ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    (typeIIDiffOp γ m P).eval x =
      x ^ (-γ) * iteratedDeriv m (fun t : ℝ ↦ t ^ ((m : ℝ) + γ) * P.eval t) x := by
  have hdeg : (typeIIDiffOp γ m P).natDegree ≤ P.natDegree := by
    rcases eq_or_ne (typeIIDiffOp γ m P) 0 with h0 | hne
    · simp [h0]
    · rcases eq_or_ne P 0 with rfl | hPne
      · simp at hne
      · have hle := degree_typeIIDiffOp_le γ m P
        rw [degree_eq_natDegree hne, degree_eq_natDegree hPne] at hle
        exact WithBot.coe_le_coe.mp hle
  rw [iteratedDeriv_rpow_mul_poly ((m : ℝ) + γ) m P hx, mul_sum,
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [coeff_typeIIDiffOp, show (m : ℝ) + γ + (r : ℝ) - (m : ℝ) + 1 = (r : ℝ) + γ + 1 by ring,
    show (m : ℝ) + γ + (r : ℝ) - (m : ℝ) = γ + (r : ℝ) by ring, Real.rpow_add hx,
    Real.rpow_natCast]
  have hcancel : x ^ (-γ) * x ^ γ = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  linear_combination
    -((ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r * x ^ r) * hcancel

/-- Closed-form `r`-th coefficient of `typeIIPoly α ν n m`. -/
theorem coeff_typeIIPoly (α ν : ℝ) (n m r : ℕ) :
    (typeIIPoly α ν n m).coeff r =
      if r ≤ n + m then
        (-1 : ℝ) ^ r * (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1) *
          Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - r) / (r ! : ℝ)
      else 0 := by
  rw [typeIIPoly_def, coeff_typeIIDiffOp, coeff_genLaguerre]
  split_ifs with hr
  · rw [show (r : ℝ) + (α + ν) + 1 = (r : ℝ) + α + ν + 1 by ring]; ring
  · rw [mul_zero]

/-- Exact natural degree of `typeIIPoly α ν n m` when `-1 < α + ν`. -/
theorem natDegree_typeIIPoly {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    (typeIIPoly α ν n m).natDegree = n + m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · have hle : (typeIIPoly α ν n m).degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
      rw [typeIIPoly_def]; exact (degree_typeIIDiffOp_le _ _ _).trans (by simp)
    rcases eq_or_ne (typeIIPoly α ν n m) 0 with h0 | hne
    · simp [h0]
    · rw [degree_eq_natDegree hne] at hle; exact WithBot.coe_le_coe.mp hle
  · rw [coeff_typeIIPoly, ite_eq_left le_rfl, Nat.sub_self, Ring.choose_zero_right, mul_one]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n + m)]) m).ne')
      (Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero)

/-- Exact leading coefficient of `typeIIPoly α ν n m` when `-1 < α + ν`. -/
theorem leadingCoeff_typeIIPoly {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    (typeIIPoly α ν n m).leadingCoeff =
      (-1 : ℝ) ^ (n + m) * (ascPochhammer ℝ m).eval (((n + m : ℕ) : ℝ) + α + ν + 1) /
        ((n + m)! : ℝ) := by
  rw [leadingCoeff, natDegree_typeIIPoly hαν n m, coeff_typeIIPoly, ite_eq_left le_rfl,
    Nat.sub_self, Ring.choose_zero_right, mul_one]

/-- Non-vanishing of `typeIINormConst α ν n m` when `-1 < α + ν`. -/
theorem typeIINormConst_ne_zero {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    typeIINormConst α ν n m ≠ 0 := by
  rw [typeIINormConst_def]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero))
      (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + m)).ne')
    (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + 2 * m)).ne'

/-- Exact natural degree `n + m` of `typeIIMonicPoly α ν n m` when `-1 < α + ν`. -/
theorem natDegree_typeIIMonicPoly {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    (typeIIMonicPoly α ν n m).natDegree = n + m := by
  rw [typeIIMonicPoly_def, natDegree_C_mul (typeIINormConst_ne_zero hαν n m),
    natDegree_typeIIPoly hαν n m]

/-- Monicity of `typeIIMonicPoly α ν n m` when `-1 < α + ν`. -/
theorem typeIIMonicPoly_monic {α ν : ℝ} (hαν : -1 < α + ν) (n m : ℕ) :
    (typeIIMonicPoly α ν n m).Monic := by
  rw [Monic, leadingCoeff, natDegree_typeIIMonicPoly hαν n m, typeIIMonicPoly_def, coeff_C_mul,
    ← natDegree_typeIIPoly hαν n m, ← leadingCoeff, leadingCoeff_typeIIPoly hαν n m,
    typeIINormConst_def]
  have hsplit : (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + m)).eval (α + ν + 1) *
        (ascPochhammer ℝ m).eval (((n + m : ℕ) : ℝ) + α + ν + 1) := by
    rw [show n + 2 * m = (n + m) + m by omega, ascPochhammer_eval_add_nat]; congr 2; ring
  have h1 := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (n + m)).ne'
  have h2 := (ascPochhammer_eval_pos_of_pos (r := ((n + m : ℕ) : ℝ) + α + ν + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) (n + m)]) m).ne'
  have hnf : ((n + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero
  rw [hsplit]; field_simp [h1, h2, hnf]; linear_combination neg_one_pow_sq (n + m)

/-- Closed-form `r`-th coefficient of `typeIIMonicPoly α ν n m`. -/
theorem coeff_typeIIMonicPoly (α ν : ℝ) (n m r : ℕ) :
    (typeIIMonicPoly α ν n m).coeff r =
      if r ≤ n + m then
        (-1 : ℝ) ^ (n + m + r) * ((n + m)! : ℝ) *
          (ascPochhammer ℝ (n + m)).eval (α + ν + 1) *
          (ascPochhammer ℝ m).eval ((r : ℝ) + α + ν + 1) *
          Ring.choose (α + ((n + m : ℕ) : ℝ)) (n + m - r) /
          ((ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) * (r ! : ℝ))
      else 0 := by
  rw [typeIIMonicPoly_def, coeff_C_mul, coeff_typeIIPoly, typeIINormConst_def]
  split_ifs with hr
  · rw [pow_add]; ring
  · simp

private lemma integral_Ioi_zero_eq_zero_of_hasDerivAt {u v f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ u t * v t) (f' x) x)
    (hf' : IntegrableOn f' (Ioi 0))
    (h0 : Tendsto (fun t ↦ u t * v t) (𝓝[>] 0) (𝓝 0))
    (hatTop : Tendsto (fun t ↦ u t * v t) atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), f' x = 0 := by
  let g : ℝ → ℝ := fun t ↦ if 0 < t then u t * v t else 0
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy0
    · simpa [hg0] using hε
    · simpa [g, ite_eq_left hy0, hg0] using hδ_ball (mem_Ioi.mpr hy0) (by simpa using hdist)
  have hgd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (f' x) x := fun x (hx : 0 < x) ↦
    (hderiv x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (eventually_gt_nhds hx) fun t ht ↦ ite_eq_left ht)
  have hgTop : Tendsto g atTop (𝓝 0) :=
    hatTop.congr' (Filter.eventually_of_mem (eventually_gt_atTop 0) fun t ht ↦
      (ite_eq_left ht).symm)
  simpa [hg0] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hgd hf' hgTop

private lemma integrableOn_poly_mul_exp_neg_rpow_shift (P : ℝ[X]) {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Real.exp (-x) * x ^ γ) (Ioi 0) :=
  (Polynomial.integrableOn_poly_mul_laguerreWeight hγ P).congr_fun
    (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi

private lemma integrableOn_poly_mul_expIntegral_rpow_shift (P : ℝ[X]) {γ ν : ℝ}
    (hγ : -1 < γ) (hγν : -1 < γ + ν) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * expIntegral (ν + 1) x * x ^ γ) (Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ r ∈ range (P.natDegree + 1),
        P.coeff r * (x ^ (((r : ℝ) + γ + 1) - 1) * expIntegral (ν + 1) x)) (Ioi 0) :=
    integrable_finsetSum _ fun r _ ↦
      (integrableOn_rpow_mul_expIntegral
        (by linarith [Nat.cast_nonneg (α := ℝ) r])
        (by linarith [Nat.cast_nonneg (α := ℝ) r])).const_mul _
  refine hsum.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Polynomial.eval_eq_sum_range, sum_mul, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]; ring

private lemma tendsto_poly_rpow_exp_neg_nhdsGT_zero (P : ℝ[X]) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ P.eval t * Real.exp (-t) * t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ P.eval t * Real.exp (-t) * t ^ p) :=
    ((contDiff_poly_eval P).continuous.mul (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma tendsto_poly_rpow_exp_neg_atTop (P : ℝ[X]) (p : ℝ) :
    Tendsto (fun t : ℝ ↦ P.eval t * Real.exp (-t) * t ^ p) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ P.eval t * Real.exp (-t) * t ^ p) =ᶠ[atTop]
      fun t : ℝ ↦ ∑ r ∈ range (P.natDegree + 1),
        P.coeff r * (t ^ ((r : ℝ) + p) * Real.exp (-(1 : ℝ) * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Polynomial.eval_eq_sum_range, sum_mul, sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Real.rpow_add ht, Real.rpow_natCast, neg_one_mul]; ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _r ∈ range (P.natDegree + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun r _ ↦ by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((r : ℝ) + p) 1 zero_lt_one).const_mul (P.coeff r)

private lemma tendsto_poly_rpow_expIntegral_nhdsGT_zero (P : ℝ[X]) {ν p : ℝ}
    (hp : 0 < p) (hpν : 1 - ν < p) :
    Tendsto (fun t : ℝ ↦ P.eval t * expIntegral ν t * t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ P.eval t * (t ^ p * expIntegral ν t)) (𝓝[>] 0)
      (𝓝 (P.eval 0 * 0)) :=
    ((contDiff_poly_eval P).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_rpow_mul_expIntegral_nhdsGT_zero hp hpν)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; ring

private lemma tendsto_poly_rpow_expIntegral_atTop (P : ℝ[X]) (ν p : ℝ) :
    Tendsto (fun t : ℝ ↦ P.eval t * expIntegral ν t * t ^ p) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ P.eval t * expIntegral ν t * t ^ p) =ᶠ[atTop]
      fun t : ℝ ↦ ∑ r ∈ range (P.natDegree + 1),
        P.coeff r * (t ^ ((r : ℝ) + p) * expIntegral ν t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Polynomial.eval_eq_sum_range, sum_mul, sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Real.rpow_add ht, Real.rpow_natCast]; ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _r ∈ range (P.natDegree + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun r _ ↦ by
    simpa using (tendsto_rpow_mul_expIntegral_atTop ν ((r : ℝ) + p)).const_mul (P.coeff r)

end HelpersAndAPI

/-! ### 3. Reduction Property (Section 3.1) -/

section ReductionProperty

/-- **Integration-by-parts reduction step**: if `P` satisfies `IsTypeIIMOP α ν n m` with
`m + 1 ≤ n`, `-1 < α`, and `0 < α + ν`, then `typeIIStepOp (α + ν - 1) P` satisfies
`IsTypeIIMOP α (ν - 1) (n - 1) (m + 1)`. -/
theorem isTypeIIMOP_typeIIStepOp {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m + 1 ≤ n) (hα : -1 < α) (hαν : 0 < α + ν)
    (hP : IsTypeIIMOP α ν n m P) :
    IsTypeIIMOP α (ν - 1) (n - 1) (m + 1) (typeIIStepOp (α + ν - 1) P) := by
  obtain ⟨hdeg, horth1, horth2⟩ := hP
  set P' : ℝ[X] := typeIIStepOp (α + ν - 1) P
  have hdeg' : P'.natDegree ≤ (n - 1) + (m + 1) := by
    have hle : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_natDegree (by
      simpa only [P', typeIIDiffOp_succ, typeIIDiffOp_zero] using
        degree_typeIIDiffOp_le (α + ν - 1) 1 P)
    omega
  refine ⟨hdeg', ?_, ?_⟩
  · intro k hk
    let g1 : ℝ → ℝ := fun t ↦ P'.eval t * Real.exp (-t) * t ^ ((k : ℝ) + α)
    let g2 : ℝ → ℝ := fun t ↦ ((k : ℝ) - ν + 1) * (P.eval t * Real.exp (-t) * t ^ ((k : ℝ) + α))
    let g3 : ℝ → ℝ := fun t ↦ P.eval t * Real.exp (-t) * t ^ (((k + 1 : ℕ) : ℝ) + α)
    have hderiv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ (t ^ (α + ν) * P.eval t) * (Real.exp (-t) * t ^ ((k : ℝ) - ν + 1)))
          (g1 x + (g2 x - g3 x)) x := by
      intro x (hx : 0 < x)
      have hv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * t ^ ((k : ℝ) - ν + 1))
          (((k : ℝ) - ν + 1) * Real.exp (-x) * x ^ ((k : ℝ) - ν) -
            Real.exp (-x) * x ^ ((k : ℝ) - ν + 1)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ ((k : ℝ) - ν + 1))
            (((k : ℝ) - ν + 1) * x ^ ((k : ℝ) - ν)) x := by
          simpa [add_sub_cancel_right] using
            Real.hasDerivAt_rpow_const (p := (k : ℝ) - ν + 1) (Or.inl hx.ne')
        exact (h1.mul h2).congr_deriv (by ring)
      refine ((hasDerivAt_rpow_mul_poly (α + ν) P hx).mul hv).congr_deriv ?_
      have hp1 : x ^ (α + ν - 1) * x ^ ((k : ℝ) - ν + 1) = x ^ ((k : ℝ) + α) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have hp2 : x ^ (α + ν) * x ^ ((k : ℝ) - ν) = x ^ ((k : ℝ) + α) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have hp3 : x ^ (α + ν) * x ^ ((k : ℝ) - ν + 1) = x ^ (((k + 1 : ℕ) : ℝ) + α) := by
        rw [← Real.rpow_add hx]; congr 1; push_cast; ring
      dsimp only [g1, g2, g3, P']
      linear_combination P'.eval x * Real.exp (-x) * hp1 +
        ((k : ℝ) - ν + 1) * P.eval x * Real.exp (-x) * hp2 - P.eval x * Real.exp (-x) * hp3
    have hint1 : IntegrableOn g1 (Ioi 0) :=
      integrableOn_poly_mul_exp_neg_rpow_shift P' (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hint2 : IntegrableOn g2 (Ioi 0) :=
      (integrableOn_poly_mul_exp_neg_rpow_shift P
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _
    have hint3 : IntegrableOn g3 (Ioi 0) :=
      integrableOn_poly_mul_exp_neg_rpow_shift P (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
    have hpow_lim : ∀ {t : ℝ}, 0 < t →
        (t ^ (α + ν) * P.eval t) * (Real.exp (-t) * t ^ ((k : ℝ) - ν + 1)) =
          P.eval t * Real.exp (-t) * t ^ ((k : ℝ) + α + 1) := fun {t} ht ↦ by
      have ha : t ^ (α + ν) * t ^ ((k : ℝ) - ν + 1) = t ^ ((k : ℝ) + α + 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      linear_combination P.eval t * Real.exp (-t) * ha
    have h0 : Tendsto (fun t ↦ (t ^ (α + ν) * P.eval t) *
        (Real.exp (-t) * t ^ ((k : ℝ) - ν + 1))) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_poly_rpow_exp_neg_nhdsGT_zero P (p := (k : ℝ) + α + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ (hpow_lim ht).symm)
    have hatTop : Tendsto (fun t ↦ (t ^ (α + ν) * P.eval t) *
        (Real.exp (-t) * t ^ ((k : ℝ) - ν + 1))) atTop (𝓝 0) :=
      (tendsto_poly_rpow_exp_neg_atTop P ((k : ℝ) + α + 1)).congr'
        (Filter.eventually_of_mem (eventually_gt_atTop 0) fun _ ht ↦ (hpow_lim ht).symm)
    have hftc : ∫ x in Ioi (0 : ℝ), g1 x + (g2 - g3) x = 0 :=
      integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.add (hint2.sub hint3)) h0 hatTop
    rw [integral_add hint1 (hint2.sub hint3),
      show (∫ a in Ioi (0 : ℝ), (g2 - g3) a) = ∫ a in Ioi (0 : ℝ), g2 a - g3 a from rfl,
      integral_sub hint2 hint3] at hftc
    dsimp only [g1, g2, g3] at hftc
    rw [integral_const_mul, horth1 k (by omega), horth1 (k + 1) (by omega)] at hftc
    linarith
  · intro k hk
    rw [sub_add_cancel]
    have hv_deriv : ∀ x > 0, HasDerivAt (fun t ↦ expIntegral ν t * t ^ ((k : ℝ) - ν + 1))
        (x ^ ((k : ℝ) - ν) * ((k : ℝ) * expIntegral ν x - Real.exp (-x))) x := by
      intro x hx
      have hrec := expIntegral_recurrence (ν - 1) hx
      rw [sub_add_cancel] at hrec
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ ((k : ℝ) - ν + 1))
          (((k : ℝ) - ν + 1) * x ^ ((k : ℝ) - ν)) x := by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (p := (k : ℝ) - ν + 1) (Or.inl hx.ne')
      refine ((hasDerivAt_expIntegral ν hx).mul h2).congr_deriv ?_
      have hpow : x ^ ((k : ℝ) - ν + 1) = x ^ ((k : ℝ) - ν) * x := by
        rw [Real.rpow_add hx, Real.rpow_one]
      rw [hpow]; linear_combination -x ^ ((k : ℝ) - ν) * hrec
    have hpow_lim : ∀ {t : ℝ}, 0 < t →
        (t ^ (α + ν) * P.eval t) * (expIntegral ν t * t ^ ((k : ℝ) - ν + 1)) =
          P.eval t * expIntegral ν t * t ^ ((k : ℝ) + α + 1) := fun {t} ht ↦ by
      have ha : t ^ (α + ν) * t ^ ((k : ℝ) - ν + 1) = t ^ ((k : ℝ) + α + 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      linear_combination P.eval t * expIntegral ν t * ha
    have h0 : Tendsto (fun t ↦ (t ^ (α + ν) * P.eval t) *
        (expIntegral ν t * t ^ ((k : ℝ) - ν + 1))) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_poly_rpow_expIntegral_nhdsGT_zero P (ν := ν) (p := (k : ℝ) + α + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ (hpow_lim ht).symm)
    have hatTop : Tendsto (fun t ↦ (t ^ (α + ν) * P.eval t) *
        (expIntegral ν t * t ^ ((k : ℝ) - ν + 1))) atTop (𝓝 0) :=
      (tendsto_poly_rpow_expIntegral_atTop P ν ((k : ℝ) + α + 1)).congr'
        (Filter.eventually_of_mem (eventually_gt_atTop 0) fun _ ht ↦ (hpow_lim ht).symm)
    let g1 : ℝ → ℝ := fun t ↦ P'.eval t * expIntegral ν t * t ^ ((k : ℝ) + α)
    have hint1 : IntegrableOn g1 (Ioi 0) := by
      simpa only [sub_add_cancel] using integrableOn_poly_mul_expIntegral_rpow_shift P' (ν := ν - 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hp12 : ∀ {x : ℝ}, 0 < x →
        x ^ (α + ν - 1) * x ^ ((k : ℝ) - ν + 1) = x ^ ((k : ℝ) + α) ∧
          x ^ (α + ν) * x ^ ((k : ℝ) - ν) = x ^ ((k : ℝ) + α) := fun {x} hx ↦
      ⟨by rw [← Real.rpow_add hx]; congr 1; ring, by rw [← Real.rpow_add hx]; congr 1; ring⟩
    cases k with
    | zero =>
      let g2 : ℝ → ℝ := fun t ↦ P.eval t * Real.exp (-t) * t ^ (((0 : ℕ) : ℝ) + α)
      have hderiv : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t ↦ (t ^ (α + ν) * P.eval t) *
            (expIntegral ν t * t ^ (((0 : ℕ) : ℝ) - ν + 1))) (g1 x - g2 x) x := by
        intro x (hx : 0 < x)
        refine ((hasDerivAt_rpow_mul_poly (α + ν) P hx).mul (hv_deriv x hx)).congr_deriv ?_
        obtain ⟨hp1, hp2⟩ := hp12 hx
        dsimp only [g1, g2, P']
        simp only [Nat.cast_zero, zero_mul, zero_sub] at hp1 hp2 ⊢
        linear_combination P'.eval x * expIntegral ν x * hp1 - P.eval x * Real.exp (-x) * hp2
      have hint2 : IntegrableOn g2 (Ioi 0) :=
        integrableOn_poly_mul_exp_neg_rpow_shift P (by linarith)
      have hftc := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.sub hint2) h0 hatTop
      rw [integral_sub hint1 hint2] at hftc
      dsimp only [g1, g2] at hftc
      rw [horth1 0 (by omega)] at hftc
      linarith
    | succ k' =>
      let g2 : ℝ → ℝ :=
        fun t ↦ ((k' + 1 : ℕ) : ℝ) * (P.eval t * Real.exp (-t) * t ^ ((k' : ℝ) + α))
      let g3 : ℝ → ℝ := fun t ↦ P.eval t * Real.exp (-t) * t ^ (((k' + 1 : ℕ) : ℝ) + α)
      let g4 : ℝ → ℝ := fun t ↦
        (((k' + 1 : ℕ) : ℝ) * ν) * (P.eval t * expIntegral (ν + 1) t * t ^ ((k' : ℝ) + α))
      have hderiv : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t ↦ (t ^ (α + ν) * P.eval t) *
            (expIntegral ν t * t ^ (((k' + 1 : ℕ) : ℝ) - ν + 1)))
            (g1 x + ((g2 x - g3 x) - g4 x)) x := by
        intro x (hx : 0 < x)
        have hrec := expIntegral_recurrence ν hx
        refine ((hasDerivAt_rpow_mul_poly (α + ν) P hx).mul (hv_deriv x hx)).congr_deriv ?_
        obtain ⟨hp1, hp2⟩ := hp12 hx
        have hp3 : x ^ (((k' + 1 : ℕ) : ℝ) + α) = x ^ ((k' : ℝ) + α) * x := by
          rw [← Real.rpow_add_one hx.ne']; congr 1; push_cast; ring
        dsimp only [g1, g2, g3, g4, P']
        linear_combination P'.eval x * expIntegral ν x * hp1 +
          P.eval x * (((k' + 1 : ℕ) : ℝ) * expIntegral ν x - Real.exp (-x)) * hp2 +
          ((k' + 1 : ℕ) : ℝ) * P.eval x * expIntegral ν x * hp3 +
          ((k' + 1 : ℕ) : ℝ) * P.eval x * x ^ ((k' : ℝ) + α) * hrec
      have hint2 : IntegrableOn g2 (Ioi 0) :=
        (integrableOn_poly_mul_exp_neg_rpow_shift P
          (by linarith [Nat.cast_nonneg (α := ℝ) k'])).const_mul _
      have hint3 : IntegrableOn g3 (Ioi 0) :=
        integrableOn_poly_mul_exp_neg_rpow_shift P (by linarith [Nat.cast_nonneg (α := ℝ) (k' + 1)])
      have hint4 : IntegrableOn g4 (Ioi 0) :=
        (integrableOn_poly_mul_expIntegral_rpow_shift P (γ := (k' : ℝ) + α) (ν := ν)
          (by linarith [Nat.cast_nonneg (α := ℝ) k'])
          (by linarith [Nat.cast_nonneg (α := ℝ) k'])).const_mul _
      have hftc : ∫ x in Ioi (0 : ℝ), g1 x + ((g2 - g3) - g4) x = 0 :=
        integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv
          (hint1.add ((hint2.sub hint3).sub hint4)) h0 hatTop
      rw [integral_add hint1 ((hint2.sub hint3).sub hint4),
        show (∫ a in Ioi (0 : ℝ), ((g2 - g3) - g4) a) =
          ∫ a in Ioi (0 : ℝ), (g2 - g3) a - g4 a from rfl,
        integral_sub (hint2.sub hint3) hint4,
        show (∫ a in Ioi (0 : ℝ), (g2 - g3) a) = ∫ a in Ioi (0 : ℝ), g2 a - g3 a from rfl,
        integral_sub hint2 hint3] at hftc
      dsimp only [g1, g2, g3, g4] at hftc
      rw [integral_const_mul, integral_const_mul,
        horth1 k' (by omega), horth1 (k' + 1) (by omega), horth2 k' (by omega)] at hftc
      linarith

end ReductionProperty

/-! ### 4. Differentiation Formula, Existence, and Uniqueness (Section 3.1) -/

section DifferentiationAndUniqueness

/-- **Differentiation formula** on `(0, ∞)` for `typeIIPoly`:
`P_{n,m}(x) = x^{-(α + ν)} d^m/dx^m [x^{m + α + ν} L_{n + m}^{(α)}(x)]`. -/
theorem eval_typeIIPoly_eq_iteratedDeriv (α ν : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (typeIIPoly α ν n m).eval x =
      x ^ (-(α + ν)) *
        iteratedDeriv m (fun t : ℝ ↦ t ^ ((m : ℝ) + α + ν) *
          (genLaguerre ℝ α (n + m)).eval t) x := by
  rw [typeIIPoly_def, eval_typeIIDiffOp_eq_iteratedDeriv (α + ν) m (genLaguerre ℝ α (n + m)) hx]
  simp_rw [add_assoc]

/-- **Rodrigues formula for type II polynomials**: substituting the Laguerre Rodrigues formula
into the differentiation formula expresses `P_{n,m}(x)` for `0 < x` as
`x^{-(α + ν)} / (n + m)! * d^m/dx^m [x^{m + ν} e^x d^{n + m}/dx^{n + m} [x^{n + m + α} e^{-x}]]`.
-/
theorem eval_typeIIPoly_rodrigues (α ν : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (typeIIPoly α ν n m).eval x =
      x ^ (-(α + ν)) / ((n + m)! : ℝ) *
        iteratedDeriv m (fun t ↦
          t ^ ((m : ℝ) + ν) * Real.exp t *
            iteratedDeriv (n + m)
              (fun u ↦ u ^ (((n + m : ℕ) : ℝ) + α) * Real.exp (-u)) t) x := by
  rw [eval_typeIIPoly_eq_iteratedDeriv α ν n m hx]
  let g : ℝ → ℝ := fun t ↦
    t ^ ((m : ℝ) + ν) * Real.exp t *
      iteratedDeriv (n + m) (fun u ↦ u ^ (((n + m : ℕ) : ℝ) + α) * Real.exp (-u)) t
  have hev : (fun t : ℝ ↦ t ^ ((m : ℝ) + α + ν) * (genLaguerre ℝ α (n + m)).eval t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (((n + m)! : ℝ)⁻¹) * g t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [genLaguerre_rodrigues α (n + m) ht]
    have hrpow : t ^ ((m : ℝ) + α + ν) * t ^ (-α) = t ^ ((m : ℝ) + ν) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    dsimp only [g]
    calc t ^ ((m : ℝ) + α + ν) *
          (t ^ (-α) * Real.exp t / ((n + m)! : ℝ) *
            iteratedDeriv (n + m)
              (fun u ↦ u ^ (((n + m : ℕ) : ℝ) + α) * Real.exp (-u)) t)
        = (t ^ ((m : ℝ) + α + ν) * t ^ (-α)) * Real.exp t / ((n + m)! : ℝ) *
            iteratedDeriv (n + m)
              (fun u ↦ u ^ (((n + m : ℕ) : ℝ) + α) * Real.exp (-u)) t := by
          ring
      _ = (((n + m)! : ℝ)⁻¹) *
            (t ^ ((m : ℝ) + ν) * Real.exp t *
              iteratedDeriv (n + m)
                (fun u ↦ u ^ (((n + m : ℕ) : ℝ) + α) * Real.exp (-u)) t) := by
          rw [hrpow]; ring
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]
  dsimp only [g]
  ring

/-- **Existence**: `typeIIPoly α ν n m` satisfies `IsTypeIIMOP α ν n m` whenever `m ≤ n + 1`,
`-1 < α`, and `-1 < α + ν`. -/
theorem isTypeIIMOP_typeIIPoly {α ν : ℝ} {n m : ℕ}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν) :
    IsTypeIIMOP α ν n m (typeIIPoly α ν n m) := by
  induction m generalizing n ν with
  | zero =>
    rw [typeIIPoly_def, typeIIDiffOp_zero, add_zero]
    refine ⟨by simp, fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).trans
      (integral_poly_mul_genLaguerre_eq_zero hα (n := n) (Q := (X : ℝ[X]) ^ k) (by simpa using hk))
    simp only [eval_pow, eval_X]; rw [Real.rpow_add hx, Real.rpow_natCast]; ring
  | succ m ih =>
    have hred := isTypeIIMOP_typeIIStepOp (by omega) hα (by linarith)
      (ih (n := n + 1) (ν := ν + 1) (by omega) (by linarith))
    have hpoly : typeIIStepOp (α + (ν + 1) - 1) (typeIIPoly α (ν + 1) (n + 1) m) =
        typeIIPoly α ν n (m + 1) := by
      rw [typeIIPoly_def, typeIIPoly_def, typeIIDiffOp_succ,
        show α + (ν + 1) - 1 = α + ν by ring,
        show α + (ν + 1) = α + ν + 1 by ring, show (n + 1) + m = n + (m + 1) by omega]
    simpa only [add_sub_cancel_right, Nat.add_sub_cancel, hpoly] using hred

/-- The monic polynomial `typeIIMonicPoly α ν n m` satisfies `IsTypeIIMOP α ν n m` whenever
`m ≤ n + 1`, `-1 < α`, and `-1 < α + ν`. -/
theorem isTypeIIMOP_typeIIMonicPoly {α ν : ℝ} {n m : ℕ}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν) :
    IsTypeIIMOP α ν n m (typeIIMonicPoly α ν n m) := by
  obtain ⟨hdeg, horth1, horth2⟩ := isTypeIIMOP_typeIIPoly hmn hα hαν
  have hscale : ∀ u v : ℝ → ℝ,
      ∫ x in Ioi (0 : ℝ), (typeIIMonicPoly α ν n m).eval x * u x * v x =
        typeIINormConst α ν n m * ∫ x in Ioi (0 : ℝ), (typeIIPoly α ν n m).eval x * u x * v x :=
    fun u v ↦ by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [typeIIMonicPoly_def, eval_mul, eval_C]; ring
  refine ⟨(natDegree_C_mul_le _ _).trans hdeg, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hscale, horth1 k hk, mul_zero]
  · rw [hscale, horth2 k hk, mul_zero]

private def invTypeIIDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ r ∈ range (P.natDegree + 1),
    C (P.coeff r / (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1)) * X ^ r

private lemma coeff_invTypeIIDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) (r : ℕ) :
    (invTypeIIDiffOp γ m P).coeff r = P.coeff r / (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) := by
  rw [invTypeIIDiffOp, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hr : r ≤ P.natDegree
  · rw [sum_eq_single r (fun j _ hjr ↦ by simp [hjr.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot), ite_eq_left rfl]
  · rw [sum_eq_zero fun j hj ↦ by
      have : r ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [this], coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

private lemma typeIIDiffOp_invTypeIIDiffOp {γ : ℝ} (hγ : -1 < γ) (m : ℕ) (P : ℝ[X]) :
    typeIIDiffOp γ m (invTypeIIDiffOp γ m P) = P := by
  ext r; rw [coeff_typeIIDiffOp, coeff_invTypeIIDiffOp]
  exact mul_div_cancel₀ _
    (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) m).ne'

private lemma natDegree_invTypeIIDiffOp_le (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    (invTypeIIDiffOp γ m P).natDegree ≤ P.natDegree :=
  natDegree_le_of_degree_le ((degree_le_iff_coeff_zero _ _).mpr fun r hr ↦ by
    rw [coeff_invTypeIIDiffOp,
      coeff_eq_zero_of_natDegree_lt (WithBot.coe_lt_coe.mp (by exact_mod_cast hr)), zero_div])

private lemma gamma_add_nat_add_poch {α : ℝ} (hα : -1 < α) (r k : ℕ) :
    Real.Gamma ((r : ℝ) + k + α + 1) =
      Real.Gamma ((r : ℝ) + α + 1) * (ascPochhammer ℝ k).eval ((r : ℝ) + α + 1) := by
  have h := Real.Gamma_add_nat_div_Gamma_eq (n := k) ((r : ℝ) + α + 1) fun t ht ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t]
  rw [div_eq_iff (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'] at h
  rw [show (r : ℝ) + k + α + 1 = ((r : ℝ) + α + 1) + k by ring, h, mul_comm]

private lemma integral_poly_exp_neg_rpow_poch {α : ℝ} (hα : -1 < α) {N : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ N) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + α) =
      ∑ r ∈ range (N + 1), P.coeff r * Real.Gamma ((r : ℝ) + α + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + α + 1) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + α) =
      ∫ x in Ioi (0 : ℝ), ∑ r ∈ range (N + 1),
        P.coeff r * (x ^ (((r : ℝ) + k + α + 1) - 1) * Real.exp (-x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) x, sum_mul, sum_mul]
    exact sum_congr rfl fun r _ ↦ by
      simp only [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]; ring
  rw [hcongr, integral_finsetSum _ fun r _ ↦ (integrableOn_rpow_mul_exp_neg
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul _]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_exp_neg
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]),
    gamma_add_nat_add_poch hα r k, mul_assoc]

private lemma integral_poly_expIntegral_rpow_poch {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {N : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ N) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (ν + 1) x * x ^ ((k : ℝ) + α) =
      ∑ r ∈ range (N + 1), P.coeff r * Real.Gamma ((r : ℝ) + α + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + α + 1) / ((r : ℝ) + k + α + ν + 1) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), P.eval x * expIntegral (ν + 1) x * x ^ ((k : ℝ) + α) =
      ∫ x in Ioi (0 : ℝ), ∑ r ∈ range (N + 1),
        P.coeff r * (x ^ (((r : ℝ) + k + α + 1) - 1) * expIntegral (ν + 1) x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) x, sum_mul, sum_mul]
    exact sum_congr rfl fun r _ ↦ by
      simp only [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]; ring
  rw [hcongr, integral_finsetSum _ fun r _ ↦ (integrableOn_rpow_mul_expIntegral (ν := ν)
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul _]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_expIntegral
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]),
    gamma_add_nat_add_poch hα r k,
    show ((r : ℝ) + k + α + 1) + ν = (r : ℝ) + k + α + ν + 1 by ring, mul_assoc, ← mul_div_assoc]

private lemma ascPochhammer_comp_eq_prod_linear (c : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).comp (X + C c) = ∏ j ∈ range m, (X - C (-(c + (j : ℝ)))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]; congr 1
    simp [add_assoc, map_add]; ring

private lemma functional_zero_on_mul_of_pochhammer (α : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (W : ℝ[X]) (N : ℕ)
    (hpoch : ∀ j < N, L (((ascPochhammer ℝ j).comp (X + C (α + 1))) * W) = 0) :
    ∀ Q : ℝ[X], Q.degree < (N : WithBot ℕ) → L (Q * W) = 0 := by
  intro Q
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    intro hQlt
    rcases eq_or_ne Q 0 with rfl | hQne
    · simp
    · have hdl : d < N := WithBot.coe_lt_coe.mp (by rwa [degree_eq_natDegree hQne, hd] at hQlt)
      let P : ℝ[X] := (ascPochhammer ℝ d).comp (X + C (α + 1))
      have hP_mon : P.Monic := (monic_ascPochhammer ℝ d).comp (monic_X_add_C (α + 1))
        (by rw [natDegree_X_add_C]; norm_num)
      have hP_deg : P.natDegree = d := by
        rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
      let R : ℝ[X] := Q - C Q.leadingCoeff * P
      have hR_zero : L (R * W) = 0 := by
        rcases eq_or_ne R 0 with hR0 | hRne
        · simp [hR0]
        · have hR_le : R.natDegree ≤ d :=
            (natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans hP_deg.le)).mpr hd.le
          have hR_lt : R.natDegree < d := by
            refine lt_of_le_of_ne hR_le fun hRd ↦ ?_
            have hRc : R.coeff d = 0 := by
              simp only [R, coeff_sub, coeff_C_mul]
              rw [← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff, mul_one, hP_deg, ← hd,
                ← leadingCoeff, sub_self]
            exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRd]; exact hRc)
          refine ih R.natDegree hR_lt R rfl ?_
          rw [degree_eq_natDegree hRne]; exact WithBot.coe_lt_coe.mpr (hR_lt.trans hdl)
      have hrew : R * W = Q * W - Q.leadingCoeff • (P * W) := by
        simp only [R, sub_mul, C_mul', smul_mul_assoc]
      rw [hrew, map_sub, map_smul, smul_eq_mul, hpoch d hdl, mul_zero, sub_zero] at hR_zero
      exact hR_zero

private lemma lagrange_decomp_range (x : ℕ → ℝ) (hx : Function.Injective x) (m : ℕ) (R : ℝ[X])
    (hR : R.degree < (m : WithBot ℕ)) :
    R = ∑ k ∈ range m, C (R.eval (x k) /
      (∏ j ∈ (range m).erase k, (x k - x j))) * ∏ j ∈ (range m).erase k, (X - C (x j)) := by
  let B : ℕ → ℝ[X] := fun k ↦ ∏ j ∈ (range m).erase k, (X - C (x j))
  let L : ℝ[X] := ∑ k ∈ range m, C (R.eval (x k) / (B k).eval (x k)) * B k
  have hB_eval : ∀ k, (B k).eval (x k) = ∏ j ∈ (range m).erase k, (x k - x j) := fun k ↦ by
    simp [B, eval_prod]
  suffices h : R = L from h.trans (sum_congr rfl fun k _ ↦ by rw [hB_eval k])
  have hB_mon : ∀ k ∈ range m, (B k).Monic := fun k _ ↦
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hB_deg : ∀ k ∈ range m, (B k).natDegree = m - 1 := fun k hk ↦ by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]
    simp [Finset.card_erase_of_mem hk]
  have hL_deg : L.degree < (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_)
    refine lt_of_le_of_lt ((degree_mul_le _ _).trans
      ((add_le_add_left (degree_C_le (a := _)) _).trans_eq (zero_add _))) ?_
    rw [degree_eq_natDegree (hB_mon k hk).ne_zero, hB_deg k hk]
    have hk_pos : 0 < m := Nat.pos_of_ne_zero (by have := Finset.mem_range.mp hk; omega)
    exact Nat.cast_lt.mpr (Nat.sub_lt hk_pos one_pos)
  by_contra hne
  have hsub : R - L ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_sub : (R - L).natDegree < m := by
    have hlt : ((R - L).natDegree : WithBot ℕ) < (m : WithBot ℕ) := by
      rw [← degree_eq_natDegree hsub]
      exact lt_of_le_of_lt (degree_sub_le R L) (max_lt hR hL_deg)
    exact_mod_cast hlt
  have hroots : (range m).image x ⊆ (R - L).roots.toFinset := by
    intro y hy; obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    simp only [L, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single k]
    · exact (div_mul_cancel₀ _ (by
        rw [hB_eval k]; exact prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (fun heq ↦ (mem_erase.mp hj).1 (hx heq.symm)))).symm
    · intro l _ hlk
      have hBk : (B l).eval (x k) = 0 := by
        simp only [B, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨hlk.symm, hk⟩) (sub_self _)
      rw [hBk, mul_zero]
    · intro hnot; exact absurd hk hnot
  have h1 := Finset.card_le_card hroots
  rw [Finset.card_image_of_injective _ hx, card_range] at h1
  have h2 := h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

private lemma eq_const_mul_genLaguerre_of_orth {α : ℝ} (hα : -1 < α) {N : ℕ} {Q : ℝ[X]}
    (hQdeg : Q.natDegree ≤ N)
    (horth : ∀ j < N,
      ∫ x in Ioi (0 : ℝ), Q.eval x * x ^ j * (x ^ α * Real.exp (-x)) = 0) :
    ∃ c : ℝ, Q = C c * genLaguerre ℝ α N := by
  let c : ℝ := Q.coeff N / (genLaguerre ℝ α N).leadingCoeff
  let R : ℝ[X] := Q - C c * genLaguerre ℝ α N
  have hLne : (genLaguerre ℝ α N).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (genLaguerre_ne_zero ℝ α N)
  have hR_coeffN : R.coeff N = 0 := by
    simp only [R, coeff_sub, coeff_C_mul]
    rw [show (genLaguerre ℝ α N).coeff N = (genLaguerre ℝ α N).leadingCoeff by
      rw [leadingCoeff, natDegree_genLaguerre], div_mul_cancel₀ _ hLne, sub_self]
  have hR_le : R.natDegree ≤ N :=
    (natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans (by simp))).mpr hQdeg
  refine ⟨c, eq_of_sub_eq_zero (by_contra fun hRne ↦ ?_)⟩
  have hR_lt : R.natDegree < N := lt_of_le_of_ne hR_le fun hRN ↦
    leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRN]; exact hR_coeffN)
  have hR_sq : ∫ x in Ioi (0 : ℝ), R.eval x * R.eval x * (x ^ α * Real.exp (-x)) = 0 := by
    have hsum : ∀ x : ℝ, R.eval x * R.eval x * (x ^ α * Real.exp (-x)) =
        ∑ j ∈ range (R.natDegree + 1),
          R.coeff j * (R.eval x * x ^ j * (x ^ α * Real.exp (-x))) := fun x ↦ by
      rw [R.eval_eq_sum_range, mul_sum, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ hsum x), integral_finsetSum _ fun j _ ↦
      ((integrableOn_poly_mul_laguerreWeight hα (R * X ^ j)).congr_fun
        (fun x _ ↦ by simp [eval_mul, eval_pow, eval_X]) measurableSet_Ioi).const_mul _]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjN : j < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hR_lt
    have hLint : ∫ x in Ioi (0 : ℝ),
        (genLaguerre ℝ α N).eval x * x ^ j * (x ^ α * Real.exp (-x)) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [eval_pow, eval_X]; ring).trans
        (integral_poly_mul_genLaguerre_eq_zero hα (n := N) (Q := (X : ℝ[X]) ^ j)
          (by simpa using hjN))
    have hsplit : ∫ x in Ioi (0 : ℝ), R.eval x * x ^ j * (x ^ α * Real.exp (-x)) =
        (∫ x in Ioi (0 : ℝ), Q.eval x * x ^ j * (x ^ α * Real.exp (-x))) -
          c * ∫ x in Ioi (0 : ℝ),
            (genLaguerre ℝ α N).eval x * x ^ j * (x ^ α * Real.exp (-x)) := by
      rw [← integral_const_mul, ← integral_sub
        ((integrableOn_poly_mul_laguerreWeight hα (Q * X ^ j)).congr_fun
          (fun x _ ↦ by simp only [eval_mul, eval_pow, eval_X]) measurableSet_Ioi)
        (((integrableOn_poly_mul_laguerreWeight hα (genLaguerre ℝ α N * X ^ j)).congr_fun
          (fun x _ ↦ by simp only [eval_mul, eval_pow, eval_X]) measurableSet_Ioi).const_mul c)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        simp only [R, eval_sub, eval_mul, eval_C]; ring
    rw [integral_const_mul, hsplit, horth j hjN, hLint, mul_zero, sub_zero, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact mul_nonneg (mul_self_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hx.le α) (Real.exp_pos _).le))
    ((integrableOn_poly_mul_laguerreWeight hα (R * R)).congr_fun
      (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi)).mp hR_sq
  have hzero_on : EqOn (fun x : ℝ ↦ R.eval x * R.eval x * (x ^ α * Real.exp (-x)))
      (fun _ ↦ 0) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
      ((((contDiff_poly_eval R).continuous.mul
          (contDiff_poly_eval R).continuous).continuousOn).mul
        ((continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn)) continuousOn_const
  exact hRne (Polynomial.eq_zero_of_infinite_isRoot R ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ by
    have hx : 0 < x := hx
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp (hzero_on hx)).resolve_right
      (mul_ne_zero (Real.rpow_pos_of_pos hx α).ne' (Real.exp_pos _).ne'))))

/-- **Uniqueness up to scalar multiple**: if `m ≤ n + 1`, `-1 < α`, `-1 < α + ν`,
`ν ∉ ℤ_{≤ -1}`, and `P` satisfies `IsTypeIIMOP α ν n m P`, then `P` is a scalar multiple of
`typeIIPoly α ν n m`. -/
theorem eq_const_mul_typeIIPoly_of_isTypeIIMOP {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ))
    (hP : IsTypeIIMOP α ν n m P) :
    ∃ c : ℝ, P = C c * typeIIPoly α ν n m := by
  obtain ⟨hdeg, horth1, horth2⟩ := hP
  let Q : ℝ[X] := invTypeIIDiffOp (α + ν) m P
  have hQdeg : Q.natDegree ≤ n + m := (natDegree_invTypeIIDiffOp_le _ _ _).trans hdeg
  have hP_eq : P = typeIIDiffOp (α + ν) m Q := (typeIIDiffOp_invTypeIIDiffOp hαν m P).symm
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ r ∈ range (n + m + 1),
        Q.coeff r * Real.Gamma ((r : ℝ) + α + 1) * f.eval (r : ℝ)
      map_add' := fun f g ↦ by simp only [eval_add, mul_add, sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  let x : ℕ → ℝ := fun j ↦ -(α + ν + 1 + (j : ℝ))
  have hx_inj : Function.Injective x := fun i j h ↦ by
    dsimp [x] at h; exact Nat.cast_injective (by linarith : (i : ℝ) = j)
  let W : ℝ[X] := ∏ j ∈ range m, (X - C (x j))
  have hW_eq : W = (ascPochhammer ℝ m).comp (X + C (α + ν + 1)) :=
    (ascPochhammer_comp_eq_prod_linear (α + ν + 1) m).symm
  have hW_mon : W.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hW_deg : W.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]; simp
  have hL_mul_W : ∀ R : ℝ[X], R.degree < (n : WithBot ℕ) → L (R * W) = 0 := by
    refine functional_zero_on_mul_of_pochhammer α L W n fun k hk ↦ ?_
    have hint := horth1 k hk
    rw [integral_poly_exp_neg_rpow_poch hα hdeg k] at hint
    refine Eq.trans ?_ hint
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hP_eq, coeff_typeIIDiffOp, eval_mul, hW_eq]
    simp only [eval_comp, eval_add, eval_X, eval_C]
    rw [show (r : ℝ) + (α + ν + 1) = (r : ℝ) + (α + ν) + 1 by ring,
      show (r : ℝ) + (α + 1) = (r : ℝ) + α + 1 by ring]; ring
  have hL_Wk : ∀ k ∈ range m, L (∏ j ∈ (range m).erase k, (X - C (x j))) = 0 := by
    intro k hk
    let Wk : ℝ[X] := ∏ j ∈ (range m).erase k, (X - C (x j))
    let Pk : ℝ[X] := (ascPochhammer ℝ k).comp (X + C (α + 1))
    have hW_split : (X - C (x k)) * Wk = W := mul_prod_erase (range m) (fun j ↦ X - C (x j)) hk
    have hL_PkWk : L (Pk * Wk) = 0 := by
      have hint := horth2 k (Finset.mem_range.mp hk)
      rw [integral_poly_expIntegral_rpow_poch hα hαν hdeg k] at hint
      refine Eq.trans ?_ hint
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      refine sum_congr rfl fun r _ ↦ ?_
      have hden : (r : ℝ) + k + α + ν + 1 ≠ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
      have hWk_eval : Wk.eval (r : ℝ) =
          (ascPochhammer ℝ m).eval ((r : ℝ) + (α + ν) + 1) / ((r : ℝ) + k + α + ν + 1) := by
        have h1 := congrArg (eval (r : ℝ)) hW_split
        rw [eval_mul, eval_sub, eval_X, eval_C, hW_eq, eval_comp, eval_add, eval_X, eval_C] at h1
        have h2 : (r : ℝ) - x k = (r : ℝ) + k + α + ν + 1 := by dsimp [x]; ring
        have h3 : (r : ℝ) + (α + ν + 1) = (r : ℝ) + (α + ν) + 1 := by ring
        rw [h2, h3] at h1; exact eq_div_of_mul_eq hden (by linarith)
      rw [hP_eq, coeff_typeIIDiffOp, eval_mul, hWk_eval,
        show Pk.eval (r : ℝ) = (ascPochhammer ℝ k).eval ((r : ℝ) + α + 1) by
          simp [Pk, eval_comp, add_assoc]]
      field_simp [hden]
    let Hk : ℝ[X] := Pk /ₘ (X - C (x k))
    have hdiv : Pk = (X - C (x k)) * Hk + C (Pk.eval (x k)) := by
      have h := modByMonic_add_div Pk (X - C (x k))
      rw [modByMonic_X_sub_C_eq_C_eval] at h; linear_combination -h
    have hHk_lt : Hk.degree < (n : WithBot ℕ) := by
      rcases eq_or_ne Hk 0 with h0 | hne
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
      · have hPk_deg : Pk.natDegree = k := by
          rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
        have hsub_eq : (X - C (x k)) * Hk = Pk - C (Pk.eval (x k)) := by linear_combination -hdiv
        have h1 : 1 + Hk.natDegree ≤ k := by
          have hle := (natDegree_sub_le Pk (C (Pk.eval (x k)))).trans
            (max_le hPk_deg.le ((natDegree_C _).le.trans (Nat.zero_le k)))
          rwa [← hsub_eq, natDegree_mul (monic_X_sub_C (x k)).ne_zero hne, natDegree_X_sub_C] at hle
        rw [degree_eq_natDegree hne]
        have hk_lt : k < m := Finset.mem_range.mp hk
        exact Nat.cast_lt.mpr (by omega)
    have hprod_eq : Pk * Wk = Hk * W + Pk.eval (x k) • Wk := by
      nth_rw 1 [hdiv]; rw [add_mul, mul_assoc, ← hW_split, C_mul']; ring_nf
    rw [hprod_eq, map_add, map_smul, smul_eq_mul, hL_mul_W Hk hHk_lt, zero_add] at hL_PkWk
    have hPk_ne : Pk.eval (x k) ≠ 0 := by
      rw [show Pk.eval (x k) = (ascPochhammer ℝ k).eval (-(ν + (k : ℝ))) by
        simp only [Pk, x, eval_comp, eval_add, eval_X, eval_C]; congr 1; ring,
        ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hj, heq⟩
      exact hν (k - j - 1) (by
        have hsub : ((k - j - 1 + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hj.le]
        linarith)
    exact (mul_eq_zero.mp hL_PkWk).resolve_left hPk_ne
  have hL_all : ∀ f : ℝ[X], f.degree < ((n + m : ℕ) : WithBot ℕ) → L f = 0 := by
    intro f hf
    let Qdiv : ℝ[X] := f /ₘ W
    let Rrem : ℝ[X] := f %ₘ W
    have hdecomp : f = Qdiv * W + Rrem := by
      have h := modByMonic_add_div f W; linear_combination -h
    have hR_lt : Rrem.degree < (m : WithBot ℕ) := by
      rcases eq_or_ne m 0 with rfl | hm2
      · simp [Rrem, W]
      · have h1 := degree_modByMonic_lt f hW_mon
        rwa [degree_eq_natDegree hW_mon.ne_zero, hW_deg] at h1
    have hQ_lt : Qdiv.degree < (n : WithBot ℕ) := by
      rcases eq_or_ne Qdiv 0 with hQ0 | hQne
      · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe n
      · have hQW_deg : (Qdiv * W).degree = ((Qdiv.natDegree + m : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree (mul_ne_zero hQne hW_mon.ne_zero),
            natDegree_mul hQne hW_mon.ne_zero, hW_deg]
        have hR_lt' : Rrem.degree < (Qdiv * W).degree := by
          rw [hQW_deg]; exact hR_lt.trans_le (WithBot.coe_le_coe.mpr (Nat.le_add_left m _))
        rw [hdecomp, degree_add_eq_left_of_degree_lt hR_lt', hQW_deg] at hf
        rw [degree_eq_natDegree hQne]
        have hlt_nat : Qdiv.natDegree + m < n + m := by exact_mod_cast hf
        exact Nat.cast_lt.mpr (by omega)
    have hLR : L Rrem = 0 := by
      conv_lhs => rw [lagrange_decomp_range x hx_inj m Rrem hR_lt]
      rw [map_sum]; refine sum_eq_zero fun k hk ↦ ?_
      rw [C_mul', map_smul, smul_eq_mul, hL_Wk k hk, mul_zero]
    rw [hdecomp, map_add, hL_mul_W Qdiv hQ_lt, hLR, add_zero]
  have hQ_orth : ∀ j < n + m,
      ∫ x in Ioi (0 : ℝ), Q.eval x * x ^ j * (x ^ α * Real.exp (-x)) = 0 := by
    intro j hj
    have hL0 := hL_all ((ascPochhammer ℝ j).comp (X + C (α + 1))) (by
      have hneP : (ascPochhammer ℝ j).comp (X + C (α + 1)) ≠ 0 :=
        ((monic_ascPochhammer ℝ j).comp (monic_X_add_C (α + 1))
          (by rw [natDegree_X_add_C]; norm_num)).ne_zero
      rw [degree_eq_natDegree hneP, natDegree_comp, ascPochhammer_natDegree,
        natDegree_X_add_C, mul_one]; exact WithBot.coe_lt_coe.mpr hj)
    have h1 : ∫ x in Ioi (0 : ℝ), Q.eval x * x ^ j * (x ^ α * Real.exp (-x)) =
        ∫ x in Ioi (0 : ℝ), Q.eval x * Real.exp (-x) * x ^ ((j : ℝ) + α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [Real.rpow_add hx, Real.rpow_natCast]; ring
    rw [h1, integral_poly_exp_neg_rpow_poch hα hQdeg j]
    refine Eq.trans ?_ hL0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    exact sum_congr rfl fun r _ ↦ by simp [eval_comp, add_assoc]
  obtain ⟨c, hc⟩ := eq_const_mul_genLaguerre_of_orth hα hQdeg hQ_orth
  exact ⟨c, by rw [hP_eq, hc, ← smul_eq_C_mul, typeIIDiffOp_smul, typeIIPoly_def, smul_eq_C_mul]⟩

/-- **Uniqueness for monic type II polynomials**: if `m ≤ n + 1`, `-1 < α`, `-1 < α + ν`,
`ν ∉ ℤ_{≤ -1}`, `IsTypeIIMOP α ν n m P`, `P.Monic`, and `P.natDegree = n + m`, then
`P = typeIIMonicPoly α ν n m`. -/
theorem eq_typeIIMonicPoly_of_isTypeIIMOP {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (hP : IsTypeIIMOP α ν n m P)
    (hmon : P.Monic) (hdeg : P.natDegree = n + m) :
    P = typeIIMonicPoly α ν n m := by
  obtain ⟨c, hc⟩ := eq_const_mul_typeIIPoly_of_isTypeIIMOP hmn hα hαν hν hP
  have hlc : c * (typeIIPoly α ν n m).leadingCoeff = 1 := by
    have h1 := congrArg (fun Q : ℝ[X] ↦ Q.coeff (n + m)) hc
    rw [← hdeg, hmon.coeff_natDegree, coeff_C_mul] at h1
    rw [hdeg, ← natDegree_typeIIPoly hαν n m, ← leadingCoeff] at h1
    exact h1.symm
  have hcm : typeIINormConst α ν n m * (typeIIPoly α ν n m).leadingCoeff = 1 := by
    have h1 := (typeIIMonicPoly_monic hαν n m).leadingCoeff
    rwa [typeIIMonicPoly_def, leadingCoeff_mul, leadingCoeff_C] at h1
  have hlt : (typeIIPoly α ν n m).leadingCoeff ≠ 0 := right_ne_zero_of_mul_eq_one hlc
  rw [hc, mul_right_cancel₀ hlt (hlc.trans hcm.symm), typeIIMonicPoly_def]

/-- **Full reduction proportionality**: if `IsTypeIIMOP α ν n m P` with `m + 1 ≤ n`, `-1 < α`,
`0 < α + ν`, and `ν - 1 ∉ ℤ_{≤ -1}`, then `d/dx [x^{α + ν} P(x)]` is proportional to
`x^{α + ν - 1} P_{n - 1, m + 1}^{(II)}(x)` (with nonzero constant when `P ≠ 0`). -/
theorem typeII_reduction_proportional {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m + 1 ≤ n) (hα : -1 < α) (hαν : 0 < α + ν)
    (hν : ∀ k : ℕ, ν - 1 ≠ -((k + 1 : ℕ) : ℝ))
    (hP : IsTypeIIMOP α ν n m P) (hPne : P ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ {x : ℝ}, 0 < x →
      deriv (fun t : ℝ ↦ t ^ (α + ν) * P.eval t) x =
        c * (x ^ (α + ν - 1) * (typeIIMonicPoly α (ν - 1) (n - 1) (m + 1)).eval x) := by
  obtain ⟨c0, hc0⟩ := eq_const_mul_typeIIPoly_of_isTypeIIMOP (by omega) hα (by linarith) hν
    (isTypeIIMOP_typeIIStepOp hmn hα hαν hP)
  have hP'_ne : typeIIStepOp (α + ν - 1) P ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff P.natDegree) h0
    rw [coeff_typeIIStepOp, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hPne ((mul_eq_zero.mp hcoeff).resolve_left
      (by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]))
  have hc0_ne : c0 ≠ 0 := fun h0 ↦ by rw [h0, map_zero, zero_mul] at hc0; exact hP'_ne hc0
  have hnorm_ne := typeIINormConst_ne_zero (α := α) (ν := ν - 1) (by linarith) (n - 1) (m + 1)
  refine ⟨c0 / typeIINormConst α (ν - 1) (n - 1) (m + 1), div_ne_zero hc0_ne hnorm_ne,
    fun {x} hx ↦ ?_⟩
  rw [(hasDerivAt_rpow_mul_poly (α + ν) P hx).deriv, hc0, eval_mul, eval_C,
    typeIIMonicPoly_def, eval_mul, eval_C]; field_simp [hnorm_ne]

end DifferentiationAndUniqueness

/-! ### 5. Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Canonical bridge: for `-1 < α` and `-1 < α + ν`, a polynomial `P` satisfies
`Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![n, m] P`
if and only if `P ≠ 0 ∧ IsTypeIIMOP α ν n m P`. -/
theorem isTypeIIMultipleOrthogonalOn_iff_isTypeIIMOP {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (n m : ℕ) (P : ℝ[X]) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] P ↔
      P ≠ 0 ∧ IsTypeIIMOP α ν n m P := by
  constructor
  · intro h
    refine ⟨h.ne_zero, by simpa using h.natDegree_le, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h0 := (h.ortho 0 k (by simpa using hk)).2
      simp only [Matrix.cons_val_zero] at h0
      refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).symm.trans h0
      rw [gammaWeight_def, ← Real.rpow_natCast x k, Real.rpow_add hx]
      ring
    · have h1 := (h.ortho 1 k (by simpa using hk)).2
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).symm.trans h1
      rw [expIntWeight_def, ← Real.rpow_natCast x k, Real.rpow_add hx]
      ring
  · rintro ⟨hPne, hdeg, horth1, horth2⟩
    refine
      { ne_zero := hPne
        natDegree_le := by simpa using hdeg
        ortho := fun j k hk ↦ ?_ }
    fin_cases j
    · change k < n at hk
      change MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ P.eval x * x ^ k * gammaWeight α x) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), P.eval x * x ^ k * gammaWeight α x = 0
      have hint0 := integrableOn_poly_mul_exp_neg_rpow_shift P
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ) + α)
      have hcongr : EqOn (fun x : ℝ ↦ P.eval x * x ^ k * gammaWeight α x)
          (fun x : ℝ ↦ P.eval x * Real.exp (-x) * x ^ ((k : ℝ) + α)) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ by
          dsimp only
          rw [gammaWeight_def, ← Real.rpow_natCast x k, Real.rpow_add hx]
          ring
      refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact horth1 k hk
    · change k < m at hk
      change MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ P.eval x * x ^ k * expIntWeight α ν x) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), P.eval x * x ^ k * expIntWeight α ν x = 0
      have hint0 := integrableOn_poly_mul_expIntegral_rpow_shift P
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ) + α)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ) + α + ν)
      have hcongr : EqOn (fun x : ℝ ↦ P.eval x * x ^ k * expIntWeight α ν x)
          (fun x : ℝ ↦ P.eval x * expIntegral (ν + 1) x * x ^ ((k : ℝ) + α)) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ by
          dsimp only
          rw [expIntWeight_def, ← Real.rpow_natCast x k, Real.rpow_add hx]
          ring
      refine ⟨hint0.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact horth2 k hk

/-- Canonical bridge: for `-1 < α` and `-1 < α + ν`, a polynomial `P` satisfies
`Polynomial.IsMonicTypeIIOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![n, m] P` if and only
if `P.Monic ∧ P.natDegree = n + m ∧ IsTypeIIMOP α ν n m P`. -/
theorem isMonicTypeIIOn_iff_isTypeIIMOP {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (n m : ℕ) (P : ℝ[X]) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
        ![gammaWeight α, expIntWeight α ν] ![n, m] P ↔
      P.Monic ∧ P.natDegree = n + m ∧ IsTypeIIMOP α ν n m P := by
  constructor
  · intro h
    have hmo := ((isTypeIIMultipleOrthogonalOn_iff_isTypeIIMOP hα hαν n m P).mp
      h.isTypeIIMultipleOrthogonalOn).2
    exact ⟨h.monic, by simpa using h.natDegree, hmo⟩
  · rintro ⟨hmon, hdeg, hP⟩
    have hmo := (isTypeIIMultipleOrthogonalOn_iff_isTypeIIMOP hα hαν n m P).mpr
      ⟨hmon.ne_zero, hP⟩
    exact ⟨hmon, by simpa using hdeg, hmo.ortho⟩

/-- Any nonzero polynomial satisfying `IsTypeIIMOP α ν n m P` defines a canonical
`Polynomial.IsTypeIIMultipleOrthogonalOn` on `(0, ∞)`. -/
theorem IsTypeIIMOP.isTypeIIMultipleOrthogonalOn {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {n m : ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP α ν n m P) (hPne : P ≠ 0) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] P :=
  (isTypeIIMultipleOrthogonalOn_iff_isTypeIIMOP hα hαν n m P).mpr ⟨hPne, hP⟩

/-- Any monic polynomial of degree `n + m` satisfying `IsTypeIIMOP α ν n m P` defines a
canonical `Polynomial.IsMonicTypeIIOn` on `(0, ∞)`. -/
theorem IsTypeIIMOP.isMonicTypeIIOn {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {n m : ℕ} {P : ℝ[X]} (hP : IsTypeIIMOP α ν n m P)
    (hmon : P.Monic) (hdeg : P.natDegree = n + m) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] P :=
  (isMonicTypeIIOn_iff_isTypeIIMOP hα hαν n m P).mpr ⟨hmon, hdeg, hP⟩

/-- The monic type II polynomial `typeIIMonicPoly α ν n m` satisfies
`Polynomial.IsMonicTypeIIOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![n, m]` whenever
`m ≤ n + 1`, `-1 < α`, and `-1 < α + ν`. -/
theorem isMonicTypeIIOn_typeIIMonicPoly {α ν : ℝ} {n m : ℕ}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] (typeIIMonicPoly α ν n m) :=
  (isTypeIIMOP_typeIIMonicPoly hmn hα hαν).isMonicTypeIIOn hα hαν
    (typeIIMonicPoly_monic hαν n m) (natDegree_typeIIMonicPoly hαν n m)

/-- Uniqueness for canonical `Polynomial.IsMonicTypeIIOn` on `(0, ∞)` with weights
`(gammaWeight α, expIntWeight α ν)`. -/
theorem eq_typeIIMonicPoly_of_isMonicTypeIIOn {α ν : ℝ} {n m : ℕ} {P : ℝ[X]}
    (hmn : m ≤ n + 1) (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ))
    (hP : Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![n, m] P) :
    P = typeIIMonicPoly α ν n m := by
  obtain ⟨hmon, hdeg, hP'⟩ := (isMonicTypeIIOn_iff_isTypeIIMOP hα hαν n m P).mp hP
  exact eq_typeIIMonicPoly_of_isTypeIIMOP hmn hα hαν hν hP' hmon hdeg

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858

end
