module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.HypergeometricSeries
public import Papers.arxiv_2211_04858.MultipleLaguerreI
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
# Mixed Type Multiple Orthogonal Polynomials (Second Family)

Formalizes the second family of mixed type multiple orthogonal polynomials associated with the
pairs of weights `(x^α, x^β)` and `(e^{-x}, E_{ν + 1}(x))` on `(0, ∞)` from Walter Van Assche and
Thomas Wolfs, *"Multiple orthogonal polynomials associated with the exponential integral"*
(`arXiv:2211.04858`):

1. **Core definitions & shift-differentiation operator**: defines `mixedTypeIIEval`, the mixed
   orthogonality specification `IsMixedTypeII`, the polynomial shift-differentiation operator
   `shiftDiffOp`, the explicit component polynomials `mixedTypeIIC` and `mixedTypeIID`, the
   mixed type function `mixedTypeIIFun`, parameter-index swap symmetry, exact degrees, and the
   leading hypergeometric constants `mixedTypeIICCoeff`, `mixedTypeIIDCoeff`.
2. **Reduction property**: establishes `(x^ν G(x))' = x^{ν - 1} G'(x)` and proves via integration
   by parts and `expIntegral_recurrence` that `IsMixedTypeII` shifts
   `(m₁, m₂; ν) ↦ (m₁ - 1, m₂ + 1; ν - 1)`, together with the proportionality statement.
3. **Differentiation formula, existence, and uniqueness**: expresses `mixedTypeIIFun` via the
   `m₂`-th derivative of `x^{m₂ + ν} L_{n₁, n₂}^{(I | α, β)}(x)`, proves `IsMixedTypeII` for
   `(mixedTypeIIC, mixedTypeIID)`, and proves uniqueness up to a scalar multiple by inverting
   `shiftDiffOp` and applying Lagrange interpolation modulo `(X + ν + 1)_{m₂}` followed by
   `multiLaguerreIFun_unique`.
4. **Hypergeometric `${}_3F_3$` representations**: derives the terminating `${}_3F_3$` formulas
   for `mixedTypeIIC` and `mixedTypeIID` (in both `Hypergeometric.terminatingGeneralized` and
   `hgSeries` forms) from `multiLaguerreIC_eq_2F2`, `multiLaguerreID_eq_2F2`, and DLMF 16.3.2.
5. **Canonical `MultipleOrthogonal` bridges**: connects `mixedTypeIIEval` to
   `Polynomial.typeILinearForm` on `(x ↦ x ^ α, x ↦ x ^ β)`, connects the Type-II boundary
   regimes `n₂ = 0` and `n₁ = 0` (`IsMixedTypeII` and `mixedTypeIIFun`) to
   `Polynomial.IsTypeIIMultipleOrthogonalOn` and `Polynomial.IsMonicTypeIIOn` on `(0, ∞)` with
   weights `(gammaWeight α, expIntWeight α ν)` and `(gammaWeight β, expIntWeight β ν)`, and
   connects `m₂ = 0` to `Polynomial.IsNormalTypeIOn`.

## Main declarations

* `mixedTypeIIEval`, `IsMixedTypeII`, `shiftDiffOp`, `coeff_shiftDiffOp`, `eval_shiftDiffOp`,
  `mixedTypeIIC`, `mixedTypeIID`, `mixedTypeIID_eq_swap`, `mixedTypeIIFun`, `mixedTypeIIFun_swap`,
  `mixedTypeIICCoeff`, `mixedTypeIIDCoeff`, `mixedTypeIIDCoeff_eq_swap`.
* `degree_mixedTypeIIC_lt`, `degree_mixedTypeIID_lt`, `natDegree_mixedTypeIIC`,
  `natDegree_mixedTypeIID`, `mixedTypeIIC_ne_zero`, `mixedTypeIID_ne_zero`.
* `hasDerivAt_rpow_mul_mixedTypeIIEval`, `deriv_rpow_mul_mixedTypeIIEval`,
  `isMixedTypeII_reduction`, `deriv_rpow_mul_mixedTypeIIFun`,
  `mixedTypeII_reduction_proportional`.
* `mixedTypeIIFun_eq_iteratedDeriv`, `isMixedTypeII_mixedTypeIIFun`, `mixedTypeII_unique`.
* `mixedTypeIIC_eq_3F3`, `mixedTypeIIC_eq_hgSeries_3F3`, `mixedTypeIID_eq_3F3`,
  `mixedTypeIID_eq_hgSeries_3F3`.
* `mixedTypeIIEval_eq_typeILinearForm`, `isTypeIIMultipleOrthogonalOn_left_of_isMixedTypeII`,
  `isMonicTypeIIOn_left_of_isMixedTypeII`, `isTypeIIMultipleOrthogonalOn_mixedTypeIIC_zero_right`,
  `isMonicTypeIIOn_normalized_mixedTypeIIC_zero_right`,
  `isTypeIIMultipleOrthogonalOn_right_of_isMixedTypeII`, `isMonicTypeIIOn_right_of_isMixedTypeII`,
  `isTypeIIMultipleOrthogonalOn_mixedTypeIID_zero_left`,
  `isNormalTypeIOn_mixedTypeIIFun_zero_right`.

## Source correspondence

Corresponds to `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
* Section 4.2, `\eqref{defG_MT}` (lines 955–977): `mixedTypeIIEval`, `IsMixedTypeII`, and the
  degenerate Type-II / Type-I reductions (`n₂ = 0`, `n₁ = 0`, `m₂ = 0`).
* Section 4.2.2, Lemma 4.7 (lines 1026–1045): `hasDerivAt_rpow_mul_mixedTypeIIEval`,
  `deriv_rpow_mul_mixedTypeIIEval`, `isMixedTypeII_reduction`, `deriv_rpow_mul_mixedTypeIIFun`,
  `mixedTypeII_reduction_proportional`.
* Section 4.2.2, Theorem 4.8 `\eqref{mixedII_form}` (lines 1049–1061):
  `mixedTypeIIFun_eq_iteratedDeriv`, `isMixedTypeII_mixedTypeIIFun`, `mixedTypeII_unique`.
* Section 4.2.3, Proposition 4.9 (lines 1068–1077): `mixedTypeIICCoeff`, `mixedTypeIIDCoeff`,
  `mixedTypeIIC_eq_3F3`, `mixedTypeIIC_eq_hgSeries_3F3`, `mixedTypeIID_eq_3F3`,
  `mixedTypeIID_eq_hgSeries_3F3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Core Definitions and Shift-Differentiation Operator -/

section CoreDefs

/-- Linear combination `C(x) x^α + D(x) x^β` associated with a polynomial pair `(C, D)`. -/
def mixedTypeIIEval (α β : ℝ) (C D : ℝ[X]) (x : ℝ) : ℝ :=
  C.eval x * x ^ α + D.eval x * x ^ β

/-- Definitional expansion of `mixedTypeIIEval`. -/
theorem mixedTypeIIEval_def (α β : ℝ) (C D : ℝ[X]) (x : ℝ) :
    mixedTypeIIEval α β C D x = C.eval x * x ^ α + D.eval x * x ^ β := by
  rfl

/-- Orthogonality and degree specification for the second family of mixed type multiple orthogonal
polynomials `(C, D)` with multi-indices `(n₁, n₂)` and `(m₁, m₂)`. -/
def IsMixedTypeII (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (C D : ℝ[X]) : Prop :=
  (n₁ = 0 → C = 0) ∧ (0 < n₁ → C.natDegree < n₁) ∧
  (n₂ = 0 → D = 0) ∧ (0 < n₂ → D.natDegree < n₂) ∧
  (∀ k < m₁, ∫ x in Ioi (0 : ℝ), mixedTypeIIEval α β C D x * x ^ k * Real.exp (-x) = 0) ∧
  (∀ k < m₂, ∫ x in Ioi (0 : ℝ), mixedTypeIIEval α β C D x * x ^ k * expIntegral (ν + 1) x = 0)

/-- Definitional expansion of `IsMixedTypeII`. -/
theorem IsMixedTypeII_def (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (C D : ℝ[X]) :
    IsMixedTypeII α β ν n₁ n₂ m₁ m₂ C D ↔
      (n₁ = 0 → C = 0) ∧ (0 < n₁ → C.natDegree < n₁) ∧
      (n₂ = 0 → D = 0) ∧ (0 < n₂ → D.natDegree < n₂) ∧
      (∀ k < m₁, ∫ x in Ioi (0 : ℝ), mixedTypeIIEval α β C D x * x ^ k * Real.exp (-x) = 0) ∧
      (∀ k < m₂,
        ∫ x in Ioi (0 : ℝ), mixedTypeIIEval α β C D x * x ^ k * expIntegral (ν + 1) x = 0) := by
  rfl

/-- Polynomial shift-differentiation operator multiplying the `r`-th coefficient of `P` by
`(r + γ + 1)_m`; on `(0, ∞)` it realizes `x ↦ x ^ (-γ) * (d^m / dx^m) (x ^ (m + γ) * P(x))`. -/
def shiftDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ r ∈ range (P.natDegree + 1),
    C ((ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r) * X ^ r

/-- Definitional expansion of `shiftDiffOp`. -/
theorem shiftDiffOp_def (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    shiftDiffOp γ m P =
      ∑ r ∈ range (P.natDegree + 1),
        C ((ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r) * X ^ r := by
  rfl

/-- Coefficient formula for `shiftDiffOp`. -/
@[simp]
theorem coeff_shiftDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) (r : ℕ) :
    (shiftDiffOp γ m P).coeff r = (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r := by
  rw [shiftDiffOp_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hr : r ≤ P.natDegree
  · rw [sum_eq_single r (fun j _ hjr ↦ by simp [hjr.symm])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hnot), ite_eq_left rfl]
  · rw [sum_eq_zero fun j hj ↦ by have := mem_range.mp hj; simp [show r ≠ j by omega],
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- `shiftDiffOp γ 0` is the identity on `ℝ[X]`. -/
@[simp, grind =]
theorem shiftDiffOp_zero (γ : ℝ) (P : ℝ[X]) : shiftDiffOp γ 0 P = P := by
  ext r; simp

/-- First-order shift-differentiation equals `(γ + 1) P + X P'`. -/
theorem shiftDiffOp_one (γ : ℝ) (P : ℝ[X]) :
    shiftDiffOp γ 1 P = C (γ + 1) * P + X * derivative P := by
  ext r; rw [coeff_shiftDiffOp, ascPochhammer_one, eval_X, coeff_add, coeff_C_mul]
  cases r with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Composition law for `shiftDiffOp`. -/
theorem shiftDiffOp_add (γ : ℝ) (m₁ m₂ : ℕ) (P : ℝ[X]) :
    shiftDiffOp γ (m₁ + m₂) P = shiftDiffOp γ m₁ (shiftDiffOp (γ + m₁) m₂ P) := by
  ext r; simp only [coeff_shiftDiffOp]
  have hmul : (ascPochhammer ℝ (m₁ + m₂)).eval ((r : ℝ) + γ + 1) =
      (ascPochhammer ℝ m₁).eval ((r : ℝ) + γ + 1) *
        (ascPochhammer ℝ m₂).eval ((r : ℝ) + (γ + m₁) + 1) := by
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]; congr 2; ring
  rw [hmul, mul_assoc]

/-- `shiftDiffOp` preserves scalar multiplication. -/
theorem shiftDiffOp_smul (γ : ℝ) (m : ℕ) (c : ℝ) (P : ℝ[X]) :
    shiftDiffOp γ m (c • P) = c • shiftDiffOp γ m P := by
  ext r; simp only [smul_eq_C_mul, coeff_shiftDiffOp, coeff_C_mul]; ring

/-- `shiftDiffOp` maps `0` to `0`. -/
@[simp, grind =]
theorem shiftDiffOp_zero_poly (γ : ℝ) (m : ℕ) : shiftDiffOp γ m 0 = 0 := by
  ext r; simp

/-- `shiftDiffOp` does not increase polynomial degree. -/
theorem degree_shiftDiffOp_le (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    (shiftDiffOp γ m P).degree ≤ P.degree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [degree_eq_natDegree hP]
    refine (degree_le_iff_coeff_zero _ _).mpr fun r hr ↦ ?_
    rw [coeff_shiftDiffOp, coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp hr), mul_zero]

private lemma ascPochhammer_eval_pos_of_pos {u : ℝ} (hu : 0 < u) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- When `-1 < γ`, `shiftDiffOp γ m` preserves `natDegree`. -/
theorem natDegree_shiftDiffOp_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) (m : ℕ) (P : ℝ[X]) :
    (shiftDiffOp γ m P).natDegree = P.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · have hle := degree_shiftDiffOp_le γ m P
      rcases eq_or_ne (shiftDiffOp γ m P) 0 with h0 | hne
      · simp [h0]
      · rw [degree_eq_natDegree hne, degree_eq_natDegree hP] at hle; exact Nat.cast_le.mp hle
    · rw [coeff_shiftDiffOp]
      exact mul_ne_zero
        (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]) m).ne'
        (leadingCoeff_ne_zero.mpr hP)

/-- Analytic realization of `shiftDiffOp` via `iteratedDeriv` on `(0, ∞)`. -/
theorem eval_shiftDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    (shiftDiffOp γ m P).eval x =
      x ^ (-γ) * iteratedDeriv m (fun t : ℝ ↦ t ^ ((m : ℝ) + γ) * P.eval t) x := by
  rw [iteratedDeriv_rpow_mul_poly ((m : ℝ) + γ) m P hx, shiftDiffOp_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X,
    show (m : ℝ) + γ + (r : ℝ) - (m : ℝ) + 1 = (r : ℝ) + γ + 1 by ring,
    show (m : ℝ) + γ + (r : ℝ) - (m : ℝ) = γ + (r : ℝ) by ring,
    Real.rpow_add hx, Real.rpow_natCast]
  have hc : x ^ (-γ) * x ^ γ = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  linear_combination -((ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) * P.coeff r * x ^ r) * hc

/-- First component polynomial `C_{n₁, n₂; m₁, m₂}` of the second mixed type family. -/
def mixedTypeIIC (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) : ℝ[X] :=
  shiftDiffOp (α + ν) m₂ (multiLaguerreIC α β n₁ n₂)

/-- Definitional expansion of `mixedTypeIIC`. -/
theorem mixedTypeIIC_def (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIIC α β ν n₁ n₂ m₂ = shiftDiffOp (α + ν) m₂ (multiLaguerreIC α β n₁ n₂) := by
  rfl

/-- Second component polynomial `D_{n₁, n₂; m₁, m₂}` of the second mixed type family. -/
def mixedTypeIID (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) : ℝ[X] :=
  shiftDiffOp (β + ν) m₂ (multiLaguerreID α β n₁ n₂)

/-- Definitional expansion of `mixedTypeIID`. -/
theorem mixedTypeIID_def (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIID α β ν n₁ n₂ m₂ = shiftDiffOp (β + ν) m₂ (multiLaguerreID α β n₁ n₂) := by
  rfl

/-- Parameter-index swap symmetry `D_{n₁, n₂; m₂}^{α, β, ν} = C_{n₂, n₁; m₂}^{β, α, ν}`. -/
theorem mixedTypeIID_eq_swap (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIID α β ν n₁ n₂ m₂ = mixedTypeIIC β α ν n₂ n₁ m₂ := by
  rw [mixedTypeIID_def, mixedTypeIIC_def, multiLaguerreID_eq_swap]

/-- Canonical mixed type function `G_{n, m}(x) = C_{n, m}(x) x^α + D_{n, m}(x) x^β`. -/
def mixedTypeIIFun (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) (x : ℝ) : ℝ :=
  mixedTypeIIEval α β (mixedTypeIIC α β ν n₁ n₂ m₂) (mixedTypeIID α β ν n₁ n₂ m₂) x

/-- Definitional expansion of `mixedTypeIIFun`. -/
theorem mixedTypeIIFun_def (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) (x : ℝ) :
    mixedTypeIIFun α β ν n₁ n₂ m₂ x =
      mixedTypeIIEval α β (mixedTypeIIC α β ν n₁ n₂ m₂) (mixedTypeIID α β ν n₁ n₂ m₂) x := by
  rfl

/-- Symmetry of `mixedTypeIIFun` under swapping `(α, n₁)` with `(β, n₂)`. -/
theorem mixedTypeIIFun_swap (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) (x : ℝ) :
    mixedTypeIIFun α β ν n₁ n₂ m₂ x = mixedTypeIIFun β α ν n₂ n₁ m₂ x := by
  simp only [mixedTypeIIFun_def, mixedTypeIIEval_def, mixedTypeIID_eq_swap, add_comm]

/-- Hypergeometric prefactor `𝒞_{n, m}` for `C_{n, m}`. -/
def mixedTypeIICCoeff (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n₁ + n₂ + 1) * (ascPochhammer ℝ m₂).eval (α + ν + 1) /
    (Real.Gamma (α + 1) * (ascPochhammer ℝ n₂).eval (β - α) * ((n₁ - 1)! : ℝ))

/-- Definitional expansion of `mixedTypeIICCoeff`. -/
theorem mixedTypeIICCoeff_def (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIICCoeff α β ν n₁ n₂ m₂ =
      (-1 : ℝ) ^ (n₁ + n₂ + 1) * (ascPochhammer ℝ m₂).eval (α + ν + 1) /
        (Real.Gamma (α + 1) * (ascPochhammer ℝ n₂).eval (β - α) * ((n₁ - 1)! : ℝ)) := by
  rfl

/-- Hypergeometric prefactor `𝒟_{n, m}` for `D_{n, m}`. -/
def mixedTypeIIDCoeff (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n₁ + n₂ + 1) * (ascPochhammer ℝ m₂).eval (β + ν + 1) /
    (Real.Gamma (β + 1) * (ascPochhammer ℝ n₁).eval (α - β) * ((n₂ - 1)! : ℝ))

/-- Definitional expansion of `mixedTypeIIDCoeff`. -/
theorem mixedTypeIIDCoeff_def (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIIDCoeff α β ν n₁ n₂ m₂ =
      (-1 : ℝ) ^ (n₁ + n₂ + 1) * (ascPochhammer ℝ m₂).eval (β + ν + 1) /
        (Real.Gamma (β + 1) * (ascPochhammer ℝ n₁).eval (α - β) * ((n₂ - 1)! : ℝ)) := by
  rfl

/-- Parameter-index swap symmetry for the hypergeometric prefactors. -/
theorem mixedTypeIIDCoeff_eq_swap (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    mixedTypeIIDCoeff α β ν n₁ n₂ m₂ = mixedTypeIICCoeff β α ν n₂ n₁ m₂ := by
  simp only [mixedTypeIIDCoeff_def, mixedTypeIICCoeff_def, add_comm n₁ n₂]

/-- Strict degree upper bound `(mixedTypeIIC α β ν n₁ n₂ m₂).degree < n₁`. -/
theorem degree_mixedTypeIIC_lt (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    (mixedTypeIIC α β ν n₁ n₂ m₂).degree < (n₁ : WithBot ℕ) :=
  (degree_shiftDiffOp_le _ _ _).trans_lt (degree_multiLaguerreIC_lt α β n₁ n₂)

/-- Strict degree upper bound `(mixedTypeIID α β ν n₁ n₂ m₂).degree < n₂`. -/
theorem degree_mixedTypeIID_lt (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) :
    (mixedTypeIID α β ν n₁ n₂ m₂).degree < (n₂ : WithBot ℕ) := by
  rw [mixedTypeIID_eq_swap]; exact degree_mixedTypeIIC_lt β α ν n₂ n₁ m₂

/-- Exact degree `natDegree (mixedTypeIIC α β ν n₁ n₂ m₂) = n₁ - 1` when `1 ≤ n₁`, `-1 < α`,
`-1 < α + ν`, and `α - β ∉ ℤ`. -/
theorem natDegree_mixedTypeIIC {α β ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ m₂ : ℕ) :
    (mixedTypeIIC α β ν n₁ n₂ m₂).natDegree = n₁ - 1 := by
  rw [mixedTypeIIC_def, natDegree_shiftDiffOp_of_gt_neg_one hαν,
    natDegree_multiLaguerreIC hα hαβ hn₁ n₂]

/-- Exact degree `natDegree (mixedTypeIID α β ν n₁ n₂ m₂) = n₂ - 1` when `1 ≤ n₂`, `-1 < β`,
`-1 < β + ν`, and `α - β ∉ ℤ`. -/
theorem natDegree_mixedTypeIID {α β ν : ℝ} (hβ : -1 < β) (hβν : -1 < β + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₂ : ℕ) :
    (mixedTypeIID α β ν n₁ n₂ m₂).natDegree = n₂ - 1 := by
  rw [mixedTypeIID_eq_swap]
  exact natDegree_mixedTypeIIC hβ hβν (fun k hk ↦ hαβ (-k) (by push_cast; linarith)) hn₂ n₁ m₂

/-- Nonvanishing of `mixedTypeIIC` whenever `1 ≤ n₁`, `-1 < α`, `-1 < α + ν`, and `α - β ∉ ℤ`. -/
theorem mixedTypeIIC_ne_zero {α β ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ m₂ : ℕ) :
    mixedTypeIIC α β ν n₁ n₂ m₂ ≠ 0 := by
  intro hz
  have hc0 : (mixedTypeIIC α β ν n₁ n₂ m₂).coeff 0 = 0 := by rw [hz, coeff_zero]
  rw [mixedTypeIIC_def, coeff_shiftDiffOp, Nat.cast_zero, zero_add] at hc0
  have hC0 : (multiLaguerreIC α β n₁ n₂).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp hc0).resolve_left (ascPochhammer_eval_pos_of_pos (by linarith) m₂).ne'
  have h2F2 := multiLaguerreIC_eq_2F2 hα hαβ hn₁ n₂ 0
  rw [hC0, Hypergeometric.terminatingGeneralized_def,
    sum_eq_single 0 (fun k _ hk ↦ Hypergeometric.generalizedCoeff_zero_arg _ _ hk)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.succ_pos _)) hnot),
    Hypergeometric.generalizedCoeff_zero, mul_one] at h2F2
  have hpoch : (ascPochhammer ℝ n₂).eval (β - α) ≠ 0 :=
    ascPochhammer_eval_ne_zero (fun k hk ↦ hαβ (k : ℤ) (by push_cast; linarith)) n₂
  exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' hpoch)
      (Nat.cast_ne_zero.mpr (n₁ - 1).factorial_ne_zero)) h2F2.symm

/-- Nonvanishing of `mixedTypeIID` whenever `1 ≤ n₂`, `-1 < β`, `-1 < β + ν`, and `α - β ∉ ℤ`. -/
theorem mixedTypeIID_ne_zero {α β ν : ℝ} (hβ : -1 < β) (hβν : -1 < β + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₂ : ℕ) :
    mixedTypeIID α β ν n₁ n₂ m₂ ≠ 0 := by
  rw [mixedTypeIID_eq_swap]
  exact mixedTypeIIC_ne_zero hβ hβν (fun k hk ↦ hαβ (-k) (by push_cast; linarith)) hn₂ n₁ m₂

end CoreDefs

/-! ### 2. Analytic Helpers and Reduction Property -/

section ReductionProperty

private lemma degree_lt_iff_bounds (P : ℝ[X]) (n : ℕ) :
    P.degree < (n : WithBot ℕ) ↔ (n = 0 → P = 0) ∧ (0 < n → P.natDegree < n) := by
  constructor
  · intro h; refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · subst hn; exact degree_eq_bot.mp (WithBot.lt_coe_bot.mp h)
    · rcases eq_or_ne P 0 with rfl | hP
      · simpa using hn
      · rw [degree_eq_natDegree hP] at h; exact Nat.cast_lt.mp h
  · rintro ⟨h0, hpos⟩; cases n with
    | zero => simp [h0 rfl]
    | succ m =>
      rcases eq_or_ne P 0 with rfl | hP
      · simp
      · rw [degree_eq_natDegree hP]; exact Nat.cast_lt.mpr (hpos (Nat.succ_pos m))

private lemma poly_rpow_pow_eq_sum {N : ℕ} {P : ℝ[X]} (hP : P.degree < (N : WithBot ℕ))
    (γ : ℝ) (k : ℕ) (w : ℝ) {x : ℝ} (hx : 0 < x) :
    P.eval x * x ^ γ * x ^ k * w =
      ∑ r ∈ range N, P.coeff r * (x ^ (((r : ℝ) + k + γ + 1) - 1) * w) := by
  have hPsum : P.eval x = ∑ r ∈ range N, P.coeff r * x ^ r := by
    rcases eq_or_ne P 0 with rfl | hPne
    · simp
    · exact eval_eq_sum_range' (Nat.cast_lt.mp (by rwa [degree_eq_natDegree hPne] at hP)) x
  rw [hPsum, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_add hx,
    Real.rpow_natCast, Real.rpow_natCast]; ring

private lemma integrableOn_poly_rpow_exp_neg (P : ℝ[X]) {γ : ℝ} (hγ : -1 < γ) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * x ^ γ * x ^ k * Real.exp (-x)) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum (range (P.natDegree + 1)) fun r _ ↦
      (integrableOn_rpow_mul_exp_neg (s := (r : ℝ) + k + γ + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul
        (P.coeff r))
    (fun _ hx ↦ (poly_rpow_pow_eq_sum
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self P.natDegree)))
      γ k _ hx).symm)
    measurableSet_Ioi

private lemma integrableOn_poly_rpow_expIntegral (P : ℝ[X]) {γ ν : ℝ} (hγ : -1 < γ)
    (hγν : -1 < γ + ν) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * x ^ γ * x ^ k * expIntegral (ν + 1) x) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum (range (P.natDegree + 1)) fun r _ ↦
      (integrableOn_rpow_mul_expIntegral (ν := ν) (s := (r : ℝ) + k + γ + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul
        (P.coeff r))
    (fun _ hx ↦ (poly_rpow_pow_eq_sum
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self P.natDegree)))
      γ k _ hx).symm)
    measurableSet_Ioi

private lemma integrableOn_mixedTypeIIEval_exp_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (C D : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * Real.exp (-x)) (Ioi 0) :=
  ((integrableOn_poly_rpow_exp_neg C hα k).add
    (integrableOn_poly_rpow_exp_neg D hβ k)).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, mixedTypeIIEval_def]; ring) measurableSet_Ioi

private lemma integrableOn_mixedTypeIIEval_expIntegral {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (C D : ℝ[X]) (k : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * expIntegral (ν + 1) x) (Ioi 0) :=
  ((integrableOn_poly_rpow_expIntegral C hα hαν k).add
    (integrableOn_poly_rpow_expIntegral D hβ hβν k)).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, mixedTypeIIEval_def]; ring) measurableSet_Ioi

private lemma tendsto_poly_rpow_exp_neg_nhdsGT_zero (P : ℝ[X]) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ P.eval x * x ^ p * Real.exp (-x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ P.eval x) (𝓝[>] 0) (𝓝 (P.eval 0)) :=
    ((contDiff_poly_eval P).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ x ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp.le
    simpa [Real.zero_rpow hp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-x)) := Real.continuous_exp.comp continuous_neg
    simpa [neg_zero, Real.exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (h1.mul h2).mul h3

private lemma tendsto_poly_rpow_mul_zero {P : ℝ[X]} {w : ℝ → ℝ} {F : Filter ℝ}
    (hpos : ∀ᶠ x in F, (0 : ℝ) < x) (p : ℝ)
    (hterm : ∀ r ∈ range (P.natDegree + 1), Tendsto (fun x : ℝ ↦ x ^ (p + r) * w x) F (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ P.eval x * x ^ p * w x) F (𝓝 0) := by
  have hsum := tendsto_finsetSum (range (P.natDegree + 1)) fun r hr ↦ by
    simpa using (hterm r hr).const_mul (P.coeff r)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' (hpos.mono fun x hx ↦ ?_)
  dsimp only; rw [Polynomial.eval_eq_sum_range x, sum_mul, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Real.rpow_add hx, Real.rpow_natCast]; ring

private lemma tendsto_mixedTypeII_prod {α β ν : ℝ} {C D : ℝ[X]} {w : ℝ → ℝ} {F : Filter ℝ}
    (hpos : ∀ᶠ x in F, (0 : ℝ) < x) (k : ℕ)
    (hC : Tendsto (fun t : ℝ ↦ C.eval t * t ^ (α + (k : ℝ) + 1) * w t) F (𝓝 0))
    (hD : Tendsto (fun t : ℝ ↦ D.eval t * t ^ (β + (k : ℝ) + 1) * w t) F (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (t ^ ν * mixedTypeIIEval α β C D t) *
      (t ^ ((k : ℝ) - ν + 1) * w t)) F (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ ↦ C.eval t * t ^ (α + (k : ℝ) + 1) * w t +
      D.eval t * t ^ (β + (k : ℝ) + 1) * w t) F (𝓝 0) := by simpa using hC.add hD
  refine hsum.congr' (hpos.mono fun t ht ↦ ?_)
  dsimp only [mixedTypeIIEval]
  have ha : t ^ ν * t ^ α * t ^ ((k : ℝ) - ν + 1) = t ^ (α + (k : ℝ) + 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hb : t ^ ν * t ^ β * t ^ ((k : ℝ) - ν + 1) = t ^ (β + (k : ℝ) + 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  linear_combination -C.eval t * w t * ha - D.eval t * w t * hb

private lemma integral_Ioi_zero_eq_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hf' : IntegrableOn f' (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hTop : Tendsto f atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), f' x = 0 := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hg0 : g 0 = 0 := ite_eq_right (lt_irrefl 0)
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hg0]
    exact h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ (ite_eq_left hx).symm)
  have hgd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (f' x) x := fun x (hx : 0 < x) ↦
    (hderiv x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (eventually_gt_nhds hx) fun _ ht ↦ ite_eq_left ht)
  have hgTop : Tendsto g atTop (𝓝 0) :=
    hTop.congr' (Filter.eventually_of_mem (eventually_gt_atTop 0) fun _ ht ↦ (ite_eq_left ht).symm)
  simpa [hg0] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hgd hf' hgTop

private lemma hasDerivAt_poly_mul_rpow (P : ℝ[X]) (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ P.eval t * t ^ γ)
      ((shiftDiffOp (γ - 1) 1 P).eval x * x ^ (γ - 1)) x := by
  refine ((P.hasDerivAt x).mul (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))).congr_deriv ?_
  rw [shiftDiffOp_one, eval_add, eval_mul, eval_C, eval_mul, eval_X, sub_add_cancel]
  have hpow : x ^ γ = x * x ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [hpow]; ring

/-- Pointwise derivative of `t ↦ t ^ ν * mixedTypeIIEval α β C D t` on `(0, ∞)`. -/
theorem hasDerivAt_rpow_mul_mixedTypeIIEval (α β ν : ℝ) (C D : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ ν * mixedTypeIIEval α β C D t)
      (x ^ (ν - 1) * mixedTypeIIEval α β
        (shiftDiffOp (α + ν - 1) 1 C) (shiftDiffOp (β + ν - 1) 1 D) x) x := by
  have hsum : HasDerivAt (fun t : ℝ ↦ C.eval t * t ^ (α + ν) + D.eval t * t ^ (β + ν))
      (x ^ (ν - 1) * mixedTypeIIEval α β
        (shiftDiffOp (α + ν - 1) 1 C) (shiftDiffOp (β + ν - 1) 1 D) x) x := by
    refine ((hasDerivAt_poly_mul_rpow C (α + ν) hx).add
      (hasDerivAt_poly_mul_rpow D (β + ν) hx)).congr_deriv ?_
    rw [mixedTypeIIEval_def, show α + ν - 1 = (ν - 1) + α by ring,
      show β + ν - 1 = (ν - 1) + β by ring, Real.rpow_add hx, Real.rpow_add hx]; ring
  refine hsum.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun t ht ↦ ?_)
  simp only [mixedTypeIIEval_def, Real.rpow_add ht]; ring

/-- Explicit `deriv` formula for `t ↦ t ^ ν * mixedTypeIIEval α β C D t` on `(0, ∞)`. -/
theorem deriv_rpow_mul_mixedTypeIIEval (α β ν : ℝ) (C D : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ ν * mixedTypeIIEval α β C D t) x =
      x ^ (ν - 1) * mixedTypeIIEval α β
        (shiftDiffOp (α + ν - 1) 1 C) (shiftDiffOp (β + ν - 1) 1 D) x :=
  (hasDerivAt_rpow_mul_mixedTypeIIEval α β ν C D hx).deriv

/-- **Reduction property** for the second mixed type family: applying `shiftDiffOp` of order `1`
shifts `IsMixedTypeII` from `(m₁, m₂; ν)` to `(m₁ - 1, m₂ + 1; ν - 1)` when `m₂ + 1 ≤ m₁`,
`-1 < α`, `-1 < β`, `0 < α + ν`, and `0 < β + ν`. -/
theorem isMixedTypeII_reduction {α β ν : ℝ} {n₁ n₂ m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hm : m₂ + 1 ≤ m₁) (hα : -1 < α) (hβ : -1 < β) (hαν : 0 < α + ν) (hβν : 0 < β + ν)
    (hG : IsMixedTypeII α β ν n₁ n₂ m₁ m₂ C D) :
    IsMixedTypeII α β (ν - 1) n₁ n₂ (m₁ - 1) (m₂ + 1)
      (shiftDiffOp (α + ν - 1) 1 C) (shiftDiffOp (β + ν - 1) 1 D) := by
  obtain ⟨hC0, hCdeg, hD0, hDdeg, horth1, horth2⟩ := hG
  set C' := shiftDiffOp (α + ν - 1) 1 C
  set D' := shiftDiffOp (β + ν - 1) 1 D
  have hC'b := (degree_lt_iff_bounds C' n₁).mp
    ((degree_shiftDiffOp_le _ _ _).trans_lt ((degree_lt_iff_bounds C n₁).mpr ⟨hC0, hCdeg⟩))
  have hD'b := (degree_lt_iff_bounds D' n₂).mp
    ((degree_shiftDiffOp_le _ _ _).trans_lt ((degree_lt_iff_bounds D n₂).mpr ⟨hD0, hDdeg⟩))
  refine ⟨hC'b.1, hC'b.2, hD'b.1, hD'b.2, ?_, ?_⟩
  · intro k hk
    let u : ℝ → ℝ := fun t ↦ t ^ ν * mixedTypeIIEval α β C D t
    let v : ℝ → ℝ := fun t ↦ t ^ ((k : ℝ) - ν + 1) * Real.exp (-t)
    let f' : ℝ → ℝ := fun t ↦ mixedTypeIIEval α β C' D' t * t ^ k * Real.exp (-t) +
      (((k : ℝ) - ν + 1) * (mixedTypeIIEval α β C D t * t ^ k * Real.exp (-t)) -
        mixedTypeIIEval α β C D t * t ^ (k + 1) * Real.exp (-t))
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ u t * v t) (f' x) x := by
      intro x (hx : 0 < x)
      have hv : HasDerivAt v (((k : ℝ) - ν + 1) * x ^ ((k : ℝ) - ν) * Real.exp (-x) -
          x ^ ((k : ℝ) - ν + 1) * Real.exp (-x)) x := by
        refine ((Real.hasDerivAt_rpow_const (p := (k : ℝ) - ν + 1) (Or.inl hx.ne')).mul
          (by simpa using (hasDerivAt_neg x).exp)).congr_deriv ?_
        rw [add_sub_cancel_right]; ring
      refine ((hasDerivAt_rpow_mul_mixedTypeIIEval α β ν C D hx).mul hv).congr_deriv ?_
      have hp1 : x ^ (ν - 1) * x ^ ((k : ℝ) - ν + 1) = x ^ k := by
        rw [← Real.rpow_add hx, show ν - 1 + ((k : ℝ) - ν + 1) = (k : ℝ) by ring, Real.rpow_natCast]
      have hp2 : x ^ ν * x ^ ((k : ℝ) - ν) = x ^ k := by
        rw [← Real.rpow_add hx, show ν + ((k : ℝ) - ν) = (k : ℝ) by ring, Real.rpow_natCast]
      have hp3 : x ^ ν * x ^ ((k : ℝ) - ν + 1) = x ^ (k + 1) := by
        rw [← Real.rpow_add hx, show ν + ((k : ℝ) - ν + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      dsimp only [u, v, f']
      linear_combination mixedTypeIIEval α β C' D' x * Real.exp (-x) * hp1 +
        ((k : ℝ) - ν + 1) * mixedTypeIIEval α β C D x * Real.exp (-x) * hp2 -
        mixedTypeIIEval α β C D x * Real.exp (-x) * hp3
    have hint1 := integrableOn_mixedTypeIIEval_exp_neg hα hβ C' D' k
    have hint2 := (integrableOn_mixedTypeIIEval_exp_neg hα hβ C D k).const_mul ((k : ℝ) - ν + 1)
    have hint3 := integrableOn_mixedTypeIIEval_exp_neg hα hβ C D (k + 1)
    have h0 := tendsto_mixedTypeII_prod (α := α) (β := β) (ν := ν) (C := C) (D := D)
      (self_mem_nhdsWithin) k
      (tendsto_poly_rpow_exp_neg_nhdsGT_zero C (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (tendsto_poly_rpow_exp_neg_nhdsGT_zero D (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hTop := tendsto_mixedTypeII_prod (α := α) (β := β) (ν := ν) (C := C) (D := D)
      (eventually_gt_atTop 0) k
      (tendsto_poly_rpow_mul_zero (eventually_gt_atTop 0) (α + k + 1) fun r _ ↦ by
        simpa [neg_one_mul] using
          tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + k + 1 + r) 1 one_pos)
      (tendsto_poly_rpow_mul_zero (eventually_gt_atTop 0) (β + k + 1) fun r _ ↦ by
        simpa [neg_one_mul] using
          tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + k + 1 + r) 1 one_pos)
    have hint23 : IntegrableOn (fun t : ℝ ↦
        ((k : ℝ) - ν + 1) * (mixedTypeIIEval α β C D t * t ^ k * Real.exp (-t)) -
          mixedTypeIIEval α β C D t * t ^ (k + 1) * Real.exp (-t)) (Ioi 0) := hint2.sub hint3
    have hftc := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.add hint23) h0 hTop
    dsimp only [f'] at hftc
    rw [integral_add hint1 hint23, integral_sub hint2 hint3, integral_const_mul,
      horth1 k (by omega), horth1 (k + 1) (by omega)] at hftc
    linarith
  · intro k hk; rw [sub_add_cancel]
    let u : ℝ → ℝ := fun t ↦ t ^ ν * mixedTypeIIEval α β C D t
    let v : ℝ → ℝ := fun t ↦ t ^ ((k : ℝ) - ν + 1) * expIntegral ν t
    have hv_deriv : ∀ x > 0, HasDerivAt v
        (x ^ ((k : ℝ) - ν) * ((k : ℝ) * expIntegral ν x - Real.exp (-x))) x := by
      intro x hx
      have hrec := expIntegral_recurrence (ν - 1) hx; rw [sub_add_cancel] at hrec
      refine ((Real.hasDerivAt_rpow_const (p := (k : ℝ) - ν + 1) (Or.inl hx.ne')).mul
        (hasDerivAt_expIntegral ν hx)).congr_deriv ?_
      have hpow : x ^ ((k : ℝ) - ν + 1) = x ^ ((k : ℝ) - ν) * x := by
        rw [Real.rpow_add hx, Real.rpow_one]
      rw [add_sub_cancel_right, hpow]; linear_combination -x ^ ((k : ℝ) - ν) * hrec
    have h0 := tendsto_mixedTypeII_prod (α := α) (β := β) (ν := ν) (C := C) (D := D)
      (self_mem_nhdsWithin) k
      (tendsto_poly_rpow_mul_zero self_mem_nhdsWithin (α + k + 1) fun r _ ↦
        tendsto_rpow_mul_expIntegral_nhdsGT_zero
          (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])
          (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]))
      (tendsto_poly_rpow_mul_zero self_mem_nhdsWithin (β + k + 1) fun r _ ↦
        tendsto_rpow_mul_expIntegral_nhdsGT_zero
          (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])
          (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]))
    have hTop := tendsto_mixedTypeII_prod (α := α) (β := β) (ν := ν) (C := C) (D := D)
      (eventually_gt_atTop 0) k
      (tendsto_poly_rpow_mul_zero (eventually_gt_atTop 0) (α + k + 1) fun r _ ↦
        tendsto_rpow_mul_expIntegral_atTop ν (α + k + 1 + r))
      (tendsto_poly_rpow_mul_zero (eventually_gt_atTop 0) (β + k + 1) fun r _ ↦
        tendsto_rpow_mul_expIntegral_atTop ν (β + k + 1 + r))
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ mixedTypeIIEval α β C' D' x * x ^ k * expIntegral ν x) (Ioi 0) := by
      simpa only [sub_add_cancel] using integrableOn_mixedTypeIIEval_expIntegral (ν := ν - 1)
        hα hβ (by linarith) (by linarith) C' D' k
    cases k with
    | zero =>
      let f' : ℝ → ℝ := fun t ↦ mixedTypeIIEval α β C' D' t * t ^ 0 * expIntegral ν t -
        mixedTypeIIEval α β C D t * t ^ 0 * Real.exp (-t)
      have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ u t * v t) (f' x) x := by
        intro x (hx : 0 < x)
        refine ((hasDerivAt_rpow_mul_mixedTypeIIEval α β ν C D hx).mul
          (hv_deriv x hx)).congr_deriv ?_
        have hp1 : x ^ (ν - 1) * x ^ (-ν + 1) = 1 := by
          rw [← Real.rpow_add hx, show ν - 1 + (-ν + 1) = 0 by ring, Real.rpow_zero]
        have hp2 : x ^ ν * x ^ (-ν) = 1 := by
          rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
        dsimp only [u, v, f']
        simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul, zero_sub]
        linear_combination mixedTypeIIEval α β C' D' x * expIntegral ν x * hp1 -
          mixedTypeIIEval α β C D x * Real.exp (-x) * hp2
      have hint2 := integrableOn_mixedTypeIIEval_exp_neg hα hβ C D 0
      have hftc := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.sub hint2) h0 hTop
      dsimp only [f'] at hftc
      rw [integral_sub hint1 hint2, horth1 0 (by omega)] at hftc; linarith
    | succ k' =>
      let f' : ℝ → ℝ := fun t ↦
        mixedTypeIIEval α β C' D' t * t ^ (k' + 1) * expIntegral ν t +
          (((k' + 1 : ℕ) : ℝ) * (mixedTypeIIEval α β C D t * t ^ k' * Real.exp (-t)) -
            mixedTypeIIEval α β C D t * t ^ (k' + 1) * Real.exp (-t) -
            (((k' + 1 : ℕ) : ℝ) * ν) *
              (mixedTypeIIEval α β C D t * t ^ k' * expIntegral (ν + 1) t))
      have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ u t * v t) (f' x) x := by
        intro x (hx : 0 < x)
        have hrec := expIntegral_recurrence ν hx
        refine ((hasDerivAt_rpow_mul_mixedTypeIIEval α β ν C D hx).mul
          (hv_deriv x hx)).congr_deriv ?_
        have hp1 : x ^ (ν - 1) * x ^ (((k' + 1 : ℕ) : ℝ) - ν + 1) = x ^ (k' + 1) := by
          rw [← Real.rpow_add hx, show ν - 1 + (((k' + 1 : ℕ) : ℝ) - ν + 1) = ((k' + 1 : ℕ) : ℝ)
            by ring, Real.rpow_natCast]
        have hp2 : x ^ ν * x ^ (((k' + 1 : ℕ) : ℝ) - ν) = x ^ (k' + 1) := by
          rw [← Real.rpow_add hx, show ν + (((k' + 1 : ℕ) : ℝ) - ν) = ((k' + 1 : ℕ) : ℝ) by ring,
            Real.rpow_natCast]
        dsimp only [u, v, f']; rw [pow_succ x k']
        linear_combination mixedTypeIIEval α β C' D' x * expIntegral ν x * hp1 +
          mixedTypeIIEval α β C D x *
            ((((k' + 1 : ℕ) : ℝ)) * expIntegral ν x - Real.exp (-x)) * hp2 +
          ((k' + 1 : ℕ) : ℝ) * mixedTypeIIEval α β C D x * x ^ k' * hrec
      have hint2 := (integrableOn_mixedTypeIIEval_exp_neg hα hβ C D k').const_mul ((k' + 1 : ℕ) : ℝ)
      have hint3 := integrableOn_mixedTypeIIEval_exp_neg hα hβ C D (k' + 1)
      have hint4 := (integrableOn_mixedTypeIIEval_expIntegral hα hβ (by linarith) (by linarith)
        C D k').const_mul (((k' + 1 : ℕ) : ℝ) * ν)
      have hint23 : IntegrableOn (fun t : ℝ ↦
          ((k' + 1 : ℕ) : ℝ) * (mixedTypeIIEval α β C D t * t ^ k' * Real.exp (-t)) -
            mixedTypeIIEval α β C D t * t ^ (k' + 1) * Real.exp (-t)) (Ioi 0) := hint2.sub hint3
      have hint234 : IntegrableOn (fun t : ℝ ↦
          ((k' + 1 : ℕ) : ℝ) * (mixedTypeIIEval α β C D t * t ^ k' * Real.exp (-t)) -
            mixedTypeIIEval α β C D t * t ^ (k' + 1) * Real.exp (-t) -
            (((k' + 1 : ℕ) : ℝ) * ν) *
              (mixedTypeIIEval α β C D t * t ^ k' * expIntegral (ν + 1) t)) (Ioi 0) :=
        hint23.sub hint4
      have hftc := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.add hint234) h0 hTop
      dsimp only [f'] at hftc
      rw [integral_add hint1 hint234, integral_sub hint23 hint4, integral_sub hint2 hint3,
        integral_const_mul, integral_const_mul,
        horth1 k' (by omega), horth1 (k' + 1) (by omega), horth2 k' (by omega)] at hftc
      linarith

/-- Exact derivative identity for the canonical mixed type function `mixedTypeIIFun`:
`d/dx [x^ν G_{n, (m₁, m₂)}^{α, β, ν}(x)] = x^{ν - 1} G_{n, (m₁ - 1, m₂ + 1)}^{α, β, ν - 1}(x)`. -/
theorem deriv_rpow_mul_mixedTypeIIFun (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ ν * mixedTypeIIFun α β ν n₁ n₂ m₂ t) x =
      x ^ (ν - 1) * mixedTypeIIFun α β (ν - 1) n₁ n₂ (m₂ + 1) x := by
  rw [show (fun t : ℝ ↦ t ^ ν * mixedTypeIIFun α β ν n₁ n₂ m₂ t) =
      fun t ↦ t ^ ν * mixedTypeIIEval α β
        (mixedTypeIIC α β ν n₁ n₂ m₂) (mixedTypeIID α β ν n₁ n₂ m₂) t from rfl,
    deriv_rpow_mul_mixedTypeIIEval α β ν _ _ hx]
  have hC : shiftDiffOp (α + ν - 1) 1 (mixedTypeIIC α β ν n₁ n₂ m₂) =
      mixedTypeIIC α β (ν - 1) n₁ n₂ (m₂ + 1) := by
    rw [mixedTypeIIC_def, mixedTypeIIC_def, show α + (ν - 1) = α + ν - 1 by ring,
      show m₂ + 1 = 1 + m₂ by omega, shiftDiffOp_add, Nat.cast_one, sub_add_cancel]
  have hD : shiftDiffOp (β + ν - 1) 1 (mixedTypeIID α β ν n₁ n₂ m₂) =
      mixedTypeIID α β (ν - 1) n₁ n₂ (m₂ + 1) := by
    rw [mixedTypeIID_def, mixedTypeIID_def, show β + (ν - 1) = β + ν - 1 by ring,
      show m₂ + 1 = 1 + m₂ by omega, shiftDiffOp_add, Nat.cast_one, sub_add_cancel]
  rw [hC, hD, mixedTypeIIFun_def]

end ReductionProperty

/-! ### 3. Differentiation Formula, Existence, and Uniqueness -/

section DifferentiationAndUniqueness

/-- **Differentiation formula** expressing `mixedTypeIIFun` via the `m₂`-th derivative of
`t ↦ t ^ (m₂ + ν) * L_{n₁, n₂}^{(I | α, β)}(t)` on `(0, ∞)`. -/
theorem mixedTypeIIFun_eq_iteratedDeriv (α β ν : ℝ) (n₁ n₂ m₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    mixedTypeIIFun α β ν n₁ n₂ m₂ x =
      x ^ (-ν) * iteratedDeriv m₂
        (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + ν) * multiLaguerreIFun α β n₁ n₂ t) x := by
  have hev : (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + ν) * multiLaguerreIFun α β n₁ n₂ t) =ᶠ[𝓝 x]
      fun t ↦ t ^ ((m₂ : ℝ) + (α + ν)) * (multiLaguerreIC α β n₁ n₂).eval t +
        t ^ ((m₂ : ℝ) + (β + ν)) * (multiLaguerreID α β n₁ n₂).eval t := by
    filter_upwards [eventually_gt_nhds hx] with t (ht : 0 < t)
    have h1 : t ^ ((m₂ : ℝ) + (α + ν)) = t ^ ((m₂ : ℝ) + ν) * t ^ α := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have h2 : t ^ ((m₂ : ℝ) + (β + ν)) = t ^ ((m₂ : ℝ) + ν) * t ^ β := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [multiLaguerreIFun_def, h1, h2]; ring
  have hcdC : ContDiffAt ℝ m₂
      (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + (α + ν)) * (multiLaguerreIC α β n₁ n₂).eval t) x :=
    (Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      ((contDiff_poly_eval _).contDiffAt.of_le (by simp))
  have hcdD : ContDiffAt ℝ m₂
      (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + (β + ν)) * (multiLaguerreID α β n₁ n₂).eval t) x :=
    (Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      ((contDiff_poly_eval _).contDiffAt.of_le (by simp))
  rw [hev.iteratedDeriv_eq m₂, iteratedDeriv_fun_add hcdC hcdD]
  have hC' : iteratedDeriv m₂
      (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + (α + ν)) * (multiLaguerreIC α β n₁ n₂).eval t) x =
      x ^ (α + ν) * (mixedTypeIIC α β ν n₁ n₂ m₂).eval x := by
    rw [mixedTypeIIC_def, eval_shiftDiffOp (α + ν) m₂ (multiLaguerreIC α β n₁ n₂) hx,
      ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  have hD' : iteratedDeriv m₂
      (fun t : ℝ ↦ t ^ ((m₂ : ℝ) + (β + ν)) * (multiLaguerreID α β n₁ n₂).eval t) x =
      x ^ (β + ν) * (mixedTypeIID α β ν n₁ n₂ m₂).eval x := by
    rw [mixedTypeIID_def, eval_shiftDiffOp (β + ν) m₂ (multiLaguerreID α β n₁ n₂) hx,
      ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hC', hD', mixedTypeIIFun_def, mixedTypeIIEval_def, mul_add]
  have hxa : x ^ (-ν) * x ^ (α + ν) = x ^ α := by rw [← Real.rpow_add hx]; congr 1; ring
  have hxb : x ^ (-ν) * x ^ (β + ν) = x ^ β := by rw [← Real.rpow_add hx]; congr 1; ring
  linear_combination (mixedTypeIIC α β ν n₁ n₂ m₂).eval x * hxa.symm +
    (mixedTypeIID α β ν n₁ n₂ m₂).eval x * hxb.symm

/-- **Existence**: the explicit pair `(mixedTypeIIC, mixedTypeIID)` satisfies `IsMixedTypeII`
whenever `m₂ ≤ m₁ + 1`, `n₁ + n₂ = m₁ + m₂ + 1`, `-1 < α`, `-1 < β`, `-1 < α + ν`,
`-1 < β + ν`, and `α - β ∉ ℤ`. -/
theorem isMixedTypeII_mixedTypeIIFun {α β ν : ℝ} {n₁ n₂ m₁ m₂ : ℕ}
    (hm : m₂ ≤ m₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    (hα : -1 < α) (hβ : -1 < β) (hαν : -1 < α + ν) (hβν : -1 < β + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) :
    IsMixedTypeII α β ν n₁ n₂ m₁ m₂
      (mixedTypeIIC α β ν n₁ n₂ m₂) (mixedTypeIID α β ν n₁ n₂ m₂) := by
  induction m₂ generalizing m₁ ν with
  | zero =>
    have hCb := (degree_lt_iff_bounds (multiLaguerreIC α β n₁ n₂) n₁).mp
      (degree_multiLaguerreIC_lt α β n₁ n₂)
    have hDb := (degree_lt_iff_bounds (multiLaguerreID α β n₁ n₂) n₂).mp
      (degree_multiLaguerreID_lt α β n₁ n₂)
    refine ⟨by simpa [mixedTypeIIC_def] using hCb.1, by simpa [mixedTypeIIC_def] using hCb.2,
      by simpa [mixedTypeIID_def] using hDb.1, by simpa [mixedTypeIID_def] using hDb.2, ?_,
      fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    intro k hk
    simpa only [mixedTypeIIC_def, mixedTypeIID_def, shiftDiffOp_zero, mixedTypeIIEval_def,
      ← multiLaguerreIFun_def] using multiLaguerreIFun_orth hα hβ hαβ (by omega) k (by omega)
  | succ m₂ ih =>
    have hprev := ih (m₁ := m₁ + 1) (ν := ν + 1) (by omega) (by omega) (by linarith) (by linarith)
    have hred := isMixedTypeII_reduction (hm := by omega) hα hβ (by linarith) (by linarith) hprev
    have hC : shiftDiffOp (α + (ν + 1) - 1) 1 (mixedTypeIIC α β (ν + 1) n₁ n₂ m₂) =
        mixedTypeIIC α β ν n₁ n₂ (m₂ + 1) := by
      rw [mixedTypeIIC_def, mixedTypeIIC_def, show α + (ν + 1) - 1 = α + ν by ring,
        show m₂ + 1 = 1 + m₂ by omega, shiftDiffOp_add, Nat.cast_one]
      congr 2; ring
    have hD : shiftDiffOp (β + (ν + 1) - 1) 1 (mixedTypeIID α β (ν + 1) n₁ n₂ m₂) =
        mixedTypeIID α β ν n₁ n₂ (m₂ + 1) := by
      rw [mixedTypeIID_def, mixedTypeIID_def, show β + (ν + 1) - 1 = β + ν by ring,
        show m₂ + 1 = 1 + m₂ by omega, shiftDiffOp_add, Nat.cast_one]
      congr 2; ring
    simpa only [add_sub_cancel_right, Nat.add_sub_cancel, hC, hD] using hred

private def invShiftDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ r ∈ range (P.natDegree + 1),
    C (P.coeff r / (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1)) * X ^ r

private lemma coeff_invShiftDiffOp (γ : ℝ) (m : ℕ) (P : ℝ[X]) (r : ℕ) :
    (invShiftDiffOp γ m P).coeff r = P.coeff r / (ascPochhammer ℝ m).eval ((r : ℝ) + γ + 1) := by
  rw [invShiftDiffOp, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hr : r ≤ P.natDegree
  · rw [sum_eq_single r (fun j _ hjr ↦ by simp [hjr.symm])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hnot), ite_eq_left rfl]
  · rw [sum_eq_zero fun j hj ↦ by have := mem_range.mp hj; simp [show r ≠ j by omega],
      coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

private lemma shiftDiffOp_invShiftDiffOp {γ : ℝ} (hγ : -1 < γ) (m : ℕ) (P : ℝ[X]) :
    shiftDiffOp γ m (invShiftDiffOp γ m P) = P := by
  ext r; rw [coeff_shiftDiffOp, coeff_invShiftDiffOp]
  exact mul_div_cancel₀ _
    (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) m).ne'

private lemma degree_invShiftDiffOp_le (γ : ℝ) (m : ℕ) (P : ℝ[X]) :
    (invShiftDiffOp γ m P).degree ≤ P.degree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [invShiftDiffOp]
  · rw [degree_eq_natDegree hP]
    refine (degree_le_iff_coeff_zero _ _).mpr fun r hr ↦ ?_
    rw [coeff_invShiftDiffOp, coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp hr), zero_div]

private lemma gamma_add_nat_step {γ : ℝ} (hγ : -1 < γ) (r k : ℕ) :
    Real.Gamma ((r : ℝ) + k + γ + 1) =
      Real.Gamma ((r : ℝ) + γ + 1) * (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) := by
  have hne : ∀ t : ℕ, ((r : ℝ) + γ + 1) ≠ -(t : ℝ) := fun t ht ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t]
  have h := Real.Gamma_add_nat_div_Gamma_eq (n := k) ((r : ℝ) + γ + 1) hne
  rw [div_eq_iff (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'] at h
  rw [show (r : ℝ) + k + γ + 1 = ((r : ℝ) + γ + 1) + k by ring, h, mul_comm]

private lemma integral_poly_rpow_exp_neg {γ : ℝ} (hγ : -1 < γ) {N : ℕ} {P : ℝ[X]}
    (hP : P.degree < (N : WithBot ℕ)) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * x ^ γ * x ^ k * Real.exp (-x) =
      ∑ r ∈ range N, P.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) := by
  have hint : ∀ r ∈ range N, IntegrableOn
      (fun x : ℝ ↦ P.coeff r * (x ^ (((r : ℝ) + k + γ + 1) - 1) * Real.exp (-x))) (Ioi 0) :=
    fun r _ ↦ (integrableOn_rpow_mul_exp_neg
      (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx ↦ poly_rpow_pow_eq_sum hP γ k _ hx),
    integral_finsetSum _ hint]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_exp_neg
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]),
    gamma_add_nat_step hγ r k, mul_assoc]

private lemma integral_poly_rpow_expIntegral {γ ν : ℝ} (hγ : -1 < γ) (hγν : -1 < γ + ν)
    {N : ℕ} {P : ℝ[X]} (hP : P.degree < (N : WithBot ℕ)) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), P.eval x * x ^ γ * x ^ k * expIntegral (ν + 1) x =
      ∑ r ∈ range N, P.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
        (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) / ((r : ℝ) + k + γ + ν + 1) := by
  have hint : ∀ r ∈ range N, IntegrableOn
      (fun x : ℝ ↦ P.coeff r * (x ^ (((r : ℝ) + k + γ + 1) - 1) * expIntegral (ν + 1) x))
      (Ioi 0) := fun r _ ↦
    (integrableOn_rpow_mul_expIntegral (ν := ν) (s := (r : ℝ) + k + γ + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx ↦ poly_rpow_pow_eq_sum hP γ k _ hx),
    integral_finsetSum _ hint]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_expIntegral
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
    (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]),
    gamma_add_nat_step hγ r k, show (r : ℝ) + k + γ + 1 + ν = (r : ℝ) + k + γ + ν + 1 by ring,
    ← mul_div_assoc, mul_assoc]

private lemma ascPochhammer_comp_eq_prod (c : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).comp (X + C c) = ∏ j ∈ range m, (X - C (-(c + (j : ℝ)))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, prod_range_succ]; congr 1
    simp only [add_comp, X_comp, natCast_comp, map_neg, map_add, map_natCast]; ring

private lemma functional_zero_on_mul_of_pochhammer (L : ℝ[X] →ₗ[ℝ] ℝ) (W : ℝ[X]) (N : ℕ)
    (hpoch : ∀ j < N, L (((ascPochhammer ℝ j).comp (X + 1)) * W) = 0) :
    ∀ Q : ℝ[X], Q.degree < (N : WithBot ℕ) → L (Q * W) = 0 := by
  intro Q
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    intro hQlt
    rcases eq_or_ne Q 0 with rfl | hQne
    · simp
    · have hdl : d < N := Nat.cast_lt.mp (by rwa [degree_eq_natDegree hQne, hd] at hQlt)
      let P : ℝ[X] := (ascPochhammer ℝ d).comp (X + 1)
      have hP_mon : P.Monic := (monic_ascPochhammer ℝ d).comp
        (by rw [← C_1]; exact monic_X_add_C 1) (by rw [← C_1, natDegree_X_add_C]; norm_num)
      have hP_deg : P.natDegree = d := by
        rw [natDegree_comp, ascPochhammer_natDegree, ← C_1, natDegree_X_add_C, mul_one]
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
          rw [degree_eq_natDegree hRne]; exact Nat.cast_lt.mpr (hR_lt.trans hdl)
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
  suffices h : R = L by
    conv_lhs => rw [h]
    exact sum_congr rfl fun k _ ↦ by rw [hB_eval k]
  have hB_mon : ∀ k ∈ range m, (B k).Monic := fun k _ ↦
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hB_deg : ∀ k ∈ range m, (B k).natDegree = m - 1 := fun k hk ↦ by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]
    simp [card_erase_of_mem hk]
  have hL_deg : L.degree < (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_)
    refine lt_of_le_of_lt ((degree_mul_le _ _).trans
      ((add_le_add_left (degree_C_le (a := _)) _).trans_eq (zero_add _))) ?_
    rw [degree_eq_natDegree (hB_mon k hk).ne_zero, hB_deg k hk]
    exact Nat.cast_lt.mpr (Nat.sub_lt (Nat.pos_of_ne_zero (by have := mem_range.mp hk; omega))
      one_pos)
  by_contra hne
  have hsub : R - L ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_sub : (R - L).natDegree < m := by
    have hlt := (degree_sub_le R L).trans_lt (max_lt hR hL_deg)
    exact Nat.cast_lt.mp (by rwa [degree_eq_natDegree hsub] at hlt)
  have hroots : (range m).image x ⊆ (R - L).roots.toFinset := by
    intro y hy; obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    symm
    simp only [L, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single k]
    · refine div_mul_cancel₀ _ ?_
      rw [hB_eval k]
      exact prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (fun heq ↦ (mem_erase.mp hj).1 (hx heq.symm))
    · intro l _ hlk
      have hBk : (B l).eval (x k) = 0 := by
        simp only [B, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨hlk.symm, hk⟩) (sub_self _)
      rw [hBk, mul_zero]
    · intro hnot; exact absurd hk hnot
  have hcard : m ≤ (R - L).natDegree := by
    have h1 := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective _ hx, card_range] at h1
    exact h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

/-- **Uniqueness** for the second mixed type family: when `m₂ ≤ m₁ + 1`, `n₁ + n₂ = m₁ + m₂ + 1`,
`-1 < α`, `-1 < β`, `-1 < α + ν`, `-1 < β + ν`, `ν ∉ ℤ_{≤ -1}`, and `α - β ∉ ℤ`, any pair `(C, D)`
satisfying `IsMixedTypeII` is a scalar multiple of `(mixedTypeIIC, mixedTypeIID)`. -/
theorem mixedTypeII_unique {α β ν : ℝ} {n₁ n₂ m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hm : m₂ ≤ m₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    (hα : -1 < α) (hβ : -1 < β) (hαν : -1 < α + ν) (hβν : -1 < β + ν)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (hαβ : ∀ k : ℤ, α - β ≠ k)
    (hG : IsMixedTypeII α β ν n₁ n₂ m₁ m₂ C D) :
    ∃ c : ℝ, C = c • mixedTypeIIC α β ν n₁ n₂ m₂ ∧ D = c • mixedTypeIID α β ν n₁ n₂ m₂ := by
  obtain ⟨hC0, hCdeg, hD0, hDdeg, horth1, horth2⟩ := hG
  have hC_lt : C.degree < (n₁ : WithBot ℕ) := (degree_lt_iff_bounds C n₁).mpr ⟨hC0, hCdeg⟩
  have hD_lt : D.degree < (n₂ : WithBot ℕ) := (degree_lt_iff_bounds D n₂).mpr ⟨hD0, hDdeg⟩
  let C₀ : ℝ[X] := invShiftDiffOp (α + ν) m₂ C
  let D₀ : ℝ[X] := invShiftDiffOp (β + ν) m₂ D
  have hC₀_lt : C₀.degree < (n₁ : WithBot ℕ) := (degree_invShiftDiffOp_le _ _ _).trans_lt hC_lt
  have hD₀_lt : D₀.degree < (n₂ : WithBot ℕ) := (degree_invShiftDiffOp_le _ _ _).trans_lt hD_lt
  have hC_eq : C = shiftDiffOp (α + ν) m₂ C₀ := (shiftDiffOp_invShiftDiffOp hαν m₂ C).symm
  have hD_eq : D = shiftDiffOp (β + ν) m₂ D₀ := (shiftDiffOp_invShiftDiffOp hβν m₂ D).symm
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦
        (∑ r ∈ range n₁, C₀.coeff r * Real.Gamma ((r : ℝ) + α + 1) * f.eval ((r : ℝ) + α)) +
        (∑ r ∈ range n₂, D₀.coeff r * Real.Gamma ((r : ℝ) + β + 1) * f.eval ((r : ℝ) + β))
      map_add' := fun f g ↦ by simp only [eval_add, mul_add, sum_add_distrib]; ring
      map_smul' := fun c f ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, mul_sum, mul_sum]; congr 1 <;> refine sum_congr rfl fun _ _ ↦ by ring }
  let x : ℕ → ℝ := fun j ↦ -(ν + 1 + (j : ℝ))
  have hx_inj : Function.Injective x := fun i j h ↦
    Nat.cast_injective (R := ℝ) (by dsimp [x] at h; linarith)
  let W : ℝ[X] := ∏ j ∈ range m₂, (X - Polynomial.C (x j))
  have hW_eq : W = (ascPochhammer ℝ m₂).comp (X + Polynomial.C (ν + 1)) :=
    (ascPochhammer_comp_eq_prod (ν + 1) m₂).symm
  have hW_mon : W.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)
  have hW_deg : W.natDegree = m₂ := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (x j)]; simp
  have hL_mul_W : ∀ Q : ℝ[X], Q.degree < (m₁ : WithBot ℕ) → L (Q * W) = 0 := by
    refine functional_zero_on_mul_of_pochhammer L W m₁ fun k hk ↦ ?_
    have hint := horth1 k hk
    have hsplit : ∫ t in Ioi (0 : ℝ), mixedTypeIIEval α β C D t * t ^ k * Real.exp (-t) =
        (∫ t in Ioi (0 : ℝ), C.eval t * t ^ α * t ^ k * Real.exp (-t)) +
          ∫ t in Ioi (0 : ℝ), D.eval t * t ^ β * t ^ k * Real.exp (-t) := by
      rw [← integral_add (integrableOn_poly_rpow_exp_neg C hα k)
        (integrableOn_poly_rpow_exp_neg D hβ k)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        simp only [mixedTypeIIEval_def]; ring
    rw [hsplit, integral_poly_rpow_exp_neg hα hC_lt k,
      integral_poly_rpow_exp_neg hβ hD_lt k] at hint
    have hterm : ∀ (γ : ℝ) (P P₀ : ℝ[X]) (N : ℕ), P = shiftDiffOp (γ + ν) m₂ P₀ →
        ∑ r ∈ range N, P₀.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
          (((ascPochhammer ℝ k).comp (X + 1)) * W).eval ((r : ℝ) + γ) =
        ∑ r ∈ range N, P.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
          (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) := fun γ P P₀ N hP ↦
      sum_congr rfl fun r _ ↦ by
        rw [hP, coeff_shiftDiffOp, hW_eq]
        simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_one]
        rw [show (r : ℝ) + γ + (ν + 1) = (r : ℝ) + (γ + ν) + 1 by ring]; ring
    rw [← hint]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hterm α C C₀ n₁ hC_eq, hterm β D D₀ n₂ hD_eq]
  have hL_Wk : ∀ k ∈ range m₂, L (∏ j ∈ (range m₂).erase k, (X - Polynomial.C (x j))) = 0 := by
    intro k hk
    let Wk : ℝ[X] := ∏ j ∈ (range m₂).erase k, (X - Polynomial.C (x j))
    let Pk : ℝ[X] := (ascPochhammer ℝ k).comp (X + 1)
    have hW_split : (X - Polynomial.C (x k)) * Wk = W :=
      mul_prod_erase (range m₂) (fun j ↦ X - Polynomial.C (x j)) hk
    have hL_PkWk : L (Pk * Wk) = 0 := by
      have hint := horth2 k (mem_range.mp hk)
      have hsplit : ∫ t in Ioi (0 : ℝ), mixedTypeIIEval α β C D t * t ^ k * expIntegral (ν + 1) t =
          (∫ t in Ioi (0 : ℝ), C.eval t * t ^ α * t ^ k * expIntegral (ν + 1) t) +
            ∫ t in Ioi (0 : ℝ), D.eval t * t ^ β * t ^ k * expIntegral (ν + 1) t := by
        rw [← integral_add (integrableOn_poly_rpow_expIntegral C hα hαν k)
          (integrableOn_poly_rpow_expIntegral D hβ hβν k)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          simp only [mixedTypeIIEval_def]; ring
      rw [hsplit, integral_poly_rpow_expIntegral hα hαν hC_lt k,
        integral_poly_rpow_expIntegral hβ hβν hD_lt k] at hint
      have hterm : ∀ (γ : ℝ) (P P₀ : ℝ[X]) (N : ℕ), -1 < γ + ν →
          P = shiftDiffOp (γ + ν) m₂ P₀ →
          ∑ r ∈ range N, P₀.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
            (Pk * Wk).eval ((r : ℝ) + γ) =
          ∑ r ∈ range N, P.coeff r * Real.Gamma ((r : ℝ) + γ + 1) *
            (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) / ((r : ℝ) + k + γ + ν + 1) :=
        fun γ P P₀ N hγν hP ↦ sum_congr rfl fun r _ ↦ by
          have hden : (r : ℝ) + k + γ + ν + 1 ≠ 0 := by
            linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
          have hWk_eval : Wk.eval ((r : ℝ) + γ) =
              (ascPochhammer ℝ m₂).eval ((r : ℝ) + (γ + ν) + 1) / ((r : ℝ) + k + γ + ν + 1) := by
            have h1 := congrArg (eval ((r : ℝ) + γ)) hW_split
            rw [eval_mul, eval_sub, eval_X, eval_C, hW_eq, eval_comp, eval_add, eval_X, eval_C,
              show (r : ℝ) + γ - x k = (r : ℝ) + k + γ + ν + 1 by dsimp [x]; ring,
              show (r : ℝ) + γ + (ν + 1) = (r : ℝ) + (γ + ν) + 1 by ring] at h1
            exact eq_div_of_mul_eq hden (by linarith)
          rw [hP, coeff_shiftDiffOp, eval_mul, hWk_eval,
            show Pk.eval ((r : ℝ) + γ) = (ascPochhammer ℝ k).eval ((r : ℝ) + γ + 1) by
              simp [Pk, eval_comp]]
          field_simp [hden]
      rw [← hint]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hterm α C C₀ n₁ hαν hC_eq, hterm β D D₀ n₂ hβν hD_eq]
    let Hk : ℝ[X] := Pk /ₘ (X - Polynomial.C (x k))
    have hdiv : Pk = (X - Polynomial.C (x k)) * Hk + Polynomial.C (Pk.eval (x k)) := by
      have h := modByMonic_add_div Pk (X - Polynomial.C (x k))
      rw [modByMonic_X_sub_C_eq_C_eval] at h; linear_combination -h
    have hHk_lt : Hk.degree < (m₁ : WithBot ℕ) := by
      rcases eq_or_ne Hk 0 with h0 | hne
      · simp [h0]
      · have hPk_deg : Pk.natDegree = k := by
          rw [natDegree_comp, ascPochhammer_natDegree, ← C_1, natDegree_X_add_C, mul_one]
        have hsub_eq : (X - Polynomial.C (x k)) * Hk = Pk - Polynomial.C (Pk.eval (x k)) := by
          linear_combination -hdiv
        have h1 : 1 + Hk.natDegree ≤ k := by
          have hle := natDegree_sub_le Pk (Polynomial.C (Pk.eval (x k)))
          rw [← hsub_eq, natDegree_mul (monic_X_sub_C (x k)).ne_zero hne,
            natDegree_X_sub_C, hPk_deg, natDegree_C, max_eq_left (Nat.zero_le k)] at hle
          exact hle
        rw [degree_eq_natDegree hne]
        have hk_lt : k < m₂ := mem_range.mp hk
        exact Nat.cast_lt.mpr (by omega)
    have hprod_eq : Pk * Wk = Hk * W + Pk.eval (x k) • Wk := by
      conv_lhs => rw [hdiv]
      rw [add_mul, C_mul', ← hW_split]; ring
    rw [hprod_eq, map_add, map_smul, smul_eq_mul, hL_mul_W Hk hHk_lt, zero_add] at hL_PkWk
    have hPk_ne : Pk.eval (x k) ≠ 0 := by
      rw [show Pk.eval (x k) = (ascPochhammer ℝ k).eval (-(ν + (k : ℝ))) by
        simp only [Pk, x, eval_comp, eval_add, eval_X, eval_one]; congr 1; ring,
        ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hj, heq⟩
      exact hν (k - j - 1) (by
        have hsub : ((k - j - 1 + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hj.le]
        linarith)
    exact (mul_eq_zero.mp hL_PkWk).resolve_left hPk_ne
  have hL_all : ∀ f : ℝ[X], f.degree < ((m₁ + m₂ : ℕ) : WithBot ℕ) → L f = 0 := by
    intro f hf
    let Q : ℝ[X] := f /ₘ W; let R : ℝ[X] := f %ₘ W
    have hdecomp : f = Q * W + R := by
      have h := modByMonic_add_div f W; linear_combination -h
    have hR_lt : R.degree < (m₂ : WithBot ℕ) := by
      rcases eq_or_ne m₂ 0 with rfl | _
      · have hW1 : W = 1 := by simp [W]
        simp [R, hW1]
      · have h1 := degree_modByMonic_lt f hW_mon
        rwa [degree_eq_natDegree hW_mon.ne_zero, hW_deg] at h1
    have hQ_lt : Q.degree < (m₁ : WithBot ℕ) := by
      rcases eq_or_ne Q 0 with hQ0 | hQne
      · simp [hQ0]
      · have hQW_deg : (Q * W).degree = ((Q.natDegree + m₂ : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree (mul_ne_zero hQne hW_mon.ne_zero),
            natDegree_mul hQne hW_mon.ne_zero, hW_deg]
        have hf_deg : f.degree = (Q * W).degree := by
          rw [hdecomp, degree_add_eq_left_of_degree_lt]
          exact hR_lt.trans_le (by rw [hQW_deg]; exact Nat.cast_le.mpr (by omega))
        rw [hf_deg, hQW_deg] at hf; rw [degree_eq_natDegree hQne]
        exact Nat.cast_lt.mpr (by have := Nat.cast_lt.mp hf; omega)
    have hLR : L R = 0 := by
      conv_lhs => rw [lagrange_decomp_range x hx_inj m₂ R hR_lt]
      rw [map_sum]
      exact sum_eq_zero fun k hk ↦ by rw [C_mul', map_smul, smul_eq_mul, hL_Wk k hk, mul_zero]
    rw [hdecomp, map_add, hL_mul_W Q hQ_lt, hLR, add_zero]
  have hL_int : ∀ j : ℕ,
      ∫ t in Ioi (0 : ℝ), (C₀.eval t * t ^ α + D₀.eval t * t ^ β) * t ^ j * Real.exp (-t) =
        L ((ascPochhammer ℝ j).comp (X + 1)) := fun j ↦ by
    have hsplit : ∫ t in Ioi (0 : ℝ),
        (C₀.eval t * t ^ α + D₀.eval t * t ^ β) * t ^ j * Real.exp (-t) =
        (∫ t in Ioi (0 : ℝ), C₀.eval t * t ^ α * t ^ j * Real.exp (-t)) +
          ∫ t in Ioi (0 : ℝ), D₀.eval t * t ^ β * t ^ j * Real.exp (-t) := by
      rw [← integral_add (integrableOn_poly_rpow_exp_neg C₀ hα j)
        (integrableOn_poly_rpow_exp_neg D₀ hβ j)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsplit, integral_poly_rpow_exp_neg hα hC₀_lt j, integral_poly_rpow_exp_neg hβ hD₀_lt j]
    simp [L, LinearMap.coe_mk, AddHom.coe_mk, eval_comp]
  let c : ℝ := ∫ t in Ioi (0 : ℝ),
    (C₀.eval t * t ^ α + D₀.eval t * t ^ β) * t ^ (n₁ + n₂ - 1) * Real.exp (-t)
  let C₁ : ℝ[X] := C₀ + (1 - c) • multiLaguerreIC α β n₁ n₂
  let D₁ : ℝ[X] := D₀ + (1 - c) • multiLaguerreID α β n₁ n₂
  have hC₁_lt : C₁.degree < (n₁ : WithBot ℕ) := (degree_add_le _ _).trans_lt
    (max_lt hC₀_lt ((degree_smul_le _ _).trans_lt (degree_multiLaguerreIC_lt α β n₁ n₂)))
  have hD₁_lt : D₁.degree < (n₂ : WithBot ℕ) := (degree_add_le _ _).trans_lt
    (max_lt hD₀_lt ((degree_smul_le _ _).trans_lt (degree_multiLaguerreID_lt α β n₁ n₂)))
  have hC₁D₁_int : ∀ j : ℕ,
      ∫ t in Ioi (0 : ℝ), (C₁.eval t * t ^ α + D₁.eval t * t ^ β) * t ^ j * Real.exp (-t) =
        (∫ t in Ioi (0 : ℝ), (C₀.eval t * t ^ α + D₀.eval t * t ^ β) * t ^ j * Real.exp (-t)) +
          (1 - c) *
            ∫ t in Ioi (0 : ℝ), multiLaguerreIFun α β n₁ n₂ t * t ^ j * Real.exp (-t) := fun j ↦ by
    have hi0 : IntegrableOn
        (fun t : ℝ ↦ (C₀.eval t * t ^ α + D₀.eval t * t ^ β) * t ^ j * Real.exp (-t)) (Ioi 0) :=
      integrableOn_mixedTypeIIEval_exp_neg hα hβ C₀ D₀ j
    rw [← integral_const_mul, ← integral_add hi0
      ((integrableOn_multiLaguerreIFun_mul_pow_exp_neg hα hβ n₁ n₂ j).const_mul (1 - c))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [C₁, D₁, eval_add, eval_smul, smul_eq_mul, multiLaguerreIFun_def]; ring
  have huniq := multiLaguerreIFun_unique hα hβ hαβ (by omega) hC₁_lt hD₁_lt
    (fun j hj ↦ by
      rw [hC₁D₁_int j, hL_int j, multiLaguerreIFun_orth hα hβ hαβ (by omega) j hj, mul_zero,
        add_zero]
      refine hL_all _ ?_
      have hne : (ascPochhammer ℝ j).comp (X + 1) ≠ 0 :=
        ((monic_ascPochhammer ℝ j).comp (by rw [← C_1]; exact monic_X_add_C 1)
          (by rw [← C_1, natDegree_X_add_C]; norm_num)).ne_zero
      rw [degree_eq_natDegree hne, natDegree_comp, ascPochhammer_natDegree, ← C_1,
        natDegree_X_add_C, mul_one]
      exact Nat.cast_lt.mpr (by omega))
    (by rw [hC₁D₁_int (n₁ + n₂ - 1), multiLaguerreIFun_norm hα hβ hαβ (by omega)]; dsimp [c]; ring)
  have hC₀_eq : C₀ = c • multiLaguerreIC α β n₁ n₂ := by
    have h := huniq.1; dsimp only [C₁] at h; rw [sub_smul, one_smul] at h
    exact eq_of_sub_eq_zero (by linear_combination h)
  have hD₀_eq : D₀ = c • multiLaguerreID α β n₁ n₂ := by
    have h := huniq.2; dsimp only [D₁] at h; rw [sub_smul, one_smul] at h
    exact eq_of_sub_eq_zero (by linear_combination h)
  exact ⟨c, by rw [hC_eq, hC₀_eq, shiftDiffOp_smul, mixedTypeIIC_def],
    by rw [hD_eq, hD₀_eq, shiftDiffOp_smul, mixedTypeIID_def]⟩

/-- **Proportionality form of the reduction property**: for any `(C, D)` satisfying
`IsMixedTypeII` with `m₂ + 1 ≤ m₁`, `n₁ + n₂ = m₁ + m₂ + 1`, `-1 < α`, `-1 < β`, `0 < α + ν`,
`0 < β + ν`, `ν - 1 ∉ ℤ_{≤ -1}`, and `α - β ∉ ℤ`, the derivative of `x ^ ν G(x)` is a scalar
multiple of `x ^ (ν - 1) G_{n, (m₁ - 1, m₂ + 1)}^{α, β, ν - 1}(x)`, with nonzero scalar whenever
`(C, D) ≠ (0, 0)`. -/
theorem mixedTypeII_reduction_proportional {α β ν : ℝ} {n₁ n₂ m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hm : m₂ + 1 ≤ m₁) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    (hα : -1 < α) (hβ : -1 < β) (hαν : 0 < α + ν) (hβν : 0 < β + ν)
    (hν : ∀ k : ℕ, ν - 1 ≠ -((k + 1 : ℕ) : ℝ)) (hαβ : ∀ k : ℤ, α - β ≠ k)
    (hG : IsMixedTypeII α β ν n₁ n₂ m₁ m₂ C D) :
    ∃ c : ℝ, ((C ≠ 0 ∨ D ≠ 0) → c ≠ 0) ∧
      ∀ x > 0, deriv (fun t : ℝ ↦ t ^ ν * mixedTypeIIEval α β C D t) x =
        c * (x ^ (ν - 1) * mixedTypeIIFun α β (ν - 1) n₁ n₂ (m₂ + 1) x) := by
  have hred := isMixedTypeII_reduction hm hα hβ hαν hβν hG
  obtain ⟨c, hC', hD'⟩ := mixedTypeII_unique (hm := by omega) (hnm := by omega)
    hα hβ (by linarith) (by linarith) hν hαβ hred
  refine ⟨c, ?_, ?_⟩
  · intro hne hc; subst hc; rw [zero_smul] at hC' hD'
    have hzero : ∀ {γ : ℝ} {P : ℝ[X]}, 0 < γ → shiftDiffOp (γ - 1) 1 P = 0 → P = 0 := by
      intro γ P hγ hP; ext r
      have hr := congrArg (fun Q : ℝ[X] ↦ Q.coeff r) hP
      rw [coeff_shiftDiffOp, coeff_zero, ascPochhammer_one, eval_X] at hr
      exact (mul_eq_zero.mp hr).resolve_left (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact hne.elim (fun h ↦ h (hzero hαν hC')) (fun h ↦ h (hzero hβν hD'))
  · intro x hx
    rw [deriv_rpow_mul_mixedTypeIIEval α β ν C D hx, hC', hD', mixedTypeIIFun_def,
      mixedTypeIIEval_def, mixedTypeIIEval_def, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
    ring

end DifferentiationAndUniqueness

/-! ### 4. Terminating `${}_3F_3$` Hypergeometric Representations -/

section Hypergeometric3F3

private lemma terminatingGeneralized_cons_perm3 (d : ℕ) (a₀ a₁ a₂ b₀ b₁ b₂ x : ℝ) :
    Hypergeometric.terminatingGeneralized d
        (Fin.cons a₂ ![a₀, a₁]) (Fin.cons b₂ ![b₀, b₁]) x =
      Hypergeometric.terminatingGeneralized d ![a₀, a₁, a₂] ![b₀, b₁, b₂] x := by
  rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  ring

private lemma poly_eq_of_eqOn_Ioi {P Q : ℝ[X]} (h : ∀ x > 0, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨x, hx, hnot⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset (P - Q).roots.toFinset
  exact hnot (Multiset.mem_toFinset.mpr ((mem_roots hsub).mpr
    (by rw [IsRoot.def, eval_sub, h x hx, sub_self])))

/-- Terminating `${}_3F_3$` hypergeometric representation of `mixedTypeIIC` for `1 ≤ n₁`, `-1 < α`,
`-1 < α + ν`, and `α - β ∉ ℤ`. -/
theorem mixedTypeIIC_eq_3F3 {α β ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ m₂ : ℕ) (x : ℝ) :
    (mixedTypeIIC α β ν n₁ n₂ m₂).eval x =
      mixedTypeIICCoeff α β ν n₁ n₂ m₂ *
        Hypergeometric.terminatingGeneralized (n₁ - 1)
          ![-(n₁ : ℝ) + 1, -(n₂ : ℝ) + α - β + 1, (m₂ : ℝ) + α + ν + 1]
          ![α + 1, α - β + 1, α + ν + 1] x := by
  let a : Fin 3 → ℝ := ![-(n₁ : ℝ) + 1, -(n₂ : ℝ) + α - β + 1, (m₂ : ℝ) + α + ν + 1]
  let b : Fin 3 → ℝ := ![α + 1, α - β + 1, α + ν + 1]
  suffices hpoly : mixedTypeIIC α β ν n₁ n₂ m₂ =
      C (mixedTypeIICCoeff α β ν n₁ n₂ m₂) * hgPoly (n₁ - 1) a b by
    rw [hpoly, eval_mul, eval_C, eval_hgPoly_eq_terminatingGeneralized]
  refine poly_eq_of_eqOn_Ioi fun t ht ↦ ?_
  rw [eval_mul, eval_C, eval_hgPoly_eq_terminatingGeneralized, mixedTypeIIC_def,
    eval_shiftDiffOp (α + ν) m₂ (multiLaguerreIC α β n₁ n₂) ht]
  let c₀ : ℝ := (-1 : ℝ) ^ (n₁ + n₂ + 1) /
    (Real.Gamma (α + 1) * (ascPochhammer ℝ n₂).eval (β - α) * ((n₁ - 1)! : ℝ))
  let a₂ : Fin 2 → ℝ := ![-(n₁ : ℝ) + 1, -(n₂ : ℝ) + α - β + 1]
  let b₂ : Fin 2 → ℝ := ![α + 1, α - β + 1]
  have hfun : (fun s : ℝ ↦ s ^ ((m₂ : ℝ) + (α + ν)) * (multiLaguerreIC α β n₁ n₂).eval s) =
      fun s ↦ c₀ * (s ^ ((m₂ : ℝ) + (α + ν)) *
        Hypergeometric.terminatingGeneralized (n₁ - 1) a₂ b₂ s) := by
    funext s; rw [multiLaguerreIC_eq_2F2 hα hαβ hn₁ n₂ s]; ring
  have hγ : ∀ k : ℕ, (((m₂ : ℝ) + (α + ν)) + 1 - (m₂ : ℝ)) + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_rpow_mul_terminatingGeneralized (n₁ - 1) ((m₂ : ℝ) + (α + ν)) m₂ a₂ b₂ hγ ht,
    show (m₂ : ℝ) + (α + ν) - (m₂ : ℝ) + 1 = α + ν + 1 by ring,
    show (m₂ : ℝ) + (α + ν) - (m₂ : ℝ) = α + ν by ring,
    show (m₂ : ℝ) + (α + ν) + 1 = (m₂ : ℝ) + α + ν + 1 by ring,
    show (m₂ : ℝ) + α + ν + 1 - (m₂ : ℝ) = α + ν + 1 by ring,
    terminatingGeneralized_cons_perm3]
  have hcancel : t ^ (-(α + ν)) * t ^ (α + ν) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hcoeff : c₀ * (ascPochhammer ℝ m₂).eval (α + ν + 1) = mixedTypeIICCoeff α β ν n₁ n₂ m₂ := by
    rw [mixedTypeIICCoeff_def]; dsimp only [c₀]; ring
  calc t ^ (-(α + ν)) * (c₀ * ((ascPochhammer ℝ m₂).eval (α + ν + 1) * t ^ (α + ν) *
          Hypergeometric.terminatingGeneralized (n₁ - 1) a b t))
      = (t ^ (-(α + ν)) * t ^ (α + ν)) * ((c₀ * (ascPochhammer ℝ m₂).eval (α + ν + 1)) *
          Hypergeometric.terminatingGeneralized (n₁ - 1) a b t) := by ring
    _ = _ := by rw [hcancel, one_mul, hcoeff]

/-- `${}_3F_3$` `hgSeries` representation of `mixedTypeIIC` for `1 ≤ n₁`, `-1 < α`, `-1 < α + ν`,
and `α - β ∉ ℤ`. -/
theorem mixedTypeIIC_eq_hgSeries_3F3 {α β ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ m₂ : ℕ) (x : ℝ) :
    (mixedTypeIIC α β ν n₁ n₂ m₂).eval x =
      mixedTypeIICCoeff α β ν n₁ n₂ m₂ *
        hgSeries ![-(n₁ : ℝ) + 1, -(n₂ : ℝ) + α - β + 1, (m₂ : ℝ) + α + ν + 1]
          ![α + 1, α - β + 1, α + ν + 1] x := by
  rw [mixedTypeIIC_eq_3F3 hα hαν hαβ hn₁ n₂ m₂ x,
    hgSeries_eq_terminatingGeneralized (m := n₁ - 1) (i₀ := 0)]
  simp only [Matrix.cons_val_zero, Nat.cast_sub hn₁, Nat.cast_one]; ring

/-- Terminating `${}_3F_3$` hypergeometric representation of `mixedTypeIID` for `1 ≤ n₂`, `-1 < β`,
`-1 < β + ν`, and `α - β ∉ ℤ`. -/
theorem mixedTypeIID_eq_3F3 {α β ν : ℝ} (hβ : -1 < β) (hβν : -1 < β + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₂ : ℕ) (x : ℝ) :
    (mixedTypeIID α β ν n₁ n₂ m₂).eval x =
      mixedTypeIIDCoeff α β ν n₁ n₂ m₂ *
        Hypergeometric.terminatingGeneralized (n₂ - 1)
          ![-(n₂ : ℝ) + 1, -(n₁ : ℝ) - α + β + 1, (m₂ : ℝ) + β + ν + 1]
          ![β + 1, -α + β + 1, β + ν + 1] x := by
  rw [mixedTypeIID_eq_swap, mixedTypeIIDCoeff_eq_swap,
    mixedTypeIIC_eq_3F3 hβ hβν (fun k hk ↦ hαβ (-k) (by push_cast; linarith)) hn₂ n₁ m₂ x]
  congr 1; congr 1
  · funext i; fin_cases i
    · simp
    · simp; ring
    · simp
  · funext j; fin_cases j
    · simp
    · simp; ring
    · simp

/-- `${}_3F_3$` `hgSeries` representation of `mixedTypeIID` for `1 ≤ n₂`, `-1 < β`, `-1 < β + ν`,
and `α - β ∉ ℤ`. -/
theorem mixedTypeIID_eq_hgSeries_3F3 {α β ν : ℝ} (hβ : -1 < β) (hβν : -1 < β + ν)
    (hαβ : ∀ k : ℤ, α - β ≠ k) (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (m₂ : ℕ) (x : ℝ) :
    (mixedTypeIID α β ν n₁ n₂ m₂).eval x =
      mixedTypeIIDCoeff α β ν n₁ n₂ m₂ *
        hgSeries ![-(n₂ : ℝ) + 1, -(n₁ : ℝ) - α + β + 1, (m₂ : ℝ) + β + ν + 1]
          ![β + 1, -α + β + 1, β + ν + 1] x := by
  rw [mixedTypeIID_eq_3F3 hβ hβν hαβ n₁ hn₂ m₂ x,
    hgSeries_eq_terminatingGeneralized (m := n₂ - 1) (i₀ := 0)]
  simp only [Matrix.cons_val_zero, Nat.cast_sub hn₂, Nat.cast_one]; ring

end Hypergeometric3F3

/-! ### 5. Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Type-I linear form representation of `mixedTypeIIEval α β C D` with respect to power
weights `(x ↦ x ^ α, x ↦ x ^ β)`. -/
theorem mixedTypeIIEval_eq_typeILinearForm (α β : ℝ) (C D : ℝ[X]) (x : ℝ) :
    mixedTypeIIEval α β C D x =
      Polynomial.typeILinearForm ![fun t : ℝ ↦ t ^ α, fun t : ℝ ↦ t ^ β] ![C, D] x := by
  rw [mixedTypeIIEval_def, Polynomial.typeILinearForm_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Type-II boundary reduction (`n₂ = 0`, Section 4.2, line 966 of `MOP_ExpInt_Rev.tex`): any
nonzero polynomial `C` in a pair `(C, D)` satisfying `IsMixedTypeII α β ν (m₁ + m₂ + 1) 0 m₁ m₂`
is Type-II multiple orthogonal on `(0, ∞)` with respect to `(gammaWeight α, expIntWeight α ν)`. -/
theorem isTypeIIMultipleOrthogonalOn_left_of_isMixedTypeII {α β ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hG : IsMixedTypeII α β ν (m₁ + m₂ + 1) 0 m₁ m₂ C D) (hCne : C ≠ 0) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![m₁, m₂] C := by
  obtain ⟨_, hCdeg, hD0, _, horth1, horth2⟩ := hG
  have hD : D = 0 := hD0 rfl
  refine ⟨hCne, ?_, fun j k hk ↦ ?_⟩
  · simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.lt_succ_iff.mp (hCdeg (by omega))
  fin_cases j
  · change k < m₁ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ C.eval x * x ^ k * gammaWeight α x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), C.eval x * x ^ k * gammaWeight α x = 0
    have hcongr : EqOn (fun x : ℝ ↦ C.eval x * x ^ k * gammaWeight α x)
        (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * Real.exp (-x)) (Ioi 0) :=
      fun x _ ↦ by
        dsimp only; rw [mixedTypeIIEval_def, hD, gammaWeight_def]
        simp only [eval_zero, zero_mul, add_zero]; ring
    refine ⟨(integrableOn_poly_rpow_exp_neg C hα k).congr_fun
      (fun x _ ↦ by dsimp only; rw [gammaWeight_def]; ring) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; exact horth1 k hk
  · change k < m₂ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ C.eval x * x ^ k * expIntWeight α ν x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), C.eval x * x ^ k * expIntWeight α ν x = 0
    have hcongr : EqOn (fun x : ℝ ↦ C.eval x * x ^ k * expIntWeight α ν x)
        (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * expIntegral (ν + 1) x) (Ioi 0) :=
      fun x _ ↦ by
        dsimp only; rw [mixedTypeIIEval_def, hD, expIntWeight_def]
        simp only [eval_zero, zero_mul, add_zero]; ring
    refine ⟨(integrableOn_poly_rpow_expIntegral C hα hαν k).congr_fun
      (fun x _ ↦ by dsimp only; rw [expIntWeight_def]; ring) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; exact horth2 k hk

/-- Monic Type-II boundary reduction (`n₂ = 0`): any monic polynomial `C` of degree `m₁ + m₂`
in a pair `(C, D)` satisfying `IsMixedTypeII α β ν (m₁ + m₂ + 1) 0 m₁ m₂` satisfies
`Polynomial.IsMonicTypeIIOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![m₁, m₂] C`. -/
theorem isMonicTypeIIOn_left_of_isMixedTypeII {α β ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) {m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hG : IsMixedTypeII α β ν (m₁ + m₂ + 1) 0 m₁ m₂ C D)
    (hmon : C.Monic) (hdeg : C.natDegree = m₁ + m₂) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![m₁, m₂] C where
  monic := hmon
  natDegree := by simpa using hdeg
  ortho := (isTypeIIMultipleOrthogonalOn_left_of_isMixedTypeII hα hαν hG hmon.ne_zero).ortho

/-- Canonical Type-II bridge for `mixedTypeIIC` in the boundary regime `n₂ = 0`, `n₁ = m₁ + m₂ + 1`:
`mixedTypeIIC α β ν (m₁ + m₂ + 1) 0 m₂` satisfies
`Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![m₁, m₂]`. -/
theorem isTypeIIMultipleOrthogonalOn_mixedTypeIIC_zero_right {α β ν : ℝ}
    {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁ + 1) (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hαβ : ∀ k : ℤ, α - β ≠ k) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![m₁, m₂]
      (mixedTypeIIC α β ν (m₁ + m₂ + 1) 0 m₂) :=
  isTypeIIMultipleOrthogonalOn_left_of_isMixedTypeII hα hαν
    (isMixedTypeII_mixedTypeIIFun hm rfl hα hβ hαν hβν hαβ)
    (mixedTypeIIC_ne_zero hα hαν hαβ (by omega) 0 m₂)

/-- Monic normalization of `mixedTypeIIC α β ν (m₁ + m₂ + 1) 0 m₂` satisfies
`Polynomial.IsMonicTypeIIOn (Ioi 0) ![gammaWeight α, expIntWeight α ν] ![m₁, m₂]`. -/
theorem isMonicTypeIIOn_normalized_mixedTypeIIC_zero_right {α β ν : ℝ}
    {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁ + 1) (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hαβ : ∀ k : ℤ, α - β ≠ k) :
    let P₀ := mixedTypeIIC α β ν (m₁ + m₂ + 1) 0 m₂
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight α, expIntWeight α ν] ![m₁, m₂] (C P₀.leadingCoeff⁻¹ * P₀) := by
  intro P₀
  have hP₀_ne : P₀ ≠ 0 := mixedTypeIIC_ne_zero hα hαν hαβ (by omega) 0 m₂
  have hlc_ne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  have hP₀_deg : P₀.natDegree = m₁ + m₂ := by
    simpa [P₀] using natDegree_mixedTypeIIC hα hαν hαβ (by omega : 1 ≤ m₁ + m₂ + 1) 0 m₂
  have hsmul := (isTypeIIMultipleOrthogonalOn_mixedTypeIIC_zero_right hm hα hβ hαν hβν hαβ).smul
    (inv_ne_zero hlc_ne)
  rw [smul_eq_C_mul] at hsmul
  refine ⟨?_, ?_, hsmul.ortho⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), Polynomial.coeff_C_mul,
      ← Polynomial.leadingCoeff, inv_mul_cancel₀ hlc_ne]
  · simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hP₀_deg]

/-- Symmetric Type-II boundary reduction (`n₁ = 0`): any nonzero polynomial `D` in a pair `(C, D)`
satisfying `IsMixedTypeII α β ν 0 (m₁ + m₂ + 1) m₁ m₂` is Type-II multiple orthogonal on `(0, ∞)`
with respect to `(gammaWeight β, expIntWeight β ν)`. -/
theorem isTypeIIMultipleOrthogonalOn_right_of_isMixedTypeII {α β ν : ℝ} (hβ : -1 < β)
    (hβν : -1 < β + ν) {m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hG : IsMixedTypeII α β ν 0 (m₁ + m₂ + 1) m₁ m₂ C D) (hDne : D ≠ 0) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight β, expIntWeight β ν] ![m₁, m₂] D := by
  obtain ⟨hC0, _, _, hDdeg, horth1, horth2⟩ := hG
  have hC : C = 0 := hC0 rfl
  refine ⟨hDne, ?_, fun j k hk ↦ ?_⟩
  · simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.lt_succ_iff.mp (hDdeg (by omega))
  fin_cases j
  · change k < m₁ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ D.eval x * x ^ k * gammaWeight β x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), D.eval x * x ^ k * gammaWeight β x = 0
    have hcongr : EqOn (fun x : ℝ ↦ D.eval x * x ^ k * gammaWeight β x)
        (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * Real.exp (-x)) (Ioi 0) :=
      fun x _ ↦ by
        dsimp only; rw [mixedTypeIIEval_def, hC, gammaWeight_def]
        simp only [eval_zero, zero_mul, zero_add]; ring
    refine ⟨(integrableOn_poly_rpow_exp_neg D hβ k).congr_fun
      (fun x _ ↦ by dsimp only; rw [gammaWeight_def]; ring) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; exact horth1 k hk
  · change k < m₂ at hk
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ D.eval x * x ^ k * expIntWeight β ν x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), D.eval x * x ^ k * expIntWeight β ν x = 0
    have hcongr : EqOn (fun x : ℝ ↦ D.eval x * x ^ k * expIntWeight β ν x)
        (fun x : ℝ ↦ mixedTypeIIEval α β C D x * x ^ k * expIntegral (ν + 1) x) (Ioi 0) :=
      fun x _ ↦ by
        dsimp only; rw [mixedTypeIIEval_def, hC, expIntWeight_def]
        simp only [eval_zero, zero_mul, zero_add]; ring
    refine ⟨(integrableOn_poly_rpow_expIntegral D hβ hβν k).congr_fun
      (fun x _ ↦ by dsimp only; rw [expIntWeight_def]; ring) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; exact horth2 k hk

/-- Symmetric monic Type-II boundary reduction (`n₁ = 0`): any monic polynomial `D` of degree
`m₁ + m₂` in a pair `(C, D)` satisfying `IsMixedTypeII α β ν 0 (m₁ + m₂ + 1) m₁ m₂` satisfies
`Polynomial.IsMonicTypeIIOn (Ioi 0) ![gammaWeight β, expIntWeight β ν] ![m₁, m₂] D`. -/
theorem isMonicTypeIIOn_right_of_isMixedTypeII {α β ν : ℝ} (hβ : -1 < β)
    (hβν : -1 < β + ν) {m₁ m₂ : ℕ} {C D : ℝ[X]}
    (hG : IsMixedTypeII α β ν 0 (m₁ + m₂ + 1) m₁ m₂ C D)
    (hmon : D.Monic) (hdeg : D.natDegree = m₁ + m₂) :
    Polynomial.IsMonicTypeIIOn (Ioi (0 : ℝ))
      ![gammaWeight β, expIntWeight β ν] ![m₁, m₂] D where
  monic := hmon
  natDegree := by simpa using hdeg
  ortho := (isTypeIIMultipleOrthogonalOn_right_of_isMixedTypeII hβ hβν hG hmon.ne_zero).ortho

/-- Canonical Type-II bridge for `mixedTypeIID` in the boundary regime `n₁ = 0`, `n₂ = m₁ + m₂ + 1`:
`mixedTypeIID α β ν 0 (m₁ + m₂ + 1) m₂` satisfies
`Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi 0) ![gammaWeight β, expIntWeight β ν] ![m₁, m₂]`. -/
theorem isTypeIIMultipleOrthogonalOn_mixedTypeIID_zero_left {α β ν : ℝ}
    {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁ + 1) (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hαβ : ∀ k : ℤ, α - β ≠ k) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Ioi (0 : ℝ))
      ![gammaWeight β, expIntWeight β ν] ![m₁, m₂]
      (mixedTypeIID α β ν 0 (m₁ + m₂ + 1) m₂) :=
  isTypeIIMultipleOrthogonalOn_right_of_isMixedTypeII hβ hβν
    (isMixedTypeII_mixedTypeIIFun hm (by omega) hα hβ hαν hβν hαβ)
    (mixedTypeIID_ne_zero hβ hβν hαβ 0 (by omega) m₂)

/-- Type-I boundary reduction (`m₂ = 0`, Section 4.2, line 966 of `MOP_ExpInt_Rev.tex`):
at `m₂ = 0`, `![mixedTypeIIC α β ν n₁ n₂ 0, mixedTypeIID α β ν n₁ n₂ 0]` satisfies
`Polynomial.IsNormalTypeIOn (Ioi 0)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]`. -/
theorem isNormalTypeIOn_mixedTypeIIFun_zero_right {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n₁ n₂ : ℕ} (hnm : 1 ≤ n₁ + n₂) :
    Polynomial.IsNormalTypeIOn (Ioi (0 : ℝ))
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ β * Real.exp (-x)]
      ![n₁, n₂] ![mixedTypeIIC α β ν n₁ n₂ 0, mixedTypeIID α β ν n₁ n₂ 0] := by
  simpa only [mixedTypeIIC_def, mixedTypeIID_def, shiftDiffOp_zero] using
    isNormalTypeIOn_multiLaguerreI hα hβ hαβ hnm

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858

end
