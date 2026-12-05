module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Babaei, Kimia Mohammadi Mohammadi,
   Zeinab Hajimohammadi, Kourosh Parand, "JDNN: Jacobi Deep Neural Network for Solving Telegraph
   Equation", arXiv:2212.12700, https://arxiv.org/abs/2212.12700. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi, Legendre, and Chebyshev Orthogonal Polynomial Bases (`arXiv:2212.12700`)

Formalizes the classical Jacobi polynomial preliminaries and their Legendre and Chebyshev
specializations under standard Lean axioms, matching `main.tex`
(Section 3.1, lines 210–240).

## Main declarations

* **Sturm–Liouville ODE**: `jacobiPoly_sturmLiouville_ode`, `jacobiPoly_sturmLiouville_ode_eval`.
* **Weighted orthogonality and squared norms**: `jacobiPoly_natDegree_eq`,
  `jacobi_orthogonality_kronecker`, `jacobiNormSq_pos_of_gt_neg_one`.
* **Explicit three-term recurrence**: `jacobiRecRho`, `jacobiRecRho_def`, `jacobiRecSigma`,
  `jacobiRecSigma_def`, `jacobiRecTau`, `jacobiRecTau_def`, `jacobiRec_denom_add_pos`,
  `jacobiRec_denom_two_mul_pos`, `jacobiPoly_base_zero`, `jacobiPoly_base_one`,
  `jacobiPoly_base_one_eval`, `jacobiPoly_three_term_recurrence`,
  `jacobiPoly_eval_three_term_recurrence`, `jacobiPoly_three_term_recurrence_witness_two`.
* **Legendre specialization ($\alpha = \beta = 0$)**: `legendre_eq_jacobi_zero_zero`,
  `legendre_base_zero_one`, `jacobiPoly_zero_zero_base_zero_one`, `legendre_three_term_recurrence`,
  `legendre_eval_three_term_recurrence`, `legendre_weight_eq`, `legendre_orthogonality`,
  `legendre_orthogonality_witness_one`.
* **Chebyshev first-kind specialization ($\alpha = \beta = -1/2$)**: `chebyshevT_base_zero_one`,
  `chebyshevT_three_term_recurrence`, `chebyshevT_eval_three_term_recurrence`,
  `chebyshevT_eq_scaled_jacobi`, `jacobiPoly_neg_half_eq_choose_mul_chebyshevT`,
  `jacobiPoly_neg_half_one_eq`, `chebyshevT_weight_eq`, `chebyshevT_orthogonality`,
  `chebyshevT_orthogonality_witness_one`.

## Source correspondence

* `main.tex`, Section 3.1 (lines 210–240):
  - Line 211 (parameters, degree, weight $\omega^{\alpha, \beta}$): `jacobiPoly_natDegree_eq`,
    `Polynomial.jacobiWeight`.
  - Line 214 (singular Sturm–Liouville ODE): `jacobiPoly_sturmLiouville_ode`,
    `jacobiPoly_sturmLiouville_ode_eval`.
  - Lines 218–220 (orthogonality and squared norm $\gamma_n^{\alpha,\beta}$):
    `jacobi_orthogonality_kronecker`, `jacobiNormSq_pos_of_gt_neg_one`.
  - Lines 222–229 (base degrees and three-term recurrence $\rho_n, \sigma_n, \tau_n$):
    `jacobiRecRho` through `jacobiPoly_three_term_recurrence_witness_two`.
  - Lines 230–235 (Legendre $\alpha = \beta = 0$): `legendre_eq_jacobi_zero_zero` through
    `legendre_orthogonality_witness_one`.
  - Lines 235–240 (Chebyshev first kind $\alpha = \beta = -1/2$): `chebyshevT_base_zero_one`
    through `chebyshevT_orthogonality_witness_one`. Note that `Polynomial.Chebyshev.T ℝ n` follows
    the standard endpoint normalization $T_n(1) = 1$, which differs from
    $J_n^{(-1/2, -1/2)}$ by the positive factor $\binom{n - 1/2}{n} = (2n)! / (4^n (n!)^2)$
    (made explicit in `chebyshevT_eq_scaled_jacobi` and `jacobiPoly_neg_half_one_eq`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Polynomial PaperLib.Polynomial
open scoped Nat

namespace Papers.arxiv_2212_12700

section Helpers

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    congr 1
    ext t
    exact p.deriv

private lemma choose_neg_half_add_eq_factorial (n : ℕ) :
    Ring.choose (-(1 / 2 : ℝ) + n) n =
      ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
  have h1 : (n ! : ℝ) * Ring.multichoose (1 / 2 : ℝ) n =
      (ascPochhammer ℕ n).smeval (1 / 2 : ℝ) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
    show (1 / 2 : ℝ) + n - 1 = -(1 / 2 : ℝ) + n by ring] at h1
  have h2 := Real.Gamma_add_nat_div_Gamma_eq (n := n) (1 / 2 : ℝ)
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [← h2, show (1 / 2 : ℝ) + n = (n : ℝ) + 1 / 2 by ring,
    Real.Gamma_nat_add_half_eq_factorial n, Real.Gamma_one_half_eq] at h1
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hn, h4, hpi] at h1 ⊢
  linear_combination h1

end Helpers

/-! ### 1. Singular Sturm–Liouville Differential Equation -/

section SturmLiouvilleODE

/-- Polynomial Sturm–Liouville differential equation for the classical Jacobi polynomial over any
characteristic-zero field `K`:
`-(1 - X ^ 2) * P'' + (C (α + β + 2) * X + C (α - β)) * P' - C (n * (n + α + β + 1)) * P = 0`. -/
theorem jacobiPoly_sturmLiouville_ode (K : Type*) [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    -(1 - X ^ 2) * (jacobiPoly K α β n).derivative.derivative +
      (C (α + β + 2) * X + C (α - β)) * (jacobiPoly K α β n).derivative -
      C ((n : K) * ((n : K) + α + β + 1)) * jacobiPoly K α β n = 0 := by
  have hode := jacobiPoly_ode K α β n
  have hC : (C (α - β) : K[X]) = -C (β - α) := by rw [← map_neg]; congr 1; ring
  rw [hC]
  linear_combination -hode

/-- Analytic Sturm–Liouville differential equation for `fun t ↦ (jacobiPoly ℝ α β n).eval t`
expressed using `iteratedDeriv 2` and `iteratedDeriv 1` at every `x : ℝ`. -/
theorem jacobiPoly_sturmLiouville_ode_eval (α β : ℝ) (n : ℕ) (x : ℝ) :
    -(1 - x ^ 2) * iteratedDeriv 2 (fun t ↦ (jacobiPoly ℝ α β n).eval t) x +
      ((α + β + 2) * x + (α - β)) *
        iteratedDeriv 1 (fun t ↦ (jacobiPoly ℝ α β n).eval t) x -
      (n : ℝ) * ((n : ℝ) + α + β + 1) * (jacobiPoly ℝ α β n).eval x = 0 := by
  rw [iteratedDeriv_poly_eval _ 2 x, iteratedDeriv_poly_eval _ 1 x,
    Function.iterate_succ_apply', Function.iterate_one]
  simpa [eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat, mul_assoc] using congrArg (eval x) (jacobiPoly_sturmLiouville_ode ℝ α β n)

end SturmLiouvilleODE

/-! ### 2. Degree, Weighted Orthogonality, and Squared Norm -/

section WeightedOrthogonality

/-- When `-1 < α` and `-1 < β`, the classical Jacobi polynomial `jacobiPoly ℝ α β n` has exact
degree `n`. -/
theorem jacobiPoly_natDegree_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).natDegree = n :=
  natDegree_jacobiPoly α β n fun k hk ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith

/-- Weighted `L²([-1, 1], jacobiWeight α β)` orthogonality of Jacobi polynomials in Kronecker
delta form for `-1 < α` and `-1 < β`. -/
theorem jacobi_orthogonality_kronecker {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β m).eval x * jacobiWeight α β x =
      if n = m then jacobiNormSq α β n else 0 := by
  split_ifs with hnm
  · subst hnm
    rw [jacobiNormSq_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  · have hrew : ∫ x in (-1 : ℝ)..1,
        (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β m).eval x * jacobiWeight α β x =
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
          (jacobiPoly ℝ α β n).eval x * (jacobiPoly ℝ α β m).eval x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [jacobiWeight_def]
      ring
    rw [hrew]
    exact integral_jacobiPoly_mul_eq_zero hα hβ hnm

/-- Strict positivity of the squared weighted `L²` norm `jacobiNormSq α β n` for `-1 < α` and
`-1 < β`. -/
theorem jacobiNormSq_pos_of_gt_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiNormSq α β n :=
  jacobiNormSq_pos hα hβ n

end WeightedOrthogonality

/-! ### 3. Explicit Three-Term Recurrence -/

section ThreeTermRecurrence

/-- Leading linear recurrence coefficient
`ρ_n = (2n + α + β)(2n + α + β - 1) / (2n(n + α + β))`. -/
@[expose] noncomputable def jacobiRecRho (α β : ℝ) (n : ℕ) : ℝ :=
  (2 * n + α + β) * (2 * n + α + β - 1) / (2 * n * (n + α + β))

/-- Definitional formula for `jacobiRecRho`. -/
theorem jacobiRecRho_def (α β : ℝ) (n : ℕ) :
    jacobiRecRho α β n =
      (2 * n + α + β) * (2 * n + α + β - 1) / (2 * n * (n + α + β)) := rfl

/-- Constant-shift recurrence coefficient
`σ_n = (α^2 - β^2)(2n + α + β - 1) / (2n(n + α + β)(2n + α + β - 2))`. -/
@[expose] noncomputable def jacobiRecSigma (α β : ℝ) (n : ℕ) : ℝ :=
  (α ^ 2 - β ^ 2) * (2 * n + α + β - 1) / (2 * n * (n + α + β) * (2 * n + α + β - 2))

/-- Definitional formula for `jacobiRecSigma`. -/
theorem jacobiRecSigma_def (α β : ℝ) (n : ℕ) :
    jacobiRecSigma α β n =
      (α ^ 2 - β ^ 2) * (2 * n + α + β - 1) /
        (2 * n * (n + α + β) * (2 * n + α + β - 2)) := rfl

/-- Previous-degree recurrence coefficient
`τ_n = -(n + α - 1)(n + β - 1)(2n + α + β) / (n(n + α + β)(2n + α + β - 2))`. -/
@[expose] noncomputable def jacobiRecTau (α β : ℝ) (n : ℕ) : ℝ :=
  -((n + α - 1) * (n + β - 1) * (2 * n + α + β) /
    (n * (n + α + β) * (2 * n + α + β - 2)))

/-- Definitional formula for `jacobiRecTau`. -/
theorem jacobiRecTau_def (α β : ℝ) (n : ℕ) :
    jacobiRecTau α β n =
      -((n + α - 1) * (n + β - 1) * (2 * n + α + β) /
        (n * (n + α + β) * (2 * n + α + β - 2))) := rfl

/-- Denominator positivity `0 < n + α + β` for `-1 < α`, `-1 < β`, and `2 ≤ n`. -/
theorem jacobiRec_denom_add_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) + α + β := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Denominator positivity `0 < 2 * n + α + β - 2` for `-1 < α`, `-1 < β`, and `2 ≤ n`. -/
theorem jacobiRec_denom_two_mul_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < 2 * (n : ℝ) + α + β - 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Degree-zero base case `J_0^{(α, β)} = 1`. -/
theorem jacobiPoly_base_zero {K : Type*} [Field K] [CharZero K] (α β : K) :
    jacobiPoly K α β 0 = 1 :=
  jacobiPoly_zero K α β

/-- Degree-one base case `J_1^{(α, β)} = ((α + β + 2) / 2) * X + (α - β) / 2`. -/
theorem jacobiPoly_base_one {K : Type*} [Field K] [CharZero K] (α β : K) :
    jacobiPoly K α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) :=
  jacobiPoly_one K α β

/-- Pointwise degree-one base case `J_1^{(α, β)}(x) = (α + β + 2) / 2 * x + (α - β) / 2`. -/
theorem jacobiPoly_base_one_eval (α β x : ℝ) :
    (jacobiPoly ℝ α β 1).eval x = (α + β + 2) / 2 * x + (α - β) / 2 := by
  rw [jacobiPoly_base_one, eval_add, eval_mul, eval_C, eval_X, eval_C]

/-- Explicit three-term polynomial recurrence for Jacobi polynomials (`-1 < α`, `-1 < β`, `2 ≤ n`):
`J_n^{(α, β)} = (ρ_n X + σ_n) J_{n - 1}^{(α, β)} + τ_n J_{n - 2}^{(α, β)}`. -/
theorem jacobiPoly_three_term_recurrence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    jacobiPoly ℝ α β n =
      (C (jacobiRecRho α β n) * X + C (jacobiRecSigma α β n)) * jacobiPoly ℝ α β (n - 1) +
        C (jacobiRecTau α β n) * jacobiPoly ℝ α β (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hclear := jacobiPoly_three_term_cleared ℝ α β m
  have hd1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hd2 : (0 : ℝ) < (m : ℝ) + α + β + 2 := by
    have h := jacobiRec_denom_add_pos hα hβ (by omega : 2 ≤ m + 2)
    push_cast at h
    linarith
  have hd3 : (0 : ℝ) < 2 * (m : ℝ) + α + β + 2 := by
    have h := jacobiRec_denom_two_mul_pos hα hβ (by omega : 2 ≤ m + 2)
    push_cast at h
    linarith
  set d : ℝ := 2 * ((m : ℝ) + 2) * ((m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 2)
  have hd_ne : d ≠ 0 := (by positivity : 0 < d).ne'
  have hcast1 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((m + 2 : ℕ) : ℝ) + α + β = (m : ℝ) + α + β + 2 := by push_cast; ring
  have hcast3 : 2 * ((m + 2 : ℕ) : ℝ) + α + β - 2 = 2 * (m : ℝ) + α + β + 2 := by
    push_cast; ring
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  rw [hm1, hm2]
  apply mul_left_cancel₀ (C_ne_zero.mpr hd_ne)
  have hρ : d * jacobiRecRho α β (m + 2) =
      (2 * (m : ℝ) + α + β + 3) * ((2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 4)) := by
    rw [jacobiRecRho_def, hcast2, hcast1]
    dsimp only [d]
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring
  have hσ : d * jacobiRecSigma α β (m + 2) = (2 * (m : ℝ) + α + β + 3) * (α ^ 2 - β ^ 2) := by
    rw [jacobiRecSigma_def, hcast2, hcast3, hcast1]
    dsimp only [d]
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring
  have hτ : d * jacobiRecTau α β (m + 2) =
      -(2 * ((m : ℝ) + 1 + α) * ((m : ℝ) + 1 + β) * (2 * (m : ℝ) + α + β + 4)) := by
    rw [jacobiRecTau_def, hcast2, hcast3, hcast1]
    dsimp only [d]
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring
  have hC : C d * ((C (jacobiRecRho α β (m + 2)) * X +
        C (jacobiRecSigma α β (m + 2))) * jacobiPoly ℝ α β (m + 1) +
      C (jacobiRecTau α β (m + 2)) * jacobiPoly ℝ α β m) =
      C (2 * (m : ℝ) + α + β + 3) *
        (C ((2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 4)) * X +
          C (α ^ 2 - β ^ 2)) * jacobiPoly ℝ α β (m + 1) -
      C (2 * ((m : ℝ) + 1 + α) * ((m : ℝ) + 1 + β) * (2 * (m : ℝ) + α + β + 4)) *
        jacobiPoly ℝ α β m := by
    calc C d * ((C (jacobiRecRho α β (m + 2)) * X +
            C (jacobiRecSigma α β (m + 2))) * jacobiPoly ℝ α β (m + 1) +
          C (jacobiRecTau α β (m + 2)) * jacobiPoly ℝ α β m)
        = (C (d * jacobiRecRho α β (m + 2)) * X + C (d * jacobiRecSigma α β (m + 2))) *
            jacobiPoly ℝ α β (m + 1) +
          C (d * jacobiRecTau α β (m + 2)) * jacobiPoly ℝ α β m := by
            simp only [map_mul]; ring
      _ = _ := by rw [hρ, hσ, hτ]; simp only [map_mul, map_neg]; ring
  rw [hC, ← hclear]

/-- Pointwise explicit three-term recurrence for Jacobi polynomials (`-1 < α`, `-1 < β`, `2 ≤ n`):
`J_n^{(α, β)}(x) = (ρ_n x + σ_n) J_{n - 1}^{(α, β)}(x) + τ_n J_{n - 2}^{(α, β)}(x)`. -/
theorem jacobiPoly_eval_three_term_recurrence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (jacobiPoly ℝ α β n).eval x =
      (jacobiRecRho α β n * x + jacobiRecSigma α β n) *
          (jacobiPoly ℝ α β (n - 1)).eval x +
        jacobiRecTau α β n * (jacobiPoly ℝ α β (n - 2)).eval x := by
  simpa [eval_add, eval_mul, eval_C, eval_X] using
    congrArg (eval x) (jacobiPoly_three_term_recurrence hα hβ hn)

/-- Concrete `n = 2` non-vacuity witness for the three-term recurrence with asymmetric parameters
`α = 1`, `β = 0`: verifies the recurrence coefficients and computes
`J_2^{(1, 0)}(X) = (5 / 2) * X^2 + X - 1 / 2`. -/
theorem jacobiPoly_three_term_recurrence_witness_two :
    jacobiRecRho 1 0 2 = 5 / 3 ∧
      jacobiRecSigma 1 0 2 = 1 / 9 ∧
      jacobiRecTau 1 0 2 = -5 / 9 ∧
      jacobiPoly ℝ 1 0 2 = C (5 / 2 : ℝ) * X ^ 2 + X - C (1 / 2 : ℝ) := by
  have hρ : jacobiRecRho 1 0 2 = 5 / 3 := by rw [jacobiRecRho_def]; norm_num
  have hσ : jacobiRecSigma 1 0 2 = 1 / 9 := by rw [jacobiRecSigma_def]; norm_num
  have hτ : jacobiRecTau 1 0 2 = -5 / 9 := by rw [jacobiRecTau_def]; norm_num
  refine ⟨hρ, hσ, hτ, ?_⟩
  have hrec := jacobiPoly_three_term_recurrence (α := 1) (β := 0) (by norm_num) (by norm_num)
    (n := 2) le_rfl
  rw [hρ, hσ, hτ, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
    jacobiPoly_base_one, jacobiPoly_base_zero] at hrec
  rw [hrec]
  have h1 : C (5 / 3 : ℝ) * C ((1 + 0 + 2) / 2 : ℝ) = C (5 / 2 : ℝ) := by
    rw [← map_mul]; norm_num
  have h2 : C (5 / 3 : ℝ) * C ((1 - 0) / 2 : ℝ) + C (1 / 9 : ℝ) * C ((1 + 0 + 2) / 2 : ℝ) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add]; norm_num
  have h3 : C (1 / 9 : ℝ) * C ((1 - 0) / 2 : ℝ) + C (-5 / 9 : ℝ) = -C (1 / 2 : ℝ) := by
    rw [← map_mul, ← map_add, ← map_neg]; norm_num
  linear_combination (X ^ 2) * h1 + X * h2 + h3

end ThreeTermRecurrence

/-! ### 4. Legendre Specialization (`α = β = 0`) -/

section LegendreSpecialization

/-- Pointwise agreement between PaperLib's `Polynomial.legendre n` and the Jacobi polynomial
`jacobiPoly ℝ 0 0 n`. -/
theorem legendre_eq_jacobi_zero_zero (n : ℕ) (x : ℝ) :
    aeval x (legendre n) = (jacobiPoly ℝ 0 0 n).eval x :=
  aeval_legendre_eq_eval_jacobiPoly n x

/-- Base cases for classical Legendre polynomials: `L_0 = 1` and `L_1 = X`. -/
theorem legendre_base_zero_one : legendre 0 = 1 ∧ legendre 1 = X :=
  ⟨legendre_zero, legendre_one⟩

/-- Base cases for `jacobiPoly ℝ 0 0`: `J_0^{(0, 0)} = 1` and `J_1^{(0, 0)} = X`. -/
theorem jacobiPoly_zero_zero_base_zero_one :
    jacobiPoly ℝ 0 0 0 = 1 ∧ jacobiPoly ℝ 0 0 1 = X := by
  refine ⟨jacobiPoly_base_zero 0 0, ?_⟩
  rw [jacobiPoly_base_one]
  norm_num

/-- Three-term Bonnet recurrence for Legendre polynomials in `ℚ[X]` for `1 ≤ n`:
`(n + 1) * L_{n + 1} = (2n + 1) * X * L_n - n * L_{n - 1}`. -/
theorem legendre_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) :
    C ((n : ℚ) + 1) * legendre (n + 1) =
      C (2 * (n : ℚ) + 1) * X * legendre n - C (n : ℚ) * legendre (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, show (m : ℚ) + 1 + 1 = m + 2 by ring,
    show 2 * ((m : ℚ) + 1) + 1 = 2 * m + 3 by ring] using legendre_mul_add_two m

/-- Pointwise real three-term recurrence for `jacobiPoly ℝ 0 0` (`1 ≤ n`):
`(n + 1) * J_{n + 1}^{(0, 0)}(x) = (2n + 1) * x * J_n^{(0, 0)}(x) - n * J_{n - 1}^{(0, 0)}(x)`. -/
theorem legendre_eval_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((n : ℝ) + 1) * (jacobiPoly ℝ 0 0 (n + 1)).eval x =
      (2 * (n : ℝ) + 1) * x * (jacobiPoly ℝ 0 0 n).eval x -
        (n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval x := by
  have h := congrArg (aeval x) (legendre_three_term_recurrence hn)
  simp only [map_sub, map_mul, aeval_C, aeval_X, aeval_legendre_eq_eval_jacobiPoly] at h
  simpa only [eq_ratCast, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_one] using h

/-- For `α = β = 0`, the Jacobi weight equals `1` identically on `ℝ`. -/
theorem legendre_weight_eq (x : ℝ) : jacobiWeight 0 0 x = 1 := by
  simp [jacobiWeight_def]

/-- `L²([-1, 1])` orthogonality and squared norm `2 / (2n + 1)` for `jacobiPoly ℝ 0 0`
(Legendre polynomials). -/
theorem legendre_orthogonality (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 0 n).eval x * (jacobiPoly ℝ 0 0 m).eval x =
      if n = m then 2 / (2 * n + 1 : ℝ) else 0 := by
  have h := jacobi_orthogonality_kronecker (α := 0) (β := 0) (by norm_num) (by norm_num) m n
  simp_rw [legendre_weight_eq, mul_one, jacobiNormSq_zero_zero] at h
  exact h

/-- Concrete witness for Legendre orthogonality at `n = 1`: `‖J_1^{(0, 0)}‖² = 2 / 3`. -/
theorem legendre_orthogonality_witness_one :
    ∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 0 1).eval x * (jacobiPoly ℝ 0 0 1).eval x = 2 / 3 := by
  rw [legendre_orthogonality 1 1]
  norm_num

end LegendreSpecialization

/-! ### 5. Chebyshev First-Kind Specialization (`α = β = -1 / 2`) -/

section ChebyshevSpecialization

/-- Base cases for Chebyshev polynomials of the first kind: `T_0 = 1` and `T_1 = X`. -/
theorem chebyshevT_base_zero_one :
    Chebyshev.T ℝ 0 = 1 ∧ Chebyshev.T ℝ 1 = X :=
  ⟨Chebyshev.T_zero ℝ, Chebyshev.T_one ℝ⟩

/-- Three-term polynomial recurrence for Chebyshev polynomials of the first kind (`1 ≤ n`):
`T_{n + 1} = 2 * X * T_n - T_{n - 1}`. -/
theorem chebyshevT_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) =
      2 * X * Chebyshev.T ℝ (n : ℤ) - Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ) := by
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hsub, Nat.cast_add, Nat.cast_one]
  exact Chebyshev.T_add_one ℝ (n : ℤ)

/-- Pointwise real three-term recurrence for Chebyshev polynomials of the first kind (`1 ≤ n`):
`T_{n + 1}(x) = 2 * x * T_n(x) - T_{n - 1}(x)`. -/
theorem chebyshevT_eval_three_term_recurrence {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval x =
      2 * x * (Chebyshev.T ℝ (n : ℤ)).eval x -
        (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)).eval x := by
  simpa [eval_sub, eval_mul, eval_ofNat, eval_X] using
    congrArg (eval x) (chebyshevT_three_term_recurrence hn)

/-- Scaling bridge expressing `Chebyshev.T ℝ n` as a scalar multiple of
`jacobiPoly ℝ (-1 / 2) (-1 / 2) n`. -/
theorem chebyshevT_eq_scaled_jacobi (n : ℕ) :
    Chebyshev.T ℝ (n : ℤ) =
      C (Ring.choose (-(1 / 2 : ℝ) + n) n)⁻¹ * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n :=
  Chebyshev.T_eq_C_inv_choose_mul_jacobiPoly ℝ n

/-- Inverse scaling relation: `jacobiPoly ℝ (-1 / 2) (-1 / 2) n = choose (-1 / 2 + n) n * T_n`. -/
theorem jacobiPoly_neg_half_eq_choose_mul_chebyshevT (n : ℕ) :
    jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n =
      C (Ring.choose (-(1 / 2 : ℝ) + n) n) * Chebyshev.T ℝ (n : ℤ) :=
  (Chebyshev.T_eq_C_mul_jacobiPoly ℝ n).symm

/-- Explicit degree-one scaling check: `J_1^{(-1 / 2, -1 / 2)}(x) = (1 / 2) * x` and
`T_1(x) = 2 * J_1^{(-1 / 2, -1 / 2)}(x)`. -/
theorem jacobiPoly_neg_half_one_eq (x : ℝ) :
    (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 1).eval x = (1 / 2 : ℝ) * x ∧
      (Chebyshev.T ℝ 1).eval x = 2 * (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 1).eval x := by
  have h1 : (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 1).eval x = (1 / 2 : ℝ) * x := by
    rw [jacobiPoly_base_one_eval]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Chebyshev.T_one, eval_X]
  ring

/-- On the open interval `(-1, 1)`, the Jacobi weight with `α = β = -1 / 2` equals
`1 / Real.sqrt (1 - x ^ 2)`. -/
theorem chebyshevT_weight_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiWeight (-(1 / 2)) (-(1 / 2)) x = 1 / Real.sqrt (1 - x ^ 2) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [jacobiWeight_def, ← Real.mul_rpow h1x hx1, show (1 - x) * (1 + x) = 1 - x ^ 2 by ring,
    Real.rpow_neg h1x2, ← Real.sqrt_eq_rpow, one_div]

/-- Weighted `L²([-1, 1], (1 - x ^ 2)^(-1/2))` orthogonality of Chebyshev polynomials of the
first kind: `π` when `m = n = 0`, `π / 2` when `m = n ≥ 1`, and `0` when `m ≠ n`. -/
theorem chebyshevT_orthogonality (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (Chebyshev.T ℝ m).eval x * (Chebyshev.T ℝ n).eval x / Real.sqrt (1 - x ^ 2) =
      if m = n then (if n = 0 then Real.pi else Real.pi / 2) else 0 := by
  have hα : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  set cm : ℝ := (Ring.choose (-(1 / 2 : ℝ) + m) m)⁻¹
  set cn : ℝ := (Ring.choose (-(1 / 2 : ℝ) + n) n)⁻¹
  have hint_eq : ∫ x in (-1 : ℝ)..1,
        (Chebyshev.T ℝ m).eval x * (Chebyshev.T ℝ n).eval x / Real.sqrt (1 - x ^ 2) =
      cm * cn * ∫ x in (-1 : ℝ)..1,
        (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) m).eval x *
          (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n).eval x *
          jacobiWeight (-(1 / 2)) (-(1 / 2)) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · simp [jacobiWeight_def]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · simp [jacobiWeight_def]
      · have hw := chebyshevT_weight_eq ⟨hx1, hx2⟩
        have hTm := congrArg (eval x) (chebyshevT_eq_scaled_jacobi m)
        have hTn := congrArg (eval x) (chebyshevT_eq_scaled_jacobi n)
        simp only [eval_mul, eval_C] at hTm hTn
        rw [hTm, hTn, div_eq_mul_inv, ← one_div (Real.sqrt (1 - x ^ 2)), ← hw]
        dsimp only [cm, cn]
        ring
  rw [hint_eq, jacobi_orthogonality_kronecker hα hα n m]
  split_ifs with hmn hn0
  · subst hmn hn0
    have hnorm0 : jacobiNormSq (-(1 / 2)) (-(1 / 2)) 0 = Real.pi := by
      rw [jacobiNormSq_zero_eq hα hα, ProbabilityTheory.beta]
      norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
      exact Real.mul_self_sqrt Real.pi_pos.le
    simp only [cm, cn, Nat.cast_zero, add_zero, Ring.choose_zero_right, inv_one, one_mul, hnorm0]
  · subst hmn
    have hcm : Ring.choose (-(1 / 2 : ℝ) + m) m =
        ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) :=
      choose_neg_half_add_eq_factorial m
    have hnorm : jacobiNormSq (-(1 / 2)) (-(1 / 2)) m =
        2 ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1) / (2 * m + -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1) *
          (Real.Gamma (m + -(1 / 2 : ℝ) + 1) * Real.Gamma (m + -(1 / 2 : ℝ) + 1) /
            (Real.Gamma (m + -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1) * (m ! : ℝ))) :=
      jacobiNormSq_eq hα hα m (Or.inl hn0)
    have hΓhalf : Real.Gamma ((m : ℝ) + -(1 / 2 : ℝ) + 1) =
        ((2 * m).factorial : ℝ) * Real.sqrt Real.pi / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [show (m : ℝ) + -(1 / 2 : ℝ) + 1 = (m : ℝ) + 1 / 2 by ring,
        Real.Gamma_nat_add_half_eq_factorial m]
    have hΓm : Real.Gamma ((m : ℝ) + -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1) =
        ((m - 1).factorial : ℝ) := by
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hn0
      rw [show (m : ℝ) + -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hm1]; push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hm_fac : (m ! : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [Nat.succ_sub_one, Nat.factorial_succ]
      push_cast
      ring
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hmf_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero
    have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
    have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [hnorm, hΓhalf, hΓm, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 = 0 by ring, Real.rpow_zero,
      show 2 * (m : ℝ) + -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 = 2 * m by ring]
    dsimp only [cm, cn]
    rw [hcm, hm_fac]
    field_simp [hm_ne, hmf_ne, h2m_ne, h4_ne]
    exact Real.sq_sqrt Real.pi_pos.le
  · simp

/-- Concrete witness for Chebyshev orthogonality at `m = n = 1`:
`∫ x in (-1)..1, T_1(x)^2 / √(1 - x^2) = π / 2`. -/
theorem chebyshevT_orthogonality_witness_one :
    ∫ x in (-1 : ℝ)..1,
        (Chebyshev.T ℝ 1).eval x * (Chebyshev.T ℝ 1).eval x / Real.sqrt (1 - x ^ 2) =
      Real.pi / 2 := by
  simpa using chebyshevT_orthogonality 1 1

end ChebyshevSpecialization

end Papers.arxiv_2212_12700
