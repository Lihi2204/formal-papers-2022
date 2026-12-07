module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.SturmConvexity
public import Papers.arxiv_2212_02260.ZerosAndSturm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complementary Romanovski–Routh Zeros: Extreme Bounds, Convexity, and Spacing

Formalization of Section 3 of Ribeiro, Sri Ranga, and Lun (`arXiv:2212.02260v3`), under standard
Lean axioms:

1. **Theorem 3.1 (Extreme bounds)**: `crrDiscriminant`, `crrLowerBound`, `crrUpperBound`,
   `crrDiscriminant_pos`, root enclosure for $\mathcal{P}_n(b; x)$ ($n \ge 4$), and
   `crrZero_min_gt`, `crrZero_max_lt`, `crrZero_bounds`.
2. **Theorem 3.2 (Convexity and concavity)**: `crrCritRatio` ($\mathfrak{M}_n$) and strict
   concavity/convexity across all six parameter regimes (direct `crrZero` formulations and the
   translated polynomial $\mathcal{P}_n(b; x + \mathfrak{M}_n)$ in Cases II and III).
3. **Corollary (`\label{coro-dist-zeros}`, Corollary 3.2.1; angular zero spacing)**:
   `crrMinPotentialF` ($f_n^{(\eta,\lambda)}$), `crrMinPotentialG` ($g_n^{(\eta)}$),
   `sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le` on the closed boundary
   $\eta^2 \le \lambda(1 - \lambda)$, the Case III $\eta = 0$ counterexample, and Cases I–III.

## Main declarations

* `crrDiscriminant`, `crrDiscriminant_pos`, `crrLowerBound`, `crrUpperBound`,
  `crrLowerBound_lt_crrUpperBound`, `crrZero_min_gt`, `crrZero_max_lt`, `crrZero_bounds`.
* `crrCritRatio`, `crrZero_concave_neg_of_one_lt_eta_zero`,
  `crrZero_convex_pos_of_one_lt_eta_zero`, `crrZero_concave_neg_of_one_lt_eta_pos`,
  `crrZero_convex_gt_crit_of_one_lt_eta_pos`, `crrPoly_shift_convex_pos_of_one_lt_eta_pos`,
  `crrZero_concave_lt_crit_of_one_lt_eta_neg`, `crrPoly_shift_concave_neg_of_one_lt_eta_neg`,
  `crrZero_convex_pos_of_one_lt_eta_neg`, `crrZero_concave_Ioo_of_lt_one_eta_pos`,
  `crrZero_convex_Ioo_of_lt_one_eta_neg`, `crrThetaZero_concave_of_lam_eq_one_eta_pos`,
  `crrZero_concave_neg_of_lam_eq_one_eta_pos`, `crrThetaZero_convex_of_lam_eq_one_eta_neg`,
  `crrZero_convex_pos_of_lam_eq_one_eta_neg`.
* `crrMinPotentialF`, `crrMinPotentialG`, `crrThetaZero_dist_lam_one_eta_zero`,
  `crrThetaZero_dist_caseIII_eta_zero_counterexample`, `crrThetaZero_dist_lt_of_lt_one`,
  `crrThetaZero_dist_le_of_lt_one`, `crrThetaZero_dist_le_div_sqrt_of_lt_one`,
  `sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le`, `crrThetaZero_dist_gt_of_one_lt`,
  `crrThetaZero_dist_ge_of_one_lt`, `crrThetaZero_dist_ge_div_sqrt_of_one_lt`,
  `crrThetaZero_dist_gt_of_lam_eq_one`, `crrThetaZero_dist_ge_of_lam_eq_one`,
  `crrThetaZero_dist_gt_div_sqrt_of_lam_eq_one`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v3`):
  - Section 3, Theorem 3.1: `crrDiscriminant`, `crrLowerBound`,
    `crrUpperBound`, `crrZero_bounds`.
  - Section 3, Theorem 3.2: `crrCritRatio` and all six
    convexity/concavity regimes.
  - Section 3, Corollary 3.2.1: `crrMinPotentialF`,
    `crrMinPotentialG`, `sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le` on the closed boundary
    $\eta^2 \le \lambda(1 - \lambda)$, the Case III $\eta = 0$ counterexample, and Cases I–III.

## Formalization Notes

* In `arXiv:2212.02260v3` (Section 3, Case III), strict inequality
  fails at $\eta = 0$, where $\theta_{n,k+1}^{(0,1)} - \theta_{n,k}^{(0,1)} = \pi/(n+1) =
  (\pi^2 / g_n^{(0)})^{1/2}$; see `crrThetaZero_dist_caseIII_eta_zero_counterexample` and
  repaired `crrThetaZero_dist_gt_of_lam_eq_one` ($\eta \ne 0$) /
  `crrThetaZero_dist_ge_of_lam_eq_one` ($\eta \in \mathbb{R}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter Finset Polynomial Set
open scoped Topology

/-! ### 1. Theorem 3.1: Extreme Bounds for CRR Zeros -/

section ExtremeBounds

/-- Discriminant $\Delta_n$ appearing in the extreme bounds of Theorem 3.1. -/
def crrDiscriminant (lam eta : ℝ) (n : ℕ) : ℝ :=
  (eta ^ 2 + lam * (lam + 2)) * (n : ℝ) ^ 2 +
    2 * lam * (eta ^ 2 + lam ^ 2 + 2 * lam - 3) * (n : ℝ) +
    4 * lam * (eta ^ 2 + (lam - 1) ^ 2)

/-- Definitional unfolding of `crrDiscriminant`. -/
theorem crrDiscriminant_def (lam eta : ℝ) (n : ℕ) :
    crrDiscriminant lam eta n =
      (eta ^ 2 + lam * (lam + 2)) * (n : ℝ) ^ 2 +
        2 * lam * (eta ^ 2 + lam ^ 2 + 2 * lam - 3) * (n : ℝ) +
        4 * lam * (eta ^ 2 + (lam - 1) ^ 2) := by rfl

/-- Specialization of `crrDiscriminant` at `lam = 1`. -/
theorem crrDiscriminant_one (eta : ℝ) (n : ℕ) :
    crrDiscriminant 1 eta n =
      eta ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) + 3 * (n : ℝ) ^ 2 := by
  rw [crrDiscriminant_def]; ring

/-- Positivity of `crrDiscriminant lam eta n` for `0 < lam` and `2 ≤ n`. -/
theorem crrDiscriminant_pos {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    0 < crrDiscriminant lam eta n := by
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdecomp : crrDiscriminant lam eta n =
      eta ^ 2 * ((n : ℝ) ^ 2 + 2 * lam * (n : ℝ) + 4 * lam) +
        lam * (lam * ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 8 + 2 * lam * (n : ℝ) + 4 * lam) +
          2 * (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by rw [crrDiscriminant_def]; ring
  rw [hdecomp]
  have h1 : 0 ≤ eta ^ 2 * ((n : ℝ) ^ 2 + 2 * lam * (n : ℝ) + 4 * lam) := by positivity
  have h2 : 0 < (n : ℝ) ^ 2 + 4 * (n : ℝ) - 8 + 2 * lam * (n : ℝ) + 4 * lam := by nlinarith
  have h3 : 0 ≤ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by nlinarith
  have h4 := mul_pos hlam (by linarith [mul_pos hlam h2] :
    0 < lam * ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 8 + 2 * lam * (n : ℝ) + 4 * lam) +
      2 * (((n : ℝ) - 1) * ((n : ℝ) - 2)))
  linarith

/-- Lower extreme bound $x_1$ for the zeros of $\mathcal{P}_n(\lambda + i\eta; x)$ ($n \ge 4$). -/
def crrLowerBound (lam eta : ℝ) (n : ℕ) : ℝ :=
  (eta * ((n : ℝ) ^ 2 + 2 * lam + (n : ℝ) * (lam - 1)) -
      ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n)) /
    (lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam))

/-- Definitional unfolding of `crrLowerBound`. -/
theorem crrLowerBound_def (lam eta : ℝ) (n : ℕ) :
    crrLowerBound lam eta n =
      (eta * ((n : ℝ) ^ 2 + 2 * lam + (n : ℝ) * (lam - 1)) -
          ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n)) /
        (lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam)) := by rfl

/-- Upper extreme bound $x_2$ for the zeros of $\mathcal{P}_n(\lambda + i\eta; x)$ ($n \ge 4$). -/
def crrUpperBound (lam eta : ℝ) (n : ℕ) : ℝ :=
  (eta * ((n : ℝ) ^ 2 + 2 * lam + (n : ℝ) * (lam - 1)) +
      ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n)) /
    (lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam))

/-- Definitional unfolding of `crrUpperBound`. -/
theorem crrUpperBound_def (lam eta : ℝ) (n : ℕ) :
    crrUpperBound lam eta n =
      (eta * ((n : ℝ) ^ 2 + 2 * lam + (n : ℝ) * (lam - 1)) +
          ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n)) /
        (lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam)) := by rfl

/-- Specialization of `crrLowerBound` at `lam = 1`. -/
theorem crrLowerBound_one (eta : ℝ) (n : ℕ) :
    crrLowerBound 1 eta n =
      (eta * ((n : ℝ) ^ 2 + 2) -
          ((n : ℝ) - 1) * Real.sqrt (eta ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) +
            3 * (n : ℝ) ^ 2)) / (3 * (n : ℝ)) := by
  rw [crrLowerBound_def, crrDiscriminant_one]; ring_nf

/-- Specialization of `crrUpperBound` at `lam = 1`. -/
theorem crrUpperBound_one (eta : ℝ) (n : ℕ) :
    crrUpperBound 1 eta n =
      (eta * ((n : ℝ) ^ 2 + 2) +
          ((n : ℝ) - 1) * Real.sqrt (eta ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) +
            3 * (n : ℝ) ^ 2)) / (3 * (n : ℝ)) := by
  rw [crrUpperBound_def, crrDiscriminant_one]; ring_nf

/-- Strict ordering `crrLowerBound lam eta n < crrUpperBound lam eta n` for `0 < lam`, `2 ≤ n`. -/
theorem crrLowerBound_lt_crrUpperBound {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ}
    (hn : 2 ≤ n) : crrLowerBound lam eta n < crrUpperBound lam eta n := by
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam) := mul_pos hlam (by nlinarith)
  have hsqrt : 0 < ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr (crrDiscriminant_pos hlam eta hn))
  rw [crrLowerBound_def, crrUpperBound_def, div_lt_div_iff_of_pos_right hden]; linarith

private lemma crrPoly_ode_diff_poly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (X ^ 2 + 1) * derivative (derivative (derivative (crrPoly lam eta n))) -
      2 * (C ((n : ℝ) + lam - 2) * X - C eta) * derivative (derivative (crrPoly lam eta n)) +
      C (((n : ℝ) - 2) * ((n : ℝ) + lam - 1) + (n : ℝ) * lam) *
        derivative (crrPoly lam eta n) = 0 := by
  set P := crrPoly lam eta n
  have hode := congrArg Polynomial.derivative (crrPoly_ode_poly hlam eta n)
  have hd_alg :
      derivative ((X ^ 2 + 1) * derivative (derivative P) -
          2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative P +
          C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * P) =
        (X ^ 2 + 1) * derivative (derivative (derivative P)) -
          2 * (C ((n : ℝ) + lam - 2) * X - C eta) * derivative (derivative P) +
          C (((n : ℝ) - 2) * ((n : ℝ) + lam - 1) + (n : ℝ) * lam) * derivative P := by
    apply Polynomial.funext; intro z
    simp only [show (2 : ℝ[X]) = C 2 from rfl, derivative_add, derivative_sub, derivative_mul,
      derivative_X_pow, derivative_C, derivative_X, derivative_one, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C, eval_one, eval_zero]
    ring
  rwa [hd_alg, derivative_zero] at hode

private lemma crrZero_mem_Ioo_bounds_of_eval {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ}
    (hn : 4 ≤ n) {ζ : ℝ} (hζ : (crrPoly lam eta n).eval ζ = 0) :
    crrLowerBound lam eta n < ζ ∧ ζ < crrUpperBound lam eta n := by
  have h2 := crrPoly_ode hlam eta n ζ
  rw [hζ, mul_zero, add_zero, sub_eq_zero] at h2
  have h3 := congrArg (Polynomial.eval ζ) (crrPoly_ode_diff_poly hlam eta n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
    eval_zero] at h3
  set P := crrPoly lam eta n
  set y1 := P.derivative.eval ζ
  set y2 := P.derivative.derivative.eval ζ
  set y3 := P.derivative.derivative.derivative.eval ζ
  set D := lam * (2 * ((n : ℝ) - 1) + ((n : ℝ) + 2) * lam)
  set B := eta * ((n : ℝ) ^ 2 + 2 * lam + (n : ℝ) * (lam - 1))
  set Qζ := -D * ζ ^ 2 + 2 * B * ζ + ((n : ℝ) ^ 3 + 2 * (lam - 2) * (n : ℝ) ^ 2 -
    (eta ^ 2 + 4 * lam - 5) * (n : ℝ) - 2 * (eta ^ 2 - lam + 1))
  have hdn_pos := crrPoly_dimitrovNikolov_strict_ineq hlam eta hn hζ
  have hq_eq : (ζ ^ 2 + 1) ^ 2 * (3 * ((n : ℝ) - 2) * y2 ^ 2 - 4 * ((n : ℝ) - 1) * y1 * y3) =
      4 * y1 ^ 2 * Qζ := by
    have hmul : (ζ ^ 2 + 1) ^ 2 * (3 * ((n : ℝ) - 2) * y2 ^ 2 - 4 * ((n : ℝ) - 1) * y1 * y3) =
        3 * ((n : ℝ) - 2) * ((ζ ^ 2 + 1) * y2) ^ 2 -
          4 * ((n : ℝ) - 1) * y1 * (2 * (((n : ℝ) + lam - 2) * ζ - eta) * ((ζ ^ 2 + 1) * y2) -
            (((n : ℝ) - 2) * ((n : ℝ) + lam - 1) + (n : ℝ) * lam) * (ζ ^ 2 + 1) * y1) := by
      linear_combination -4 * ((n : ℝ) - 1) * (ζ ^ 2 + 1) * y1 * h3
    rw [hmul, h2]; dsimp only [Qζ, D, B]; ring
  have hQ_pos : 0 < Qζ := pos_of_mul_pos_right
    (by rw [← hq_eq]; exact mul_pos (pow_pos (by positivity) 2) hdn_pos) (by positivity)
  have hn_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hD_pos : 0 < D := mul_pos hlam (by nlinarith)
  have hcomp : D * Qζ = ((n : ℝ) - 1) ^ 2 * crrDiscriminant lam eta n - (D * ζ - B) ^ 2 := by
    dsimp only [Qζ, D, B]; rw [crrDiscriminant_def]; ring
  set R := ((n : ℝ) - 1) * Real.sqrt (crrDiscriminant lam eta n)
  have hΔ_pos := crrDiscriminant_pos hlam eta (n := n) (by omega)
  have hpos : 0 < R ^ 2 - (D * ζ - B) ^ 2 := by
    have hR_sq : R ^ 2 = ((n : ℝ) - 1) ^ 2 * crrDiscriminant lam eta n := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt hΔ_pos.le]
    rw [hR_sq, ← hcomp]; exact mul_pos hD_pos hQ_pos
  have hR_pos : 0 < R := mul_pos (by linarith) (Real.sqrt_pos.mpr hΔ_pos)
  have hsub := abs_lt.mp ((sq_lt_sq.mp (sub_pos.mp hpos)).trans_eq (abs_of_pos hR_pos))
  rw [crrLowerBound_def, crrUpperBound_def, div_lt_iff₀ hD_pos, lt_div_iff₀ hD_pos]
  dsimp only [D, B, R] at hsub ⊢; exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

/-- Lower bound of Theorem 3.1 for any zero $\zeta$ of $\mathcal{P}_n(b; x)$ ($n \ge 4$). -/
theorem crrLowerBound_lt_of_eval_crrPoly_eq_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : (crrPoly lam eta n).eval ζ = 0) :
    crrLowerBound lam eta n < ζ := (crrZero_mem_Ioo_bounds_of_eval hlam eta hn hζ).1

/-- Upper bound of Theorem 3.1 for any zero $\zeta$ of $\mathcal{P}_n(b; x)$ ($n \ge 4$). -/
theorem lt_crrUpperBound_of_eval_crrPoly_eq_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : (crrPoly lam eta n).eval ζ = 0) :
    ζ < crrUpperBound lam eta n := (crrZero_mem_Ioo_bounds_of_eval hlam eta hn hζ).2

/-- Every `crrZero lam eta n j` exceeds `crrLowerBound lam eta n` for `n ≥ 4`. -/
theorem crrLowerBound_lt_crrZero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (j : Fin n) : crrLowerBound lam eta n < crrZero lam eta n j :=
  crrLowerBound_lt_of_eval_crrPoly_eq_zero hlam eta hn (eval_crrZero hlam eta n j)

/-- Every `crrZero lam eta n j` is strictly below `crrUpperBound lam eta n` for `n ≥ 4`. -/
theorem crrZero_lt_crrUpperBound {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (j : Fin n) : crrZero lam eta n j < crrUpperBound lam eta n :=
  lt_crrUpperBound_of_eval_crrPoly_eq_zero hlam eta hn (eval_crrZero hlam eta n j)

/-- Lower bound for the smallest zero $x_{n,1}^{(\eta,\lambda)}$ (Theorem 3.1). -/
theorem crrZero_min_gt {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    crrLowerBound lam eta n < crrZero lam eta n ⟨0, by omega⟩ :=
  crrLowerBound_lt_crrZero hlam eta hn ⟨0, by omega⟩

/-- Upper bound for the largest zero $x_{n,n}^{(\eta,\lambda)}$ (Theorem 3.1). -/
theorem crrZero_max_lt {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    crrZero lam eta n ⟨n - 1, by omega⟩ < crrUpperBound lam eta n :=
  crrZero_lt_crrUpperBound hlam eta hn ⟨n - 1, by omega⟩

/-- **Theorem 3.1**: for $\lambda > 0$, $\eta \in \mathbb{R}$, and
$n \ge 4$, `crrLowerBound < x_{n,1} < x_{n,n} < crrUpperBound`. -/
theorem crrZero_bounds {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    crrLowerBound lam eta n < crrZero lam eta n ⟨0, by omega⟩ ∧
      crrZero lam eta n ⟨0, by omega⟩ < crrZero lam eta n ⟨n - 1, by omega⟩ ∧
      crrZero lam eta n ⟨n - 1, by omega⟩ < crrUpperBound lam eta n :=
  ⟨crrZero_min_gt hlam eta hn,
    strictMono_crrZero hlam eta n (Fin.mk_lt_mk.mpr (by omega)), crrZero_max_lt hlam eta hn⟩

end ExtremeBounds

/-! ### 2. Theorem 3.2: Convexity and Concavity of CRR Zeros -/

section ConvexityOfZeros

/-- Critical ratio $\mathfrak{M}_n = \eta(n + \lambda) / (\lambda(\lambda - 1))$ of
Theorem 3.2. -/
def crrCritRatio (lam eta : ℝ) (n : ℕ) : ℝ :=
  eta * ((n : ℝ) + lam) / (lam * (lam - 1))

/-- Definitional unfolding of `crrCritRatio`. -/
theorem crrCritRatio_def (lam eta : ℝ) (n : ℕ) :
    crrCritRatio lam eta n = eta * ((n : ℝ) + lam) / (lam * (lam - 1)) := by rfl

private lemma tan_lt_tan_of_mem_Ioo {a b : ℝ}
    (ha : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hab : a < b) :
    Real.tan a < Real.tan b := by
  by_contra hle; push Not at hle
  have h1 := Real.arctan_strictMono.monotone hle
  rw [Real.arctan_tan hb.1 hb.2, Real.arctan_tan ha.1 ha.2] at h1
  exact absurd hab (not_lt.mpr h1)

private lemma tan_gt_of_mem_Ioo_arctan {M θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.arctan M) (Real.pi / 2)) : M < Real.tan θ := by
  simpa only [Real.tan_arctan] using tan_lt_tan_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan M, Real.arctan_lt_pi_div_two M⟩
    ⟨(Real.neg_pi_div_two_lt_arctan M).trans hθ.1, hθ.2⟩ hθ.1

private lemma tan_lt_of_mem_Ioo_arctan {M θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.arctan M)) : Real.tan θ < M := by
  simpa only [Real.tan_arctan] using tan_lt_tan_of_mem_Ioo
    ⟨hθ.1, hθ.2.trans (Real.arctan_lt_pi_div_two M)⟩
    ⟨Real.neg_pi_div_two_lt_arctan M, Real.arctan_lt_pi_div_two M⟩ hθ.2

private lemma tan_neg_of_mem_Ioo_neg {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) 0) : Real.tan θ < 0 :=
  tan_lt_of_mem_Ioo_arctan (M := 0) (by simpa only [Real.arctan_zero] using hθ)

private lemma tan_pos_of_mem_Ioo_pos {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.tan θ :=
  tan_gt_of_mem_Ioo_arctan (M := 0) (by simpa only [Real.arctan_zero] using hθ)

private lemma potentialDerivFactor_eq {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (eta : ℝ)
    (n : ℕ) (θ : ℝ) :
    eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ =
      lam * (lam - 1) * (crrCritRatio lam eta n - Real.tan θ) := by
  rw [crrCritRatio_def]; field_simp [hlam0, sub_ne_zero.mpr hlam1]

private lemma isSturmLiouvilleSolOn_crrSturmSol_Ioo {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    {r s : ℝ} (hr : -(Real.pi / 2) ≤ r) (hs : s ≤ Real.pi / 2) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (crrSturmPotential lam eta n)
      (crrSturmSol lam eta n) (deriv (crrSturmSol lam eta n)) (Set.Ioo r s) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro θ hθ
  have hθ_ioo := Set.Ioo_subset_Ioo hr hs hθ
  exact ⟨zero_lt_one, by simpa only [div_one] using
    (hasDerivAt_crrSturmSol lam eta n hθ_ioo).differentiableAt.hasDerivAt.hasDerivWithinAt,
    by simpa only [neg_mul] using
      (hasDerivAt_deriv_crrSturmSol hlam eta n hθ_ioo).hasDerivWithinAt⟩

private lemma hasDerivAt_tan_sq_add_one {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt Real.tan (Real.tan θ ^ 2 + 1) θ := by
  refine (Real.hasDerivAt_tan_of_mem_Ioo hθ).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]; field_simp [(Real.cos_pos_of_mem_Ioo hθ).ne']
  exact (Real.sin_sq_add_cos_sq θ).symm

private lemma hasDerivAt_crrSturmPotential (lam eta : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (crrSturmPotential lam eta n)
      (2 * (Real.tan θ ^ 2 + 1) * (eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ)) θ := by
  have htan := hasDerivAt_tan_sq_add_one hθ
  have hpow : HasDerivAt (fun t ↦ Real.tan t ^ 2) (2 * Real.tan θ * (Real.tan θ ^ 2 + 1)) θ :=
    (htan.fun_pow 2).congr_deriv (by simp)
  have hf := (((hpow.const_mul (lam * (1 - lam))).fun_add
      (htan.const_mul (2 * eta * ((n : ℝ) + lam)))).fun_add
    (hasDerivAt_const θ ((n : ℝ) ^ 2 + 2 * (n : ℝ) * lam + lam - eta ^ 2)))
  exact (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    rw [crrSturmPotential_def]; ring)).congr_deriv (by ring)

private lemma crrSturmSol_eq_zero_at_theta {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (j : Fin n) : crrSturmSol lam eta n (crrThetaZero lam eta n j) = 0 :=
  (crrSturmSol_eq_zero_iff hlam eta n
    ⟨neg_pi_div_two_lt_crrThetaZero _ _ _ _, crrThetaZero_lt_pi_div_two _ _ _ _⟩).mpr ⟨j, rfl⟩

private lemma crrSturmSol_ne_zero_between {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (k : ℕ) (hk : k + 1 < n) :
    ∀ t ∈ Set.Ioo (crrThetaZero lam eta n ⟨k, by omega⟩) (crrThetaZero lam eta n ⟨k + 1, hk⟩),
      crrSturmSol lam eta n t ≠ 0 := by
  intro t ht hzero
  have ht_ioo : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(neg_pi_div_two_lt_crrThetaZero lam eta n ⟨k, by omega⟩).trans ht.1,
      ht.2.trans (crrThetaZero_lt_pi_div_two lam eta n ⟨k + 1, hk⟩)⟩
  obtain ⟨j, rfl⟩ := (crrSturmSol_eq_zero_iff hlam eta n ht_ioo).mp hzero
  have h1 : k < j.val :=
    Fin.lt_def.mp ((strictMono_crrThetaZero hlam eta n).lt_iff_lt.mp ht.1)
  have h2 : j.val < k + 1 :=
    Fin.lt_def.mp ((strictMono_crrThetaZero hlam eta n).lt_iff_lt.mp ht.2)
  omega

private lemma crrSturmSol_ne_zero_prev {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    ∀ t ∈ Set.Ioo (crrThetaZero lam eta n ⟨k - 1, by omega⟩)
        (crrThetaZero lam eta n ⟨k, by omega⟩),
      crrSturmSol lam eta n t ≠ 0 := by
  have heq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
    ext; exact Nat.sub_add_cancel hk1
  simpa only [heq] using crrSturmSol_ne_zero_between hlam eta n (k - 1) (by omega)

private lemma crrThetaZero_spacing_dec_of_potential_pos {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} {r s : ℝ} (hr : -(Real.pi / 2) ≤ r) (hs : s ≤ Real.pi / 2)
    (hpos : ∀ θ ∈ Set.Ioo r s, 0 < eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hra : r < crrThetaZero lam eta n ⟨k - 1, by omega⟩)
    (hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < s) :
    crrThetaZero lam eta n ⟨k + 1, hkn⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ <
      crrThetaZero lam eta n ⟨k, by omega⟩ - crrThetaZero lam eta n ⟨k - 1, by omega⟩ := by
  have hm : StrictMonoOn (crrSturmPotential lam eta n) (Set.Ioo r s) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo r s)
      ((continuousOn_crrSturmPotential lam eta n).mono (Set.Ioo_subset_Ioo hr hs))
      (fun θ hθ ↦ (hasDerivAt_crrSturmPotential lam eta n
        (Set.Ioo_subset_Ioo hr hs (by rwa [interior_Ioo] at hθ))).hasDerivWithinAt)
      (fun θ hθ ↦ mul_pos (mul_pos zero_lt_two (by positivity))
        (hpos θ (by rwa [interior_Ioo] at hθ)))
  exact convexity_triple_strictMono hra
    (strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega)))
    (strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega))) hcs
    ((continuousOn_crrSturmPotential lam eta n).mono (Set.Ioo_subset_Ioo hr hs)) hm
    (isSturmLiouvilleSolOn_crrSturmSol_Ioo hlam eta n hr hs)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k - 1, by omega⟩)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k, by omega⟩)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k + 1, hkn⟩)
    (crrSturmSol_ne_zero_prev hlam eta hk1 hkn) (crrSturmSol_ne_zero_between hlam eta n k hkn)

private lemma crrThetaZero_spacing_inc_of_potential_neg {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} {r s : ℝ} (hr : -(Real.pi / 2) ≤ r) (hs : s ≤ Real.pi / 2)
    (hneg : ∀ θ ∈ Set.Ioo r s, eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ < 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hra : r < crrThetaZero lam eta n ⟨k - 1, by omega⟩)
    (hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < s) :
    crrThetaZero lam eta n ⟨k, by omega⟩ - crrThetaZero lam eta n ⟨k - 1, by omega⟩ <
      crrThetaZero lam eta n ⟨k + 1, hkn⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ := by
  have ha : StrictAntiOn (crrSturmPotential lam eta n) (Set.Ioo r s) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo r s)
      ((continuousOn_crrSturmPotential lam eta n).mono (Set.Ioo_subset_Ioo hr hs))
      (fun θ hθ ↦ (hasDerivAt_crrSturmPotential lam eta n
        (Set.Ioo_subset_Ioo hr hs (by rwa [interior_Ioo] at hθ))).hasDerivWithinAt)
      (fun θ hθ ↦ mul_neg_of_pos_of_neg (mul_pos zero_lt_two (by positivity))
        (hneg θ (by rwa [interior_Ioo] at hθ)))
  exact convexity_triple_strictAnti hra
    (strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega)))
    (strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega))) hcs
    ((continuousOn_crrSturmPotential lam eta n).mono (Set.Ioo_subset_Ioo hr hs)) ha
    (isSturmLiouvilleSolOn_crrSturmSol_Ioo hlam eta n hr hs)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k - 1, by omega⟩)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k, by omega⟩)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k + 1, hkn⟩)
    (crrSturmSol_ne_zero_prev hlam eta hk1 hkn) (crrSturmSol_ne_zero_between hlam eta n k hkn)

private lemma tan_mvt_Ioo {a b : ℝ} (ha : -(Real.pi / 2) < a) (hab : a < b)
    (hb : b < Real.pi / 2) :
    ∃ ξ ∈ Set.Ioo a b, Real.tan b - Real.tan a = (Real.tan ξ ^ 2 + 1) * (b - a) := by
  have hcont : ContinuousOn Real.tan (Set.Icc a b) :=
    (ContinuousOn.div (s := Set.Icc a b) Real.continuous_sin.continuousOn
      Real.continuous_cos.continuousOn
      fun t ht ↦ (Real.cos_pos_of_mem_Ioo ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩).ne').congr
      fun t _ ↦ Real.tan_eq_sin_div_cos t
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.tan _ hab hcont
    fun t ht ↦ hasDerivAt_tan_sq_add_one ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope; exact ⟨ξ, hξ, by linarith⟩

private lemma crrZero_concave_of_potential_pos {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ}
    {r s : ℝ} (hr : -(Real.pi / 2) ≤ r) (hs : s ≤ Real.pi / 2)
    (hpos : ∀ θ ∈ Set.Ioo r s, 0 < eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hra : r < crrThetaZero lam eta n ⟨k - 1, by omega⟩)
    (hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < s)
    (hneg : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < 0) :
    crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ <
      crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ := by
  have ha := neg_pi_div_two_lt_crrThetaZero lam eta n ⟨k - 1, by omega⟩
  have hab := strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k - 1, by omega⟩ : Fin n) < ⟨k, by omega⟩)
  have hbc := strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hkn⟩)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨ξ1, hξ1, h1⟩ := tan_mvt_Ioo ha hab (hbc.trans (hneg.trans hpi2))
  obtain ⟨ξ2, hξ2, h2⟩ := tan_mvt_Ioo (ha.trans hab) hbc (hneg.trans hpi2)
  have h1_ioo : ξ1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨ha.trans hξ1.1, hξ1.2.trans (hbc.trans (hneg.trans hpi2))⟩
  have h2_ioo : ξ2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨ha.trans (hab.trans hξ2.1), hξ2.2.trans (hneg.trans hpi2)⟩
  have ht1 := tan_lt_tan_of_mem_Ioo h1_ioo h2_ioo (hξ1.2.trans hξ2.1)
  have ht2 := tan_neg_of_mem_Ioo_neg ⟨h2_ioo.1, hξ2.2.trans hneg⟩
  have hsp := crrThetaZero_spacing_dec_of_potential_pos hlam eta hr hs hpos hk1 hkn hra hcs
  simp only [← tan_crrThetaZero] at h1 h2 ⊢
  rw [h1, h2]
  exact (mul_lt_mul_of_pos_left hsp (by positivity : 0 < Real.tan ξ2 ^ 2 + 1)).trans
    (mul_lt_mul_of_pos_right (by nlinarith) (sub_pos.mpr hab))

private lemma crrZero_convex_of_potential_neg {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) {n : ℕ}
    {r s : ℝ} (hr : -(Real.pi / 2) ≤ r) (hs : s ≤ Real.pi / 2)
    (hneg : ∀ θ ∈ Set.Ioo r s, eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ < 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hra : r < crrThetaZero lam eta n ⟨k - 1, by omega⟩)
    (hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < s)
    (hpos : 0 < crrThetaZero lam eta n ⟨k - 1, by omega⟩) :
    crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ <
      crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ := by
  have hab := strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k - 1, by omega⟩ : Fin n) < ⟨k, by omega⟩)
  have hbc := strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hkn⟩)
  have hc := crrThetaZero_lt_pi_div_two lam eta n ⟨k + 1, hkn⟩
  have hpi2 : -(Real.pi / 2) < (0 : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨ξ1, hξ1, h1⟩ := tan_mvt_Ioo (hpi2.trans hpos) hab (hbc.trans hc)
  obtain ⟨ξ2, hξ2, h2⟩ := tan_mvt_Ioo (hpi2.trans (hpos.trans hab)) hbc hc
  have h1_ioo : ξ1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hpi2.trans (hpos.trans hξ1.1), hξ1.2.trans (hbc.trans hc)⟩
  have h2_ioo : ξ2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hpi2.trans (hpos.trans (hab.trans hξ2.1)), hξ2.2.trans hc⟩
  have ht1 := tan_pos_of_mem_Ioo_pos ⟨hpos.trans hξ1.1, h1_ioo.2⟩
  have ht2 := tan_lt_tan_of_mem_Ioo h1_ioo h2_ioo (hξ1.2.trans hξ2.1)
  have hsp := crrThetaZero_spacing_inc_of_potential_neg hlam eta hr hs hneg hk1 hkn hra hcs
  simp only [← tan_crrThetaZero] at h1 h2 ⊢
  rw [h1, h2]
  exact (mul_lt_mul_of_pos_right (by nlinarith) (sub_pos.mpr hab)).trans
    (mul_lt_mul_of_pos_left hsp (by positivity : 0 < Real.tan ξ2 ^ 2 + 1))

private lemma crrZero_concave_neg_of_one_le_eta_nonneg {lam eta : ℝ} (hlam : 1 ≤ lam)
    (heta : 0 ≤ eta) (hne : 1 < lam ∨ 0 < eta) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hneg : crrZero lam eta n ⟨k + 1, hkn⟩ < 0) :
    crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ <
      crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ := by
  have hlam0 : 0 < lam := by linarith
  have hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < 0 := by
    simpa only [crrThetaZero_def, Real.arctan_zero] using Real.arctan_strictMono hneg
  refine crrZero_concave_of_potential_pos hlam0 eta le_rfl (by positivity) (fun θ hθ ↦ ?_)
    hk1 hkn (neg_pi_div_two_lt_crrThetaZero _ _ _ _) hcs hcs
  have htan := tan_neg_of_mem_Ioo_neg hθ
  have hn : (0 : ℝ) < (n : ℝ) + lam := by positivity
  rcases hne with hlt | heta_pos
  · nlinarith [mul_pos hlam0 (sub_pos.mpr hlt), mul_nonneg heta hn.le]
  · nlinarith [mul_nonneg hlam0.le (sub_nonneg.mpr hlam), mul_pos heta_pos hn]

private lemma crrZero_convex_pos_of_one_le_eta_nonpos {lam eta : ℝ} (hlam : 1 ≤ lam)
    (heta : eta ≤ 0) (hne : 1 < lam ∨ eta < 0) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hpos : 0 < crrZero lam eta n ⟨k - 1, by omega⟩) :
    crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ <
      crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ := by
  have hlam0 : 0 < lam := by linarith
  have hra : 0 < crrThetaZero lam eta n ⟨k - 1, by omega⟩ := by
    simpa only [crrThetaZero_def, Real.arctan_zero] using Real.arctan_strictMono hpos
  refine crrZero_convex_of_potential_neg hlam0 eta (by linarith [Real.pi_pos]) le_rfl
    (fun θ hθ ↦ ?_) hk1 hkn hra (crrThetaZero_lt_pi_div_two _ _ _ _) hra
  have htan := tan_pos_of_mem_Ioo_pos hθ
  have hn : (0 : ℝ) < (n : ℝ) + lam := by positivity
  rcases hne with hlt | heta_neg
  · nlinarith [mul_pos hlam0 (sub_pos.mpr hlt), mul_nonpos_of_nonpos_of_nonneg heta hn.le]
  · nlinarith [mul_nonneg hlam0.le (sub_nonneg.mpr hlam), mul_neg_of_neg_of_pos heta_neg hn]

private lemma consecutive_roots_comp_shift_eq_crrZero {lam : ℝ} (hlam : 0 < lam) (eta M : ℝ)
    (n : ℕ) {u₀ u₁ u₂ : ℝ} (h01 : u₀ < u₁) (h12 : u₁ < u₂)
    (hu₀ : ((crrPoly lam eta n).comp (X + C M)).eval u₀ = 0)
    (hu₁ : ((crrPoly lam eta n).comp (X + C M)).eval u₁ = 0)
    (hu₂ : ((crrPoly lam eta n).comp (X + C M)).eval u₂ = 0)
    (hno01 : ∀ t ∈ Set.Ioo u₀ u₁, ((crrPoly lam eta n).comp (X + C M)).eval t ≠ 0)
    (hno12 : ∀ t ∈ Set.Ioo u₁ u₂, ((crrPoly lam eta n).comp (X + C M)).eval t ≠ 0) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n),
      u₀ + M = crrZero lam eta n ⟨k - 1, by omega⟩ ∧
      u₁ + M = crrZero lam eta n ⟨k, by omega⟩ ∧
      u₂ + M = crrZero lam eta n ⟨k + 1, hkn⟩ := by
  have hne := crrPoly_ne_zero hlam eta n
  obtain ⟨j₀, hj₀⟩ := (mem_roots_crrPoly_iff_exists_crrZero hlam eta).mp
    ((mem_roots hne).mpr (by simpa [eval_comp] using hu₀))
  obtain ⟨j₁, hj₁⟩ := (mem_roots_crrPoly_iff_exists_crrZero hlam eta).mp
    ((mem_roots hne).mpr (by simpa [eval_comp] using hu₁))
  obtain ⟨j₂, hj₂⟩ := (mem_roots_crrPoly_iff_exists_crrZero hlam eta).mp
    ((mem_roots hne).mpr (by simpa [eval_comp] using hu₂))
  have hj01 : j₀ < j₁ := (strictMono_crrZero hlam eta n).lt_iff_lt.mp (by linarith)
  have hj12 : j₁ < j₂ := (strictMono_crrZero hlam eta n).lt_iff_lt.mp (by linarith)
  have hgap : ∀ a b : Fin n, a < b →
      (∀ t ∈ Set.Ioo (crrZero lam eta n a - M) (crrZero lam eta n b - M),
        ((crrPoly lam eta n).comp (X + C M)).eval t ≠ 0) → b.val = a.val + 1 := by
    intro a b hab hno; by_contra hne_s
    have hlt : a.val + 1 < b.val := by have := Fin.lt_def.mp hab; omega
    let jmid : Fin n := ⟨a.val + 1, by omega⟩
    have hm1 := strictMono_crrZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) : a < jmid)
    have hm2 := strictMono_crrZero hlam eta n (Fin.mk_lt_mk.mpr hlt : jmid < b)
    exact hno (crrZero lam eta n jmid - M) ⟨by linarith, by linarith⟩ (by
      simp only [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_crrZero hlam eta n])
  have hstep01 := hgap j₀ j₁ hj01 (by simpa only [hj₀, hj₁, add_sub_cancel_right] using hno01)
  have hstep12 := hgap j₁ j₂ hj12 (by simpa only [hj₁, hj₂, add_sub_cancel_right] using hno12)
  have h0 : (⟨j₁.val - 1, by omega⟩ : Fin n) = j₀ := Fin.ext (by dsimp only; omega)
  have h2 : (⟨j₁.val + 1, by omega⟩ : Fin n) = j₂ := Fin.ext (by dsimp only; omega)
  exact ⟨j₁.val, by omega, by omega, by rw [h0, hj₀], by rw [hj₁], by rw [h2, hj₂]⟩

/-- **Theorem 3.2 (I, negative zeros)**: for $\lambda > 1$ and $\eta = 0$, negative zeros of
$\mathcal{P}_n(\lambda; x)$ are strictly concave. -/
theorem crrZero_concave_neg_of_one_lt_eta_zero {lam : ℝ} (hlam : 1 < lam) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hneg : crrZero lam 0 n ⟨k + 1, hkn⟩ < 0) :
    crrZero lam 0 n ⟨k + 1, hkn⟩ - crrZero lam 0 n ⟨k, by omega⟩ <
      crrZero lam 0 n ⟨k, by omega⟩ - crrZero lam 0 n ⟨k - 1, by omega⟩ :=
  crrZero_concave_neg_of_one_le_eta_nonneg hlam.le le_rfl (Or.inl hlam) hk1 hkn hneg

/-- **Theorem 3.2 (I, positive zeros)**: for $\lambda > 1$ and $\eta = 0$, positive zeros of
$\mathcal{P}_n(\lambda; x)$ are strictly convex. -/
theorem crrZero_convex_pos_of_one_lt_eta_zero {lam : ℝ} (hlam : 1 < lam) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hpos : 0 < crrZero lam 0 n ⟨k - 1, by omega⟩) :
    crrZero lam 0 n ⟨k, by omega⟩ - crrZero lam 0 n ⟨k - 1, by omega⟩ <
      crrZero lam 0 n ⟨k + 1, hkn⟩ - crrZero lam 0 n ⟨k, by omega⟩ :=
  crrZero_convex_pos_of_one_le_eta_nonpos hlam.le le_rfl (Or.inl hlam) hk1 hkn hpos

/-- **Theorem 3.2 (II, negative zeros)**: for $\lambda > 1$ and $\eta > 0$, negative zeros of
$\mathcal{P}_n(b; x)$ are strictly concave. -/
theorem crrZero_concave_neg_of_one_lt_eta_pos {lam eta : ℝ} (hlam : 1 < lam) (heta : 0 < eta)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hneg : crrZero lam eta n ⟨k + 1, hkn⟩ < 0) :
    crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ <
      crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ :=
  crrZero_concave_neg_of_one_le_eta_nonneg hlam.le heta.le (Or.inl hlam) hk1 hkn hneg

/-- **Theorem 3.2 (II, zeros $> \mathfrak{M}_n$)**: for $\lambda > 1$ and $\eta > 0$, zeros of
$\mathcal{P}_n(b; x)$ in $(\mathfrak{M}_n, \infty)$ are strictly convex. -/
theorem crrZero_convex_gt_crit_of_one_lt_eta_pos {lam eta : ℝ} (hlam : 1 < lam) (heta : 0 < eta)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hgt : crrCritRatio lam eta n < crrZero lam eta n ⟨k - 1, by omega⟩) :
    crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ <
      crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ := by
  have hlam0 : 0 < lam := by linarith
  set M := crrCritRatio lam eta n
  have hM_pos : 0 < M := by dsimp only [M]; rw [crrCritRatio_def]; positivity
  have hθc_pos : 0 < Real.arctan M := by
    simpa only [Real.arctan_zero] using Real.arctan_strictMono hM_pos
  have hra : Real.arctan M < crrThetaZero lam eta n ⟨k - 1, by omega⟩ := by
    rw [crrThetaZero_def]; exact Real.arctan_strictMono hgt
  refine crrZero_convex_of_potential_neg hlam0 eta (Real.neg_pi_div_two_lt_arctan M).le le_rfl
    (fun θ hθ ↦ ?_) hk1 hkn hra (crrThetaZero_lt_pi_div_two _ _ _ _) (hθc_pos.trans hra)
  rw [potentialDerivFactor_eq hlam0.ne' hlam.ne']
  exact mul_neg_of_pos_of_neg (mul_pos hlam0 (sub_pos.mpr hlam))
    (sub_neg.mpr (tan_gt_of_mem_Ioo_arctan hθ))

/-- **Theorem 3.2 (II, shifted polynomial form)**: for $\lambda > 1$ and $\eta > 0$, positive
consecutive zeros of $\mathcal{P}_n(b; x + \mathfrak{M}_n)$ are strictly convex. -/
theorem crrPoly_shift_convex_pos_of_one_lt_eta_pos {lam eta : ℝ} (hlam : 1 < lam) (heta : 0 < eta)
    (n : ℕ) {u₀ u₁ u₂ : ℝ} (hu₀_pos : 0 < u₀) (h01 : u₀ < u₁) (h12 : u₁ < u₂)
    (hu₀ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₀ = 0)
    (hu₁ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₁ = 0)
    (hu₂ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₂ = 0)
    (hno01 : ∀ t ∈ Set.Ioo u₀ u₁,
      ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval t ≠ 0)
    (hno12 : ∀ t ∈ Set.Ioo u₁ u₂,
      ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval t ≠ 0) :
    u₁ - u₀ < u₂ - u₁ := by
  obtain ⟨k, hk1, hkn, hx0, hx1, hx2⟩ := consecutive_roots_comp_shift_eq_crrZero (by linarith) eta
    (crrCritRatio lam eta n) n h01 h12 hu₀ hu₁ hu₂ hno01 hno12
  have hc := crrZero_convex_gt_crit_of_one_lt_eta_pos hlam heta hk1 hkn (by linarith)
  linarith

/-- **Theorem 3.2 (III, zeros $< \mathfrak{M}_n$)**: for $\lambda > 1$ and $\eta < 0$, zeros of
$\mathcal{P}_n(b; x)$ in $(-\infty, \mathfrak{M}_n)$ are strictly concave. -/
theorem crrZero_concave_lt_crit_of_one_lt_eta_neg {lam eta : ℝ} (hlam : 1 < lam) (heta : eta < 0)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hlt : crrZero lam eta n ⟨k + 1, hkn⟩ < crrCritRatio lam eta n) :
    crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ <
      crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ := by
  have hlam0 : 0 < lam := by linarith
  set M := crrCritRatio lam eta n
  have hM_neg : M < 0 := by
    dsimp only [M]; rw [crrCritRatio_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos heta (by positivity))
      (mul_pos hlam0 (sub_pos.mpr hlam))
  have hθc_neg : Real.arctan M < 0 := by
    simpa only [Real.arctan_zero] using Real.arctan_strictMono hM_neg
  have hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < Real.arctan M := by
    rw [crrThetaZero_def]; exact Real.arctan_strictMono hlt
  refine crrZero_concave_of_potential_pos hlam0 eta le_rfl (Real.arctan_lt_pi_div_two M).le
    (fun θ hθ ↦ ?_) hk1 hkn (neg_pi_div_two_lt_crrThetaZero _ _ _ _) hcs (hcs.trans hθc_neg)
  rw [potentialDerivFactor_eq hlam0.ne' hlam.ne']
  exact mul_pos (mul_pos hlam0 (sub_pos.mpr hlam)) (sub_pos.mpr (tan_lt_of_mem_Ioo_arctan hθ))

/-- **Theorem 3.2 (III, shifted polynomial form)**: for $\lambda > 1$ and $\eta < 0$, negative
consecutive zeros of $\mathcal{P}_n(b; x + \mathfrak{M}_n)$ are strictly concave. -/
theorem crrPoly_shift_concave_neg_of_one_lt_eta_neg {lam eta : ℝ} (hlam : 1 < lam)
    (heta : eta < 0) (n : ℕ) {u₀ u₁ u₂ : ℝ} (h01 : u₀ < u₁) (h12 : u₁ < u₂) (hu₂_neg : u₂ < 0)
    (hu₀ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₀ = 0)
    (hu₁ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₁ = 0)
    (hu₂ : ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval u₂ = 0)
    (hno01 : ∀ t ∈ Set.Ioo u₀ u₁,
      ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval t ≠ 0)
    (hno12 : ∀ t ∈ Set.Ioo u₁ u₂,
      ((crrPoly lam eta n).comp (X + C (crrCritRatio lam eta n))).eval t ≠ 0) :
    u₂ - u₁ < u₁ - u₀ := by
  obtain ⟨k, hk1, hkn, hx0, hx1, hx2⟩ := consecutive_roots_comp_shift_eq_crrZero (by linarith) eta
    (crrCritRatio lam eta n) n h01 h12 hu₀ hu₁ hu₂ hno01 hno12
  have hc := crrZero_concave_lt_crit_of_one_lt_eta_neg hlam heta hk1 hkn (by linarith)
  linarith

/-- **Theorem 3.2 (III, positive zeros)**: for $\lambda > 1$ and $\eta < 0$, positive zeros of
$\mathcal{P}_n(b; x)$ are strictly convex. -/
theorem crrZero_convex_pos_of_one_lt_eta_neg {lam eta : ℝ} (hlam : 1 < lam) (heta : eta < 0)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hpos : 0 < crrZero lam eta n ⟨k - 1, by omega⟩) :
    crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ <
      crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ :=
  crrZero_convex_pos_of_one_le_eta_nonpos hlam.le heta.le (Or.inl hlam) hk1 hkn hpos

/-- **Theorem 3.2 (IV)**: for $0 < \lambda < 1$ and $\eta > 0$, zeros of $\mathcal{P}_n(b; x)$ in
$(\mathfrak{M}_n, 0)$ are strictly concave. -/
theorem crrZero_concave_Ioo_of_lt_one_eta_pos {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : 0 < eta) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hgt : crrCritRatio lam eta n < crrZero lam eta n ⟨k - 1, by omega⟩)
    (hlt : crrZero lam eta n ⟨k + 1, hkn⟩ < 0) :
    crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ <
      crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ := by
  set M := crrCritRatio lam eta n
  have hM_neg : M < 0 := by
    dsimp only [M]; rw [crrCritRatio_def]
    exact div_neg_of_pos_of_neg (mul_pos heta (by positivity))
      (mul_neg_of_pos_of_neg hlam0 (sub_neg.mpr hlam1))
  have hra : Real.arctan M < crrThetaZero lam eta n ⟨k - 1, by omega⟩ := by
    rw [crrThetaZero_def]; exact Real.arctan_strictMono hgt
  have hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < 0 := by
    simpa only [crrThetaZero_def, Real.arctan_zero] using Real.arctan_strictMono hlt
  refine crrZero_concave_of_potential_pos hlam0 eta (Real.neg_pi_div_two_lt_arctan M).le
    (by positivity) (fun θ hθ ↦ ?_) hk1 hkn hra hcs hcs
  have htan_gt := tan_gt_of_mem_Ioo_arctan ⟨hθ.1, hθ.2.trans (by positivity)⟩
  have hfac : eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ =
      eta * ((n : ℝ) + lam) * (1 - Real.tan θ / M) := by
    dsimp only [M]; rw [crrCritRatio_def]
    field_simp [hlam0.ne', sub_ne_zero.mpr hlam1.ne, heta.ne',
      (by positivity : (n : ℝ) + lam ≠ 0)]
  rw [hfac]
  exact mul_pos (mul_pos heta (by positivity))
    (by rw [show 1 - Real.tan θ / M = (M - Real.tan θ) / M by field_simp [hM_neg.ne]]
        exact div_pos_of_neg_of_neg (sub_neg.mpr htan_gt) hM_neg)

/-- **Theorem 3.2 (V)**: for $0 < \lambda < 1$ and $\eta < 0$, zeros of $\mathcal{P}_n(b; x)$ in
$(0, \mathfrak{M}_n)$ are strictly convex. -/
theorem crrZero_convex_Ioo_of_lt_one_eta_neg {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta : eta < 0) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hgt : 0 < crrZero lam eta n ⟨k - 1, by omega⟩)
    (hlt : crrZero lam eta n ⟨k + 1, hkn⟩ < crrCritRatio lam eta n) :
    crrZero lam eta n ⟨k, by omega⟩ - crrZero lam eta n ⟨k - 1, by omega⟩ <
      crrZero lam eta n ⟨k + 1, hkn⟩ - crrZero lam eta n ⟨k, by omega⟩ := by
  set M := crrCritRatio lam eta n
  have hM_pos : 0 < M := by
    dsimp only [M]; rw [crrCritRatio_def]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos heta (by positivity))
      (mul_neg_of_pos_of_neg hlam0 (sub_neg.mpr hlam1))
  have hra : 0 < crrThetaZero lam eta n ⟨k - 1, by omega⟩ := by
    simpa only [crrThetaZero_def, Real.arctan_zero] using Real.arctan_strictMono hgt
  have hcs : crrThetaZero lam eta n ⟨k + 1, hkn⟩ < Real.arctan M := by
    rw [crrThetaZero_def]; exact Real.arctan_strictMono hlt
  refine crrZero_convex_of_potential_neg hlam0 eta (by linarith [Real.pi_pos])
    (Real.arctan_lt_pi_div_two M).le (fun θ hθ ↦ ?_) hk1 hkn hra hcs hra
  have htan_lt := tan_lt_of_mem_Ioo_arctan
    ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) < 0).trans hθ.1, hθ.2⟩
  have hfac : eta * ((n : ℝ) + lam) - lam * (lam - 1) * Real.tan θ =
      eta * ((n : ℝ) + lam) * (1 - Real.tan θ / M) := by
    dsimp only [M]; rw [crrCritRatio_def]
    field_simp [hlam0.ne', sub_ne_zero.mpr hlam1.ne, heta.ne, (by positivity : (n : ℝ) + lam ≠ 0)]
  rw [hfac]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos heta (by positivity))
    (by rw [show 1 - Real.tan θ / M = (M - Real.tan θ) / M by field_simp [hM_pos.ne']]
        exact div_pos (sub_pos.mpr htan_lt) hM_pos)

/-- **Theorem 3.2 ($\lambda = 1$, angular concavity)**: for $\lambda = 1$ and $\eta > 0$, all
angular zeros $\theta_{n,j}^{(\eta,1)}$ are strictly concave on $(-\pi/2, \pi/2)$. -/
theorem crrThetaZero_concave_of_lam_eq_one_eta_pos {eta : ℝ} (heta : 0 < eta) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    crrThetaZero 1 eta n ⟨k + 1, hkn⟩ - crrThetaZero 1 eta n ⟨k, by omega⟩ <
      crrThetaZero 1 eta n ⟨k, by omega⟩ - crrThetaZero 1 eta n ⟨k - 1, by omega⟩ :=
  crrThetaZero_spacing_dec_of_potential_pos zero_lt_one eta le_rfl le_rfl (fun _ _ ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith) hk1 hkn (neg_pi_div_two_lt_crrThetaZero _ _ _ _)
    (crrThetaZero_lt_pi_div_two _ _ _ _)

/-- **Theorem 3.2 ($\lambda = 1$, negative zeros)**: for $\lambda = 1$ and $\eta > 0$, negative
zeros of $\mathcal{P}_n(1 + i\eta; x)$ are strictly concave. -/
theorem crrZero_concave_neg_of_lam_eq_one_eta_pos {eta : ℝ} (heta : 0 < eta) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hneg : crrZero 1 eta n ⟨k + 1, hkn⟩ < 0) :
    crrZero 1 eta n ⟨k + 1, hkn⟩ - crrZero 1 eta n ⟨k, by omega⟩ <
      crrZero 1 eta n ⟨k, by omega⟩ - crrZero 1 eta n ⟨k - 1, by omega⟩ :=
  crrZero_concave_neg_of_one_le_eta_nonneg le_rfl heta.le (Or.inr heta) hk1 hkn hneg

/-- **Theorem 3.2 ($\lambda = 1$, angular convexity)**: for $\lambda = 1$ and $\eta < 0$, all
angular zeros $\theta_{n,j}^{(\eta,1)}$ are strictly convex on $(-\pi/2, \pi/2)$. -/
theorem crrThetaZero_convex_of_lam_eq_one_eta_neg {eta : ℝ} (heta : eta < 0) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    crrThetaZero 1 eta n ⟨k, by omega⟩ - crrThetaZero 1 eta n ⟨k - 1, by omega⟩ <
      crrThetaZero 1 eta n ⟨k + 1, hkn⟩ - crrThetaZero 1 eta n ⟨k, by omega⟩ :=
  crrThetaZero_spacing_inc_of_potential_neg zero_lt_one eta le_rfl le_rfl (fun _ _ ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith) hk1 hkn (neg_pi_div_two_lt_crrThetaZero _ _ _ _)
    (crrThetaZero_lt_pi_div_two _ _ _ _)

/-- **Theorem 3.2 ($\lambda = 1$, positive zeros)**: for $\lambda = 1$ and $\eta < 0$, positive
zeros of $\mathcal{P}_n(1 + i\eta; x)$ are strictly convex. -/
theorem crrZero_convex_pos_of_lam_eq_one_eta_neg {eta : ℝ} (heta : eta < 0) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hpos : 0 < crrZero 1 eta n ⟨k - 1, by omega⟩) :
    crrZero 1 eta n ⟨k, by omega⟩ - crrZero 1 eta n ⟨k - 1, by omega⟩ <
      crrZero 1 eta n ⟨k + 1, hkn⟩ - crrZero 1 eta n ⟨k, by omega⟩ :=
  crrZero_convex_pos_of_one_le_eta_nonpos le_rfl heta.le (Or.inr heta) hk1 hkn hpos

end ConvexityOfZeros

/-! ### 3. Corollary 3.2.1: Angular Zero-Spacing Bounds (Counterexamples and Repaired Forms) -/

section CorollaryDistZeros

/-- Extremal potential value $f_n^{(\eta,\lambda)} = [n^2 + \lambda(2n + 1)]
(1 - \eta^2 / (\lambda(1 - \lambda)))$ of Corollary 3.2.1 (Cases I and II). -/
def crrMinPotentialF (lam eta : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + lam * (2 * (n : ℝ) + 1)) * (1 - eta ^ 2 / (lam * (1 - lam)))

/-- Definitional unfolding of `crrMinPotentialF`. -/
theorem crrMinPotentialF_def (lam eta : ℝ) (n : ℕ) :
    crrMinPotentialF lam eta n =
      ((n : ℝ) ^ 2 + lam * (2 * (n : ℝ) + 1)) * (1 - eta ^ 2 / (lam * (1 - lam))) := by rfl

/-- Extremal potential bound $g_n^{(\eta)}$ of Corollary 3.2.1 (Case III, $\lambda = 1$). -/
def crrMinPotentialG (eta : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 +
    (1 / (3 * (n : ℝ))) *
      (eta ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) ^ 2 + (n : ℝ) ^ 3 + 4) +
        (if 0 ≤ eta then (1 : ℝ) else -1) * 2 * eta * ((n : ℝ) ^ 2 - 1) *
          Real.sqrt (eta ^ 2 * ((n : ℝ) + 1) ^ 2 + 3 * (eta ^ 2 + (n : ℝ) ^ 2)))

/-- Definitional unfolding of `crrMinPotentialG`. -/
theorem crrMinPotentialG_def (eta : ℝ) (n : ℕ) :
    crrMinPotentialG eta n =
      ((n : ℝ) + 1) ^ 2 +
        (1 / (3 * (n : ℝ))) *
          (eta ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) ^ 2 + (n : ℝ) ^ 3 + 4) +
            (if 0 ≤ eta then (1 : ℝ) else -1) * 2 * eta * ((n : ℝ) ^ 2 - 1) *
              Real.sqrt (eta ^ 2 * ((n : ℝ) + 1) ^ 2 + 3 * (eta ^ 2 + (n : ℝ) ^ 2))) := by rfl

private lemma rpow_half_pi_sq_div (c : ℝ) :
    (Real.pi ^ 2 / c) ^ (1 / 2 : ℝ) = Real.pi / Real.sqrt c := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]

/-- Exact square-completion identity $\Lambda_n(\theta) - f_n^{(\eta,\lambda)} =
\lambda(1 - \lambda)(\tan\theta - \mathfrak{M}_n)^2$ for $\lambda \notin \{0, 1\}$. -/
theorem crrSturmPotential_sub_crrMinPotentialF {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (eta : ℝ) (n : ℕ) (θ : ℝ) :
    crrSturmPotential lam eta n θ - crrMinPotentialF lam eta n =
      lam * (1 - lam) * (Real.tan θ - crrCritRatio lam eta n) ^ 2 := by
  rw [crrSturmPotential_def, crrMinPotentialF_def, crrCritRatio_def]
  field_simp [hlam0, sub_ne_zero.mpr hlam1.symm, sub_ne_zero.mpr hlam1]; ring

/-- Positivity of `crrMinPotentialF` in Case I
($0 < \lambda < 1$, $\eta^2 < \lambda(1 - \lambda)$). -/
theorem crrMinPotentialF_pos_of_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {eta : ℝ} (heta : eta ^ 2 < lam * (1 - lam)) (n : ℕ) :
    0 < crrMinPotentialF lam eta n := by
  rw [crrMinPotentialF_def]
  exact mul_pos (by positivity)
    (sub_pos.mpr ((div_lt_one (mul_pos hlam0 (sub_pos.mpr hlam1))).mpr heta))

/-- Positivity of `crrMinPotentialF` in Case II ($1 < \lambda$, $\eta \in \mathbb{R}$). -/
theorem crrMinPotentialF_pos_of_one_lt {lam : ℝ} (hlam : 1 < lam) (eta : ℝ) (n : ℕ) :
    0 < crrMinPotentialF lam eta n := by
  rw [crrMinPotentialF_def]
  have hle : eta ^ 2 / (lam * (1 - lam)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlam)).le
  exact mul_pos (by positivity) (by linarith)

/-- Exact value of `crrMinPotentialG 0 n`. -/
@[simp]
theorem crrMinPotentialG_zero (n : ℕ) : crrMinPotentialG 0 n = ((n : ℝ) + 1) ^ 2 := by
  rw [crrMinPotentialG_def]; simp

/-- Positivity of `crrMinPotentialG eta n` for `1 ≤ n`. -/
theorem crrMinPotentialG_pos (eta : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < crrMinPotentialG eta n := by
  rw [crrMinPotentialG_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsign : 0 ≤ (if 0 ≤ eta then (1 : ℝ) else -1) * 2 * eta := by
    split_ifs with h
    · positivity
    · have := lt_of_not_ge h; nlinarith
  have hterm : 0 ≤ (1 / (3 * (n : ℝ))) *
      (eta ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) ^ 2 + (n : ℝ) ^ 3 + 4) +
        (if 0 ≤ eta then (1 : ℝ) else -1) * 2 * eta * ((n : ℝ) ^ 2 - 1) *
          Real.sqrt (eta ^ 2 * ((n : ℝ) + 1) ^ 2 + 3 * (eta ^ 2 + (n : ℝ) ^ 2))) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hsign (by nlinarith)) (Real.sqrt_nonneg _)))
  linarith [show (0 : ℝ) < ((n : ℝ) + 1) ^ 2 by positivity]

private lemma crrMinPotentialG_eq_upper (eta : ℝ) {n : ℕ} (hn : 1 ≤ n) (h0 : 0 ≤ eta) :
    crrMinPotentialG eta n =
      2 * eta * ((n : ℝ) + 1) * crrUpperBound 1 eta n + ((n : ℝ) + 1) ^ 2 - eta ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [crrMinPotentialG_def, crrUpperBound_one, ite_eq_left h0,
    show eta ^ 2 * ((n : ℝ) + 1) ^ 2 + 3 * (eta ^ 2 + (n : ℝ) ^ 2) =
      eta ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) + 3 * (n : ℝ) ^ 2 by ring]
  field_simp [hn_ne]; ring

private lemma crrMinPotentialG_eq_lower (eta : ℝ) {n : ℕ} (hn : 1 ≤ n) (h0 : eta < 0) :
    crrMinPotentialG eta n =
      2 * eta * ((n : ℝ) + 1) * crrLowerBound 1 eta n + ((n : ℝ) + 1) ^ 2 - eta ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [crrMinPotentialG_def, crrLowerBound_one, ite_eq_right (not_le.mpr h0),
    show eta ^ 2 * ((n : ℝ) + 1) ^ 2 + 3 * (eta ^ 2 + (n : ℝ) ^ 2) =
      eta ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) + 3 * (n : ℝ) ^ 2 by ring]
  field_simp [hn_ne]; ring

private lemma isSturmLiouvilleSolOn_sin_shift (w θ₀ : ℝ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ w ^ 2)
      (fun θ ↦ Real.sin (w * (θ - θ₀))) (deriv (fun θ ↦ Real.sin (w * (θ - θ₀)))) S := by
  let u1 : ℝ → ℝ := fun θ ↦ w * Real.cos (w * (θ - θ₀))
  have hs : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ w * (t - θ₀)) w θ := fun θ ↦
    (((hasDerivAt_id' θ).fun_sub (hasDerivAt_const θ θ₀)).const_mul w).congr_deriv (by ring)
  have hderiv1 : ∀ θ : ℝ, HasDerivAt (fun t ↦ Real.sin (w * (t - θ₀))) (u1 θ) θ := fun θ ↦
    (hs θ).sin.congr_deriv (by dsimp only [u1]; ring)
  have hderiv2 : ∀ θ : ℝ, HasDerivAt u1 (-(w ^ 2 * Real.sin (w * (θ - θ₀)))) θ := fun θ ↦
    ((hs θ).cos.const_mul w).congr_deriv (by ring)
  have hev : deriv (fun θ ↦ Real.sin (w * (θ - θ₀))) = u1 := funext fun θ ↦ (hderiv1 θ).deriv
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro θ _
  exact ⟨zero_lt_one, by simpa only [div_one] using
    (hderiv1 θ).differentiableAt.hasDerivAt.hasDerivWithinAt,
    by simpa only [hev, neg_mul] using (hderiv2 θ).hasDerivWithinAt⟩

private lemma exists_mem_Ioo_tan_ne {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (M : ℝ) :
    ∃ t₀ ∈ Set.Ioo a b, Real.tan t₀ ≠ M := by
  have ht1 : (2 * a + b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have ht2 : (a + 2 * b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have htan := tan_lt_tan_of_mem_Ioo (hsub (Set.Ioo_subset_Icc_self ht1))
    (hsub (Set.Ioo_subset_Icc_self ht2)) (by linarith)
  by_cases h1 : Real.tan ((2 * a + b) / 3) = M
  · exact ⟨(a + 2 * b) / 3, ht2, by linarith⟩
  · exact ⟨(2 * a + b) / 3, ht1, h1⟩

private lemma crrThetaZero_dist_gt_of_potential_lt {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} (k : ℕ) (hk : k + 1 < n) {c : ℝ} (hc : 0 < c)
    (hle : ∀ t ∈ Set.Icc (crrThetaZero lam eta n ⟨k, by omega⟩)
        (crrThetaZero lam eta n ⟨k + 1, hk⟩), crrSturmPotential lam eta n t ≤ c)
    (hlt : ∃ t₀ ∈ Set.Ioo (crrThetaZero lam eta n ⟨k, by omega⟩)
        (crrThetaZero lam eta n ⟨k + 1, hk⟩), crrSturmPotential lam eta n t₀ < c) :
    (Real.pi ^ 2 / c) ^ (1 / 2 : ℝ) <
      crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ := by
  rw [rpow_half_pi_sq_div]
  set w := Real.sqrt c
  have hw : 0 < w := Real.sqrt_pos.mpr hc
  set θ₀ := crrThetaZero lam eta n ⟨k, by omega⟩
  set θ₁ := crrThetaZero lam eta n ⟨k + 1, hk⟩
  have h01 := strictMono_crrThetaZero hlam eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩)
  by_contra hnot; push Not at hnot
  have hsub := Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero lam eta n ⟨k, by omega⟩)
    (crrThetaZero_lt_pi_div_two lam eta n ⟨k + 1, hk⟩)
  obtain ⟨t₀, ht₀, hlt₀⟩ := hlt
  have hu_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ c)
      (fun θ ↦ Real.sin (w * (θ - θ₀))) (deriv (fun θ ↦ Real.sin (w * (θ - θ₀))))
      (Set.Icc θ₀ θ₁) := by
    have hw_sq : w ^ 2 = c := Real.sq_sqrt hc.le
    rw [← hw_sq]; exact isSturmLiouvilleSolOn_sin_shift w θ₀ (Set.Icc θ₀ θ₁)
  obtain ⟨t, ht, hut⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q h01 continuousOn_const
    ((continuousOn_crrSturmPotential lam eta n).mono hsub) continuousOn_const continuousOn_const
    (fun _ _ ↦ le_rfl) hle (isSturmLiouvilleSolOn_crrSturmSol hlam eta n hsub) hu_sl
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k, by omega⟩)
    (crrSturmSol_eq_zero_at_theta hlam eta n ⟨k + 1, hk⟩)
    ⟨t₀, Set.Ioo_subset_Icc_self ht₀, hlt₀, crrSturmSol_ne_zero_between hlam eta n k hk t₀ ht₀⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hw (sub_pos.mpr ht.1)) (by
    calc w * (t - θ₀) < w * (θ₁ - θ₀) := mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 θ₀) hw
      _ ≤ w * (Real.pi / w) := mul_le_mul_of_nonneg_left hnot hw.le
      _ = Real.pi := mul_div_cancel₀ Real.pi hw.ne')).ne' hut

/-- **Exact angular spacing for $\lambda = 1, \eta = 0$**: consecutive angular zeros satisfy
$\theta_{n, k+1}^{(0, 1)} - \theta_{n, k}^{(0, 1)} = \pi / (n + 1)$. -/
theorem crrThetaZero_dist_lam_one_eta_zero {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    crrThetaZero 1 0 n ⟨k + 1, hk⟩ - crrThetaZero 1 0 n ⟨k, by omega⟩ =
      Real.pi / ((n : ℝ) + 1) := by
  set w : ℝ := (n : ℝ) + 1
  have hw : 0 < w := by positivity
  set θ₀ := crrThetaZero 1 0 n ⟨k, by omega⟩
  set θ₁ := crrThetaZero 1 0 n ⟨k + 1, hk⟩
  have h01 := strictMono_crrThetaZero zero_lt_one 0 n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩)
  have hpot : crrSturmPotential 1 0 n = fun _ ↦ w ^ 2 := funext fun _ ↦ by
    rw [crrSturmPotential_def]; dsimp only [w]; ring
  let u : ℝ → ℝ := fun θ ↦ Real.sin (w * (θ - θ₀))
  have hv0 := crrSturmSol_eq_zero_at_theta zero_lt_one 0 n ⟨k, by omega⟩
  have hv1 := crrSturmSol_eq_zero_at_theta zero_lt_one 0 n ⟨k + 1, hk⟩
  have hle : Real.pi / w ≤ θ₁ - θ₀ := by
    by_contra hlt; push Not at hlt
    have hsub := Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero 1 0 n ⟨k, by omega⟩)
      (crrThetaZero_lt_pi_div_two 1 0 n ⟨k + 1, hk⟩)
    have hmid : (θ₀ + θ₁) / 2 ∈ Set.Ioo θ₀ θ₁ := ⟨by linarith, by linarith⟩
    have hv_sl := isSturmLiouvilleSolOn_crrSturmSol zero_lt_one 0 n hsub; rw [hpot] at hv_sl
    have hu_pos : ∀ t ∈ Set.Ioc θ₀ θ₁, 0 < u t := fun t ht ↦
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hw (sub_pos.mpr ht.1)) (by
        calc w * (t - θ₀) ≤ w * (θ₁ - θ₀) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 θ₀) hw.le
          _ < w * (Real.pi / w) := mul_lt_mul_of_pos_left hlt hw
          _ = Real.pi := mul_div_cancel₀ Real.pi hw.ne')
    rcases ODE.sturm_picone_comparison h01 continuousOn_const continuousOn_const
        continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
        hv_sl (isSturmLiouvilleSolOn_sin_shift w θ₀ (Set.Icc θ₀ θ₁)) hv0 hv1
        ⟨_, Set.Ioo_subset_Icc_self hmid, crrSturmSol_ne_zero_between zero_lt_one 0 n k hk _ hmid⟩
      with ⟨t, ht, hut⟩ | ⟨_, hu1, _⟩
    · exact (hu_pos t (Set.Ioo_subset_Ioc_self ht)).ne' hut
    · exact (hu_pos θ₁ (Set.right_mem_Ioc.mpr h01)).ne' hu1
  have hge : θ₁ - θ₀ ≤ Real.pi / w := by
    by_contra hlt; push Not at hlt
    set b' := θ₀ + Real.pi / w
    have hb'_gt : θ₀ < b' := by dsimp only [b']; linarith [div_pos Real.pi_pos hw]
    have hb'_lt : b' < θ₁ := by dsimp only [b']; linarith
    have hsub := Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero 1 0 n ⟨k, by omega⟩)
      (hb'_lt.trans (crrThetaZero_lt_pi_div_two 1 0 n ⟨k + 1, hk⟩))
    have hub : u b' = 0 := by
      dsimp only [u, b']; rw [add_sub_cancel_left, mul_div_cancel₀ _ hw.ne', Real.sin_pi]
    have hum : u (θ₀ + Real.pi / (2 * w)) ≠ 0 := by
      dsimp only [u]; rw [add_sub_cancel_left,
        show w * (Real.pi / (2 * w)) = Real.pi / 2 by field_simp [hw.ne'], Real.sin_pi_div_two]
      norm_num
    have hmem : θ₀ + Real.pi / (2 * w) ∈ Set.Icc θ₀ b' :=
      ⟨le_add_of_nonneg_right (by positivity), by
        dsimp only [b']
        linarith [div_le_div_of_nonneg_left Real.pi_pos.le hw (by linarith : w ≤ 2 * w)]⟩
    have hv_sl := isSturmLiouvilleSolOn_crrSturmSol zero_lt_one 0 n hsub; rw [hpot] at hv_sl
    rcases ODE.sturm_picone_comparison hb'_gt continuousOn_const continuousOn_const
        continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
        (isSturmLiouvilleSolOn_sin_shift w θ₀ (Set.Icc θ₀ b')) hv_sl
        (by simp) hub ⟨_, hmem, hum⟩ with ⟨t, ht, hvt⟩ | ⟨_, hvb, _⟩
    · exact crrSturmSol_ne_zero_between zero_lt_one 0 n k hk t ⟨ht.1, ht.2.trans hb'_lt⟩ hvt
    · exact crrSturmSol_ne_zero_between zero_lt_one 0 n k hk b' ⟨hb'_gt, hb'_lt⟩ hvb
  exact le_antisymm hge hle

/-- **Counterexample to strict inequality in Corollary 3.2.1 (III) at $\eta = 0$**: at
$\lambda = 1$, $\eta = 0$, $n = 4$, consecutive angular zeros have separation equal to $\pi / 5 =
(\pi^2 / g_4^{(0)})^{1/2}$, refuting strict inequality `>` when $\eta = 0$. -/
theorem crrThetaZero_dist_caseIII_eta_zero_counterexample :
    crrThetaZero 1 0 4 ⟨1, by omega⟩ - crrThetaZero 1 0 4 ⟨0, by omega⟩ =
        (Real.pi ^ 2 / crrMinPotentialG 0 4) ^ (1 / 2 : ℝ) ∧
      ¬ ((Real.pi ^ 2 / crrMinPotentialG 0 4) ^ (1 / 2 : ℝ) <
        crrThetaZero 1 0 4 ⟨1, by omega⟩ - crrThetaZero 1 0 4 ⟨0, by omega⟩) := by
  have hdist := crrThetaZero_dist_lam_one_eta_zero (n := 4) 0 (by omega)
  have hrhs : (Real.pi ^ 2 / crrMinPotentialG 0 4) ^ (1 / 2 : ℝ) = Real.pi / 5 := by
    rw [crrMinPotentialG_zero, rpow_half_pi_sq_div,
      show ((↑(4 : ℕ) : ℝ) + 1) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : crrThetaZero 1 0 4 ⟨1, by omega⟩ - crrThetaZero 1 0 4 ⟨0, by omega⟩ =
      (Real.pi ^ 2 / crrMinPotentialG 0 4) ^ (1 / 2 : ℝ) := by rw [hdist, hrhs]; norm_num
  exact ⟨heq, fun h ↦ by linarith⟩

/-- **Repaired Corollary 3.2.1 (I, strict form)**: for $0 < \lambda < 1$ and
$\eta^2 < \lambda(1 - \lambda)$, $\theta_{n, k+1} - \theta_{n, k} < (\pi^2 / f_n)^{1/2}$. -/
theorem crrThetaZero_dist_lt_of_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {eta : ℝ} (heta : eta ^ 2 < lam * (1 - lam)) {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ <
      (Real.pi ^ 2 / crrMinPotentialF lam eta n) ^ (1 / 2 : ℝ) := by
  set f := crrMinPotentialF lam eta n
  have hf := crrMinPotentialF_pos_of_lt_one hlam0 hlam1 heta n
  rw [rpow_half_pi_sq_div]
  set w := Real.sqrt f
  have hw : 0 < w := Real.sqrt_pos.mpr hf
  set θ₀ := crrThetaZero lam eta n ⟨k, by omega⟩
  set θ₁ := crrThetaZero lam eta n ⟨k + 1, hk⟩
  by_contra hle; push Not at hle
  set b' := θ₀ + Real.pi / w
  have hb'_gt : θ₀ < b' := by dsimp only [b']; linarith [div_pos Real.pi_pos hw]
  have hb'_le : b' ≤ θ₁ := by dsimp only [b']; linarith
  have hsub : Set.Icc θ₀ b' ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero _ _ _ _)
      (hb'_le.trans_lt (crrThetaZero_lt_pi_div_two _ _ _ _))
  have hq : ∀ t ∈ Set.Icc θ₀ b', f ≤ crrSturmPotential lam eta n t := fun t _ ↦ by
    have hdiff := crrSturmPotential_sub_crrMinPotentialF hlam0.ne' hlam1.ne eta n t
    have hnn : 0 ≤ lam * (1 - lam) * (Real.tan t - crrCritRatio lam eta n) ^ 2 :=
      mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le)) (sq_nonneg _)
    linarith
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := exists_mem_Ioo_tan_ne hb'_gt hsub (crrCritRatio lam eta n)
  have hlt_q : f < crrSturmPotential lam eta n t₀ := by
    have hdiff := crrSturmPotential_sub_crrMinPotentialF hlam0.ne' hlam1.ne eta n t₀
    have hpos : 0 < lam * (1 - lam) * (Real.tan t₀ - crrCritRatio lam eta n) ^ 2 :=
      mul_pos (mul_pos hlam0 (sub_pos.mpr hlam1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₀_ne))
    linarith
  have hu_t0 : Real.sin (w * (t₀ - θ₀)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hw (sub_pos.mpr ht₀.1)) (by
      calc w * (t₀ - θ₀) < w * (b' - θ₀) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right ht₀.2 θ₀) hw
        _ = Real.pi := by
            dsimp only [b']; rw [add_sub_cancel_left, mul_div_cancel₀ _ hw.ne'])).ne'
  have hu_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ f)
      (fun θ ↦ Real.sin (w * (θ - θ₀))) (deriv (fun θ ↦ Real.sin (w * (θ - θ₀))))
      (Set.Icc θ₀ b') := by
    have hw_sq : w ^ 2 = f := Real.sq_sqrt hf.le
    rw [← hw_sq]; exact isSturmLiouvilleSolOn_sin_shift w θ₀ (Set.Icc θ₀ b')
  obtain ⟨t, ht, hvt⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hb'_gt continuousOn_const
    continuousOn_const continuousOn_const
    ((continuousOn_crrSturmPotential lam eta n).mono hsub) (fun _ _ ↦ le_rfl) hq hu_sl
    (isSturmLiouvilleSolOn_crrSturmSol hlam0 eta n hsub) (by simp)
    (by dsimp only [b']; rw [add_sub_cancel_left, mul_div_cancel₀ _ hw.ne', Real.sin_pi])
    ⟨t₀, Set.Ioo_subset_Icc_self ht₀, hlt_q, hu_t0⟩
  exact crrSturmSol_ne_zero_between hlam0 eta n k hk t ⟨ht.1, ht.2.trans_le hb'_le⟩ hvt

/-- **Repaired Corollary 3.2.1 (I, non-strict form)**: for $0 < \lambda < 1$ and
$\eta^2 < \lambda(1 - \lambda)$, $\theta_{n, k+1} - \theta_{n, k} \le (\pi^2 / f_n)^{1/2}$. -/
theorem crrThetaZero_dist_le_of_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {eta : ℝ} (heta : eta ^ 2 < lam * (1 - lam)) {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ ≤
      (Real.pi ^ 2 / crrMinPotentialF lam eta n) ^ (1 / 2 : ℝ) :=
  (crrThetaZero_dist_lt_of_lt_one hlam0 hlam1 heta k hk).le

/-- **Repaired Corollary 3.2.1 (I, $\pi / \sqrt{f_n}$ form)**. -/
theorem crrThetaZero_dist_le_div_sqrt_of_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {eta : ℝ} (heta : eta ^ 2 < lam * (1 - lam)) {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ ≤
      Real.pi / Real.sqrt (crrMinPotentialF lam eta n) := by
  rw [← rpow_half_pi_sq_div]
  exact crrThetaZero_dist_le_of_lt_one hlam0 hlam1 heta k hk

/-- **Corollary 3.2.1 (I, boundary-inclusive cross-multiplied form)**: for $0 < \lambda < 1$
and all $\eta^2 \le \lambda(1 - \lambda)$ (including the equality boundary
$\eta^2 = \lambda(1 - \lambda)$ where $f_n^{(\eta,\lambda)} = 0$),
$\sqrt{f_n^{(\eta,\lambda)}}(\theta_{n, k+1} - \theta_{n, k}) \le \pi$. -/
theorem sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {eta : ℝ} (heta : eta ^ 2 ≤ lam * (1 - lam)) {n : ℕ} (k : ℕ)
    (hk : k + 1 < n) :
    Real.sqrt (crrMinPotentialF lam eta n) *
        (crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩) ≤
      Real.pi := by
  rcases eq_or_lt_of_le heta with heq | hlt
  · have hf0 : crrMinPotentialF lam eta n = 0 := by
      rw [crrMinPotentialF_def, heq, div_self (mul_pos hlam0 (sub_pos.mpr hlam1)).ne',
        sub_self, mul_zero]
    rw [hf0, Real.sqrt_zero, zero_mul]
    exact Real.pi_pos.le
  · have hf_pos := crrMinPotentialF_pos_of_lt_one hlam0 hlam1 hlt n
    have hle := crrThetaZero_dist_le_div_sqrt_of_lt_one hlam0 hlam1 hlt k hk
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hf_pos), mul_comm] at hle
    exact hle

/-- **Corollary 3.2.1 (II, strict form)**: for $1 < \lambda$ and $\eta \in \mathbb{R}$,
$(\pi^2 / f_n)^{1/2} < \theta_{n, k+1} - \theta_{n, k}$. -/
theorem crrThetaZero_dist_gt_of_one_lt {lam : ℝ} (hlam : 1 < lam) (eta : ℝ)
    {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (Real.pi ^ 2 / crrMinPotentialF lam eta n) ^ (1 / 2 : ℝ) <
      crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ := by
  have hlam0 : 0 < lam := by linarith
  have h01 := strictMono_crrThetaZero hlam0 eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩)
  have hsub := Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero lam eta n ⟨k, by omega⟩)
    (crrThetaZero_lt_pi_div_two lam eta n ⟨k + 1, hk⟩)
  refine crrThetaZero_dist_gt_of_potential_lt hlam0 eta k hk
    (crrMinPotentialF_pos_of_one_lt hlam eta n) (fun t _ ↦ by
      have hdiff := crrSturmPotential_sub_crrMinPotentialF hlam0.ne' hlam.ne' eta n t
      have hnp : lam * (1 - lam) * (Real.tan t - crrCritRatio lam eta n) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith))
          (sq_nonneg _)
      linarith) ?_
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := exists_mem_Ioo_tan_ne h01 hsub (crrCritRatio lam eta n)
  have hdiff := crrSturmPotential_sub_crrMinPotentialF hlam0.ne' hlam.ne' eta n t₀
  have hneg : lam * (1 - lam) * (Real.tan t₀ - crrCritRatio lam eta n) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hlam0 (by linarith))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₀_ne))
  exact ⟨t₀, ht₀, by linarith⟩

/-- **Corollary 3.2.1 (II, non-strict form)**: for $1 < \lambda$ and $\eta \in \mathbb{R}$,
$(\pi^2 / f_n)^{1/2} \le \theta_{n, k+1} - \theta_{n, k}$. -/
theorem crrThetaZero_dist_ge_of_one_lt {lam : ℝ} (hlam : 1 < lam) (eta : ℝ)
    {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (Real.pi ^ 2 / crrMinPotentialF lam eta n) ^ (1 / 2 : ℝ) ≤
      crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ :=
  (crrThetaZero_dist_gt_of_one_lt hlam eta k hk).le

/-- **Corollary 3.2.1 (II, $\pi / \sqrt{f_n}$ form)**. -/
theorem crrThetaZero_dist_ge_div_sqrt_of_one_lt {lam : ℝ} (hlam : 1 < lam) (eta : ℝ)
    {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    Real.pi / Real.sqrt (crrMinPotentialF lam eta n) ≤
      crrThetaZero lam eta n ⟨k + 1, hk⟩ - crrThetaZero lam eta n ⟨k, by omega⟩ := by
  rw [← rpow_half_pi_sq_div]
  exact crrThetaZero_dist_ge_of_one_lt hlam eta k hk

/-- **Repaired Corollary 3.2.1 (III, strict form for $\eta \neq 0$)**: for $\lambda = 1$,
$\eta \neq 0$, and $n \ge 4$, $(\pi^2 / g_n)^{1/2} < \theta_{n, k+1} - \theta_{n, k}$. -/
theorem crrThetaZero_dist_gt_of_lam_eq_one {eta : ℝ} (heta : eta ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (hk : k + 1 < n) :
    (Real.pi ^ 2 / crrMinPotentialG eta n) ^ (1 / 2 : ℝ) <
      crrThetaZero 1 eta n ⟨k + 1, hk⟩ - crrThetaZero 1 eta n ⟨k, by omega⟩ := by
  set θ₀ := crrThetaZero 1 eta n ⟨k, by omega⟩
  set θ₁ := crrThetaZero 1 eta n ⟨k + 1, hk⟩
  have h01 := strictMono_crrThetaZero zero_lt_one eta n (Fin.mk_lt_mk.mpr (by omega) :
    (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩)
  have hsub := Set.Icc_subset_Ioo (neg_pi_div_two_lt_crrThetaZero 1 eta n ⟨k, by omega⟩)
    (crrThetaZero_lt_pi_div_two 1 eta n ⟨k + 1, hk⟩)
  have hq_strict : ∀ t ∈ Set.Icc θ₀ θ₁,
      crrSturmPotential 1 eta n t < crrMinPotentialG eta n := by
    intro t ht
    have htan_lo : crrLowerBound 1 eta n < Real.tan t :=
      lt_of_lt_of_le (crrLowerBound_lt_crrZero zero_lt_one eta hn ⟨k, by omega⟩) (by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · simp [θ₀]
        · rw [← tan_crrThetaZero 1 eta n ⟨k, by omega⟩]
          exact (tan_lt_tan_of_mem_Ioo (hsub (Set.left_mem_Icc.mpr h01.le)) (hsub ht) hlt).le)
    have htan_hi : Real.tan t < crrUpperBound 1 eta n :=
      lt_of_le_of_lt (by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp [θ₁]
        · rw [← tan_crrThetaZero 1 eta n ⟨k + 1, hk⟩]
          exact (tan_lt_tan_of_mem_Ioo (hsub ht) (hsub (Set.right_mem_Icc.mpr h01.le)) hlt).le)
        (crrZero_lt_crrUpperBound zero_lt_one eta hn ⟨k + 1, hk⟩)
    have hpot : crrSturmPotential 1 eta n t =
        2 * eta * ((n : ℝ) + 1) * Real.tan t + ((n : ℝ) + 1) ^ 2 - eta ^ 2 := by
      rw [crrSturmPotential_def]; ring
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rcases lt_or_gt_of_ne heta with hneg | hpos
    · rw [hpot, crrMinPotentialG_eq_lower eta (by omega) hneg]
      linarith [mul_lt_mul_of_neg_left htan_lo (mul_neg_of_neg_of_pos (by linarith) hn1)]
    · rw [hpot, crrMinPotentialG_eq_upper eta (by omega) hpos.le]
      linarith [mul_lt_mul_of_pos_left htan_hi (mul_pos (by linarith) hn1)]
  have hmid : (θ₀ + θ₁) / 2 ∈ Set.Ioo θ₀ θ₁ := ⟨by linarith, by linarith⟩
  exact crrThetaZero_dist_gt_of_potential_lt zero_lt_one eta k hk
    (crrMinPotentialG_pos eta (by omega)) (fun t ht ↦ (hq_strict t ht).le)
    ⟨(θ₀ + θ₁) / 2, hmid, hq_strict _ (Set.Ioo_subset_Icc_self hmid)⟩

/-- **Repaired Corollary 3.2.1 (III, non-strict form for all $\eta \in \mathbb{R}$)**: for
$\lambda = 1$, $\eta \in \mathbb{R}$, and $n \ge 4$,
$(\pi^2 / g_n)^{1/2} \le \theta_{n, k+1} - \theta_{n, k}$. -/
theorem crrThetaZero_dist_ge_of_lam_eq_one (eta : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (hk : k + 1 < n) :
    (Real.pi ^ 2 / crrMinPotentialG eta n) ^ (1 / 2 : ℝ) ≤
      crrThetaZero 1 eta n ⟨k + 1, hk⟩ - crrThetaZero 1 eta n ⟨k, by omega⟩ := by
  by_cases heta : eta = 0
  · subst heta; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [crrThetaZero_dist_lam_one_eta_zero k hk, crrMinPotentialG_zero,
      rpow_half_pi_sq_div, Real.sqrt_sq hn1.le]
  · exact (crrThetaZero_dist_gt_of_lam_eq_one heta hn k hk).le

/-- **Repaired Corollary 3.2.1 (III, $\pi / \sqrt{g_n}$ form for $\eta \neq 0$)**. -/
theorem crrThetaZero_dist_gt_div_sqrt_of_lam_eq_one {eta : ℝ} (heta : eta ≠ 0) {n : ℕ}
    (hn : 4 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    Real.pi / Real.sqrt (crrMinPotentialG eta n) <
      crrThetaZero 1 eta n ⟨k + 1, hk⟩ - crrThetaZero 1 eta n ⟨k, by omega⟩ := by
  rw [← rpow_half_pi_sq_div]
  exact crrThetaZero_dist_gt_of_lam_eq_one heta hn k hk

end CorollaryDistZeros

end Papers.arxiv_2212_02260

end
