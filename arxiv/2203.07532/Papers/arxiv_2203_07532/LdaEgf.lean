module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2203_07532.LevelDescentAscent
public import Papers.arxiv_2203_07532.StirlingEulerianBijections

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Generating Function, Refined Total Polynomials, and Subsequence Remark (Section 3)

This module formalizes Theorem 3.3 (`\label{ldath}`, `\label{gxye1}`), the closed-form univariate
total polynomials for Theorem 3.4, and Remark 3.6 from Section 3 of Mansour and Shattuck
(`arXiv:2203.07532`, lines 327--381 and 402--403):

1. **Exponential generating function (`\label{ldath}`, `\label{gxye1}`)**:
   formal power series `ldaEgfPowerSeries` and real analytic EGF `ldaEgf`, the linear functional
   differential equation `hasDerivAt_ldaEgf`, and the closed forms at $(p,q,r) = (1,1,1)$
   (`ldaEgf_one_one_one` and `ldaEgf_one_one_one_one`).
2. **Refined statistic-total polynomials**: `levelTotalPoly`, `descentTotalPoly`, and
   `ascentTotalPoly`, their derivative identities at $(1,1,1)$ (`hasDerivAt_ldaPoly_p`,
   `hasDerivAt_ldaPoly_q`, `hasDerivAt_ldaPoly_r`), and their closed-form evaluations for $y \ne 1$
   (`levelTotalPoly_eq` and `ascentTotalPoly_eq`).
3. **First-letter subsequence characterization (Remark 3.6)**:
   `isGreatest_tailInversionSubseq_length` and `ascentsToAscentsPermEquiv_firstEntry_eq_iff`,
   identifying `(ascentsToAscentsPermEquiv n ρ 0 : ℕ)` with the maximum length of a subsequence of
   $(\rho_2, \dots, \rho_n)$ forming an inversion sequence when re-indexed from $1$.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset Filter Topology

/-! ### Theorem 3.3 (`\label{ldath}`, `\label{gxye1}`): Exponential generating function -/

section ExponentialGF

/-- Formal exponential generating power series
$g(x, y; p, q, r) = \sum_{n \ge 1} b_n(y; p, q, r) \frac{x^n}{n!}$ in `PowerSeries K`. -/
noncomputable def ldaEgfPowerSeries (K : Type*) [Field K] (y p q r : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ldaPoly K n y p q r / (n.factorial : K)

@[simp, grind =]
theorem coeff_ldaEgfPowerSeries_zero (K : Type*) [Field K] (y p q r : K) :
    PowerSeries.coeff 0 (ldaEgfPowerSeries K y p q r) = 0 := by simp [ldaEgfPowerSeries]

@[simp, grind =]
theorem coeff_ldaEgfPowerSeries_succ (K : Type*) [Field K] (y p q r : K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (ldaEgfPowerSeries K y p q r) =
      ldaPoly K (n + 1) y p q r / ((n + 1).factorial : K) := by simp [ldaEgfPowerSeries]

/-- Formal derivative coefficient of `ldaEgfPowerSeries` over a characteristic-zero field. -/
theorem coeff_derivative_ldaEgfPowerSeries (K : Type*) [Field K] [CharZero K]
    (y p q r : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (ldaEgfPowerSeries K y p q r)) =
      ldaPoly K (n + 1) y p q r / (n.factorial : K) := by
  rw [PowerSeries.coeff_derivative, coeff_ldaEgfPowerSeries_succ, Nat.factorial_succ,
    Nat.cast_mul]; push_cast
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1]

/-- **Theorem 3.3, formal power series form (`\label{ldath}`, `\label{gxye1}`)**: over a field
`K` of characteristic zero with `y ≠ 1`,
$$\frac{\partial}{\partial x} g(x, y) = y + \left(p + \frac{y r - q}{1 - y}\right) g(x, y) +
  \frac{y}{1 - y}\big(q g(x, 1) - y r g(x y, 1)\big).$$ -/
theorem derivative_ldaEgfPowerSeries (K : Type*) [Field K] [CharZero K] {y : K} (hy : y ≠ 1)
    (p q r : K) :
    PowerSeries.derivative (ldaEgfPowerSeries K y p q r) =
      PowerSeries.C y +
        PowerSeries.C (p + (y * r - q) / (1 - y)) * ldaEgfPowerSeries K y p q r +
        PowerSeries.C (y / (1 - y)) *
          (PowerSeries.C q * ldaEgfPowerSeries K 1 p q r -
            PowerSeries.C (y * r) * PowerSeries.rescale y (ldaEgfPowerSeries K 1 p q r)) := by
  ext n; cases n with
  | zero =>
    rw [coeff_derivative_ldaEgfPowerSeries, map_add, map_add, PowerSeries.coeff_C,
      ite_eq_left_iff.mpr (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      coeff_ldaEgfPowerSeries_zero, coeff_ldaEgfPowerSeries_zero]
    simp [ldaPoly_one]
  | succ m =>
    have hsub : m + 2 - 1 = m + 1 := rfl
    rw [coeff_derivative_ldaEgfPowerSeries, map_add, map_add, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_ldaEgfPowerSeries_succ,
      coeff_ldaEgfPowerSeries_succ, ldaPoly_succ_eq K (by omega : 2 ≤ m + 2) hy p q r, hsub]
    have hfact : ((m + 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
    field_simp [hfact, h1y]; ring

/-- Polynomial growth envelope `(1 + |y|)(1 + |p|)(1 + |q|)(1 + |r|)` for `ldaPoly ℝ`. -/
def ldaWeightBound (y p q r : ℝ) : ℝ :=
  (1 + |y|) * (1 + |p|) * (1 + |q|) * (1 + |r|)

/-- Definitional unfolding of `ldaWeightBound`. -/
theorem ldaWeightBound_def (y p q r : ℝ) :
    ldaWeightBound y p q r = (1 + |y|) * (1 + |p|) * (1 + |q|) * (1 + |r|) := rfl

theorem one_le_ldaWeightBound (y p q r : ℝ) : 1 ≤ ldaWeightBound y p q r := by
  unfold ldaWeightBound
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg y]) (by linarith [abs_nonneg p]))
    (by linarith [abs_nonneg q])) (by linarith [abs_nonneg r])

theorem pos_ldaWeightBound (y p q r : ℝ) : 0 < ldaWeightBound y p q r :=
  lt_of_lt_of_le zero_lt_one (one_le_ldaWeightBound y p q r)

/-- Guaranteed convergence radius `(ldaWeightBound y p q r)⁻¹` for `ldaEgf · y p q r`. -/
noncomputable def ldaEgfRadius (y p q r : ℝ) : ℝ := (ldaWeightBound y p q r)⁻¹

theorem pos_ldaEgfRadius (y p q r : ℝ) : 0 < ldaEgfRadius y p q r :=
  inv_pos.mpr (pos_ldaWeightBound y p q r)

/-- Joint convergence radius guaranteeing convergence of $g(x,y)$, $g(x,1)$, and $g(xy,1)$. -/
noncomputable def ldaEgfJointRadius (y p q r : ℝ) : ℝ := ldaEgfRadius y p q r / 2

theorem pos_ldaEgfJointRadius (y p q r : ℝ) : 0 < ldaEgfJointRadius y p q r :=
  half_pos (pos_ldaEgfRadius y p q r)

private lemma mul_lt_one_of_lt_radius {W r₀ : ℝ} (hW : 0 < W) (hr₀ : r₀ < W⁻¹) :
    W * r₀ < 1 := by
  calc W * r₀ < W * W⁻¹ := mul_lt_mul_of_pos_left hr₀ hW
    _ = 1 := mul_inv_cancel₀ hW.ne'

private lemma summable_nat_add_one_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])).summable
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun n ↦ by ring

/-- Factorial-exponential upper bound $|b_n(y; p, q, r)| \le n!\, W(y,p,q,r)^n$. -/
theorem abs_ldaPoly_le (n : ℕ) (y p q r : ℝ) :
    |ldaPoly ℝ n y p q r| ≤ (n.factorial : ℝ) * ldaWeightBound y p q r ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ldaPoly_eq_sum ℝ (Nat.succ_pos m) y p q r]
    have hterm : ∀ ρ : InversionSequence (m + 1),
        |p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ *
          y ^ lastEntry (Nat.succ_pos m) ρ| ≤ ldaWeightBound y p q r ^ (m + 1) := by
      intro ρ
      have htot := levelCount_add_descentCount_add_ascentCount (Nat.succ_pos m) ρ
      have hlast := lastEntry_le (Nat.succ_pos m) ρ
      have hpy : |y ^ lastEntry (Nat.succ_pos m) ρ| ≤ (1 + |y|) ^ (m + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg y]) hlast)
      have hpp : |p ^ levelCount ρ| ≤ (1 + |p|) ^ (m + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg p) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg p]) (by omega))
      have hpq : |q ^ descentCount ρ| ≤ (1 + |q|) ^ (m + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg q) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg q]) (by omega))
      have hpr : |r ^ ascentCount ρ| ≤ (1 + |r|) ^ (m + 1) := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by omega))
      rw [abs_mul, abs_mul, abs_mul, ldaWeightBound, mul_pow, mul_pow, mul_pow]
      have h1 := mul_le_mul hpp hpq (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hpr (abs_nonneg _) (by positivity)
      calc |p ^ levelCount ρ| * |q ^ descentCount ρ| * |r ^ ascentCount ρ| *
            |y ^ lastEntry (Nat.succ_pos m) ρ|
          ≤ ((1 + |p|) ^ (m + 1) * (1 + |q|) ^ (m + 1) * (1 + |r|) ^ (m + 1)) *
              (1 + |y|) ^ (m + 1) := mul_le_mul h2 hpy (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc |∑ ρ : InversionSequence (m + 1),
            p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ *
              y ^ lastEntry (Nat.succ_pos m) ρ|
        ≤ ∑ _ρ : InversionSequence (m + 1), ldaWeightBound y p q r ^ (m + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ ↦ hterm ρ)
      _ = ((m + 1).factorial : ℝ) * ldaWeightBound y p q r ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, InversionSequence.card (m + 1), nsmul_eq_mul]

/-- The real exponential generating function
$g(x, y; p, q, r) = \sum_{n \ge 1} b_n(y; p, q, r) \frac{x^n}{n!}$ (Section 3, line 327). -/
noncomputable def ldaEgf (x y p q r : ℝ) : ℝ :=
  ∑' n : ℕ, ldaPoly ℝ (n + 1) y p q r * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Definitional unfolding of `ldaEgf`. -/
theorem ldaEgf_def (x y p q r : ℝ) :
    ldaEgf x y p q r =
      ∑' n : ℕ, ldaPoly ℝ (n + 1) y p q r * x ^ (n + 1) / ((n + 1).factorial : ℝ) := rfl

@[simp, grind =]
theorem ldaEgf_zero_left (y p q r : ℝ) : ldaEgf 0 y p q r = 0 := by simp [ldaEgf]

/-- Summability of the EGF series for `|x| < ldaEgfRadius y p q r`. -/
theorem summable_ldaEgf {x y p q r : ℝ} (hx : |x| < ldaEgfRadius y p q r) :
    Summable fun n : ℕ ↦ ldaPoly ℝ (n + 1) y p q r * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hW : 0 ≤ ldaWeightBound y p q r := (pos_ldaWeightBound y p q r).le
  have hρ : ldaWeightBound y p q r * |x| < 1 :=
    mul_lt_one_of_lt_radius (pos_ldaWeightBound y p q r) hx
  have hρ_abs : |(ldaWeightBound y p q r * |x|)| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hW (abs_nonneg x))]; exact hρ
  have hgeom : Summable fun n : ℕ ↦ (ldaWeightBound y p q r * |x|) ^ (n + 1) :=
    (summable_geometric_of_abs_lt_one hρ_abs).comp_injective (add_left_injective 1)
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have hfact : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfact, div_le_iff₀ hfact, mul_pow]
  calc |ldaPoly ℝ (n + 1) y p q r| * |x| ^ (n + 1)
      ≤ (((n + 1).factorial : ℝ) * ldaWeightBound y p q r ^ (n + 1)) * |x| ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (abs_ldaPoly_le (n + 1) y p q r) (by positivity)
    _ = ldaWeightBound y p q r ^ (n + 1) * |x| ^ (n + 1) * ((n + 1).factorial : ℝ) := by ring

private lemma abs_ldaPoly_deriv_term_le (n : ℕ) {t r₀ y p q r : ℝ} (ht : |t| ≤ r₀) :
    ‖ldaPoly ℝ (n + 1) y p q r * t ^ n / (n.factorial : ℝ)‖ ≤
      ldaWeightBound y p q r * (((n : ℝ) + 1) * (ldaWeightBound y p q r * r₀) ^ n) := by
  have hW : 0 ≤ ldaWeightBound y p q r := (pos_ldaWeightBound y p q r).le
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfact, div_le_iff₀ hfact]
  calc |ldaPoly ℝ (n + 1) y p q r| * |t| ^ n
      ≤ (((n + 1).factorial : ℝ) * ldaWeightBound y p q r ^ (n + 1)) * r₀ ^ n :=
        mul_le_mul (abs_ldaPoly_le (n + 1) y p q r) (pow_le_pow_left₀ (abs_nonneg t) ht n)
          (by positivity) (by positivity)
    _ = (ldaWeightBound y p q r * (((n : ℝ) + 1) * (ldaWeightBound y p q r * r₀) ^ n)) *
          (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', mul_pow]; push_cast; ring

/-- Termwise $x$-derivative of `ldaEgf` inside its convergence disk. -/
theorem hasDerivAt_ldaEgf_tsum {x y p q r : ℝ} (hx : |x| < ldaEgfRadius y p q r) :
    HasDerivAt (fun t ↦ ldaEgf t y p q r)
      (∑' n : ℕ, ldaPoly ℝ (n + 1) y p q r * x ^ n / (n.factorial : ℝ)) x := by
  have hW : 0 < ldaWeightBound y p q r := pos_ldaWeightBound y p q r
  obtain ⟨r₀, hxr₀, hr₀R⟩ := exists_between hx
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (abs_nonneg x) hxr₀
  have hu : Summable fun n : ℕ ↦
      ldaWeightBound y p q r * (((n : ℝ) + 1) * (ldaWeightBound y p q r * r₀) ^ n) :=
    (summable_nat_add_one_mul_geom (mul_nonneg hW.le hr₀_pos.le)
      (mul_lt_one_of_lt_radius hW hr₀R)).mul_left (ldaWeightBound y p q r)
  have hderiv : ∀ (n : ℕ) (t : ℝ),
      HasDerivAt (fun z ↦ ldaPoly ℝ (n + 1) y p q r * z ^ (n + 1) / ((n + 1).factorial : ℝ))
        (ldaPoly ℝ (n + 1) y p q r * t ^ n / (n.factorial : ℝ)) t := fun n t ↦ by
    convert ((hasDerivAt_pow (n + 1) t).const_mul (ldaPoly ℝ (n + 1) y p q r)).div_const
      (((n + 1).factorial : ℝ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r₀).isPreconnected (fun n t _ ↦ hderiv n t)
    (fun n t ht ↦ abs_ldaPoly_deriv_term_le n (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le))
    (y₀ := (0 : ℝ)) (Metric.mem_ball.mpr (by simpa using hr₀_pos))
    (summable_ldaEgf (by simpa using lt_trans hr₀_pos hr₀R))
    (Metric.mem_ball.mpr (by simpa using hxr₀))
  simpa only [ldaEgf] using htsum

private lemma jointRadius_bounds {x y p q r : ℝ} (hx : |x| < ldaEgfJointRadius y p q r) :
    |x| < ldaEgfRadius y p q r ∧ |x| < ldaEgfRadius 1 p q r ∧
      |x * y| < ldaEgfRadius 1 p q r := by
  have hself : |x| < ldaEgfRadius y p q r := by
    have hR := pos_ldaEgfRadius y p q r; unfold ldaEgfJointRadius at hx; linarith
  have hW₀ : 0 ≤ (1 + |p|) * (1 + |q|) * (1 + |r|) := by positivity
  have hWy : ldaWeightBound y p q r = (1 + |y|) * ((1 + |p|) * (1 + |q|) * (1 + |r|)) := by
    unfold ldaWeightBound; ring
  have hW1 : ldaWeightBound 1 p q r = 2 * ((1 + |p|) * (1 + |q|) * (1 + |r|)) := by
    unfold ldaWeightBound; norm_num; ring
  have hWy_pos := pos_ldaWeightBound y p q r; have hW1_pos := pos_ldaWeightBound 1 p q r
  have hmul : |x| * (2 * ((1 + |y|) * ((1 + |p|) * (1 + |q|) * (1 + |r|)))) < 1 := by
    have h2 : |x| * 2 < ldaEgfRadius y p q r := by unfold ldaEgfJointRadius at hx; linarith
    have h3 := mul_lt_mul_of_pos_left h2 hWy_pos
    rw [ldaEgfRadius, mul_inv_cancel₀ hWy_pos.ne', hWy] at h3; linarith
  refine ⟨hself, ?_, ?_⟩
  · have hlt : ldaWeightBound 1 p q r * |x| < 1 := by
      have hy0 : 0 ≤ |y| := abs_nonneg y; rw [hW1]; nlinarith [abs_nonneg x]
    calc |x| = (ldaWeightBound 1 p q r)⁻¹ * (ldaWeightBound 1 p q r * |x|) := by
          rw [inv_mul_cancel_left₀ hW1_pos.ne']
      _ < ldaEgfRadius 1 p q r := by
          simpa [ldaEgfRadius] using mul_lt_mul_of_pos_left hlt (inv_pos.mpr hW1_pos)
  · have hlt : ldaWeightBound 1 p q r * |x * y| < 1 := by
      rw [hW1, abs_mul]; have : |y| ≤ 1 + |y| := by linarith
      nlinarith [abs_nonneg x]
    calc |x * y| = (ldaWeightBound 1 p q r)⁻¹ * (ldaWeightBound 1 p q r * |x * y|) := by
          rw [inv_mul_cancel_left₀ hW1_pos.ne']
      _ < ldaEgfRadius 1 p q r := by
          simpa [ldaEgfRadius] using mul_lt_mul_of_pos_left hlt (inv_pos.mpr hW1_pos)

/-- **Theorem 3.3 (`\label{ldath}`, `\label{gxye1}`)**: for `y ≠ 1` and
`|x| < ldaEgfJointRadius y p q r`,
$$\frac{\partial}{\partial x} g(x, y) = y + \left(p + \frac{y r - q}{1 - y}\right) g(x, y) +
  \frac{y}{1 - y}\big(q g(x, 1) - y r g(x y, 1)\big).$$ -/
theorem hasDerivAt_ldaEgf {x y p q r : ℝ} (hy : y ≠ 1) (hx : |x| < ldaEgfJointRadius y p q r) :
    HasDerivAt (fun t ↦ ldaEgf t y p q r)
      (y + (p + (y * r - q) / (1 - y)) * ldaEgf x y p q r +
        y / (1 - y) * (q * ldaEgf x 1 p q r - y * r * ldaEgf (x * y) 1 p q r)) x := by
  obtain ⟨hx_y, hx_1, hxy_1⟩ := jointRadius_bounds hx
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hs_deriv : Summable fun n : ℕ ↦ ldaPoly ℝ (n + 1) y p q r * x ^ n / (n.factorial : ℝ) :=
    ((summable_nat_add_one_mul_geom (mul_nonneg (pos_ldaWeightBound y p q r).le (abs_nonneg x))
      (mul_lt_one_of_lt_radius (pos_ldaWeightBound y p q r) hx_y)).mul_left
      (ldaWeightBound y p q r)).of_norm_bounded fun n ↦ abs_ldaPoly_deriv_term_le n le_rfl
  have hterm :
      (fun m : ℕ ↦ ldaPoly ℝ (m + 1 + 1) y p q r * x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        fun m : ℕ ↦
          (p + (y * r - q) / (1 - y)) *
              (ldaPoly ℝ (m + 1) y p q r * x ^ (m + 1) / ((m + 1).factorial : ℝ)) +
            y / (1 - y) *
              (q * (ldaPoly ℝ (m + 1) 1 p q r * x ^ (m + 1) / ((m + 1).factorial : ℝ)) -
                y * r * (ldaPoly ℝ (m + 1) 1 p q r * (x * y) ^ (m + 1) /
                  ((m + 1).factorial : ℝ))) := by
    ext m; have hsub : m + 1 + 1 - 1 = m + 1 := rfl
    rw [ldaPoly_succ_eq ℝ (by omega : 2 ≤ m + 2) hy p q r, hsub, mul_pow]
    have hfact : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [hfact, h1y]; ring
  have hs_a := (summable_ldaEgf hx_y).mul_left (p + (y * r - q) / (1 - y))
  have hs_b1 := (summable_ldaEgf hx_1).mul_left q
  have hs_b2 := (summable_ldaEgf hxy_1).mul_left (y * r)
  have hs_b := (hs_b1.sub hs_b2).mul_left (y / (1 - y))
  convert hasDerivAt_ldaEgf_tsum hx_y using 1
  rw [hs_deriv.tsum_eq_zero_add, hterm, hs_a.tsum_add hs_b, tsum_mul_left, tsum_mul_left,
    hs_b1.tsum_sub hs_b2, tsum_mul_left, tsum_mul_left]
  simp [ldaPoly_one, add_assoc]; rfl

/-- Closed form $b_n(y; 1, 1, 1) = \frac{y(1 - y^n)}{1 - y} (n - 1)!$ for $n \ge 1, y \ne 1$. -/
theorem ldaPoly_one_one_one_of_ne (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) {y : K}
    (hy : y ≠ 1) :
    ldaPoly K n y 1 1 1 = y * (1 - y ^ n) / (1 - y) * ((n - 1).factorial : K) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  induction n, hn using Nat.le_induction with
  | base =>
    rw [ldaPoly_one]; simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    field_simp [h1y]
  | succ m hm _ =>
    rw [ldaPoly_succ_eq K (by omega : 2 ≤ m + 1) hy 1 1 1, Nat.add_sub_cancel,
      ldaPoly_one_one_one K hm]
    have hzero : 1 + (y * 1 - 1) / (1 - y) = 0 := by field_simp [h1y]; ring
    rw [hzero, zero_mul, zero_add]; ring

/-- **Specialization $g(x, 1; 1, 1, 1) = \frac{x}{1 - x}$** (Section 3, line 341) for `|x| < 1`. -/
theorem ldaEgf_one_one_one_one {x : ℝ} (hx : |x| < 1) :
    ldaEgf x 1 1 1 1 = x / (1 - x) := by
  have hterm :
      (fun n : ℕ ↦ ldaPoly ℝ (n + 1) 1 1 1 1 * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ ↦ x * x ^ n := by
    ext n; rw [ldaPoly_one_one_one ℝ (Nat.succ_pos n), pow_succ']
    have hfact : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp [hfact]
  rw [ldaEgf, hterm, ((hasSum_geometric_of_abs_lt_one hx).mul_left x).tsum_eq, div_eq_mul_inv]

/-- **Specialization $g(x, y; 1, 1, 1) = \frac{y}{1 - y} \ln\left(\frac{1 - x y}{1 - x}\right)$**
(Section 3, line 340) for `y ≠ 1`, `|x| < 1`, and `|x * y| < 1`. -/
theorem ldaEgf_one_one_one {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    ldaEgf x y 1 1 1 = y / (1 - y) * Real.log ((1 - x * y) / (1 - x)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx_lt : x < 1 := (abs_lt.mp hx).2; have hxy_lt : x * y < 1 := (abs_lt.mp hxy).2
  have hterm :
      (fun n : ℕ ↦ ldaPoly ℝ (n + 1) y 1 1 1 * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ ↦
          y / (1 - y) *
            (x ^ (n + 1) / ((n : ℝ) + 1) - (x * y) ^ (n + 1) / ((n : ℝ) + 1)) := by
    ext n; rw [ldaPoly_one_one_one_of_ne ℝ (Nat.succ_pos n) hy]
    have hsub : n + 1 - 1 = n := rfl
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [h1y, hfact, hn1]
  rw [ldaEgf, hterm,
    (((Real.hasSum_pow_div_log_of_abs_lt_one hx).sub
      (Real.hasSum_pow_div_log_of_abs_lt_one hxy)).mul_left (y / (1 - y))).tsum_eq,
    Real.log_div (by linarith) (by linarith)]
  ring

end ExponentialGF

/-! ### Refined total polynomials for Theorem 3.4 -/

section RefinedTotalPolynomials

/-- Total number of levels across all inversion sequences in $I_{n, j}$. -/
def refinedLevelTotal (n j : ℕ) : ℕ :=
  ∑ ρ : InversionSequence n with ∃ hn : 0 < n, lastEntry hn ρ = j, levelCount ρ

/-- Total number of descents across all inversion sequences in $I_{n, j}$. -/
def refinedDescentTotal (n j : ℕ) : ℕ :=
  ∑ ρ : InversionSequence n with ∃ hn : 0 < n, lastEntry hn ρ = j, descentCount ρ

/-- Total number of ascents across all inversion sequences in $I_{n, j}$. -/
def refinedAscentTotal (n j : ℕ) : ℕ :=
  ∑ ρ : InversionSequence n with ∃ hn : 0 < n, lastEntry hn ρ = j, ascentCount ρ

/-- Univariate generating polynomial $\sum_{j=1}^n \left(\sum_{\rho \in I_{n,j}}
\mathrm{lev}(\rho)\right) y^j$. -/
def levelTotalPoly (R : Type*) [CommRing R] (n : ℕ) (y : R) : R :=
  ∑ j ∈ Finset.Icc 1 n, (refinedLevelTotal n j : R) * y ^ j

/-- Univariate generating polynomial $\sum_{j=1}^n \left(\sum_{\rho \in I_{n,j}}
\mathrm{des}(\rho)\right) y^j$. -/
def descentTotalPoly (R : Type*) [CommRing R] (n : ℕ) (y : R) : R :=
  ∑ j ∈ Finset.Icc 1 n, (refinedDescentTotal n j : R) * y ^ j

/-- Univariate generating polynomial $\sum_{j=1}^n \left(\sum_{\rho \in I_{n,j}}
\mathrm{asc}(\rho)\right) y^j$. -/
def ascentTotalPoly (R : Type*) [CommRing R] (n : ℕ) (y : R) : R :=
  ∑ j ∈ Finset.Icc 1 n, (refinedAscentTotal n j : R) * y ^ j

private lemma statTotalPoly_eq_sum (R : Type*) [CommRing R]
    (stat : ∀ {n : ℕ}, InversionSequence n → ℕ) {n : ℕ} (hn : 0 < n) (y : R) :
    (∑ j ∈ Finset.Icc 1 n,
      ((∑ ρ : InversionSequence n with ∃ hn' : 0 < n, lastEntry hn' ρ = j,
        stat ρ : ℕ) : R) * y ^ j) =
      ∑ ρ : InversionSequence n, (stat ρ : R) * y ^ lastEntry hn ρ := by
  have hfiber : ∀ j ∈ Finset.Icc 1 n,
      ((∑ ρ : InversionSequence n with ∃ hn' : 0 < n, lastEntry hn' ρ = j,
        stat ρ : ℕ) : R) * y ^ j =
        ∑ ρ ∈ (Finset.univ : Finset (InversionSequence n)).filter (fun ρ ↦ lastEntry hn ρ = j),
          (stat ρ : R) * y ^ lastEntry hn ρ := by
    intro j _; rw [Nat.cast_sum, Finset.sum_mul]
    have hpred :
        (Finset.univ : Finset (InversionSequence n)).filter
            (fun ρ ↦ ∃ hn' : 0 < n, lastEntry hn' ρ = j) =
          (Finset.univ : Finset (InversionSequence n)).filter (fun ρ ↦ lastEntry hn ρ = j) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩
    rw [hpred]; exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
  rw [Finset.sum_congr rfl hfiber]
  exact Finset.sum_fiberwise_of_maps_to
    (fun ρ _ ↦ Finset.mem_Icc.mpr ⟨one_le_lastEntry hn ρ, lastEntry_le hn ρ⟩) _

theorem levelTotalPoly_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (y : R) :
    levelTotalPoly R n y = ∑ ρ : InversionSequence n, (levelCount ρ : R) * y ^ lastEntry hn ρ :=
  statTotalPoly_eq_sum R levelCount hn y

theorem descentTotalPoly_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (y : R) :
    descentTotalPoly R n y = ∑ ρ : InversionSequence n, (descentCount ρ : R) * y ^ lastEntry hn ρ :=
  statTotalPoly_eq_sum R descentCount hn y

theorem ascentTotalPoly_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (y : R) :
    ascentTotalPoly R n y = ∑ ρ : InversionSequence n, (ascentCount ρ : R) * y ^ lastEntry hn ρ :=
  statTotalPoly_eq_sum R ascentCount hn y

/-- Partition identity $L_n(y) + D_n(y) + A_n(y) = (n - 1) b_n(y; 1, 1, 1)$ for $n \ge 1$. -/
theorem levelTotalPoly_add_descentTotalPoly_add_ascentTotalPoly (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (y : R) :
    levelTotalPoly R n y + descentTotalPoly R n y + ascentTotalPoly R n y =
      ((n - 1 : ℕ) : R) * ldaPoly R n y 1 1 1 := by
  have hn0 : 0 < n := by omega
  rw [levelTotalPoly_eq_sum R hn0 y, descentTotalPoly_eq_sum R hn0 y,
    ascentTotalPoly_eq_sum R hn0 y, ldaPoly_eq_sum R hn0 y 1 1 1,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hnat : levelCount ρ + descentCount ρ + ascentCount ρ = n - 1 :=
    levelCount_add_descentCount_add_ascentCount hn ρ
  have hcast : ((levelCount ρ : R) + (descentCount ρ : R) + (ascentCount ρ : R)) =
      ((n - 1 : ℕ) : R) := by rw [← Nat.cast_add, ← Nat.cast_add, hnat]
  calc (levelCount ρ : R) * y ^ lastEntry hn0 ρ + (descentCount ρ : R) * y ^ lastEntry hn0 ρ +
        (ascentCount ρ : R) * y ^ lastEntry hn0 ρ
      = ((levelCount ρ : R) + (descentCount ρ : R) + (ascentCount ρ : R)) *
          y ^ lastEntry hn0 ρ := by ring
    _ = ((n - 1 : ℕ) : R) * (1 ^ levelCount ρ * 1 ^ descentCount ρ * 1 ^ ascentCount ρ *
          y ^ lastEntry hn0 ρ) := by rw [hcast]; ring

private lemma hasDerivAt_statPoly (stat : ∀ {n : ℕ}, InversionSequence n → ℕ)
    {n : ℕ} (hn0 : 0 < n) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ ρ : InversionSequence n, t ^ stat ρ * y ^ lastEntry hn0 ρ)
      (∑ ρ : InversionSequence n, (stat ρ : ℝ) * y ^ lastEntry hn0 ρ) 1 := by
  have hsum := HasDerivAt.sum (u := Finset.univ) fun ρ _ ↦
    (hasDerivAt_pow (stat ρ) (1 : ℝ)).mul_const (y ^ lastEntry hn0 ρ)
  convert hsum using 1
  · ext t; simp
  · simp

theorem hasDerivAt_ldaPoly_p {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    HasDerivAt (fun p : ℝ ↦ ldaPoly ℝ n y p 1 1) (levelTotalPoly ℝ n y) 1 := by
  have hn0 : 0 < n := by omega
  have heq : (fun p : ℝ ↦ ldaPoly ℝ n y p 1 1) =
      fun p : ℝ ↦ ∑ ρ : InversionSequence n, p ^ levelCount ρ * y ^ lastEntry hn0 ρ := by
    ext p; rw [ldaPoly_eq_sum ℝ hn0 y p 1 1]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq, levelTotalPoly_eq_sum ℝ hn0 y]; exact hasDerivAt_statPoly levelCount hn0 y

theorem hasDerivAt_ldaPoly_q {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    HasDerivAt (fun q : ℝ ↦ ldaPoly ℝ n y 1 q 1) (descentTotalPoly ℝ n y) 1 := by
  have hn0 : 0 < n := by omega
  have heq : (fun q : ℝ ↦ ldaPoly ℝ n y 1 q 1) =
      fun q : ℝ ↦ ∑ ρ : InversionSequence n, q ^ descentCount ρ * y ^ lastEntry hn0 ρ := by
    ext q; rw [ldaPoly_eq_sum ℝ hn0 y 1 q 1]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq, descentTotalPoly_eq_sum ℝ hn0 y]; exact hasDerivAt_statPoly descentCount hn0 y

theorem hasDerivAt_ldaPoly_r {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ldaPoly ℝ n y 1 1 r) (ascentTotalPoly ℝ n y) 1 := by
  have hn0 : 0 < n := by omega
  have heq : (fun r : ℝ ↦ ldaPoly ℝ n y 1 1 r) =
      fun r : ℝ ↦ ∑ ρ : InversionSequence n, r ^ ascentCount ρ * y ^ lastEntry hn0 ρ := by
    ext r; rw [ldaPoly_eq_sum ℝ hn0 y 1 1 r]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [heq, ascentTotalPoly_eq_sum ℝ hn0 y]; exact hasDerivAt_statPoly ascentCount hn0 y

/-- Closed form of `levelTotalPoly ℝ n y` for `2 ≤ n` and `y ≠ 1`. -/
theorem levelTotalPoly_eq {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ≠ 1) :
    levelTotalPoly ℝ n y =
      y * (1 - y ^ (n - 1)) / (1 - y) * ((n - 2).factorial : ℝ) +
        y * (1 - y ^ n) / (1 - y) * ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - 1) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnm0 : 0 < n - 1 := by omega
  have hlhs := (hasDerivAt_ldaPoly_p hn1 y).const_mul (1 - y)
  have hd_lin : HasDerivAt (fun p : ℝ ↦ (1 - y) * p + y * 1 - 1) (1 - y) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).const_mul (1 - y)).add_const (y * 1 - 1))
  have hrhs0 := (hd_lin.mul (hasDerivAt_ldaPoly_p hnm1 y)).add
    ((hasDerivAt_ldaPoly_p hnm1 1).const_mul (y * (1 - y ^ n * 1)))
  have hrhs : HasDerivAt (fun p : ℝ ↦ (1 - y) * ldaPoly ℝ n y p 1 1)
      ((1 - y) * ldaPoly ℝ (n - 1) y 1 1 1 + ((1 - y) * 1 + y * 1 - 1) *
        levelTotalPoly ℝ (n - 1) y + y * (1 - y ^ n * 1) * levelTotalPoly ℝ (n - 1) 1) 1 :=
    hrhs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      exact one_sub_mul_ldaPoly_succ ℝ hn y p 1 1)
  have heq := hlhs.unique hrhs
  have hcoeff0 : (1 - y) * 1 + y * 1 - 1 = 0 := by ring
  rw [hcoeff0, zero_mul, add_zero] at heq
  have hL1 : levelTotalPoly ℝ (n - 1) 1 =
      ((n - 1).factorial : ℝ) * ((harmonic (n - 1) : ℝ) - 1) := by
    rw [levelTotalPoly_eq_sum ℝ hnm0 1]
    simp only [one_pow, mul_one]; exact_mod_cast totalLevelCount_eq hnm1
  rw [ldaPoly_one_one_one_of_ne ℝ hnm1 hy, hL1] at heq
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  calc levelTotalPoly ℝ n y
      = ((1 - y) * levelTotalPoly ℝ n y) / (1 - y) := (mul_div_cancel_left₀ _ h1y).symm
    _ = _ := by rw [heq]; simp only [hsub2]; field_simp [h1y]

/-- Closed form of `ascentTotalPoly ℝ n y` for `2 ≤ n` and `y ≠ 1`. -/
theorem ascentTotalPoly_eq {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ≠ 1) :
    ascentTotalPoly ℝ n y =
      y ^ 2 * (1 - y ^ (n - 1)) / (1 - y) ^ 2 * ((n - 2).factorial : ℝ) -
        y ^ (n + 1) / (1 - y) * ((n - 1).factorial : ℝ) +
        y * (1 - y ^ n) / (1 - y) * (((n - 2 : ℕ) : ℝ) / 2) * ((n - 1).factorial : ℝ) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnm0 : 0 < n - 1 := by omega
  have hlhs := (hasDerivAt_ldaPoly_r hn1 y).const_mul (1 - y)
  have hd_lin1 : HasDerivAt (fun r : ℝ ↦ (1 - y) * 1 + y * r - 1) y 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).const_mul y).const_add ((1 - y) * 1) |>.sub_const 1)
  have hd_lin2 : HasDerivAt (fun r : ℝ ↦ y * (1 - y ^ n * r)) (-y ^ (n + 1)) 1 := by
    have hd_sub : HasDerivAt (fun r : ℝ ↦ 1 - y ^ n * r) (-y ^ n) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (y ^ n)).const_sub 1
    convert hd_sub.const_mul y using 1; rw [pow_succ']; ring
  have hrhs0 := (hd_lin1.mul (hasDerivAt_ldaPoly_r hnm1 y)).add
    (hd_lin2.mul (hasDerivAt_ldaPoly_r hnm1 1))
  have hrhs : HasDerivAt (fun r : ℝ ↦ (1 - y) * ldaPoly ℝ n y 1 1 r)
      (y * ldaPoly ℝ (n - 1) y 1 1 1 + ((1 - y) * 1 + y * 1 - 1) * ascentTotalPoly ℝ (n - 1) y +
        (-y ^ (n + 1) * ldaPoly ℝ (n - 1) 1 1 1 1 +
          y * (1 - y ^ n * 1) * ascentTotalPoly ℝ (n - 1) 1)) 1 :=
    hrhs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      exact one_sub_mul_ldaPoly_succ ℝ hn y 1 1 r)
  have heq := hlhs.unique hrhs
  have hcoeff0 : (1 - y) * 1 + y * 1 - 1 = 0 := by ring
  rw [hcoeff0, zero_mul, add_zero] at heq
  have hA1 : ascentTotalPoly ℝ (n - 1) 1 =
      (((n - 2 : ℕ) : ℝ) / 2) * ((n - 1).factorial : ℝ) := by
    rw [ascentTotalPoly_eq_sum ℝ hnm0 1]; simp only [one_pow, mul_one]
    have hq0 : (∑ x : InversionSequence (n - 1), (ascentCount x : ℚ)) =
        (((n - 2 : ℕ) : ℚ) / 2) * ((n - 1).factorial : ℚ) := by
      have h0 := totalAscentCount_eq hnm1
      have hsub2 : ((n - 2 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) - 1 := by
        rw [show n - 2 = (n - 1) - 1 by omega, Nat.cast_sub hnm1, Nat.cast_one]
      rw [hsub2]; exact h0
    have hr := congrArg (Rat.cast : ℚ → ℝ) hq0
    push_cast at hr
    exact hr
  rw [ldaPoly_one_one_one_of_ne ℝ hnm1 hy, ldaPoly_one_one_one ℝ hnm1, hA1] at heq
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  calc ascentTotalPoly ℝ n y
      = ((1 - y) * ascentTotalPoly ℝ n y) / (1 - y) := (mul_div_cancel_left₀ _ h1y).symm
    _ = _ := by rw [heq]; simp only [hsub2]; field_simp [h1y]; ring

end RefinedTotalPolynomials

/-! ### Remark 3.6 (lines 402--403): First-letter subsequence characterization -/

section FirstLetterSubsequence

/-- A strictly increasing subsequence `idx : Fin k → Fin n` avoiding the initial coordinate `0`
(`∀ s, 0 < (idx s : ℕ)`) whose entries form an inversion sequence when re-indexed from `1`
(`entry ρ (idx s) ≤ (s : ℕ) + 1`). -/
def IsTailInversionSubseq {n k : ℕ} (ρ : InversionSequence n) (idx : Fin k → Fin n) : Prop :=
  StrictMono idx ∧ (∀ s : Fin k, 0 < (idx s : ℕ)) ∧ (∀ s : Fin k, entry ρ (idx s) ≤ (s : ℕ) + 1)

/-- Step recurrence for the 0-based first letter `(ascentsToAscentsPermEquiv (m + 1) ρ 0 : ℕ)`
when appending `v : Fin (m + 1)` to `ρ : InversionSequence m` (`1 ≤ m`). -/
theorem ascentsToAscentsPermEquiv_zero_snoc {m : ℕ} (hm : 1 ≤ m) (ρ : InversionSequence m)
    (v : Fin (m + 1)) :
    (ascentsToAscentsPermEquiv (m + 1) (snoc ρ v) 0 : ℕ) =
      (ascentsToAscentsPermEquiv m ρ ⟨0, hm⟩ : ℕ) +
        if (v : ℕ) ≤ (ascentsToAscentsPermEquiv m ρ ⟨0, hm⟩ : ℕ) then 1 else 0 := by
  have h0 : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := rfl
  rw [h0, ascentsToAscentsPermEquiv_snoc_castSucc]
  set u : Fin m := ascentsToAscentsPermEquiv m ρ ⟨0, hm⟩
  by_cases hle : (v : ℕ) ≤ (u : ℕ)
  · rw [Fin.succAbove_of_le_castSucc v u (by simpa [Fin.le_def] using hle), Fin.val_succ,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  · rw [Fin.succAbove_of_castSucc_lt v u (by rw [Fin.lt_def, Fin.val_castSucc]; omega),
      Fin.val_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h hle, add_zero]

/-- **Remark 3.6 (lines 402--403)**: for `1 ≤ n` and `ρ : InversionSequence n`, the 0-based first
letter `(ascentsToAscentsPermEquiv n ρ ⟨0, hn⟩ : ℕ)` equals the maximum length of a subsequence of
$(\rho_2, \dots, \rho_n)$ forming an inversion sequence when re-indexed from $1$. -/
theorem isGreatest_tailInversionSubseq_length {n : ℕ} (hn : 1 ≤ n) (ρ : InversionSequence n) :
    IsGreatest {k : ℕ | ∃ idx : Fin k → Fin n, IsTailInversionSubseq ρ idx}
      (ascentsToAscentsPermEquiv n ρ ⟨0, hn⟩ : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hf : (ascentsToAscentsPermEquiv 1 ρ ⟨0, Nat.succ_pos 0⟩ : ℕ) = 0 := by
      have hlt := (ascentsToAscentsPermEquiv 1 ρ ⟨0, Nat.succ_pos 0⟩).isLt; omega
    rw [hf]
    refine ⟨⟨fun s ↦ Fin.elim0 s, fun a _ ↦ Fin.elim0 a, fun s ↦ Fin.elim0 s,
      fun s ↦ Fin.elim0 s⟩, ?_⟩
    rintro k ⟨idx, _, hpos, _⟩
    cases k with
    | zero => exact le_rfl
    | succ k' => have := hpos 0; have := (idx 0).isLt; omega
  | succ m ih =>
    rw [← snoc_init_lastVal ρ]
    set ρ₀ := init ρ; set v := lastVal ρ; have hm : 1 ≤ m + 1 := Nat.succ_pos m
    set f := (ascentsToAscentsPermEquiv (m + 1) ρ₀ ⟨0, hm⟩ : ℕ)
    obtain ⟨⟨idx₀, hmono₀, hpos₀, hbound₀⟩, hupper₀⟩ := ih hm ρ₀
    have h0eq : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0eq, ascentsToAscentsPermEquiv_zero_snoc hm ρ₀ v]
    constructor
    · by_cases hv : (v : ℕ) ≤ f
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
        refine ⟨Fin.lastCases (Fin.last (m + 1)) (fun s ↦ (idx₀ s).castSucc), ?_, ?_, ?_⟩
        · intro a b hab
          cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last => exact absurd rfl (ne_of_lt hab)
            | cast j => exact absurd hab (not_lt.mpr (Fin.castSucc_lt_last j).le)
          | cast i => cases b using Fin.lastCases with
            | last =>
              dsimp only
              rw [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.lt_def, Fin.val_castSucc,
                Fin.val_last]
              exact (idx₀ i).isLt
            | cast j =>
              dsimp only
              rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.castSucc_lt_castSucc_iff]
              exact hmono₀ (Fin.castSucc_lt_castSucc_iff.mp hab)
        · intro s; cases s using Fin.lastCases with
          | last => simp
          | cast i =>
            dsimp only
            rw [Fin.lastCases_castSucc, Fin.val_castSucc]; exact hpos₀ i
        · intro s; cases s using Fin.lastCases with
          | last =>
            dsimp only
            rw [Fin.lastCases_last, entry_snoc_last, Fin.val_last]; omega
          | cast i =>
            dsimp only
            rw [Fin.lastCases_castSucc, entry_snoc_castSucc, Fin.val_castSucc]; exact hbound₀ i
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, add_zero]
        exact ⟨fun s ↦ (idx₀ s).castSucc, fun a b hab ↦
          Fin.castSucc_lt_castSucc_iff.mpr (hmono₀ hab),
          fun s ↦ by rw [Fin.val_castSucc]; exact hpos₀ s,
          fun s ↦ by rw [entry_snoc_castSucc]; exact hbound₀ s⟩
    · rintro k ⟨idx, hmono, hpos, hbound⟩
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        by_cases hlast : (idx (Fin.last k') : ℕ) < m + 1
        · have hall : ∀ s : Fin (k' + 1), (idx s : ℕ) < m + 1 := fun s ↦ by
            rcases eq_or_lt_of_le (Fin.le_last s) with rfl | hlt
            · exact hlast
            · exact lt_trans (hmono hlt) hlast
          let idx' : Fin (k' + 1) → Fin (m + 1) := fun s ↦ ⟨(idx s : ℕ), hall s⟩
          have hk' : k' + 1 ≤ f := hupper₀ ⟨idx', fun a b hab ↦ hmono hab, fun s ↦ hpos s,
            fun s ↦ by
              have hcast : (idx' s).castSucc = idx s := Fin.ext rfl
              have hb := hbound s; rw [← hcast, entry_snoc_castSucc] at hb; exact hb⟩
          omega
        · have heq_last : idx (Fin.last k') = Fin.last (m + 1) := by
            have hlt := (idx (Fin.last k')).isLt; ext; dsimp; omega
          have hprev_lt : ∀ s : Fin k', (idx s.castSucc : ℕ) < m + 1 := fun s ↦ by
            have hlt := hmono (Fin.castSucc_lt_last s); rw [heq_last] at hlt
            simpa [Fin.lt_def] using hlt
          let idx' : Fin k' → Fin (m + 1) := fun s ↦ ⟨(idx s.castSucc : ℕ), hprev_lt s⟩
          have hk'_le : k' ≤ f := hupper₀ ⟨idx',
            fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab),
            fun s ↦ hpos s.castSucc, fun s ↦ by
              have hcast : (idx' s).castSucc = idx s.castSucc := Fin.ext rfl
              have hb := hbound s.castSucc; rw [← hcast, entry_snoc_castSucc] at hb; exact hb⟩
          have hv_bound := hbound (Fin.last k')
          rw [heq_last, entry_snoc_last, Fin.val_last] at hv_bound
          have hv_le : (v : ℕ) ≤ f := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_le h]; omega

/-- Equivalent 1-based formulation of **Remark 3.6**: `ascentsToAscentsPermEquiv n ρ` starts with
1-based letter `r` iff the maximum length of a subsequence of $(\rho_2, \dots, \rho_n)$ forming
an inversion sequence when re-indexed from $1$ equals `r - 1`. -/
theorem ascentsToAscentsPermEquiv_firstEntry_eq_iff {n : ℕ} (hn : 1 ≤ n)
    (ρ : InversionSequence n) (r : ℕ) :
    (ascentsToAscentsPermEquiv n ρ ⟨0, hn⟩ : ℕ) + 1 = r ↔
      ∃ k : ℕ, k + 1 = r ∧
        IsGreatest {k : ℕ | ∃ idx : Fin k → Fin n, IsTailInversionSubseq ρ idx} k := by
  constructor
  · rintro rfl; exact ⟨_, rfl, isGreatest_tailInversionSubseq_length hn ρ⟩
  · rintro ⟨k, rfl, hk⟩; have := hk.unique (isGreatest_tailInversionSubseq_length hn ρ); omega

end FirstLetterSubsequence

end Papers.arxiv_2203_07532
