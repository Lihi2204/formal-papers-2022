module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Taylor Expansion and Arithmetic Decay Bounds

This module formalizes the binomial Taylor expansion `\eqref{z_expansion}` and coefficient formula
`\eqref{fl_formula}` from Section 2.2 of Akula--Hiary (`arXiv:2207.06552`),
together with uniform geometric decay bounds, absolute summability on the unit disc, vanishing at
nonpositive integers, and the elementary arithmetic-geometric tail inequalities used in the proof of
convergence of `Z_m(s)`.

## Main declarations

* `Papers.arxiv_2207_06552.taylorCoeff`: the binomial Taylor coefficient
  `f_l(s) = ((-1)^l / l!) * ∏ u < l, (s + u)`.
* `Papers.arxiv_2207_06552.taylorCoeff_succ`,
  `Papers.arxiv_2207_06552.taylorCoeff_eq_ringChoose`: recurrence relation and equivalence with
  `Ring.choose (-s) l`.
* `Papers.arxiv_2207_06552.hasSum_taylorCoeff_mul_pow`: exact power series expansion
  `∑' l, f_l(s) * z^l = (1 + z)^(-s)` for `‖z‖ < 1`.
* `Papers.arxiv_2207_06552.exists_const_norm_taylorCoeff_mul_pow_le`: uniform geometric decay
  bound on closed discs `‖s‖ ≤ M` for every `0 ≤ r < 1` (and specialization to `r = 3 / 4`),
  yielding absolute summability without invoking asymptotics of the Gamma function.
* `Papers.arxiv_2207_06552.taylorCoeff_neg_nat_eq_zero`: vanishing of `f_l(-k)` for `k < l`.
* `Papers.arxiv_2207_06552.two_mul_sqrt_le_add_half` and companion inequalities: elementary
  lower bounds on `m * n + m / 2` and ratio bounds `|(k - m / 2) / (m * n + m / 2)| < 1` and
  `(k + m / 2) / (2 * m) ≤ 3 / 4`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open scoped BigOperators

/-! ### Taylor coefficients `f_l(s)` and algebraic identities -/

/-- The binomial Taylor coefficient `f_l(s)` in the expansion `(1 + z)^(-s) = ∑' l, f_l(s) * z^l`,
defined explicitly by `((-1 : ℂ) ^ l / (l.factorial : ℂ)) * ∏ u ∈ Finset.range l, (s + u)`. -/
noncomputable def taylorCoeff (s : ℂ) (l : ℕ) : ℂ :=
  ((-1 : ℂ) ^ l / (l.factorial : ℂ)) * ∏ u ∈ Finset.range l, (s + (u : ℂ))

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def (s : ℂ) (l : ℕ) :
    taylorCoeff s l =
      ((-1 : ℂ) ^ l / (l.factorial : ℂ)) * ∏ u ∈ Finset.range l, (s + (u : ℂ)) :=
  rfl

/-- At `l = 0`, `taylorCoeff s 0 = 1`. -/
@[simp]
theorem taylorCoeff_zero (s : ℂ) : taylorCoeff s 0 = 1 := by
  simp [taylorCoeff_def]

/-- At `l = 1`, `taylorCoeff s 1 = -s`. -/
@[simp]
theorem taylorCoeff_one (s : ℂ) : taylorCoeff s 1 = -s := by
  simp [taylorCoeff_def]

/-- At `l = 2`, `taylorCoeff s 2 = s * (s + 1) / 2`. -/
theorem taylorCoeff_two (s : ℂ) : taylorCoeff s 2 = s * (s + 1) / 2 := by
  simp only [taylorCoeff_def, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_two]
  norm_num
  ring

/-- Successor recurrence `f_{l+1}(s) = -((s + l) / (l + 1)) * f_l(s)` for `taylorCoeff`. -/
theorem taylorCoeff_succ (s : ℂ) (l : ℕ) :
    taylorCoeff s (l + 1) = -((s + (l : ℂ)) / ((l : ℂ) + 1)) * taylorCoeff s l := by
  rw [taylorCoeff_def, taylorCoeff_def, Finset.prod_range_succ, Nat.factorial_succ,
    pow_succ]
  have hl : ((l : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero l
  have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  push_cast
  field_simp

/-- Vanishing at nonpositive integers: for natural numbers `k < l`, `taylorCoeff (-(k : ℂ)) l = 0`.
-/
theorem taylorCoeff_neg_nat_eq_zero {k l : ℕ} (hkl : k < l) :
    taylorCoeff (-(k : ℂ)) l = 0 := by
  rw [taylorCoeff_def]
  have hprod : (∏ u ∈ Finset.range l, (-(k : ℂ) + (u : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hkl) (by simp)
  rw [hprod, mul_zero]

private lemma ascPochhammer_smeval_eq_prod_range (s : ℂ) (l : ℕ) :
    (ascPochhammer ℕ l).smeval s = ∏ u ∈ Finset.range l, (s + (u : ℂ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]

/-- The explicit coefficient `taylorCoeff s l` equals `Ring.choose (-s) l`. -/
theorem taylorCoeff_eq_ringChoose (s : ℂ) (l : ℕ) :
    taylorCoeff s l = Ring.choose (-s) l := by
  rw [Ring.choose_neg']
  have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  apply mul_left_cancel₀ hfac
  rw [taylorCoeff_def]
  have hmul : (l.factorial : ℂ) * (((-1 : ℂ) ^ l / (l.factorial : ℂ)) *
      ∏ u ∈ Finset.range l, (s + (u : ℂ))) =
      (-1 : ℂ) ^ l * ∏ u ∈ Finset.range l, (s + (u : ℂ)) := by
    field_simp
  rw [hmul, mul_comm (l.factorial : ℂ), smul_mul_assoc, mul_comm _ (l.factorial : ℂ)]
  have hpoch : (l.factorial : ℂ) * Ring.multichoose s l =
      ∏ u ∈ Finset.range l, (s + (u : ℂ)) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      ascPochhammer_smeval_eq_prod_range]
  rw [hpoch, Units.smul_def, zsmul_eq_mul]
  congr 1
  simp

/-! ### Exact binomial power series on the open unit disc -/

/-- Exact power series expansion `(1 + z)^(-s) = ∑' l, taylorCoeff s l * z^l` on `‖z‖ < 1`. -/
theorem hasSum_taylorCoeff_mul_pow (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun l : ℕ ↦ taylorCoeff s l * z ^ l) ((1 + z) ^ (-s)) := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hz_ball
  rw [zero_add] at h
  refine h.congr_fun fun l ↦ ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    taylorCoeff_eq_ringChoose]

/-- `tsum` form of the power series expansion `(1 + z)^(-s) = ∑' l, taylorCoeff s l * z^l` on
`‖z‖ < 1`. -/
theorem tsum_taylorCoeff_mul_pow (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' l : ℕ, taylorCoeff s l * z ^ l = (1 + z) ^ (-s) :=
  (hasSum_taylorCoeff_mul_pow s hz).tsum_eq

/-! ### Uniform geometric decay bounds and absolute summability -/

private lemma norm_taylorCoeff_succ_le (s : ℂ) (l : ℕ) :
    ‖taylorCoeff s (l + 1)‖ ≤ ((‖s‖ + (l : ℝ)) / ((l : ℝ) + 1)) * ‖taylorCoeff s l‖ := by
  rw [taylorCoeff_succ, norm_mul, norm_neg, norm_div]
  have hlpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hden : ‖((l : ℂ) + 1)‖ = (l : ℝ) + 1 := by
    have : ((l : ℂ) + 1) = (((l : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_of_nonneg hlpos.le]
  rw [hden]
  gcongr
  calc
    ‖s + (l : ℂ)‖ ≤ ‖s‖ + ‖(l : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖ + (l : ℝ) := by rw [Complex.norm_natCast]

private lemma norm_taylorCoeff_le_prod_div_factorial {M : ℝ} {s : ℂ}
    (hs : ‖s‖ ≤ M) (l : ℕ) :
    ‖taylorCoeff s l‖ ≤ (∏ u ∈ Finset.range l, (M + (u : ℝ))) / (l.factorial : ℝ) := by
  rw [taylorCoeff_def, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div, inv_mul_eq_div, Complex.norm_prod]
  gcongr with u _
  calc
    ‖s + (u : ℂ)‖ ≤ ‖s‖ + ‖(u : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖ + (u : ℝ) := by rw [Complex.norm_natCast]
    _ ≤ M + (u : ℝ) := by gcongr

/-- Uniform geometric decay bound: for any `M ≥ 0` and `0 ≤ r < 1`, there exists a constant
`C ≥ 0` such that `‖taylorCoeff s l‖ * r^l ≤ C * ((r + 1) / 2)^l` for all `‖s‖ ≤ M` and all
`l : ℕ`. -/
theorem exists_const_norm_taylorCoeff_mul_pow_le {M r : ℝ} (hM : 0 ≤ M)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ M → ∀ l : ℕ,
      ‖taylorCoeff s l‖ * r ^ l ≤ C * ((r + 1) / 2) ^ l := by
  set q : ℝ := (r + 1) / 2
  have hq_pos : 0 < q := by change 0 < (r + 1) / 2; linarith
  have hrq : r < q := by change r < (r + 1) / 2; linarith
  have hqr_pos : 0 < q - r := sub_pos.mpr hrq
  set L : ℕ := Nat.ceil (M * r / (q - r))
  have hL : M * r / (q - r) ≤ (L : ℝ) := Nat.le_ceil _
  let B : ℕ → ℝ := fun j ↦ (∏ u ∈ Finset.range j, (M + (u : ℝ))) / (j.factorial : ℝ)
  have hB_nonneg : ∀ j : ℕ, 0 ≤ B j := fun j ↦ by
    apply div_nonneg
    · exact Finset.prod_nonneg fun u _ ↦ by positivity
    · positivity
  set C : ℝ := ∑ j ∈ Finset.range (L + 1), B j
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hB_nonneg j
  refine ⟨C, hC_nonneg, fun s hs l ↦ ?_⟩
  have h_le_L : ∀ j : ℕ, j ≤ L → ‖taylorCoeff s j‖ * r ^ j ≤ C * q ^ j := by
    intro j hj
    have hj_mem : j ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hBj_le : B j ≤ C := Finset.single_le_sum (fun i _ ↦ hB_nonneg i) hj_mem
    have h1 : ‖taylorCoeff s j‖ ≤ B j := norm_taylorCoeff_le_prod_div_factorial hs j
    have h2 : r ^ j ≤ q ^ j := pow_le_pow_left₀ hr0 hrq.le j
    calc
      ‖taylorCoeff s j‖ * r ^ j ≤ B j * q ^ j :=
        mul_le_mul h1 h2 (pow_nonneg hr0 j) (hB_nonneg j)
      _ ≤ C * q ^ j :=
        mul_le_mul_of_nonneg_right hBj_le (pow_nonneg hq_pos.le j)
  by_cases hl : l ≤ L
  · exact h_le_L l hl
  · have hLl : L ≤ l := Nat.le_of_not_ge hl
    refine Nat.le_induction (h_le_L L le_rfl) (fun k hk ih ↦ ?_) l hLl
    have hk_le : M * r / (q - r) ≤ (k : ℝ) := hL.trans (Nat.cast_le.mpr hk)
    have hMr : M * r ≤ (q - r) * (k : ℝ) := by
      rw [mul_comm (q - r)]
      exact (div_le_iff₀ hqr_pos).mp hk_le
    have hratio : ((M + (k : ℝ)) / ((k : ℝ) + 1)) * r ≤ q := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hk1]
      nlinarith
    have hstep_s : ((‖s‖ + (k : ℝ)) / ((k : ℝ) + 1)) * r ≤ q := by
      refine le_trans ?_ hratio
      gcongr
    calc
      ‖taylorCoeff s (k + 1)‖ * r ^ (k + 1)
          = ‖taylorCoeff s (k + 1)‖ * r * r ^ k := by rw [pow_succ']; ring
      _ ≤ (((‖s‖ + (k : ℝ)) / ((k : ℝ) + 1)) * ‖taylorCoeff s k‖) * r * r ^ k := by
          gcongr
          exact norm_taylorCoeff_succ_le s k
      _ = (((‖s‖ + (k : ℝ)) / ((k : ℝ) + 1)) * r) * (‖taylorCoeff s k‖ * r ^ k) := by ring
      _ ≤ q * (C * q ^ k) :=
          mul_le_mul hstep_s ih (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k)) hq_pos.le
      _ = C * q ^ (k + 1) := by rw [pow_succ']; ring

/-- Specialization of `exists_const_norm_taylorCoeff_mul_pow_le` to `r = 3 / 4`, giving a uniform
bound `C * (7 / 8)^l` on `‖s‖ ≤ M`. -/
theorem exists_const_norm_taylorCoeff_mul_three_fourths_pow_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ M → ∀ l : ℕ,
      ‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l ≤ C * (7 / 8 : ℝ) ^ l := by
  have h := exists_const_norm_taylorCoeff_mul_pow_le hM (r := 3 / 4) (by norm_num) (by norm_num)
  simpa [show ((3 / 4 : ℝ) + 1) / 2 = 7 / 8 by norm_num] using h

/-- Absolute summability of `‖taylorCoeff s l‖ * r^l` for every `s : ℂ` and `0 ≤ r < 1`. -/
theorem summable_norm_taylorCoeff_mul_pow (s : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun l : ℕ ↦ ‖taylorCoeff s l‖ * r ^ l) := by
  obtain ⟨C, _, hC⟩ := exists_const_norm_taylorCoeff_mul_pow_le (norm_nonneg s) hr0 hr1
  have hgeom : Summable (fun l : ℕ ↦ C * ((r + 1) / 2) ^ l) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left C
  exact Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 l))
    (fun l ↦ hC s le_rfl l) hgeom

/-- Specialization of `summable_norm_taylorCoeff_mul_pow` to `r = 3 / 4`. -/
theorem summable_norm_taylorCoeff_mul_three_fourths_pow (s : ℂ) :
    Summable (fun l : ℕ ↦ ‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) :=
  summable_norm_taylorCoeff_mul_pow s (by norm_num) (by norm_num)

/-- Summability of `taylorCoeff s l * z^l` for every `s : ℂ` and `‖z‖ < 1`. -/
theorem summable_taylorCoeff_mul_pow (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun l : ℕ ↦ taylorCoeff s l * z ^ l) :=
  (hasSum_taylorCoeff_mul_pow s hz).summable

/-- Absolute summability of `‖taylorCoeff s l * z^l‖` for every `s : ℂ` and `‖z‖ < 1`. -/
theorem summable_norm_taylorCoeff_mul_cpow (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun l : ℕ ↦ ‖taylorCoeff s l * z ^ l‖) := by
  simpa [norm_mul, norm_pow] using summable_norm_taylorCoeff_mul_pow s (norm_nonneg z) hz

/-! ### Elementary arithmetic-geometric and tail inequalities -/

/-- Lower bound `1 ≤ (n : ℝ) - (n₀ : ℝ) + 1` for `n₀ ≤ n`. -/
theorem one_le_sub_add_one {n₀ n : ℕ} (hn : n₀ ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) - (n₀ : ℝ) + 1 := by
  have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

/-- Specialization `1 ≤ (n : ℝ) - 3 + 1` for `3 ≤ n`. -/
theorem one_le_sub_three_add_one {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) - 3 + 1 :=
  one_le_sub_add_one hn

/-- Lower bound `2 * m ≤ m * n + m / 2` for `3 ≤ n`. -/
theorem two_mul_le_add_half (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    2 * (m : ℝ) ≤ (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Arithmetic-geometric inequality `2 * m * √(n - n₀ + 1) ≤ m * n + m / 2` for `3 ≤ n₀ ≤ n`. -/
theorem two_mul_sqrt_le_add_half {m n₀ n : ℕ} (hn₀ : 3 ≤ n₀) (hn : n₀ ≤ n) :
    2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1) ≤ (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn₀' : (3 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀
  have hnonneg : 0 ≤ (n : ℝ) - (n₀ : ℝ) + 1 := by
    have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hsq : (Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ 2 = (n : ℝ) - (n₀ : ℝ) + 1 :=
    Real.sq_sqrt hnonneg
  have hdiff : 0 ≤ (Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1) - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 := by
    nlinarith
  calc
    2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)
        = (m : ℝ) * (2 * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) := by ring
    _ ≤ (m : ℝ) * ((n : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_left h1 hm0
    _ = (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by ring

/-- Variant of `two_mul_sqrt_le_add_half` using natural-number subtraction `n - n₀ + 1`. -/
theorem two_mul_sqrt_natSub_le_add_half {m n₀ n : ℕ} (hn₀ : 3 ≤ n₀) (hn : n₀ ≤ n) :
    2 * (m : ℝ) * Real.sqrt ((n - n₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by
  rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
  exact two_mul_sqrt_le_add_half hn₀ hn

/-- Ratio bound `(k + m / 2) / (2 * m) ≤ 3 / 4` for `1 ≤ m` and `k ≤ m`. -/
theorem add_half_div_two_mul_le {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    ((k : ℝ) + (m : ℝ) / 2) / (2 * (m : ℝ)) ≤ 3 / 4 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Sharp ratio bound `|k - m / 2| / (m * n + m / 2) ≤ 1 / 7` for `1 ≤ m`, `3 ≤ n`, and `k ≤ m`.
-/
theorem abs_sub_half_div_le {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hk : k ≤ m) :
    |(k : ℝ) - (m : ℝ) / 2| / ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) ≤ 1 / 7 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn0 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
  have hnum : |(k : ℝ) - (m : ℝ) / 2| ≤ (m : ℝ) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hden : (7 / 2 : ℝ) * (m : ℝ) ≤ (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by nlinarith
  have hden_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Unit-disc bound `|k - m / 2| / (m * n + m / 2) < 1` for `1 ≤ m`, `3 ≤ n`, and `k ≤ m`. -/
theorem abs_sub_half_div_lt_one {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hk : k ≤ m) :
    |(k : ℝ) - (m : ℝ) / 2| / ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) < 1 :=
  lt_of_le_of_lt (abs_sub_half_div_le hm hn hk) (by norm_num)

/-- Complex norm unit-disc bound `‖((k - m / 2) / (m * n + m / 2) : ℂ)‖ < 1` for `1 ≤ m`,
`3 ≤ n`, and `k ≤ m`. -/
theorem norm_sub_half_div_lt_one {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hk : k ≤ m) :
    ‖(((k : ℂ) - (m : ℂ) / 2) / ((m : ℂ) * (n : ℂ) + (m : ℂ) / 2))‖ < 1 := by
  have hcast :
      (((k : ℂ) - (m : ℂ) / 2) / ((m : ℂ) * (n : ℂ) + (m : ℂ) / 2)) =
        ((((k : ℝ) - (m : ℝ) / 2) / ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (show (0 : ℝ) < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity)]
  exact abs_sub_half_div_lt_one hm hn hk

/-- Tail lower bound `(n - n₀ + 1)^((σ + d)/2) * (2 * m)^(σ + l) ≤ (m * n + m / 2)^(σ + l)`
for `1 ≤ m`, `3 ≤ n₀ ≤ n`, `d ≤ l`, and `0 ≤ σ + d`. -/
theorem rpow_tail_le_add_half_rpow {m n₀ n d l : ℕ} {σ : ℝ} (hm : 1 ≤ m) (hn₀ : 3 ≤ n₀)
    (hn : n₀ ≤ n) (hdl : d ≤ l) (hσ : 0 ≤ σ + (d : ℝ)) :
    ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (d : ℝ)) / 2) * (2 * (m : ℝ)) ^ (σ + (l : ℝ)) ≤
      ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) ^ (σ + (l : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h1_le : (1 : ℝ) ≤ (n : ℝ) - (n₀ : ℝ) + 1 := one_le_sub_add_one hn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1) := by positivity
  have h2msqrt_pos : 0 < 2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1) := by positivity
  have hdl' : (d : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hdl
  have hσl : 0 ≤ σ + (l : ℝ) := by linarith
  have hbase := two_mul_sqrt_le_add_half (m := m) hn₀ hn
  have hstep1 : (2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ (σ + (l : ℝ)) ≤
      ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) ^ (σ + (l : ℝ)) :=
    Real.rpow_le_rpow h2msqrt_pos.le hbase hσl
  have hmul : (2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ (σ + (l : ℝ)) =
      (2 * (m : ℝ)) ^ (σ + (l : ℝ)) * (Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ (σ + (l : ℝ)) :=
    Real.mul_rpow h2m.le hsqrt_pos.le
  have hsqrt_rpow : (Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ (σ + (l : ℝ)) =
      ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (l : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    ring_nf
  have hexp : ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (d : ℝ)) / 2) ≤
      ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (l : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
  calc
    ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (d : ℝ)) / 2) * (2 * (m : ℝ)) ^ (σ + (l : ℝ))
        ≤ ((n : ℝ) - (n₀ : ℝ) + 1) ^ ((σ + (l : ℝ)) / 2) * (2 * (m : ℝ)) ^ (σ + (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg h2m.le _)
    _ = (2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (n₀ : ℝ) + 1)) ^ (σ + (l : ℝ)) := by
      rw [hmul, hsqrt_rpow, mul_comm]
    _ ≤ ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) ^ (σ + (l : ℝ)) := hstep1

/-- Reciprocal tail upper bound for `((m * n + m / 2) ^ (-(σ + l)))`. -/
theorem inv_add_half_rpow_le {m n₀ n d l : ℕ} {σ : ℝ} (hm : 1 ≤ m) (hn₀ : 3 ≤ n₀)
    (hn : n₀ ≤ n) (hdl : d ≤ l) (hσ : 0 ≤ σ + (d : ℝ)) :
    ((m : ℝ) * (n : ℝ) + (m : ℝ) / 2) ^ (-(σ + (l : ℝ))) ≤
      ((n : ℝ) - (n₀ : ℝ) + 1) ^ (-((σ + (d : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-(σ + (l : ℝ))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h1_le : (0 : ℝ) < (n : ℝ) - (n₀ : ℝ) + 1 := by linarith [one_le_sub_add_one hn]
  have hden_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by positivity
  rw [Real.rpow_neg hden_pos.le, Real.rpow_neg h1_le.le, Real.rpow_neg h2m.le, ← mul_inv]
  exact inv_anti₀ (by positivity) (rpow_tail_le_add_half_rpow hm hn₀ hn hdl hσ)

end Papers.arxiv_2207_06552
