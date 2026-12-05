module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   involving degenerate Stirling numbers associated with several degenerate polynomials and
   numbers", arXiv:2205.01928, https://arxiv.org/abs/2205.01928, DOI:
   https://doi.org/10.1134/S1061920823010041. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Papers.arxiv_2205_01928.DegenerateHyperharmonic
public import Papers.arxiv_2205_01928.DegenerateEulerAndBernoulli

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Polylogarithms and Hyperharmonic--Bernoulli Identities (Kim--Kim Theorems 8--10)

Formalization of degenerate polylogarithms $\mathrm{Li}_{k, \lambda}(t)$ (both as formal power
series and as real analytic functions on $|t| < 1$), the specialization $\mathrm{Li}_{1, \lambda}(t)
= -\log_\lambda(1 - t)$, the classical dilogarithm bridge at $\lambda = 0$ via
`TauCeti.Polylog.polylog 2`, the integral and substitution identities in eqs. (41)--(48),
Theorems 8, 9, and 10 connecting degenerate harmonic numbers, degenerate Bernoulli polynomials,
and degenerate Stirling numbers of both kinds, and a concrete non-vacuity and sharpness witness
from Sections 1--2 (lines 147--151 and 359--426) of Taekyun Kim and Dae San Kim, *"Some
identities involving degenerate Stirling numbers associated with several degenerate polynomials and
numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.degPolylogSeries`, `Papers.arxiv_2205_01928.degPolylogSeries_one_eq`,
  `Papers.arxiv_2205_01928.coeff_degPolylogSeries_succ_of_ne_zero`: formal degenerate
  polylogarithm series (eqs. (14), (41), line 151).
- `Papers.arxiv_2205_01928.realDegPolylog`, `Papers.arxiv_2205_01928.hasSum_realDegPolylog`,
  `Papers.arxiv_2205_01928.hasSum_realDegPolylog_of_ne_zero`,
  `Papers.arxiv_2205_01928.realDegPolylog_one_eq`,
  `Papers.arxiv_2205_01928.ofReal_realDegPolylog_two_zero_eq_polylog`: real analytic degenerate
  polylogarithm on $|t| < 1$ and classical dilogarithm bridge.
- `Papers.arxiv_2205_01928.X_mul_derivative_degPolylogSeries_two`,
  `Papers.arxiv_2205_01928.hasDerivAt_realDegPolylog_two`,
  `Papers.arxiv_2205_01928.hasDerivAt_realDegPolylog_two_ne_zero`,
  `Papers.arxiv_2205_01928.integral_neg_realDegLog_div`: differential and integral relations
  for $\mathrm{Li}_{2, \lambda}$ (eq. (42)).
- `Papers.arxiv_2205_01928.degPolylogSeries_two_subst_one_sub_degExp_neg`,
  `Papers.arxiv_2205_01928.realDegPolylog_two_one_sub_degExp_neg_eq_integral`: eq. (43).
- `Papers.arxiv_2205_01928.degPolylogSeries_two_subst_neg_X_mul_invOneSubPow`,
  `Papers.arxiv_2205_01928.realDegPolylog_two_neg_div_one_sub_eq_integral`,
  `Papers.arxiv_2205_01928.hasSum_realDegPolylog_neg_div_one_sub`: eq. (44).
- `Papers.arxiv_2205_01928.degBernoulli_eval_subst_logOneSubSeries_neg`,
  `Papers.arxiv_2205_01928.factorial_mul_degHarmonic_neg_eq_sum_stirlingFirst`: eq. (45) and
  Theorem 8.
- `Papers.arxiv_2205_01928.degPolylogSeries_two_subst_degExp_sub_one_mul_degExp_neg`,
  `Papers.arxiv_2205_01928.degPolylogSeries_two_subst_one_sub_degExp_neg_neg`,
  `Papers.arxiv_2205_01928.realDegPolylog_two_one_sub_degExp_neg_neg_eq_integral`,
  `Papers.arxiv_2205_01928.eval_degBernoulliPoly_neg_two_mul_add_one`: eqs. (46)--(47) and
  Theorem 9.
- `Papers.arxiv_2205_01928.degPolylogSeries_two_eq_subst_neg_logOneSubSeries`,
  `Papers.arxiv_2205_01928.inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst`,
  `Papers.arxiv_2205_01928.pow_div_mul_descFactorial_eq_sum_degBernoulli_mul_stirlingFirst`:
  eq. (48) and Theorem 10.
- `Papers.arxiv_2205_01928.exists_degPolylog_witness`: non-vacuity and sharpness witness.

## Source correspondence (`main.tex`)

- Eq. (14), line 151, & eq. (41): `degPolylogSeries`,
  `degPolylogSeries_one_eq`, `coeff_degPolylogSeries_succ_of_ne_zero`, `realDegPolylog`,
  `hasSum_realDegPolylog`, `hasSum_realDegPolylog_of_ne_zero`, `realDegPolylog_one_eq`,
  `ofReal_realDegPolylog_two_zero_eq_polylog`.
- Eq. (42): `X_mul_derivative_degPolylogSeries_two`, `hasDerivAt_realDegPolylog_two`,
  `hasDerivAt_realDegPolylog_two_ne_zero`, `integral_neg_realDegLog_div`.
- Eq. (43): `degPolylogSeries_two_subst_one_sub_degExp_neg`,
  `realDegPolylog_two_one_sub_degExp_neg_eq_integral` (in line 370 of `main.tex`, the authors
  wrote `\mathrm{Li}_2(1-e_\lambda(-t))` omitting the `,\lambda` subscript while the RHS uses
  `\log_\lambda` and line 381 cites `(43)` as `\mathrm{Li}_{2,\lambda}`).
- Eq. (44): `degPolylogSeries_two_subst_neg_X_mul_invOneSubPow`,
  `realDegPolylog_two_neg_div_one_sub_eq_integral`, `hasSum_realDegPolylog_neg_div_one_sub`.
- Eq. (45) & Theorem 8: `degBernoulli_eval_subst_logOneSubSeries_neg`,
  `factorial_mul_degHarmonic_neg_eq_sum_stirlingFirst`.
- Eqs. (46)--(47) & Theorem 9:
  `degPolylogSeries_two_subst_degExp_sub_one_mul_degExp_neg`,
  `degPolylogSeries_two_subst_one_sub_degExp_neg_neg`,
  `realDegPolylog_two_one_sub_degExp_neg_neg_eq_integral`,
  `eval_degBernoulliPoly_neg_two_mul_add_one`.
- Eq. (48) & Theorem 10: `degPolylogSeries_two_eq_subst_neg_logOneSubSeries`,
  `inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst`,
  `pow_div_mul_descFactorial_eq_sum_degBernoulli_mul_stirlingFirst`.

## Formalization Notes

None (in line 370 of `main.tex`, `\mathrm{Li}_2(1-e_\lambda(-t))` omits the `,\lambda` subscript
that is implicit from `(42)`, `(43)`'s RHS, and line 381).
-/

public section

namespace Papers.arxiv_2205_01928

open Finset MeasureTheory
open scoped Topology PowerSeries

/-! ### Degenerate polylogarithms (Eq. (14), line 151, Eq. (41)) -/

section DegeneratePolylog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal degenerate polylogarithm series
$\mathrm{Li}_{k, \lambda}(X) = \sum_{n=1}^\infty
\frac{(\lambda - 1)_{n - 1}}{(n - 1)!\, n^k} (-1)^{n - 1} X^n \in R\llbracket X \rrbracket$,
agreeing with $\sum_{n=1}^\infty \frac{\lambda^{n - 1} (1)_{n, 1/\lambda}}{(n - 1)!\, n^k}
(-1)^{n - 1} X^n$ for $\lambda \neq 0$ and extending smoothly to $\lambda = 0$. -/
def degPolylogSeries (k : ℤ) (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else ((n - 1).factorial : ℚ)⁻¹ • (((n : ℚ) ^ k)⁻¹ • (degLogCoeff lam n * (-1 : R) ^ (n - 1)))

/-- Definitional unfolding of `degPolylogSeries`. -/
theorem degPolylogSeries_def (k : ℤ) (lam : R) :
    degPolylogSeries k lam = PowerSeries.mk fun n ↦
      if n = 0 then 0
      else ((n - 1).factorial : ℚ)⁻¹ •
        (((n : ℚ) ^ k)⁻¹ • (degLogCoeff lam n * (-1 : R) ^ (n - 1))) := by rfl

@[simp, grind =] theorem coeff_degPolylogSeries_zero (k : ℤ) (lam : R) :
    PowerSeries.coeff 0 (degPolylogSeries k lam) = 0 := by
  simp [degPolylogSeries_def]

@[simp, grind =] theorem coeff_degPolylogSeries_succ (k : ℤ) (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degPolylogSeries k lam) =
      (n.factorial : ℚ)⁻¹ •
        ((((n + 1 : ℕ) : ℚ) ^ k)⁻¹ • (degLogCoeff lam (n + 1) * (-1 : R) ^ n)) := by
  simp [degPolylogSeries_def]

@[simp] theorem constantCoeff_degPolylogSeries (k : ℤ) (lam : R) :
    PowerSeries.constantCoeff (degPolylogSeries k lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degPolylogSeries_zero]

@[simp] theorem map_degPolylogSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (k : ℤ) (lam : R) :
    PowerSeries.map f (degPolylogSeries k lam) = degPolylogSeries k (f lam) := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_map, coeff_degPolylogSeries_succ, Algebra.smul_def, map_mul,
      map_pow, map_neg, map_one, RingHom.map_rat_algebraMap, map_degLogCoeff]

/-- Formal specialization at $k = 1$ (line 151): $\mathrm{Li}_{1, \lambda}(X) =
-\log_\lambda(1 - X)$. -/
theorem degPolylogSeries_one_eq (lam : R) :
    degPolylogSeries 1 lam = -(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) := by
  ext n; cases n with
  | zero =>
    rw [coeff_degPolylogSeries_zero, map_neg, PowerSeries.coeff_rescale]
    simp
  | succ n =>
    rw [coeff_degPolylogSeries_succ, map_neg, PowerSeries.coeff_rescale,
      coeff_logOneAddSeries_succ, zpow_one, smul_smul]
    have hq : (n.factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : ℚ))⁻¹ = ((n + 1).factorial : ℚ)⁻¹ := by
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hn, hn1]
    rw [hq, Algebra.smul_def, Algebra.smul_def, pow_succ (-1 : R) n]; ring

/-- Eq. (14) coefficient formula over a characteristic-zero field $K$ for $\lambda \neq 0$:
$[X^{n+1}] \mathrm{Li}_{k, \lambda}(X) = \frac{\lambda^n (1)_{n+1, 1/\lambda}}{n!\, (n+1)^k}
(-1)^n$. -/
theorem coeff_degPolylogSeries_succ_of_ne_zero {K : Type*} [Field K] [CharZero K] (k : ℤ)
    {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degPolylogSeries k lam) =
      lam ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1) /
        ((n.factorial : K) * ((n + 1 : ℕ) : K) ^ k) * (-1 : K) ^ n := by
  rw [coeff_degPolylogSeries_succ, degLogCoeff_eq_pow_mul_descFactorial hlam (Nat.succ_pos n)]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Algebra.smul_def, map_inv₀, map_zpow₀,
    map_natCast]
  ring

end DegeneratePolylog

/-! ### Real analytic degenerate polylogarithm and differential/integral relations
(Eqs. (14), (41)--(42)) -/

section RealDegPolylog

/-- Real analytic degenerate polylogarithm $\mathrm{Li}_{k, \lambda}(t) =
\sum_{n=1}^\infty \frac{(\lambda - 1)_{n - 1}}{(n - 1)!\, n^k} (-1)^{n - 1} t^n$ for $|t| < 1$. -/
noncomputable def realDegPolylog (k : ℤ) (lam t : ℝ) : ℝ :=
  ∑' n : ℕ,
    (if n = 0 then 0
    else degLogCoeff lam n * (-1 : ℝ) ^ (n - 1) /
      (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * t ^ n

/-- Definitional unfolding of `realDegPolylog`. -/
theorem realDegPolylog_def (k : ℤ) (lam t : ℝ) :
    realDegPolylog k lam t =
      ∑' n : ℕ,
        (if n = 0 then 0
        else degLogCoeff lam n * (-1 : ℝ) ^ (n - 1) /
          (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * t ^ n := by rfl

@[simp, grind =] theorem realDegPolylog_zero_arg (k : ℤ) (lam : ℝ) :
    realDegPolylog k lam 0 = 0 := by
  rw [realDegPolylog_def, show (fun n : ℕ ↦ (if n = 0 then 0 else degLogCoeff lam n *
    (-1 : ℝ) ^ (n - 1) / (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * (0 : ℝ) ^ n) =
      fun _ ↦ (0 : ℝ) from funext fun n ↦ by cases n <;> simp, tsum_zero]

private lemma summable_degLogCoeff_div_factorial_mul_pow (lam : ℝ) {r : ℝ} (hr : |r| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |degLogCoeff lam (n + 1) / ((n + 1).factorial : ℝ)| * |r| ^ (n + 1) ≤ C := by
  have hs := (hasSum_realDegLog_one_add (lam := lam) (t := |r|)
    (by simpa [abs_abs] using hr)).summable
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
  have hmem := hC ⟨n + 1, rfl⟩
  dsimp only at hmem
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))] at hmem
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))]
  calc |degLogCoeff lam (n + 1)| / ((n + 1).factorial : ℝ) * |r| ^ (n + 1)
      = |degLogCoeff lam (n + 1)| * (|r| ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
    _ ≤ max C 0 := hmem.trans (le_max_left _ _)

private lemma summable_realDegPolylog_bound (k : ℤ) (lam : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      |degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k)| * r ^ (n + 1) := by
  obtain ⟨s, hs_pos, hs1, hrs⟩ : ∃ s : ℝ, 0 < s ∧ |s| < 1 ∧ r < s :=
    ⟨(1 + r) / 2, by linarith, by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩
  obtain ⟨C, hC0, hC⟩ := summable_degLogCoeff_div_factorial_mul_pow lam hs1
  let d : ℕ := (1 - k).toNat
  have hq : ‖r / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hs_pos.le), div_lt_one hs_pos]; exact hrs
  have hmaj : Summable fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ d * (r / s) ^ (n + 1) :=
    (((summable_pow_mul_geometric_of_norm_lt_one d hq).comp_injective
      Nat.succ_injective).mul_left C).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
  have hbound := hC n; rw [abs_of_pos hs_pos] at hbound
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hzpow : ((n + 1 : ℕ) : ℝ) ^ (1 - k) ≤ ((n + 1 : ℕ) : ℝ) ^ d := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by exact_mod_cast Nat.succ_pos n) (by dsimp [d]; omega)
  have habs_eq : |degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n /
      ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k)| * r ^ (n + 1) =
      |degLogCoeff lam (n + 1) / ((n + 1).factorial : ℝ)| * s ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) ^ (1 - k) * (r / s) ^ (n + 1)) := by
    rw [← abs_of_nonneg (pow_nonneg hr0 (n + 1)), ← abs_mul, show (degLogCoeff lam (n + 1) *
        (-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k)) * r ^ (n + 1) =
        (degLogCoeff lam (n + 1) / ((n + 1).factorial : ℝ) * s ^ (n + 1)) *
          ((-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ (1 - k) * (r / s) ^ (n + 1)) by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ), sub_eq_add_neg,
          zpow_add₀ hn0, zpow_one, zpow_neg, div_pow]
        field_simp [hs_pos.ne', hn0, hfac0, zpow_ne_zero k hn0]]
    simp_rw [abs_mul, abs_pow, abs_of_pos hs_pos, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (zpow_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (1 - k)),
      abs_of_nonneg (div_nonneg hr0 hs_pos.le)]
  rw [habs_eq]
  exact (mul_le_mul hbound (mul_le_mul_of_nonneg_right hzpow (by positivity))
    (by positivity) hC0).trans_eq (by ring)

/-- Convergent power series representation of `realDegPolylog` on $|t| < 1$. -/
theorem hasSum_realDegPolylog {k : ℤ} {lam t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then 0
        else degLogCoeff lam n * (-1 : ℝ) ^ (n - 1) /
          (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * t ^ n)
      (realDegPolylog k lam t) := by
  have hs_succ : Summable fun n : ℕ ↦
      (degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n /
        ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k)) * t ^ (n + 1) := by
    refine Summable.of_norm_bounded (summable_realDegPolylog_bound k lam (abs_nonneg t) ht)
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hs : Summable fun n : ℕ ↦
      (if n = 0 then 0
      else degLogCoeff lam n * (-1 : ℝ) ^ (n - 1) /
        (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * t ^ n := by
    rw [← summable_nat_add_iff 1]
    exact hs_succ.congr fun n ↦ by simp
  exact hs.hasSum

/-- Shifted-index convergent series representation of `realDegPolylog` on $|t| < 1$. -/
theorem hasSum_realDegPolylog_succ {k : ℤ} {lam t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n /
          ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k)) * t ^ (n + 1))
      (realDegPolylog k lam t) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (if n = 0 then 0
      else degLogCoeff lam n * (-1 : ℝ) ^ (n - 1) /
        (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * t ^ n) 1).mpr
    (hasSum_realDegPolylog (k := k) (lam := lam) ht)
  simpa using h

/-- **Eq. (14)** for real $\lambda \neq 0$ and $|t| < 1$:
$\sum_{n=1}^\infty \frac{\lambda^{n - 1} (1)_{n, 1/\lambda}}{(n - 1)!\, n^k} (-1)^{n - 1} t^n =
\mathrm{Li}_{k, \lambda}(t)$. -/
theorem hasSum_realDegPolylog_of_ne_zero {k : ℤ} {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        if n = 0 then 0
        else (lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n /
          (((n - 1).factorial : ℝ) * (n : ℝ) ^ k)) * (-1 : ℝ) ^ (n - 1) * t ^ n)
      (realDegPolylog k lam t) := by
  refine (hasSum_realDegPolylog (k := k) (lam := lam) ht).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [degLogCoeff_eq_pow_mul_descFactorial hlam (Nat.succ_pos n)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring

/-- **Line 151**: for all $\lambda \in \mathbb{R}$ and $|t| < 1$,
$\mathrm{Li}_{1, \lambda}(t) = -\log_\lambda(1 - t)$. -/
theorem realDegPolylog_one_eq {lam t : ℝ} (ht : |t| < 1) :
    realDegPolylog 1 lam t = -realDegLog lam (1 - t) := by
  have hlog := (hasSum_realDegLog_one_add (lam := lam) (t := -t) (by simpa using ht)).neg
  have heq : -realDegLog lam (1 + -t) = -realDegLog lam (1 - t) := by rw [sub_eq_add_neg]
  rw [heq] at hlog
  refine (hasSum_realDegPolylog (k := 1) (lam := lam) ht).unique (hlog.congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zpow_one]
    rw [Nat.factorial_succ, Nat.cast_mul, neg_pow t (n + 1), pow_succ (-1 : ℝ) n]
    ring

/-- Classical dilogarithm bridge at $\lambda = 0$: for $|t| < 1$,
$\mathrm{Li}_{2, 0}(t) = \mathrm{Li}_2(t)$ via `TauCeti.Polylog.polylog 2`. -/
theorem ofReal_realDegPolylog_two_zero_eq_polylog {t : ℝ} (ht : |t| < 1) :
    (realDegPolylog 2 0 t : ℂ) = TauCeti.Polylog.polylog 2 (t : ℂ) := by
  have hreal : HasSum (fun n : ℕ ↦ t ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2))
      (realDegPolylog 2 0 t) := by
    refine (hasSum_realDegPolylog_succ (k := 2) (lam := 0) ht).congr_fun fun n ↦ ?_
    rw [degLogCoeff_zero_left (Nat.succ_pos n), Nat.succ_eq_add_one, Nat.add_sub_cancel, zpow_two]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hlin : (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
      positivity
    field_simp [hfac, hlin]
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]
  have hc1 : HasSum (fun n : ℕ ↦ (t : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (realDegPolylog 2 0 t : ℂ) := by
    refine (Complex.ofRealCLM.hasSum hreal).congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply]; push_cast; rfl
  have hc2 : HasSum (fun n : ℕ ↦ (t : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (TauCeti.Polylog.polylog 2 (t : ℂ)) :=
    TauCeti.Polylog.hasSum_polylog_two (by simpa [Complex.norm_real] using ht.le)
  exact hc1.unique hc2

/-- **Eq. (42)** (formal): $X \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{2, \lambda}(X) =
-\log_\lambda(1 - X)$. -/
theorem X_mul_derivative_degPolylogSeries_two {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.X * d⁄dX (degPolylogSeries 2 lam) =
      -(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) := by
  ext n; cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, map_neg, PowerSeries.coeff_rescale]; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_degPolylogSeries_succ,
      map_neg, PowerSeries.coeff_rescale, coeff_logOneAddSeries_succ, zpow_two,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← Nat.cast_add_one (R := R),
      ← map_natCast (algebraMap ℚ R) (n + 1)]
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hq : (n.factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ))⁻¹ *
        ((n + 1 : ℕ) : ℚ) = ((n + 1).factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hn, hn1]
    rw [← hq, pow_succ (-1 : R) n]; simp only [map_mul]; ring

private noncomputable def derivRealDegPolylogTwo (lam t : ℝ) : ℝ :=
  if t = 0 then 1 else -realDegLog lam (1 - t) / t

private lemma hasSum_derivRealDegPolylogTwo (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * t ^ n)
      (derivRealDegPolylogTwo lam t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [derivRealDegPolylogTwo, ↓reduceIte]
    have hf0 : (fun n : ℕ ↦
        (degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * (0 : ℝ) ^ n) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      funext n; cases n with
      | zero => simp
      | succ n => simp
    rw [hf0]; exact hasSum_ite_eq 0 (1 : ℝ)
  · simp only [derivRealDegPolylogTwo, ht0, ↓reduceIte]
    have hlog := (hasSum_realDegLog_one_add (lam := lam) (t := -t) (by simpa using ht)).neg
    have heq : -realDegLog lam (1 + -t) = -realDegLog lam (1 - t) := by rw [sub_eq_add_neg]
    rw [heq] at hlog
    have hshift := ((hasSum_nat_add_iff' 1).mpr hlog).div_const t
    simp only [degLogCoeff_zero, zero_mul, Finset.sum_range_one, sub_zero, neg_zero] at hshift
    refine hshift.congr_fun fun n ↦ ?_
    have hpow : (-t) ^ (n + 1) = -((-1 : ℝ) ^ n * t ^ n * t) := by
      rw [neg_pow t (n + 1), pow_succ (-1 : ℝ) n, pow_succ t n]; ring
    rw [hpow]; field_simp [ht0]

private lemma derivRealDegPolylogTwo_eq_tsum (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    derivRealDegPolylogTwo lam t =
      ∑' n : ℕ, (degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * t ^ n :=
  (hasSum_derivRealDegPolylogTwo lam ht).tsum_eq.symm

private lemma deriv_term_norm_le {lam C r s y : ℝ} (hs_pos : 0 < s) (hy : |y| ≤ r) (n : ℕ)
    (hbound : |degLogCoeff lam (n + 1) / ((n + 1).factorial : ℝ)| * s ^ (n + 1) ≤ C) :
    ‖(degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * y ^ n‖ ≤
      (C / s) * (r / s) ^ n := by
  have hr0 : 0 ≤ r := (abs_nonneg y).trans hy
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    mul_one, abs_of_pos hfac_pos]
  have hle : |degLogCoeff lam (n + 1)| / ((n + 1).factorial : ℝ) * |y| ^ n ≤
      (|degLogCoeff lam (n + 1) / ((n + 1).factorial : ℝ)| * s ^ (n + 1)) / s * (r / s) ^ n := by
    rw [abs_div, abs_of_pos hfac_pos, pow_succ s n, div_pow]
    calc |degLogCoeff lam (n + 1)| / ((n + 1).factorial : ℝ) * |y| ^ n
        ≤ |degLogCoeff lam (n + 1)| / ((n + 1).factorial : ℝ) * r ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy n)
            (div_nonneg (abs_nonneg _) hfac_pos.le)
      _ = |degLogCoeff lam (n + 1)| / ((n + 1).factorial : ℝ) * (s ^ n * s) / s *
            (r ^ n / s ^ n) := by field_simp [hs_pos.ne']
  exact hle.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbound hs_pos.le)
    (pow_nonneg (div_nonneg hr0 hs_pos.le) n))

private lemma hasDerivAt_tsum_pow_succ {c c' : ℕ → ℝ} {r s C : ℝ}
    (hr_pos : 0 < r) (hs_pos : 0 < s) (hrs : r < s)
    (hc' : ∀ n, c n * ((n + 1 : ℕ) : ℝ) = c' n)
    (hbound : ∀ n, |c' n| * r ^ n ≤ (C / s) * (r / s) ^ n) :
    (∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ (n + 1)) (∑' n : ℕ, c' n * y ^ n) y) ∧
    ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ, c' n * y ^ n) (Metric.closedBall 0 r) := by
  have hu : Summable fun n : ℕ ↦ (C / s) * (r / s) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hr_pos.le hs_pos.le)
      ((div_lt_one hs_pos).mpr hrs)).mul_left (C / s)
  have hle : ∀ n (z : ℝ), |z| ≤ r → ‖c' n * z ^ n‖ ≤ (C / s) * (r / s) ^ n := fun n z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n)
      (abs_nonneg _)).trans (hbound n)
  refine ⟨fun y hy ↦ ?_, continuousOn_tsum (fun n ↦ by fun_prop) hu fun n z hz ↦ hle n z
    (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz)⟩
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ ↦ (C / s) * (r / s) ^ n)
    (t := Metric.ball (0 : ℝ) r) (g := fun n z ↦ c n * z ^ (n + 1))
    (g' := fun n z ↦ c' n * z ^ n) hu Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n z _ ↦ ((hasDerivAt_pow (n + 1) z).const_mul (c n)).congr_deriv (by
      simp only [Nat.add_sub_cancel, ← mul_assoc, hc']))
    (fun n z hz ↦ hle n z (by
      have hlt : |z| < r := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz
      exact hlt.le))
    (y₀ := 0) (by simp [hr_pos])
    (by rw [show (fun n : ℕ ↦ c n * (0 : ℝ) ^ (n + 1)) = 0 from funext fun _ ↦ by simp]
        exact summable_zero) hy

private lemma deriv_polylog2_ball_data (lam : ℝ) {r : ℝ} (hr_pos : 0 < r) (hr1 : r < 1) :
    (∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (realDegPolylog 2 lam) (derivRealDegPolylogTwo lam y) y) ∧
    ContinuousOn (derivRealDegPolylogTwo lam) (Metric.closedBall 0 r) := by
  let s : ℝ := (1 + r) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs1 : |s| < 1 := by rw [abs_of_pos hs_pos]; dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  obtain ⟨C, _, hC⟩ := summable_degLogCoeff_div_factorial_mul_pow lam hs1
  let c : ℕ → ℝ := fun n ↦
    degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 : ℤ))
  let c' : ℕ → ℝ := fun n ↦ degLogCoeff lam (n + 1) * (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)
  have hc' : ∀ n, c n * ((n + 1 : ℕ) : ℝ) = c' n := fun n ↦ by
    dsimp only [c, c']; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [zpow_two, Nat.factorial_succ, Nat.cast_mul]; field_simp [hn1]
  obtain ⟨hderiv, hcont⟩ := hasDerivAt_tsum_pow_succ hr_pos hs_pos hrs (C := C) hc' fun n ↦ by
    have hbound := hC n; rw [abs_of_pos hs_pos] at hbound
    have hle := deriv_term_norm_le hs_pos (r := r) (y := r) (abs_of_pos hr_pos).le n hbound
    rwa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos] at hle
  refine ⟨fun y hy ↦ ?_, hcont.congr fun y hy ↦ ?_⟩
  · have hyr : |y| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
    have hev : (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ (n + 1)) =ᶠ[𝓝 y] realDegPolylog 2 lam := by
      refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ ?_
      have hzr : |z| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz
      exact (hasSum_realDegPolylog_succ (k := 2) (lam := lam) (by linarith)).tsum_eq
    have hd := (hderiv y hy).congr_of_eventuallyEq hev.symm
    rwa [← derivRealDegPolylogTwo_eq_tsum lam (by linarith)] at hd
  · have hyr : |y| ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy
    exact derivRealDegPolylogTwo_eq_tsum lam (by linarith)

private lemma hasDerivAt_realDegPolylog_two_aux (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (realDegPolylog 2 lam) (derivRealDegPolylogTwo lam t) t :=
  (deriv_polylog2_ball_data lam (r := (1 + |t|) / 2) (by positivity) (by linarith)).1 t
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)

/-- **Eq. (42)** (real derivative at all $|t| < 1$):
$\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{Li}_{2, \lambda}(t) = -\frac{\log_\lambda(1 - t)}{t}$
(extended continuously by $1$ at $t = 0$). -/
theorem hasDerivAt_realDegPolylog_two {lam t : ℝ} (ht : |t| < 1) :
    HasDerivAt (realDegPolylog 2 lam)
      (if t = 0 then 1 else -realDegLog lam (1 - t) / t) t :=
  hasDerivAt_realDegPolylog_two_aux lam ht

/-- **Eq. (42)** (real derivative away from $t = 0$): for $t \neq 0$ with $|t| < 1$,
$\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{Li}_{2, \lambda}(t) = -\frac{\log_\lambda(1 - t)}{t}$. -/
theorem hasDerivAt_realDegPolylog_two_ne_zero {lam t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasDerivAt (realDegPolylog 2 lam) (-realDegLog lam (1 - t) / t) t := by
  simpa [ht0] using hasDerivAt_realDegPolylog_two (lam := lam) ht

private lemma continuousOn_derivRealDegPolylogTwo_ball (lam : ℝ) :
    ContinuousOn (derivRealDegPolylogTwo lam) (Metric.ball 0 1) := fun y hy ↦ by
  have hy1 : |y| < 1 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
  have hyr : y ∈ Metric.ball (0 : ℝ) ((1 + |y|) / 2) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  exact ((deriv_polylog2_ball_data lam (r := (1 + |y|) / 2) (by positivity)
    (by linarith)).2.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyr)
      Metric.ball_subset_closedBall)).continuousWithinAt

private lemma realDegPolylog_two_comp_eq_integral (lam : ℝ) {g g' rhs : ℝ → ℝ} {t : ℝ}
    (hg0 : g 0 = 0) (hgt : ∀ u ∈ Set.uIcc 0 t, |g u| < 1)
    (hg_cont : ContinuousOn g (Set.uIcc 0 t)) (hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt g (g' u) u)
    (hg'_cont : ContinuousOn g' (Set.uIcc 0 t))
    (hrhs : ∀ u ∈ Set.uIoc 0 t, u ≠ 0 → derivRealDegPolylogTwo lam (g u) * g' u = rhs u) :
    realDegPolylog 2 lam (g t) = ∫ u in (0 : ℝ)..t, rhs u := by
  have hD_cont : ContinuousOn (fun u ↦ derivRealDegPolylogTwo lam (g u) * g' u) (Set.uIcc 0 t) :=
    ((continuousOn_derivRealDegPolylogTwo_ball lam).comp hg_cont fun u hu ↦ by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hgt u hu).mul hg'_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u hu ↦ (hasDerivAt_realDegPolylog_two_aux lam (hgt u hu)).comp u (hderiv u hu))
    hD_cont.intervalIntegrable
  dsimp only [Function.comp_def] at hftc
  rw [hg0, realDegPolylog_zero_arg, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff]] with u hu hmem
  exact hrhs u hmem hu

/-- **Eq. (42)** (real integral): for all $\lambda \in \mathbb{R}$ and $|t| < 1$,
$-\int_0^t \frac{1}{x} \log_\lambda(1 - x)\, \mathrm{d}x = \mathrm{Li}_{2, \lambda}(t)$. -/
theorem integral_neg_realDegLog_div (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∫ x in (0 : ℝ)..t, -realDegLog lam (1 - x) / x) = realDegPolylog 2 lam t := by
  refine (realDegPolylog_two_comp_eq_integral lam (g := fun x ↦ x) (g' := fun _ ↦ 1) (t := t) rfl
    (fun u hu ↦ by
      rcases Set.mem_uIcc.mp hu with ⟨h0, hut⟩ | ⟨hut, h0⟩ <;> rw [abs_lt] <;>
        constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2])
    continuousOn_id (fun u _ ↦ hasDerivAt_id u) continuousOn_const fun u _ hu ↦ by
      simp [derivRealDegPolylogTwo, hu]).symm

end RealDegPolylog

/-! ### Formal and real identities: Eqs. (43)--(45) and Theorem 8 -/

section Identities43To45

section FormalHelpers

variable {R : Type*} [CommRing R]

private lemma eq_of_X_mul_eq (f g : R⟦X⟧) (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n; simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

private lemma derivative_rescale_neg_one_polylog (f : R⟦X⟧) :
    d⁄dX (PowerSeries.rescale (-1 : R) f) = -PowerSeries.rescale (-1 : R) (d⁄dX f) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']; ring

private lemma rescale_neg_one_eq_subst (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) f = f.subst (-PowerSeries.X) := by
  rw [PowerSeries.rescale_eq_subst]; congr 1; ext n; cases n <;> simp [PowerSeries.coeff_X]

private lemma rescale_neg_one_subst (f : R⟦X⟧) {g : R⟦X⟧} (hg : PowerSeries.HasSubst g) :
    (PowerSeries.rescale (-1 : R) f).subst g = f.subst (-g) := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [rescale_neg_one_eq_subst, PowerSeries.subst_comp_subst_apply hneg hg,
    ← PowerSeries.coe_substAlgHom hg, map_neg, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hg]

private lemma subst_rescale_neg_one (f : R⟦X⟧) {g : R⟦X⟧} (hg : PowerSeries.HasSubst g) :
    f.subst (PowerSeries.rescale (-1 : R) g) = PowerSeries.rescale (-1 : R) (f.subst g) := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [rescale_neg_one_eq_subst, rescale_neg_one_eq_subst,
    PowerSeries.subst_comp_subst_apply hg hneg]

private lemma eq_of_derivative_eq_of_constantCoeff_eq [Algebra ℚ R] {f g : R⟦X⟧}
    (hd : d⁄dX f = d⁄dX g) (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    f = g := by
  have : HasUniqueDiv R := .of_module_rat R
  exact PowerSeries.derivative.ext hd hc

private lemma isUnit_rescale_neg_one_degExpDivX [Algebra ℚ R] (lam : R) :
    IsUnit (PowerSeries.rescale (-1 : R) (degExpDivX lam)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale]
  simp only [pow_zero, one_mul, coeff_degExpDivX, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
    inv_one, one_smul, degenerateDescFactorial_one]
  exact isUnit_one

private lemma inv_factorial_rat_smul_cancel_pl [Algebra ℚ R] (n : ℕ) (x : R) :
    (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma sum_range_succ_eq_Icc_one_pl {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf0 : f 0 = 0) : ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', hf0, add_zero]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

private lemma inv_factorial_rat_smul_mul_factorial_pl [Algebra ℚ R] (n : ℕ) (x : R) :
    (n.factorial : ℚ)⁻¹ • ((n.factorial : R) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma succ_factorial_mul_inv_smul_pl [Algebra ℚ R] (n : ℕ) (x : R) :
    ((n + 1).factorial : R) * (((n + 1 : ℕ) : ℚ)⁻¹ • x) = (n.factorial : R) * x := by
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : R), Algebra.smul_def,
    ← map_natCast (algebraMap ℚ R) (n + 1), mul_assoc,
    ← mul_assoc (algebraMap ℚ R (n + 1 : ℕ)), ← map_mul, mul_inv_cancel₀ hn1, map_one, one_mul]

private lemma neg_one_pow_mul_sub_pl {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) :
    (-1 : R) ^ (a - 1) * (-1 : R) ^ (b - 1) = (-1 : R) ^ (a - b) := by
  have h : (a - 1) + (b - 1) = (a - b) + 2 * (b - 1) := by omega
  rw [← pow_add, h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma constantCoeff_one_sub_rescale_degExp [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff
      (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_one]
  simp [PowerSeries.coeff_rescale]

private lemma hasSubst_one_sub_rescale_degExp [Algebra ℚ R] (lam : R) :
    PowerSeries.HasSubst (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_one_sub_rescale_degExp lam)

private lemma hasSubst_neg_logOneSubSeries [Algebra ℚ R] (lam : R) :
    PowerSeries.HasSubst (-(PowerSeries.rescale (-1 : R) (logOneAddSeries lam))) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, PowerSeries.coeff_rescale]
    simp)

private lemma constantCoeff_subst_eq_zero {f g : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (f.subst g) = 0 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (by simpa [PowerSeries.constantCoeff_eq] using hg0), hf0, map_zero]

private lemma one_sub_X_mul_invOneSubPow_one :
    (1 - PowerSeries.X : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = 1 := by
  have h := (PowerSeries.invOneSubPow R 1).inv_val
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

private lemma derivative_egf_alt [Algebra ℚ R] (f : ℕ → R) :
    d⁄dX (PowerSeries.mk fun n ↦
        if n = 0 then 0 else (n.factorial : ℚ)⁻¹ • ((-1 : R) ^ (n - 1) * f (n - 1))) =
      PowerSeries.rescale (-1 : R) (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • f n) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Algebra.smul_def, ← Nat.cast_add_one (R := R), ← map_natCast (algebraMap ℚ R) (n + 1)]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hq : ((n + 1 : ℕ) : ℚ) * ((n + 1).factorial : ℚ)⁻¹ = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hn, hn1]
  rw [← hq]; simp only [map_mul]; ring

private lemma cancel_rescale_degExp_sub_one [Algebra ℚ R] (mu : R) {A B : R⟦X⟧}
    (h : (PowerSeries.rescale (-1 : R) (PowerSeries.degExp mu 1) - 1) * A =
      (PowerSeries.rescale (-1 : R) (PowerSeries.degExp mu 1) - 1) * B) : A = B := by
  have hfac : PowerSeries.rescale (-1 : R) (PowerSeries.degExp mu 1) - 1 =
      PowerSeries.X * -(PowerSeries.rescale (-1 : R) (degExpDivX mu)) := by
    rw [← map_one (PowerSeries.rescale (-1 : R)), ← map_sub, ← X_mul_degExpDivX mu,
      map_mul, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul]; ring
  rw [hfac, mul_assoc, mul_assoc] at h
  exact (isUnit_rescale_neg_one_degExpDivX mu).neg.mul_left_cancel (eq_of_X_mul_eq _ _ h)

end FormalHelpers

private lemma hasDerivAt_degenerateExp_neg (lam a u : ℝ) (hu : 0 < 1 - lam * u) :
    HasDerivAt (fun s : ℝ ↦ Real.degenerateExp lam a (-s))
      (-a * Real.degenerateExp lam (a - lam) (-u)) u := by
  by_cases hlam : lam = 0
  · subst hlam
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (a * -s)) (Real.exp (a * -u) * (a * -1)) u := by
      simpa using ((hasDerivAt_id u).neg.const_mul a).exp
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [Real.degenerateExp_zero_left])).congr_deriv ?_
    simp only [sub_zero, Real.degenerateExp_zero_left]; ring
  · have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lam * -s) (-lam) u := by
      simpa using (((hasDerivAt_id u).neg.const_mul lam).const_add 1)
    have hne : 1 + lam * -u ≠ 0 := by linarith
    have hrpow := (Real.hasDerivAt_rpow_const (p := a / lam) (Or.inl hne)).comp u hlin
    refine (hrpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [Real.degenerateExp_of_ne_zero hlam])).congr_deriv ?_
    rw [Real.degenerateExp_of_ne_zero hlam]
    have hpow_eq : a / lam - 1 = (a - lam) / lam := by field_simp [hlam]
    rw [hpow_eq]; field_simp [hlam]

private lemma continuousOn_degenerateExp_neg (lam a : ℝ) {s : Set ℝ}
    (hs : ∀ u ∈ s, 0 < 1 - lam * u) :
    ContinuousOn (fun u : ℝ ↦ Real.degenerateExp lam a (-u)) s :=
  fun u hu ↦ (hasDerivAt_degenerateExp_neg lam a u (hs u hu)).continuousAt.continuousWithinAt

private lemma realDegLog_inv (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    realDegLog lam y⁻¹ = -realDegLog (-lam) y := by
  by_cases hlam : lam = 0
  · subst hlam; simp [Real.log_inv]
  · rw [realDegLog_of_ne_zero hlam, realDegLog_of_ne_zero (neg_ne_zero.mpr hlam),
      Real.inv_rpow hy.le, Real.rpow_neg hy.le]
    ring

section Eq43

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Eq. (43)** (formal): over any commutative $\mathbb{Q}$-algebra $R$,
$\mathrm{Li}_{2, \lambda}(1 - e_\lambda(-X)) =
\sum_{n=1}^\infty (-1)^{n-1} \beta_{n-1, \lambda}(1 - \lambda) \frac{X^n}{n!}$. -/
theorem degPolylogSeries_two_subst_one_sub_degExp_neg (lam : R) :
    (degPolylogSeries 2 lam).subst
        (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (n.factorial : ℚ)⁻¹ •
          ((-1 : R) ^ (n - 1) * (degBernoulliPoly lam (n - 1)).eval (1 - lam)) := by
  set E : R⟦X⟧ := PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)
  set g : R⟦X⟧ := 1 - E
  have hg0 : PowerSeries.constantCoeff g = 0 := constantCoeff_one_sub_rescale_degExp lam
  have hg : PowerSeries.HasSubst g := hasSubst_one_sub_rescale_degExp lam
  set F : R⟦X⟧ := (degPolylogSeries 2 lam).subst g
  set G : R⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then 0
    else (n.factorial : ℚ)⁻¹ •
      ((-1 : R) ^ (n - 1) * (degBernoulliPoly lam (n - 1)).eval (1 - lam))
  have hlog : -(PowerSeries.rescale (-1 : R) (logOneAddSeries lam)).subst g = PowerSeries.X := by
    have hneg : -g = PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1 - 1) := by
      simp [g, E, map_sub]
    rw [rescale_neg_one_subst _ hg, hneg,
      subst_rescale_neg_one _ (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
      logOneAddSeries_subst_degExp_sub_one, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul,
      neg_neg]
  have hdiff : g * (d⁄dX (degPolylogSeries 2 lam)).subst g = PowerSeries.X := by
    have hsub := congrArg (PowerSeries.subst g) (X_mul_derivative_degPolylogSeries_two lam)
    rw [PowerSeries.subst_mul hg, PowerSeries.subst_X hg, ← PowerSeries.coe_substAlgHom hg,
      map_neg, PowerSeries.coe_substAlgHom] at hsub
    exact hsub.trans hlog
  have hdg : d⁄dX g = PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam (1 - lam)) := by
    dsimp [g, E]
    rw [map_sub, PowerSeries.derivative_one, zero_sub, derivative_rescale_neg_one_polylog,
      neg_neg, derivative_degExp, map_one, one_mul]
  have hF_ode : (E - 1) * d⁄dX F =
      (-PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam (1 - lam)) := by
    calc (E - 1) * d⁄dX F
        = -(g * (d⁄dX (degPolylogSeries 2 lam)).subst g * d⁄dX g) := by
          dsimp [F]; rw [PowerSeries.derivative_subst hg]; dsimp [g]; ring
      _ = (-PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam (1 - lam)) := by
          rw [hdiff, hdg]; ring
  have hG_ode : (E - 1) * d⁄dX G =
      (-PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam (1 - lam)) := by
    have hbern := congrArg (PowerSeries.rescale (-1 : R))
      (degBernoulliPoly_generating_function lam (1 - lam))
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X, map_neg, map_one,
      neg_one_mul] at hbern
    rwa [derivative_egf_alt fun n ↦ (degBernoulliPoly lam n).eval (1 - lam)]
  refine eq_of_derivative_eq_of_constantCoeff_eq
    (cancel_rescale_degExp_sub_one lam (hF_ode.trans hG_ode.symm)) ?_
  rw [constantCoeff_subst_eq_zero (constantCoeff_degPolylogSeries 2 lam) hg0,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [G]

/-- **Eq. (43)** (real integral identity): for $\lambda, t \in \mathbb{R}$ such that
$1 - \lambda u > 0$ and $|1 - e_\lambda(-u)| < 1$ on $u \in [0, t]$ (or $[t, 0]$),
$\mathrm{Li}_{2, \lambda}(1 - e_\lambda(-t)) =
\int_0^t \frac{-u}{e_\lambda(-u) - 1} e_\lambda^{1 - \lambda}(-u)\, \mathrm{d}u$. -/
theorem realDegPolylog_two_one_sub_degExp_neg_eq_integral (lam t : ℝ)
    (ht : ∀ u ∈ Set.uIcc 0 t, 0 < 1 - lam * u ∧ |1 - Real.degenerateExp lam 1 (-u)| < 1) :
    realDegPolylog 2 lam (1 - Real.degenerateExp lam 1 (-t)) =
      ∫ u in (0 : ℝ)..t,
        (-u) / (Real.degenerateExp lam 1 (-u) - 1) * Real.degenerateExp lam (1 - lam) (-u) := by
  refine realDegPolylog_two_comp_eq_integral lam (g := fun u ↦ 1 - Real.degenerateExp lam 1 (-u))
    (g' := fun u ↦ Real.degenerateExp lam (1 - lam) (-u)) (by simp) (fun u hu ↦ (ht u hu).2)
    (continuousOn_const.sub (continuousOn_degenerateExp_neg lam 1 fun u hu ↦ (ht u hu).1))
    (fun u hu ↦ by simpa using (hasDerivAt_degenerateExp_neg lam 1 u (ht u hu).1).const_sub 1)
    (continuousOn_degenerateExp_neg lam (1 - lam) fun u hu ↦ (ht u hu).1) fun u hmem hu ↦ ?_
  have hpos : 0 < 1 + lam * (-u) := by
    simpa [sub_eq_add_neg, mul_neg] using (ht u (Set.uIoc_subset_uIcc hmem)).1
  have hgu : 1 - Real.degenerateExp lam 1 (-u) ≠ 0 := fun h0 ↦ by
    have he1 : Real.degenerateExp lam 1 (-u) = 1 := by linarith
    have hinv := congrArg (realDegLog lam) he1
    rw [realDegLog_degenerateExp hpos, realDegLog_one_right] at hinv
    exact hu (by linarith)
  have he1 : Real.degenerateExp lam 1 (-u) - 1 ≠ 0 := fun h ↦ hgu (by linarith)
  have hlog : realDegLog lam (1 - (1 - Real.degenerateExp lam 1 (-u))) = -u := by
    rw [sub_sub_cancel]; exact realDegLog_degenerateExp hpos
  simp only [derivRealDegPolylogTwo, hgu, ↓reduceIte, hlog]
  field_simp [hgu, he1]; ring

end Eq43

section Eq44

/-- **Eq. (44)** (formal): over any commutative $\mathbb{Q}$-algebra $R$,
$\mathrm{Li}_{2, \lambda}\!\left(-\frac{X}{1 - X}\right) =
-\sum_{n=1}^\infty \frac{H_{n, -\lambda}}{n} X^n$. -/
theorem degPolylogSeries_two_subst_neg_X_mul_invOneSubPow {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) :
    (degPolylogSeries 2 lam).subst (-PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧)) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else -((n : ℚ)⁻¹ • degHarmonic (-lam) n) := by
  set inv1 : R⟦X⟧ := (PowerSeries.invOneSubPow R 1 : R⟦X⟧)
  set v : R⟦X⟧ := -PowerSeries.X * inv1
  have hv0 : PowerSeries.constantCoeff v = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [v]
  have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  set F : R⟦X⟧ := (degPolylogSeries 2 lam).subst v
  set G : R⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then 0 else -((n : ℚ)⁻¹ • degHarmonic (-lam) n)
  have hdiff : v * (d⁄dX (degPolylogSeries 2 lam)).subst v =
      PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) := by
    have hsub := congrArg (PowerSeries.subst v) (X_mul_derivative_degPolylogSeries_two lam)
    rw [PowerSeries.subst_mul hv, PowerSeries.subst_X hv, ← PowerSeries.coe_substAlgHom hv,
      map_neg, PowerSeries.coe_substAlgHom, rescale_neg_one_subst _ hv,
      show -v = PowerSeries.X * inv1 by dsimp [v]; ring] at hsub
    dsimp only [inv1] at hsub
    rwa [← rescale_neg_one_logOneAddSeries_neg] at hsub
  have hdv : d⁄dX v = -(inv1 * inv1) := by
    have hinv2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) = inv1 * inv1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.invOneSubPow_add, Units.val_mul]
    have hder : d⁄dX (PowerSeries.X * inv1) = (PowerSeries.invOneSubPow R 2 : R⟦X⟧) := by
      ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
      simp [inv1, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, Nat.choose_one_right,
        add_comm]
    rw [show v = -(PowerSeries.X * inv1) by dsimp [v]; ring, map_neg, hder, hinv2]
  have hF_X : PowerSeries.X * d⁄dX F =
      PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) * inv1 := by
    have h1 : (-inv1) * (PowerSeries.X * d⁄dX F) =
        (-inv1) * (PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) * inv1) := by
      calc (-inv1) * (PowerSeries.X * d⁄dX F)
          = v * (d⁄dX (degPolylogSeries 2 lam)).subst v * d⁄dX v := by
            dsimp [F]; rw [PowerSeries.derivative_subst hv]; dsimp [v]; ring
        _ = (-inv1) * (PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) * inv1) := by
            rw [hdiff, hdv]; ring
    have h2 := congrArg ((1 - PowerSeries.X : R⟦X⟧) * ·) h1
    rw [← mul_assoc, mul_neg, one_sub_X_mul_invOneSubPow_one, neg_one_mul, ← mul_assoc, mul_neg,
      one_sub_X_mul_invOneSubPow_one, neg_one_mul] at h2
    exact neg_inj.mp h2
  have hG_X : PowerSeries.X * d⁄dX G =
      PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) * inv1 := by
    have hgen := congrArg (-·) (degHarmonic_generating_function (-lam))
    rw [neg_mul, neg_neg] at hgen
    change PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) * inv1 =
      -(PowerSeries.mk fun n ↦ degHarmonic (-lam) n) at hgen
    rw [hgen]; ext n; cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_neg,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
        Algebra.smul_def, neg_mul, mul_assoc, ← Nat.cast_add_one (R := R),
        ← map_natCast (algebraMap ℚ R) (n + 1), mul_comm (degHarmonic (-lam) (n + 1)),
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
        map_one, one_mul]
  refine eq_of_derivative_eq_of_constantCoeff_eq (eq_of_X_mul_eq _ _ (hF_X.trans hG_X.symm)) ?_
  rw [constantCoeff_subst_eq_zero (constantCoeff_degPolylogSeries 2 lam) hv0,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [G]

/-- **Eq. (44)** (real integral identity): for $\lambda \in \mathbb{R}$ and $-1 < t < 1/2$,
$\mathrm{Li}_{2, \lambda}\!\left(-\frac{t}{1 - t}\right) =
\int_0^t \frac{\log_{-\lambda}(1 - u)}{u(1 - u)}\, \mathrm{d}u$. -/
theorem realDegPolylog_two_neg_div_one_sub_eq_integral (lam : ℝ) {t : ℝ} (ht1 : -1 < t)
    (ht2 : t < 1 / 2) :
    realDegPolylog 2 lam (-t / (1 - t)) =
      ∫ u in (0 : ℝ)..t, realDegLog (-lam) (1 - u) / (u * (1 - u)) := by
  have hu_bounds : ∀ u ∈ Set.uIcc (0 : ℝ) t, -1 < u ∧ u < 1 / 2 := fun u hu ↦ by
    rcases Set.mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  refine realDegPolylog_two_comp_eq_integral lam (g := fun u ↦ -u / (1 - u))
    (g' := fun u ↦ (-(1 - u) ^ 2)⁻¹) (by simp)
    (fun u hu ↦ by
      have h1u : 0 < 1 - u := by linarith [(hu_bounds u hu).2]
      rw [abs_div, abs_neg, abs_of_pos h1u, div_lt_one h1u, abs_lt]
      constructor <;> linarith [(hu_bounds u hu).1, (hu_bounds u hu).2])
    (continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id) fun u hu ↦
      by linarith [(hu_bounds u hu).2])
    (fun u hu ↦ by
      have h1u : 1 - u ≠ 0 := by linarith [(hu_bounds u hu).2]
      refine (((hasDerivAt_id u).neg).div ((hasDerivAt_id u).const_sub 1) h1u).congr_deriv ?_
      dsimp; field_simp [h1u]; ring)
    ((continuousOn_const.sub continuousOn_id).pow 2 |>.neg.inv₀
      fun u hu ↦ neg_ne_zero.mpr (pow_ne_zero 2 (by dsimp; linarith [(hu_bounds u hu).2])))
    fun u hmem hu ↦ ?_
  have h1u_pos : 0 < 1 - u := by linarith [(hu_bounds u (Set.uIoc_subset_uIcc hmem)).2]
  have hgu : -u / (1 - u) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) h1u_pos.ne'
  have h1g : 1 - (-u / (1 - u)) = (1 - u)⁻¹ := by field_simp [h1u_pos.ne']; ring
  simp only [derivRealDegPolylogTwo, hgu, ↓reduceIte, h1g, realDegLog_inv lam h1u_pos]
  field_simp [hu, h1u_pos.ne']

private lemma summable_degHarmonic_div_bound (lam : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ s C : ℝ, r < s ∧ s < 1 ∧ 0 < s ∧ 0 ≤ C ∧
      ∀ n : ℕ, ‖-degHarmonic (-lam) (n + 1)‖ * r ^ n ≤ (C / s) * (r / s) ^ n := by
  obtain ⟨s, hs_pos, hs1, hrs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ r < s :=
    ⟨(1 + r) / 2, by linarith, by linarith, by linarith⟩
  have hsum := (hasSum_degHyperharmonic (lam := -lam) (t := s) (r := 1)
    (by rw [abs_of_pos hs_pos]; exact hs1) (le_refl 1)).summable
  obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨s, max C 0, hrs, hs1, hs_pos, le_max_right _ _, fun n ↦ ?_⟩
  have hmem := hC ⟨n + 1, rfl⟩
  dsimp only [degHyperharmonic_one] at hmem
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hs_pos] at hmem
  have hle : ‖-degHarmonic (-lam) (n + 1)‖ ≤ max C 0 / s ^ (n + 1) := by
    rw [norm_neg, le_div_iff₀ (pow_pos hs_pos _)]
    exact hmem.trans (le_max_left _ _)
  calc ‖-degHarmonic (-lam) (n + 1)‖ * r ^ n
      ≤ (max C 0 / s ^ (n + 1)) * r ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 _)
    _ = (max C 0 / s) * (r / s) ^ n := by
      rw [pow_succ s n, div_pow]; field_simp [hs_pos.ne']

/-- **Eq. (44)** (convergent `HasSum` expansion): for $\lambda \in \mathbb{R}$ and
$-1 < t < 1/2$,
$\sum_{n=1}^\infty -\frac{(n - 1)!\, H_{n, -\lambda}}{n!} t^n =
\mathrm{Li}_{2, \lambda}\!\left(-\frac{t}{1 - t}\right)$. -/
theorem hasSum_realDegPolylog_neg_div_one_sub {lam t : ℝ} (ht1 : -1 < t) (ht2 : t < 1 / 2) :
    HasSum (fun n : ℕ ↦
        if n = 0 then 0
        else -(((n - 1).factorial : ℝ) * degHarmonic (-lam) n) * (t ^ n / (n.factorial : ℝ)))
      (realDegPolylog 2 lam (-t / (1 - t))) := by
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨ht1, by linarith⟩
  obtain ⟨r, hr_pos, hr1, htr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ |t| < r :=
    ⟨(1 + |t|) / 2, by positivity, by linarith, by linarith⟩
  obtain ⟨s, C, hrs, _, hs_pos, _, hbound⟩ := summable_degHarmonic_div_bound lam hr_pos.le hr1
  have hu : Summable fun n : ℕ ↦ (C / s) * (r / s) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hr_pos.le hs_pos.le)
      ((div_lt_one hs_pos).mpr hrs)).mul_left (C / s)
  let c : ℕ → ℝ := fun n ↦ -degHarmonic (-lam) (n + 1) / ((n + 1 : ℕ) : ℝ)
  let c' : ℕ → ℝ := fun n ↦ -degHarmonic (-lam) (n + 1)
  have hc' : ∀ n, c n * ((n + 1 : ℕ) : ℝ) = c' n := fun n ↦ div_mul_cancel₀ _ (by positivity)
  obtain ⟨hderiv, hcont⟩ := hasDerivAt_tsum_pow_succ hr_pos hs_pos hrs hc' fun n ↦ by
    simpa [c', Real.norm_eq_abs] using hbound n
  have hu_sub : Set.uIcc (0 : ℝ) t ⊆ Metric.ball (0 : ℝ) r := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rcases Set.mem_uIcc.mp hy with ⟨h0, hyt⟩ | ⟨hyt, h0⟩
    · rw [abs_of_nonneg h0]; exact hyt.trans_lt (lt_of_le_of_lt (le_abs_self t) htr)
    · rw [abs_of_nonpos h0]; exact lt_of_le_of_lt (by linarith [neg_le_abs t]) htr
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun y hy ↦ hderiv y (hu_sub hy))
    (hcont.mono (hu_sub.trans Metric.ball_subset_closedBall)).intervalIntegrable
  have hS0 : (∑' n : ℕ, c n * (0 : ℝ) ^ (n + 1)) = 0 := by simp
  rw [hS0, sub_zero] at hftc
  have hsum_val : (∑' n : ℕ, c n * t ^ (n + 1)) = realDegPolylog 2 lam (-t / (1 - t)) := by
    rw [realDegPolylog_two_neg_div_one_sub_eq_integral lam ht1 ht2, ← hftc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 by simp [ae_iff]] with y hy hmem
    have hy_abs : |y| < 1 := by
      have hyr := hu_sub (Set.uIoc_subset_uIcc hmem)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hyr; linarith
    have hshift := ((hasSum_nat_add_iff' 1).mpr
      (hasSum_degHyperharmonic (lam := -lam) (t := y) (r := 1) hy_abs (le_refl 1))).neg
    simp only [degHyperharmonic_one, degHarmonic_zero, zero_mul, Finset.sum_range_one,
      sub_zero, pow_one] at hshift
    have hmul : y * ∑' n : ℕ, c' n * y ^ n = -(-realDegLog (-lam) (1 - y) / (1 - y)) := by
      rw [← tsum_mul_left, ← hshift.tsum_eq]
      congr 1; funext n; dsimp [c']; rw [pow_succ y n]; ring
    have hy1 : 1 - y ≠ 0 := by linarith [(abs_lt.mp hy_abs).2]
    calc ∑' n : ℕ, c' n * y ^ n
        = (y * ∑' n : ℕ, c' n * y ^ n) / y := (mul_div_cancel_left₀ _ hy).symm
      _ = realDegLog (-lam) (1 - y) / (y * (1 - y)) := by rw [hmul]; field_simp [hy, hy1]
  have hterm : Summable fun n : ℕ ↦ c n * t ^ (n + 1) := by
    refine Summable.of_norm_bounded (hu.mul_right (|t|)) fun n ↦ ?_
    have hc_le : |c n| ≤ |c' n| := by
      dsimp only [c, c']; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos n)
    rw [Real.norm_eq_abs, abs_mul, pow_succ t n, abs_mul, abs_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
    calc |c n| * |t| ^ n ≤ |c' n| * r ^ n :=
          mul_le_mul hc_le (pow_le_pow_left₀ (abs_nonneg t) htr.le n) (by positivity) (abs_nonneg _)
      _ ≤ C / s * (r / s) ^ n := by simpa [c', Real.norm_eq_abs] using hbound n
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ if n = 0 then 0 else
      -(((n - 1).factorial : ℝ) * degHarmonic (-lam) n) * (t ^ n / (n.factorial : ℝ))) 1).mp ?_
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
  refine (hsum_val ▸ hterm.hasSum).congr_fun fun n ↦ ?_
  dsimp [c]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hn, hn1]

end Eq44

section Eq45AndTheorem8

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Eq. (45)** (formal): substituting $X \mapsto \log_{-\lambda}(1 - X)$ into the series from
eq. (43) yields $-\sum_{n=1}^\infty \frac{H_{n, -\lambda}}{n} X^n$. -/
theorem degBernoulli_eval_subst_logOneSubSeries_neg (lam : R) :
    (PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (n.factorial : ℚ)⁻¹ •
          ((-1 : R) ^ (n - 1) * (degBernoulliPoly lam (n - 1)).eval (1 - lam))).subst
        (PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam))) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else -((n : ℚ)⁻¹ • degHarmonic (-lam) n) := by
  set Lneg : R⟦X⟧ := PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam))
  have hLneg : PowerSeries.HasSubst Lneg := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp)
  have hE := hasSubst_one_sub_rescale_degExp lam
  have hcomp : (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)).subst Lneg =
      -PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    have hsubE : (PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)).subst Lneg =
        (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
      rw [show PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1) =
          PowerSeries.degExp (-lam) (-1) by simpa using rescale_neg_one_degExp_neg (-lam) 1]
      dsimp [Lneg]
      rw [subst_rescale_neg_one _ (hasSubst_logOneAddSeries (-lam)), degExp_subst_logOneAddSeries]
      simpa using (invOneSubPow_eq_oneAddPow_neg (R := R) 1).symm
    rw [PowerSeries.subst_sub hLneg, ← PowerSeries.coe_substAlgHom hLneg, map_one,
      PowerSeries.coe_substAlgHom, hsubE]
    calc (1 : R⟦X⟧) - (PowerSeries.invOneSubPow R 1 : R⟦X⟧)
        = (1 - PowerSeries.X) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) -
            (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by rw [one_sub_X_mul_invOneSubPow_one]
      _ = -PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by ring
  have h43 := congrArg (PowerSeries.subst Lneg) (degPolylogSeries_two_subst_one_sub_degExp_neg lam)
  rw [PowerSeries.subst_comp_subst_apply hE hLneg, hcomp,
    degPolylogSeries_two_subst_neg_X_mul_invOneSubPow] at h43
  exact h43.symm

/-- **Theorem 8**: for all $n \ge 1$ over any commutative $\mathbb{Q}$-algebra $R$,
$(n - 1)!\, H_{n, -\lambda} =
\sum_{k=1}^n (-1)^{n - k} \beta_{k - 1, \lambda}(1 - \lambda) S_{1, -\lambda}(n, k)$. -/
theorem factorial_mul_degHarmonic_neg_eq_sum_stirlingFirst (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1).factorial : R) * degHarmonic (-lam) n =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n - k) * (degBernoulliPoly lam (k - 1)).eval (1 - lam) *
          stirlingFirst (-lam) n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) f)
    (degBernoulli_eval_subst_logOneSubSeries_neg lam)
  rw [factorial_mul_coeff_subst_logOneSubSeries, PowerSeries.coeff_mk,
    ite_eq_right (Nat.succ_ne_zero m), mul_neg, succ_factorial_mul_inv_smul_pl,
    sum_range_succ_eq_Icc_one_pl (m + 1) _ (by simp)] at hcoef
  have hLHS : (-1 : R) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1),
      (k.factorial : R) * PowerSeries.coeff k (PowerSeries.mk fun j ↦
        if j = 0 then 0
        else (j.factorial : ℚ)⁻¹ •
          ((-1 : R) ^ (j - 1) * (degBernoulliPoly lam (j - 1)).eval (1 - lam))) *
        stirlingFirst (-lam) (m + 1) k =
      -∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : R) ^ ((m + 1) - k) * (degBernoulliPoly lam (k - 1)).eval (1 - lam) *
          stirlingFirst (-lam) (m + 1) k := by
    rw [pow_succ' (-1 : R) m, neg_one_mul, neg_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk1
    rw [PowerSeries.coeff_mk, ite_eq_right hk0, inv_factorial_rat_smul_cancel_pl,
      ← mul_assoc ((-1 : R) ^ m), ← mul_assoc ((-1 : R) ^ m)]
    congr 2; exact neg_one_pow_mul_sub_pl (Nat.succ_pos m) hk1 hkm
  rw [hLHS] at hcoef
  simpa [Nat.add_sub_cancel] using neg_inj.mp hcoef.symm

end Eq45AndTheorem8

end Identities43To45

/-! ### Formal and real identities: Eqs. (46)--(48) and Theorems 9--10 -/

section Identities46To48

section Eq46To47AndTheorem9

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Eq. (46)** (formal): over any commutative $\mathbb{Q}$-algebra $R$,
$\mathrm{Li}_{2, \lambda}\!\left(\frac{e_\lambda(X) - 1}{e_\lambda(X)}\right) =
\sum_{n=1}^\infty \left(\sum_{k=1}^n (k - 1)!\, (-1)^{k - 1} H_{k, -\lambda}
S_{2, \lambda}(n, k)\right) \frac{X^n}{n!}$. -/
theorem degPolylogSeries_two_subst_degExp_sub_one_mul_degExp_neg (lam : R) :
    (degPolylogSeries 2 lam).subst
        ((PowerSeries.degExp lam 1 - 1) *
          PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (n.factorial : ℚ)⁻¹ •
          ∑ k ∈ Finset.Icc 1 n,
            ((k - 1).factorial : R) * (-1 : R) ^ (k - 1) * degHarmonic (-lam) k *
              stirlingSecond lam n k := by
  set inv1 : R⟦X⟧ := (PowerSeries.invOneSubPow R 1 : R⟦X⟧)
  set Eneg : R⟦X⟧ := PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1)
  set u : R⟦X⟧ := 1 - PowerSeries.degExp lam 1
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hv : PowerSeries.HasSubst (-PowerSeries.X * inv1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)
  have hEneg : Eneg = PowerSeries.degExp lam (-1) := rescale_neg_one_degExp_neg lam 1
  have hinv_sub : inv1.subst u = Eneg := by
    have h1 := congrArg (PowerSeries.subst u) (one_sub_X_mul_invOneSubPow_one (R := R))
    rw [PowerSeries.subst_mul hu, PowerSeries.subst_sub hu, ← PowerSeries.coe_substAlgHom hu,
      map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hu] at h1
    rw [show (1 : R⟦X⟧) - u = PowerSeries.degExp lam 1 by dsimp [u]; ring] at h1
    have h2 := congrArg (Eneg * ·) h1
    rw [← mul_assoc, hEneg, mul_comm (PowerSeries.degExp lam (-1)), PowerSeries.degExp_mul_neg,
      one_mul, mul_one, ← hEneg] at h2
    exact h2
  have hcomp : (-PowerSeries.X * inv1).subst u = (PowerSeries.degExp lam 1 - 1) * Eneg := by
    rw [PowerSeries.subst_mul hu, ← PowerSeries.coe_substAlgHom hu, map_neg,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hu, hinv_sub]
    dsimp [u]; ring
  have h44 := congrArg (PowerSeries.subst u)
    (degPolylogSeries_two_subst_neg_X_mul_invOneSubPow lam)
  rw [PowerSeries.subst_comp_subst_apply hv hu, hcomp] at h44
  rw [h44]; ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_subst_eq_zero (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)
        (by simp [u])]
    simp
  | succ m =>
    rw [PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m),
      ← inv_factorial_rat_smul_mul_factorial_pl (m + 1) (PowerSeries.coeff (m + 1) _)]
    congr 1
    rw [show u = 1 - PowerSeries.degExp lam 1 from rfl,
      factorial_mul_coeff_subst_one_sub_degExp, sum_range_succ_eq_Icc_one_pl (m + 1) _ (by simp)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel,
      mul_assoc ((-1 : R) ^ (j + 1)), mul_neg, succ_factorial_mul_inv_smul_pl,
      pow_succ' (-1 : R) j]
    ring

private lemma oneAddPow_subst_degExp_neg_sub_one (lam x : R) :
    (PowerSeries.oneAddPow (-x) (PowerSeries.X : R⟦X⟧)).subst
        (PowerSeries.degExp lam (-1) - 1) =
      PowerSeries.degExp lam x := by
  have h := congrArg (PowerSeries.rescale (-1 : R)) (oneAddPow_subst_degExp_sub_one (-lam) (-x))
  have hE : PowerSeries.HasSubst (PowerSeries.degExp (-lam) 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rwa [← subst_rescale_neg_one _ hE, map_sub, map_one, rescale_neg_one_degExp_neg,
    rescale_neg_one_degExp_neg, neg_neg] at h

/-- **Eq. (47)** (formal): over any commutative $\mathbb{Q}$-algebra $R$,
$\mathrm{Li}_{2, \lambda}(1 - e_{-\lambda}(-X)) =
\sum_{n=1}^\infty (-1)^{n - 1} \beta_{n - 1, -\lambda}(2\lambda + 1) \frac{X^n}{n!}$. -/
theorem degPolylogSeries_two_subst_one_sub_degExp_neg_neg (lam : R) :
    (degPolylogSeries 2 lam).subst
        (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (n.factorial : ℚ)⁻¹ •
          ((-1 : R) ^ (n - 1) * (degBernoulliPoly (-lam) (n - 1)).eval (2 * lam + 1)) := by
  set Eneg : R⟦X⟧ := PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1)
  have hEneg : Eneg = PowerSeries.degExp lam (-1) := rescale_neg_one_degExp_neg lam 1
  set u : R⟦X⟧ := PowerSeries.degExp lam (-1) - 1
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  set S : R⟦X⟧ := (logOneAddSeries lam).subst u
  have hdS : d⁄dX S = -PowerSeries.degExp lam (-2 * lam) := by
    dsimp [S]
    rw [PowerSeries.derivative_subst hu, derivative_logOneAddSeries,
      show lam - 1 = -(1 - lam) by ring, oneAddPow_subst_degExp_neg_sub_one]
    dsimp [u]
    rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_degExp,
      show PowerSeries.C (-1 : R) = -1 by simp, neg_one_mul, mul_neg, ← PowerSeries.degExp_add]
    congr 2; ring
  have h1lam : (1 : R⟦X⟧) + PowerSeries.C lam * PowerSeries.X = PowerSeries.degExp lam lam :=
    (degExp_self lam).symm
  have hCS : (1 + PowerSeries.C lam * PowerSeries.X) * S = -PowerSeries.X := by
    set U : R⟦X⟧ := (1 + PowerSeries.C lam * PowerSeries.X) * S + PowerSeries.X
    have hU0 : PowerSeries.constantCoeff U = 0 := by
      have hS0 : PowerSeries.constantCoeff S = 0 := constantCoeff_subst_eq_zero
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp) (by simp [u])
      simp [U, S, hS0]
    have hdU : d⁄dX U =
        PowerSeries.C lam * S + (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX S + 1 := by
      dsimp [U]
      rw [map_add, Derivation.leibniz, map_add, Derivation.leibniz]
      simp only [PowerSeries.derivative_one, PowerSeries.derivative_C, PowerSeries.derivative_X,
        smul_eq_mul]; ring
    have hsq : (1 + PowerSeries.C lam * PowerSeries.X) *
        ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX S) = -1 := by
      rw [hdS, h1lam, mul_neg, mul_neg, ← mul_assoc, ← PowerSeries.degExp_add,
        ← PowerSeries.degExp_add, show lam + lam + -2 * lam = 0 by ring,
        PowerSeries.degExp_zero_right]
    have hU_ode : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX U = PowerSeries.C lam * U + 0 := by
      rw [hdU, mul_add, mul_add, hsq, add_zero]; dsimp [U]; ring
    exact eq_neg_of_add_eq_zero_left (PowerSeries.eq_of_mul_derivative_eq_linear
      (U := 1 + PowerSeries.C lam * PowerSeries.X) (P := PowerSeries.C lam) (R := 0)
      (by simp) (by rw [hU0, map_zero]) hU_ode (by simp))
  set h : R⟦X⟧ := 1 - Eneg
  have hh : PowerSeries.HasSubst h := hasSubst_one_sub_rescale_degExp (-lam)
  set F : R⟦X⟧ := (degPolylogSeries 2 lam).subst h
  set G : R⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then 0
    else (n.factorial : ℚ)⁻¹ •
      ((-1 : R) ^ (n - 1) * (degBernoulliPoly (-lam) (n - 1)).eval (2 * lam + 1))
  have hdiff : (Eneg - 1) * (d⁄dX (degPolylogSeries 2 lam)).subst h = S := by
    have hsub := congrArg (PowerSeries.subst h) (X_mul_derivative_degPolylogSeries_two lam)
    rw [PowerSeries.subst_mul hh, PowerSeries.subst_X hh, ← PowerSeries.coe_substAlgHom hh,
      map_neg, PowerSeries.coe_substAlgHom, rescale_neg_one_subst _ hh,
      show -h = u by dsimp [h, u]; rw [hEneg]; ring] at hsub
    calc (Eneg - 1) * (d⁄dX (degPolylogSeries 2 lam)).subst h
        = -(h * (d⁄dX (degPolylogSeries 2 lam)).subst h) := by dsimp [h]; ring
      _ = S := by rw [hsub, neg_neg]
  have hdh : d⁄dX h = PowerSeries.degExp lam (-1 - lam) := by
    dsimp [h]; rw [hEneg, map_sub, PowerSeries.derivative_one, zero_sub, derivative_degExp,
      show PowerSeries.C (-1 : R) = -1 by simp, neg_one_mul, neg_neg]
  have hF_ode : (Eneg - 1) * d⁄dX F =
      (-PowerSeries.X) * PowerSeries.degExp lam (-2 * lam - 1) := by
    have hmul : (1 + PowerSeries.C lam * PowerSeries.X) * ((Eneg - 1) * d⁄dX F) =
        (-PowerSeries.X) * PowerSeries.degExp lam (-1 - lam) := by
      dsimp [F]; rw [PowerSeries.derivative_subst hh, hdh]
      calc (1 + PowerSeries.C lam * PowerSeries.X) *
            ((Eneg - 1) * ((d⁄dX (degPolylogSeries 2 lam)).subst h *
              PowerSeries.degExp lam (-1 - lam)))
          = ((1 + PowerSeries.C lam * PowerSeries.X) *
              ((Eneg - 1) * (d⁄dX (degPolylogSeries 2 lam)).subst h)) *
              PowerSeries.degExp lam (-1 - lam) := by ring
        _ = (-PowerSeries.X) * PowerSeries.degExp lam (-1 - lam) := by rw [hdiff, hCS]
    have h2 := congrArg (PowerSeries.degExp lam (-lam) * ·) hmul
    rw [← mul_assoc, h1lam, ← PowerSeries.degExp_add, neg_add_cancel,
      PowerSeries.degExp_zero_right, one_mul] at h2
    rw [h2, mul_left_comm, ← PowerSeries.degExp_add]; congr 2; ring
  have hG_ode : (Eneg - 1) * d⁄dX G =
      (-PowerSeries.X) * PowerSeries.degExp lam (-2 * lam - 1) := by
    have hbern := congrArg (PowerSeries.rescale (-1 : R))
      (degBernoulliPoly_generating_function (-lam) (2 * lam + 1))
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X, map_neg, map_one,
      neg_one_mul, ← derivative_egf_alt fun n ↦ (degBernoulliPoly (-lam) n).eval (2 * lam + 1)]
      at hbern
    have hRHS : PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) (2 * lam + 1)) =
        PowerSeries.degExp lam (-2 * lam - 1) := by
      rw [rescale_neg_one_degExp_neg]; congr 2; ring
    rwa [hRHS] at hbern
  refine eq_of_derivative_eq_of_constantCoeff_eq
    (cancel_rescale_degExp_sub_one (-lam) (hF_ode.trans hG_ode.symm)) ?_
  rw [constantCoeff_subst_eq_zero (constantCoeff_degPolylogSeries 2 lam)
      (constantCoeff_one_sub_rescale_degExp (-lam)),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [G]

/-- **Eq. (47)** (real integral identity): for $\lambda, t \in \mathbb{R}$ such that
$1 + \lambda u > 0$ and $|1 - e_{-\lambda}(-u)| < 1$ on $u \in [0, t]$ (or $[t, 0]$),
$\mathrm{Li}_{2, \lambda}(1 - e_{-\lambda}(-t)) =
\int_0^t \frac{-u}{e_{-\lambda}(-u) - 1} e_{-\lambda}^{2\lambda + 1}(-u)\, \mathrm{d}u$. -/
theorem realDegPolylog_two_one_sub_degExp_neg_neg_eq_integral (lam t : ℝ)
    (ht : ∀ u ∈ Set.uIcc 0 t, 0 < 1 + lam * u ∧ |1 - Real.degenerateExp (-lam) 1 (-u)| < 1) :
    realDegPolylog 2 lam (1 - Real.degenerateExp (-lam) 1 (-t)) =
      ∫ u in (0 : ℝ)..t,
        (-u) / (Real.degenerateExp (-lam) 1 (-u) - 1) *
          Real.degenerateExp (-lam) (2 * lam + 1) (-u) := by
  have ht' : ∀ u ∈ Set.uIcc 0 t, 0 < 1 - (-lam) * u := fun u hu ↦ by
    simpa [sub_neg_eq_add] using (ht u hu).1
  refine realDegPolylog_two_comp_eq_integral lam (g := fun u ↦ 1 - Real.degenerateExp (-lam) 1 (-u))
    (g' := fun u ↦ Real.degenerateExp (-lam) (1 + lam) (-u)) (by simp) (fun u hu ↦ (ht u hu).2)
    (continuousOn_const.sub (continuousOn_degenerateExp_neg (-lam) 1 ht'))
    (fun u hu ↦ by
      simpa [sub_neg_eq_add] using (hasDerivAt_degenerateExp_neg (-lam) 1 u (ht' u hu)).const_sub 1)
    (continuousOn_degenerateExp_neg (-lam) (1 + lam) ht') fun u hmem hu ↦ ?_
  have hpos : 0 < 1 + lam * u := (ht u (Set.uIoc_subset_uIcc hmem)).1
  have hgu : 1 - Real.degenerateExp (-lam) 1 (-u) ≠ 0 := fun h0 ↦ by
    have he1 : Real.degenerateExp (-lam) 1 (-u) = 1 := by linarith
    have hinv := congrArg (realDegLog (-lam)) he1
    rw [realDegLog_degenerateExp (by linarith), realDegLog_one_right] at hinv
    exact hu (by linarith)
  have hlog : realDegLog lam (1 - (1 - Real.degenerateExp (-lam) 1 (-u))) =
      -u * (1 + lam * u)⁻¹ := by
    rw [sub_sub_cancel]
    by_cases hlam : lam = 0
    · subst hlam; simp
    · rw [Real.degenerateExp_of_ne_zero (neg_ne_zero.mpr hlam), realDegLog_of_ne_zero hlam,
        show 1 + -lam * -u = 1 + lam * u by ring, ← Real.rpow_mul hpos.le,
        show (1 / -lam) * lam = (-1 : ℝ) by field_simp [hlam], Real.rpow_neg_one]
      field_simp [hlam, hpos.ne']; ring
  have hexp : Real.degenerateExp (-lam) (1 + lam) (-u) * (1 + lam * u)⁻¹ =
      Real.degenerateExp (-lam) (2 * lam + 1) (-u) := by
    by_cases hlam : lam = 0
    · subst hlam; simp
    · have hinv : (1 + lam * u)⁻¹ = Real.degenerateExp (-lam) lam (-u) := by
        rw [Real.degenerateExp_of_ne_zero (neg_ne_zero.mpr hlam),
          show 1 + -lam * -u = 1 + lam * u by ring,
          show lam / -lam = (-1 : ℝ) by field_simp [hlam], Real.rpow_neg_one]
      rw [hinv, ← Real.degenerateExp_add (1 + lam) lam (-u) (by linarith)]
      congr 1; ring
  have he1 : Real.degenerateExp (-lam) 1 (-u) - 1 ≠ 0 := fun h ↦ hgu (by linarith)
  simp only [derivRealDegPolylogTwo, hgu, ↓reduceIte, hlog]
  rw [show -(-u * (1 + lam * u)⁻¹) / (1 - Real.degenerateExp (-lam) 1 (-u)) *
      Real.degenerateExp (-lam) (1 + lam) (-u) =
      (-u) / (Real.degenerateExp (-lam) 1 (-u) - 1) *
        (Real.degenerateExp (-lam) (1 + lam) (-u) * (1 + lam * u)⁻¹) by
    field_simp [hgu, he1]; ring, hexp]

/-- **Theorem 9**: for all $n \ge 1$ over any commutative $\mathbb{Q}$-algebra $R$,
$\beta_{n - 1, -\lambda}(2\lambda + 1) =
\sum_{k=1}^n (k - 1)!\, (-1)^{n - k} H_{k, -\lambda} S_{2, \lambda}(n, k)$. -/
theorem eval_degBernoulliPoly_neg_two_mul_add_one (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    (degBernoulliPoly (-lam) (n - 1)).eval (2 * lam + 1) =
      ∑ k ∈ Finset.Icc 1 n,
        ((k - 1).factorial : R) * (-1 : R) ^ (n - k) * degHarmonic (-lam) k *
          stirlingSecond lam n k := by
  have hprod : (PowerSeries.degExp lam 1 - 1) *
      PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1) =
      1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) 1) := by
    rw [rescale_neg_one_degExp_neg, sub_mul, one_mul, PowerSeries.degExp_mul_neg]
  have heq :
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.Icc 1 n,
          ((k - 1).factorial : R) * (-1 : R) ^ (k - 1) * degHarmonic (-lam) k *
            stirlingSecond lam n k) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℚ)⁻¹ •
        ((-1 : R) ^ (n - 1) * (degBernoulliPoly (-lam) (n - 1)).eval (2 * lam + 1)) := by
    rw [← degPolylogSeries_two_subst_degExp_sub_one_mul_degExp_neg lam, hprod,
      degPolylogSeries_two_subst_one_sub_degExp_neg_neg lam]
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) heq
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hn0, ite_eq_right hn0,
    inv_factorial_rat_smul_cancel_pl, inv_factorial_rat_smul_cancel_pl] at hcoef
  have hmul := congrArg ((-1 : R) ^ (n - 1) * ·) hcoef.symm
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  rw [← neg_one_pow_mul_sub_pl hn hk1 hkn]; ring

end Eq46To47AndTheorem9

section Eq48AndTheorem10

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Eq. (48)** (formal): over any commutative $\mathbb{Q}$-algebra $R$,
$\mathrm{Li}_{2, \lambda}(X) =
\sum_{n=1}^\infty \left(\sum_{k=1}^n (-1)^{n - 1} \beta_{k - 1, \lambda}(1 - \lambda)
S_{1, \lambda}(n, k)\right) \frac{X^n}{n!}$. -/
theorem degPolylogSeries_two_eq_subst_neg_logOneSubSeries (lam : R) :
    degPolylogSeries 2 lam =
      (PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (n.factorial : ℚ)⁻¹ •
          ((-1 : R) ^ (n - 1) * (degBernoulliPoly lam (n - 1)).eval (1 - lam))).subst
        (-(PowerSeries.rescale (-1 : R) (logOneAddSeries lam))) := by
  set Lsub : R⟦X⟧ := PowerSeries.rescale (-1 : R) (logOneAddSeries lam)
  have hL : PowerSeries.HasSubst (-Lsub) := hasSubst_neg_logOneSubSeries lam
  have hE : PowerSeries.HasSubst
      (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1) : R⟦X⟧) :=
    hasSubst_one_sub_rescale_degExp lam
  have hcomp : (1 - PowerSeries.rescale (-1 : R) (PowerSeries.degExp lam 1)).subst (-Lsub) =
      PowerSeries.X := by
    rw [PowerSeries.subst_sub hL, ← PowerSeries.coe_substAlgHom hL, map_one,
      PowerSeries.coe_substAlgHom, rescale_neg_one_subst _ hL, neg_neg]
    dsimp [Lsub]
    rw [subst_rescale_neg_one _ (hasSubst_logOneAddSeries lam), degExp_subst_logOneAddSeries,
      PowerSeries.oneAddPow_one PowerSeries.HasSubst.X', map_add, map_one, PowerSeries.rescale_X,
      map_neg, map_one, neg_one_mul]
    ring
  have h43 := congrArg (PowerSeries.subst (-Lsub))
    (degPolylogSeries_two_subst_one_sub_degExp_neg lam)
  rwa [PowerSeries.subst_comp_subst_apply hE hL, hcomp, PowerSeries.X_subst] at h43

/-- **Theorem 10** (all-$\lambda$ form): for all $n \ge 1$ over any commutative
$\mathbb{Q}$-algebra $R$,
$\frac{(\lambda - 1)_{n - 1}}{n} =
\sum_{k=1}^n \beta_{k - 1, \lambda}(1 - \lambda) S_{1, \lambda}(n, k)$. -/
theorem inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst (lam : R) {n : ℕ}
    (hn : 1 ≤ n) :
    ((n : ℚ)⁻¹ • degLogCoeff lam n) =
      ∑ k ∈ Finset.Icc 1 n, (degBernoulliPoly lam (k - 1)).eval (1 - lam) *
        stirlingFirst lam n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  set G : R⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0
    else (j.factorial : ℚ)⁻¹ • ((-1 : R) ^ (j - 1) * (degBernoulliPoly lam (j - 1)).eval (1 - lam))
  set H : R⟦X⟧ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else (j.factorial : ℚ)⁻¹ • (-(degBernoulliPoly lam (j - 1)).eval (1 - lam))
  have hHG : PowerSeries.rescale (-1 : R) H = G := by
    ext j; cases j with
    | zero => simp [G, H, PowerSeries.coeff_rescale]
    | succ j =>
      simp only [G, H, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, pow_succ' (-1 : R) j]
      rw [Algebra.smul_def, Algebra.smul_def]; ring
  have h48 := degPolylogSeries_two_eq_subst_neg_logOneSubSeries lam
  change degPolylogSeries 2 lam = G.subst _ at h48
  rw [← hHG, rescale_neg_one_subst _ (hasSubst_neg_logOneSubSeries lam), neg_neg] at h48
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) f)
    h48
  have hLHS : ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) (degPolylogSeries 2 lam) =
      (-1 : R) ^ m * (((m + 1 : ℕ) : ℚ)⁻¹ • degLogCoeff lam (m + 1)) := by
    rw [coeff_degPolylogSeries_succ, zpow_two, smul_smul, Algebra.smul_def, Algebra.smul_def,
      Nat.factorial_succ, Nat.cast_mul, ← map_natCast (algebraMap ℚ R) (m + 1),
      ← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul, ← mul_assoc, ← map_mul]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) *
        ((m.factorial : ℚ)⁻¹ * (((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ))⁻¹) =
        ((m + 1 : ℕ) : ℚ)⁻¹ by field_simp [hm0, hm1]]
    ring
  rw [hLHS, factorial_mul_coeff_subst_logOneSubSeries,
    sum_range_succ_eq_Icc_one_pl (m + 1) _ (by simp)] at hcoef
  have hRHS : (-1 : R) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1),
      (k.factorial : R) * PowerSeries.coeff k H * stirlingFirst lam (m + 1) k =
      (-1 : R) ^ m * ∑ k ∈ Finset.Icc 1 (m + 1),
        (degBernoulliPoly lam (k - 1)).eval (1 - lam) * stirlingFirst lam (m + 1) k := by
    rw [pow_succ' (-1 : R) m, neg_one_mul, neg_mul, ← mul_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp only [H, PowerSeries.coeff_mk, ite_eq_right hk0, inv_factorial_rat_smul_cancel_pl,
      neg_mul, neg_neg]
  rw [hRHS] at hcoef
  have hmul := congrArg ((-1 : R) ^ m * ·) hcoef
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul

/-- **Theorem 10** (paper form): over any characteristic-zero field $K$ with $\lambda \neq 0$
and $n \ge 1$,
$\frac{\lambda^{n - 1}}{n} (1)_{n, 1/\lambda} =
\sum_{k=1}^n \beta_{k - 1, \lambda}(1 - \lambda) S_{1, \lambda}(n, k)$. -/
theorem pow_div_mul_descFactorial_eq_sum_degBernoulli_mul_stirlingFirst {K : Type*} [Field K]
    [CharZero K] {lam : K} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    lam ^ (n - 1) / (n : K) * degenerateDescFactorial lam⁻¹ 1 n =
      ∑ k ∈ Finset.Icc 1 n, (degBernoulliPoly lam (k - 1)).eval (1 - lam) *
        stirlingFirst lam n k := by
  rw [← inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst lam hn,
    degLogCoeff_eq_pow_mul_descFactorial hlam hn, Algebra.smul_def, eq_ratCast]
  push_cast; ring

end Eq48AndTheorem10

end Identities46To48

/-! ### Non-vacuity and sharpness witness -/

/-- Concrete non-vacuity and sharpness witness on $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$
verifying the classical dilogarithm bridge at $\lambda = 0$, Theorems 8, 9, and 10 at
$\lambda = 1/3, n = 3$, and sharpness of the $\lambda \neq 0$ hypothesis in Theorem 10 at
$\lambda = 0$. -/
theorem exists_degPolylog_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧ Nontrivial ℂ ∧
      (realDegPolylog 2 0 (1 / 2) : ℂ) = TauCeti.Polylog.polylog 2 (1 / 2 : ℂ) ∧
      0 < realDegPolylog 2 0 (1 / 2) ∧
      ((3 - 1).factorial : ℚ) * degHarmonic (-(1 / 3 : ℚ)) 3 = 118 / 27 ∧
      (degBernoulliPoly (-(1 / 3 : ℚ)) (3 - 1)).eval (2 * (1 / 3 : ℚ) + 1) = 34 / 27 ∧
      ((3 : ℚ)⁻¹ • degLogCoeff (1 / 3 : ℚ) 3) = 10 / 27 ∧
      (0 : ℚ) ^ (3 - 1) / (3 : ℚ) * degenerateDescFactorial (0 : ℚ)⁻¹ 1 3 ≠
        ∑ k ∈ Finset.Icc 1 3,
          (degBernoulliPoly (0 : ℚ) (k - 1)).eval (1 - (0 : ℚ)) *
            stirlingFirst (0 : ℚ) 3 k := by
  have hpos : 0 < realDegPolylog 2 0 (1 / 2) := by
    have hsum := hasSum_realDegPolylog_succ (k := 2) (lam := 0) (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hterm : ∀ n : ℕ, 0 ≤
        (degLogCoeff (0 : ℝ) (n + 1) * (-1 : ℝ) ^ n /
          ((n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 : ℤ))) * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      rw [degLogCoeff_zero_left (Nat.succ_pos n), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        mul_assoc, mul_comm (n.factorial : ℝ) ((-1 : ℝ) ^ n), ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
      positivity
    rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_pos hterm 0 (by simp)
  have hH1 : degHarmonic (-(1 / 3 : ℚ)) 1 = 1 := degHarmonic_one _
  have hH2 : degHarmonic (-(1 / 3 : ℚ)) 2 = 5 / 3 := by
    rw [degHarmonic_succ, hH1, degLogCoeff_succ, degenerateDescFactorial_one]; norm_num
  have hH3 : degHarmonic (-(1 / 3 : ℚ)) 3 = 59 / 27 := by
    rw [degHarmonic_succ, hH2, degLogCoeff_succ, degenerateDescFactorial_two]; norm_num
  have hthm8 : ((3 - 1).factorial : ℚ) * degHarmonic (-(1 / 3 : ℚ)) 3 = 118 / 27 := by
    rw [hH3]; norm_num [Nat.factorial]
  have hthm9 :
      (degBernoulliPoly (-(1 / 3 : ℚ)) (3 - 1)).eval (2 * (1 / 3 : ℚ) + 1) = 34 / 27 := by
    rw [eval_degBernoulliPoly_neg_two_mul_add_one (1 / 3 : ℚ) (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [hH1, hH2, hH3, stirlingSecond_succ_succ, stirlingSecond_self,
      stirlingSecond_succ_zero, Nat.factorial]
    norm_num
  have hthm10 : ((3 : ℚ)⁻¹ • degLogCoeff (1 / 3 : ℚ) 3) = 10 / 27 := by
    rw [degLogCoeff_succ, degenerateDescFactorial_two]; norm_num
  have hsharp :
      (0 : ℚ) ^ (3 - 1) / (3 : ℚ) * degenerateDescFactorial (0 : ℚ)⁻¹ 1 3 ≠
        ∑ k ∈ Finset.Icc 1 3,
          (degBernoulliPoly (0 : ℚ) (k - 1)).eval (1 - (0 : ℚ)) *
            stirlingFirst (0 : ℚ) 3 k := by
    rw [← inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst (0 : ℚ) (by norm_num : 1 ≤ 3),
      degLogCoeff_zero_left (by norm_num : 1 ≤ 3)]
    norm_num
  exact ⟨inferInstance, inferInstance, inferInstance,
    by simpa using ofReal_realDegPolylog_two_zero_eq_polylog (t := 1 / 2) (by norm_num),
    hpos, hthm8, hthm9, hthm10, hsharp⟩

end Papers.arxiv_2205_01928
