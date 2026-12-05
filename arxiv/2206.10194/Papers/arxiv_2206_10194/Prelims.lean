module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   r-associated Stirling numbers", arXiv:2206.10194 (v1), https://arxiv.org/abs/2206.10194v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.RestrictedStirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Preliminaries for Degenerate $r$-Associated Stirling Numbers

Formal and real-analytic preliminaries from Section 1 of Taekyun Kim and Dae San Kim,
*Degenerate $r$-associated Stirling numbers* (`arXiv:2206.10194v1`), built on canonical
`Mathlib` and `PaperLib` carriers (`degenerateDescFactorial`, `PowerSeries.degExp`,
`Real.degenerateExp`, `degenerateStirlingSecond`, `degenerateStirlingFirstInv`, and
`Nat.stirlingSecondAssoc`).

## Main declarations

- `degExp_one_deriv`, `degInvLog`, `degInvLog_def`, `coeff_degInvLog_zero`,
  `coeff_degInvLog_succ`, `constantCoeff_degInvLog`, `degInvLog_zero`, `map_degInvLog`,
  `pow_mul_degenerateDescFactorial_one_inv`, `coeff_degInvLog_of_ne_zero`,
  `one_add_X_mul_deriv_degInvLog`, `subst_degExp_sub_one_degInvLog`,
  `subst_degInvLog_degExp_sub_one`: formal compositional inverse degenerate logarithm
  $\log_\lambda(1 + X)$ (eq. (3)) and two-sided formal power-series inversion with $e_\lambda(X)$.
- `realDegInvLog`, `realDegInvLog_def`, `realDegInvLog_of_ne_zero`, `realDegInvLog_zero_left`,
  `realDegInvLog_degenerateExp_sub_one`, `degenerateExp_realDegInvLog`,
  `realDegInvLog_degenerateExp_sub_one_of_pos`, `degenerateExp_realDegInvLog_of_pos`,
  `hasSum_realDegInvLog_of_ne_zero`, `tendsto_realDegInvLog_zero`: real compositional inverse
  degenerate logarithm $\log_\lambda(1 + t)$, Taylor expansion (eq. (3)), and classical limit.
- `degInvLog_pow_eq_factorial_smul`: formal generating function for `degenerateStirlingFirstInv`
  (eq. (7)).

## Source correspondence

- `main.tex` Section 1 (`main.tex:68-116`):
  - eq. (1)--(2): `degenerateDescFactorial`, `PowerSeries.degExp`, `Real.degenerateExp`,
    `Real.hasSum_degenerateExp`, `Real.tendsto_degenerateExp_zero`, `degExp_one_deriv`.
  - eq. (3): `degInvLog`, `coeff_degInvLog_of_ne_zero`, `subst_degExp_sub_one_degInvLog`,
    `subst_degInvLog_degExp_sub_one`, `realDegInvLog`, `realDegInvLog_degenerateExp_sub_one`,
    `degenerateExp_realDegInvLog`, `hasSum_realDegInvLog_of_ne_zero`,
    `tendsto_realDegInvLog_zero`.
  - eq. (7)--(9): `degInvLog_pow_eq_factorial_smul`, `PowerSeries.degExp_one_sub_one_pow`,
    `degenerateStirlingFirstInv_succ_succ`, `degenerateStirlingSecond_succ_succ`,
    `Real.tendsto_degenerateStirlingFirstInv_zero`, `Real.tendsto_degenerateStirlingSecond_zero`.
-/

public section

namespace Papers.arxiv_2206_10194

open Finset Combinatorics
open scoped Topology PowerSeries

/-! ### Formal degenerate exponential differential equation and inverse logarithm -/

section FormalDegInvLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal ODE $(1 + \lambda X)\, \frac{\mathrm{d}}{\mathrm{d}X} e_\lambda(X) = e_\lambda(X)$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_one_deriv (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        d⁄dX (PowerSeries.degExp lam 1) = PowerSeries.degExp lam 1 := by
  ext n
  have hcoeff_d : ∀ m : ℕ,
      PowerSeries.coeff m (d⁄dX (PowerSeries.degExp lam 1)) =
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ * degenerateDescFactorial lam 1 (m + 1) := by
    intro m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, Algebra.smul_def]
    have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    have hfac : ((m + 1).factorial : ℚ)⁻¹ * ((m : ℚ) + 1) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm10 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hm0, hm10]
    calc
      algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * degenerateDescFactorial lam 1 (m + 1) *
          ((m : R) + 1)
          = (algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * algebraMap ℚ R ((m : ℚ) + 1)) *
              degenerateDescFactorial lam 1 (m + 1) := by rw [hm1]; ring
      _ = algebraMap ℚ R (m.factorial : ℚ)⁻¹ * degenerateDescFactorial lam 1 (m + 1) := by
            rw [← map_mul, hfac]
  rw [add_mul, one_mul, map_add, mul_assoc]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, hcoeff_d 0,
      PowerSeries.coeff_degExp, Algebra.smul_def]
    simp
  | succ n =>
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hcoeff_d (n + 1), hcoeff_d n,
      PowerSeries.coeff_degExp, Algebra.smul_def, degenerateDescFactorial_succ lam 1 (n + 1)]
    have hinv : algebraMap ℚ R (n.factorial : ℚ)⁻¹ =
        ((n : R) + 1) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ := by
      have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hn1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn10 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn10]
    rw [hinv]
    push_cast
    ring

/-- The formal compositional inverse degenerate logarithm
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \frac{\prod_{j=1}^{n-1}(\lambda - j)}{n!} X^n
\in R\llbracket X \rrbracket$, equal to
$\sum_{n=1}^{\infty} \frac{(1)_{n, 1/\lambda} \lambda^{n-1}}{n!} X^n$ whenever $\lambda$ is
invertible. -/
@[expose] def degInvLog (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateDescFactorial (1 : R) (lam - 1) (n - 1)

/-- Definitional unfolding of `degInvLog`. -/
theorem degInvLog_def (lam : R) :
    degInvLog lam =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          degenerateDescFactorial (1 : R) (lam - 1) (n - 1) :=
  rfl

@[simp] theorem coeff_degInvLog_zero (lam : R) : PowerSeries.coeff 0 (degInvLog lam) = 0 := by
  simp [degInvLog_def]

@[simp] theorem coeff_degInvLog_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degInvLog lam) =
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        degenerateDescFactorial (1 : R) (lam - 1) n := by
  simp [degInvLog_def]

@[simp] theorem constantCoeff_degInvLog (lam : R) :
    PowerSeries.constantCoeff (degInvLog lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degInvLog_zero]

@[simp] theorem degInvLog_zero : degInvLog (0 : R) = PowerSeries.log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_degInvLog_succ, PowerSeries.coeff_log]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hdesc : degenerateDescFactorial (1 : R) ((0 : R) - 1) n =
        (-1 : R) ^ n * (n.factorial : R) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, pow_succ]
        push_cast
        ring
    rw [hdesc, one_div]
    have hpow : (-1 : R) ^ (n + 1 + 1) = (-1 : R) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    have hfac : algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * (n.factorial : R) =
        algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by
      rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn10 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn10]
    have hneg : (-1 : R) ^ n = algebraMap ℚ R ((-1 : ℚ) ^ n) := by simp
    rw [mul_left_comm, hfac, mul_comm, hneg, ← map_mul]
    congr 1
    have hpowq : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpowq]
    push_cast
    ring

@[simp] theorem map_degInvLog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degInvLog lam) = degInvLog (f lam) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_map, coeff_degInvLog_succ, coeff_degInvLog_succ, map_mul,
      RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial, map_sub, map_one]

/-- For nonzero $\lambda$ in a field $K$ and $n \ge 1$,
$\lambda^{n-1} (1)_{n, 1/\lambda} = \prod_{j=0}^{n-2} ((\lambda - 1) - j)$. -/
theorem pow_mul_degenerateDescFactorial_one_inv {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n =
      degenerateDescFactorial (1 : K) (lam - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [add_tsub_cancel_right, degenerateDescFactorial_def, degenerateDescFactorial_def,
    Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one]
  have hpow : lam ^ m = ∏ _j ∈ Finset.range m, lam := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  field_simp [hlam]
  ring

/-- Coefficient match for `degInvLog` over a characteristic-zero field for $\lambda \neq 0$:
$[X^n]\,\log_\lambda(1 + X) = \frac{(1)_{n, 1/\lambda} \lambda^{n-1}}{n!}$ for $n \ge 1$. -/
theorem coeff_degInvLog_of_ne_zero {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (degInvLog lam) =
      degenerateDescFactorial lam⁻¹ 1 n * lam ^ (n - 1) / (n.factorial : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpow := pow_mul_degenerateDescFactorial_one_inv hlam (Nat.le_add_left 1 m)
  simp only [add_tsub_cancel_right] at hpow
  rw [coeff_degInvLog_succ, add_tsub_cancel_right, ← hpow, eq_ratCast]
  push_cast
  ring

/-- Formal ODE $(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) =
1 + \lambda\, \log_\lambda(1 + X)$ in $R\llbracket X \rrbracket$. -/
theorem one_add_X_mul_deriv_degInvLog (lam : R) :
    (1 + PowerSeries.X) * d⁄dX (degInvLog lam) = 1 + PowerSeries.C lam * degInvLog lam := by
  ext n
  have hcoeff_d : ∀ m : ℕ,
      PowerSeries.coeff m (d⁄dX (degInvLog lam)) =
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          degenerateDescFactorial (1 : R) (lam - 1) m := by
    intro m
    rw [PowerSeries.coeff_derivative, coeff_degInvLog_succ, one_div]
    have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    have hfac : ((m + 1).factorial : ℚ)⁻¹ * ((m : ℚ) + 1) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm10 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hm0, hm10]
    calc
      algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ *
          degenerateDescFactorial (1 : R) (lam - 1) m * ((m : R) + 1)
          = (algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ * algebraMap ℚ R ((m : ℚ) + 1)) *
              degenerateDescFactorial (1 : R) (lam - 1) m := by rw [hm1]; ring
      _ = algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
            degenerateDescFactorial (1 : R) (lam - 1) m := by rw [← map_mul, hfac]
  rw [add_mul, one_mul, map_add, map_add]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero, hcoeff_d 0, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, coeff_degInvLog_zero, mul_zero, add_zero]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, hcoeff_d (n + 1), hcoeff_d n,
      degenerateDescFactorial_succ 1 (lam - 1) n, PowerSeries.coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [PowerSeries.coeff_C_mul, coeff_degInvLog_succ, one_div]
    have hinv : algebraMap ℚ R (n.factorial : ℚ)⁻¹ =
        ((n : R) + 1) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ := by
      have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hn1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn10 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn10]
    rw [hinv]
    ring

/-- Compositional inverse identity $(e_\lambda - 1)(\log_\lambda(1 + X)) = X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_degExp_sub_one_degInvLog (lam : R) :
    (PowerSeries.degExp lam 1 - 1).subst (degInvLog lam) = PowerSeries.X := by
  have : HasUniqueDiv R := .of_module_rat R
  let L : R⟦X⟧ := degInvLog lam
  let E : R⟦X⟧ := PowerSeries.degExp lam 1
  have hL : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_degInvLog lam)
  let f : R⟦X⟧ := E.subst L
  have hODE_sub : (1 + PowerSeries.C lam * L) * (d⁄dX E).subst L = f := by
    have h := congrArg (PowerSeries.substAlgHom hL) (degExp_one_deriv lam)
    simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C] at h
    exact h
  have hderiv : d⁄dX f * (1 + PowerSeries.X) = f := by
    have hu : IsUnit (1 + PowerSeries.C lam * L) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [L])
    have hmul : (1 + PowerSeries.C lam * L) * (d⁄dX f * (1 + PowerSeries.X)) =
        (1 + PowerSeries.C lam * L) * f := by
      calc
        (1 + PowerSeries.C lam * L) * (d⁄dX f * (1 + PowerSeries.X))
            = (1 + PowerSeries.C lam * L) * ((d⁄dX E).subst L * d⁄dX L * (1 + PowerSeries.X)) := by
                rw [PowerSeries.derivative_subst hL]
        _ = ((1 + PowerSeries.C lam * L) * (d⁄dX E).subst L) *
              ((1 + PowerSeries.X) * d⁄dX L) := by ring
        _ = f * (1 + PowerSeries.C lam * L) := by
              rw [hODE_sub, one_add_X_mul_deriv_degInvLog]
        _ = (1 + PowerSeries.C lam * L) * f := by ring
    exact hu.mul_left_cancel hmul
  have hf_const : PowerSeries.constantCoeff f = 1 := by
    have hL0 : MvPowerSeries.constantCoeff L = 0 := by
      rw [← PowerSeries.constantCoeff_eq, constantCoeff_degInvLog]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hL0]
    simp [E, PowerSeries.constantCoeff_degExp]
  have hf_eq : f = 1 + PowerSeries.X := by
    simpa [hf_const] using PowerSeries.eq_of_derivative_mul_one_add_X_eq_self hderiv
  rw [PowerSeries.subst_sub hL, ← PowerSeries.coe_substAlgHom hL (R := R), map_one,
    PowerSeries.coe_substAlgHom]
  change f - 1 = PowerSeries.X
  rw [hf_eq, add_sub_cancel_left]

/-- Compositional inverse identity $\log_\lambda(1 + (e_\lambda(X) - 1)) = X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_degInvLog_degExp_sub_one (lam : R) :
    (degInvLog lam).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  apply PowerSeries.subst_eq_X_of_subst_eq_X (P := PowerSeries.degExp lam 1 - 1)
  · simp [PowerSeries.constantCoeff_degExp]
  · simp [PowerSeries.coeff_degExp, Algebra.smul_def]
  · exact PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_degInvLog lam)
  · exact subst_degExp_sub_one_degInvLog lam

end FormalDegInvLog

/-! ### Real inverse degenerate logarithm (eq. (3)) -/

section RealDegInvLog

/-- The real inverse degenerate logarithm
$\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for $\lambda \neq 0$, extended
continuously at $\lambda = 0$ by $\log(1 + t)$. -/
@[expose] noncomputable def realDegInvLog (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam

/-- Definitional unfolding of `realDegInvLog`. -/
theorem realDegInvLog_def (lam t : ℝ) :
    realDegInvLog lam t = if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam :=
  rfl

/-- Evaluation formula $\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$. -/
theorem realDegInvLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    realDegInvLog lam t = ((1 + t) ^ lam - 1) / lam := by
  simp [realDegInvLog_def, hlam]

@[simp] theorem realDegInvLog_zero_left (t : ℝ) :
    realDegInvLog 0 t = Real.log (1 + t) := by
  simp [realDegInvLog_def]

/-- Left inverse relation $\log_\lambda(e_\lambda(t)) = t$ for $\lambda \neq 0$ and
$1 + \lambda t > 0$. -/
theorem realDegInvLog_degenerateExp_sub_one {lam t : ℝ} (hlam : lam ≠ 0) (hpos : 0 < 1 + lam * t) :
    realDegInvLog lam (Real.degenerateExp lam 1 t - 1) = t := by
  rw [realDegInvLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam, add_sub_cancel,
    ← Real.rpow_mul hpos.le, one_div, inv_mul_cancel₀ hlam, Real.rpow_one, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hlam]

/-- Right inverse relation $e_\lambda(\log_\lambda(1 + t)) = 1 + t$ for $\lambda \neq 0$ and
$1 + t > 0$. -/
theorem degenerateExp_realDegInvLog {lam t : ℝ} (hlam : lam ≠ 0) (hpos : 0 < 1 + t) :
    Real.degenerateExp lam 1 (realDegInvLog lam t) = 1 + t := by
  rw [Real.degenerateExp_of_ne_zero hlam, realDegInvLog_of_ne_zero hlam,
    mul_div_cancel₀ _ hlam, add_sub_cancel, ← Real.rpow_mul hpos.le, one_div,
    mul_inv_cancel₀ hlam, Real.rpow_one]

/-- Left inverse relation $\log_\lambda(e_\lambda(t)) = t$ for all $\lambda \in \mathbb{R}$ and
$1 + \lambda t > 0$. -/
theorem realDegInvLog_degenerateExp_sub_one_of_pos {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    realDegInvLog lam (Real.degenerateExp lam 1 t - 1) = t := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.degenerateExp_zero_left, Real.log_exp]
  · exact realDegInvLog_degenerateExp_sub_one hlam hpos

/-- Right inverse relation $e_\lambda(\log_\lambda(1 + t)) = 1 + t$ for all
$\lambda \in \mathbb{R}$ and $1 + t > 0$. -/
theorem degenerateExp_realDegInvLog_of_pos (lam : ℝ) {t : ℝ} (hpos : 0 < 1 + t) :
    Real.degenerateExp lam 1 (realDegInvLog lam t) = 1 + t := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.degenerateExp_zero_left, Real.exp_log hpos]
  · exact degenerateExp_realDegInvLog hlam hpos

/-- Convergent Taylor expansion (eq. (3))
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \frac{(1)_{n, 1/\lambda} \lambda^{n-1}}{n!} t^n$
for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_realDegInvLog_of_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        if n = 0 then 0
        else degenerateDescFactorial lam⁻¹ 1 n * lam ^ (n - 1) * (t ^ n / (n.factorial : ℝ)))
      (realDegInvLog lam t) := by
  have hbin := ((Real.hasSum_choose_mul_pow lam ht).sub (hasSum_ite_eq 0 (1 : ℝ))).div_const lam
  have hlim : ((1 + t) ^ lam - 1) / lam = realDegInvLog lam t :=
    (realDegInvLog_of_ne_zero hlam t).symm
  rw [hlim] at hbin
  refine hbin.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hch : ((n + 1).factorial : ℝ) * Ring.choose lam (n + 1) =
        (descPochhammer ℝ (n + 1)).eval lam := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      induction n + 1 with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]
        simp
    have hdesc : (descPochhammer ℝ (n + 1)).eval lam =
        lam * degenerateDescFactorial (1 : ℝ) (lam - 1) n := by
      rw [← degenerateDescFactorial_one_left, degenerateDescFactorial_def, Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, mul_one, mul_comm _ lam]
      congr 1
      rw [degenerateDescFactorial_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    have hpow := pow_mul_degenerateDescFactorial_one_inv hlam hn1
    have hn0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_tsub_cancel_right] at hpow ⊢
    rw [← hpow] at hdesc
    have hch' : Ring.choose lam (n + 1) =
        lam * (lam ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1)) / ((n + 1).factorial : ℝ) := by
      rw [eq_div_iff hn0, mul_comm, hch, hdesc]
    rw [hch']
    field_simp [hlam, hn0]
    ring

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ for $1 + t > 0$. -/
theorem tendsto_realDegInvLog_zero {t : ℝ} (hpos : 0 < 1 + t) :
    Filter.Tendsto (fun lam : ℝ ↦ realDegInvLog lam t) (𝓝 0) (𝓝 (Real.log (1 + t))) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ (1 + t) ^ lam) (Real.log (1 + t)) 0 := by
    have hexp : HasDerivAt (fun lam : ℝ ↦ Real.exp (Real.log (1 + t) * lam))
        (Real.log (1 + t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (1 + t))).exp
    refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)
    exact Real.rpow_def_of_pos hpos lam
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ ((1 + t) ^ lam - 1) / lam) (𝓝[≠] 0)
      (𝓝 (Real.log (1 + t))) := by
    simpa [div_eq_inv_mul, Real.rpow_zero] using hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun lam : ℝ ↦ realDegInvLog lam t) (𝓝[≠] 0)
      (𝓝 (Real.log (1 + t))) :=
    hslope.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lam hne
      exact (realDegInvLog_of_ne_zero hne t).symm)
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [realDegInvLog_zero_left] using tendsto_pure_nhds (fun lam : ℝ ↦ realDegInvLog lam t) 0

end RealDegInvLog

/-! ### Generating series for `degenerateStirlingFirstInv` (eq. 7) -/

section Section1Generating

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma eq_zero_of_one_add_X_mul_deriv_eq_mul_of_constantCoeff_zero
    {g : R⟦X⟧} (c : R) (hd : (1 + PowerSeries.X) * d⁄dX g = PowerSeries.C c * g)
    (hc : PowerSeries.constantCoeff g = 0) : g = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    dsimp only
    rw [map_zero, nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ,
      mul_comm, ← PowerSeries.coeff_derivative]
    have hstep := congrArg (PowerSeries.coeff n) hd
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_C_mul, ih, map_zero, mul_zero] at hstep
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, add_zero] at hstep
      exact hstep
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul] at hstep
      nth_rw 2 [PowerSeries.coeff_derivative] at hstep
      rw [ih, map_zero, zero_mul, add_zero] at hstep
      exact hstep

/-- Formal exponential generating series for `degenerateStirlingFirstInv` (eq. (7)):
$(\log_\lambda(1 + X))^k = k!\, \sum_{n=0}^{\infty} S_{1, \lambda}^{\mathrm{inv}}(n, k)
\frac{X^n}{n!}$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degInvLog_pow_eq_factorial_smul (lam : R) (k : ℕ) :
    (degInvLog lam) ^ k =
      (k.factorial : R) •
        PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirstInv lam n k := by
  let F : ℕ → R⟦X⟧ := fun j ↦
    PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirstInv lam n j
  have hF_const : ∀ j : ℕ, PowerSeries.constantCoeff (F (j + 1)) = 0 := by
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [F]
  have hF_ode : ∀ j : ℕ,
      (1 + PowerSeries.X) * d⁄dX (F (j + 1)) =
        F j + (((j + 1 : ℕ) : R) * lam) • F (j + 1) := by
    intro j
    ext n
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    have hinv : ∀ m : ℕ,
        ((m : R) + 1) * algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) =
          algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
      intro m
      have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
      rw [hm1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm10 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hm0, hm10]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative]
      simp only [F, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_zero, Nat.cast_one, div_one, map_one, one_mul, zero_add, mul_one,
        degenerateStirlingFirstInv_zero_succ, mul_zero, add_zero]
      cases j with
      | zero => simp [degenerateStirlingFirstInv_self]
      | succ j =>
        simp [degenerateStirlingFirstInv_zero_succ,
          degenerateStirlingFirstInv_eq_zero_of_lt lam (Nat.succ_lt_succ (Nat.zero_lt_succ j))]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [F, PowerSeries.coeff_mk]
      rw [mul_comm _ (((m + 1 : ℕ) : R) + 1), ← mul_assoc, hinv (m + 1)]
      have hrec : degenerateStirlingFirstInv lam (m + 2) (j + 1) +
          ((m : R) + 1) * degenerateStirlingFirstInv lam (m + 1) (j + 1) =
          degenerateStirlingFirstInv lam (m + 1) j +
            ((j : R) + 1) * lam * degenerateStirlingFirstInv lam (m + 1) (j + 1) := by
        have h := degenerateStirlingFirstInv_succ_succ lam (m + 1) j
        push_cast at h ⊢
        linear_combination h
      calc
        algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
              degenerateStirlingFirstInv lam (m + 2) (j + 1) +
            algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
              degenerateStirlingFirstInv lam (m + 1) (j + 1) * ((m : R) + 1)
            = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                (degenerateStirlingFirstInv lam (m + 2) (j + 1) +
                  ((m : R) + 1) * degenerateStirlingFirstInv lam (m + 1) (j + 1)) := by ring
        _ = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
              (degenerateStirlingFirstInv lam (m + 1) j +
                ((j : R) + 1) * lam * degenerateStirlingFirstInv lam (m + 1) (j + 1)) := by
              rw [hrec]
        _ = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                degenerateStirlingFirstInv lam (m + 1) j +
              (((j + 1 : ℕ) : R) * lam) * (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                degenerateStirlingFirstInv lam (m + 1) (j + 1)) := by
              push_cast; ring
  change (degInvLog lam) ^ k = (k.factorial : R) • F k
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp [F]
    | succ n => simp [F]
  | succ k ih =>
    set f : R⟦X⟧ := (degInvLog lam) ^ (k + 1)
    set g : R⟦X⟧ := ((k + 1).factorial : R) • F (k + 1)
    have hf_ode : (1 + PowerSeries.X) * d⁄dX f =
        (((k + 1).factorial : R) • F k) + (((k + 1 : ℕ) : R) * lam) • f := by
      dsimp only [f]
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
      calc
        (1 + PowerSeries.X) *
            (((k + 1 : ℕ) : R⟦X⟧) * degInvLog lam ^ k * d⁄dX (degInvLog lam))
            = PowerSeries.C ((k + 1 : ℕ) : R) * degInvLog lam ^ k *
                ((1 + PowerSeries.X) * d⁄dX (degInvLog lam)) := by
              rw [map_natCast]; ring
        _ = PowerSeries.C ((k + 1 : ℕ) : R) * ((k.factorial : R) • F k) *
              (1 + PowerSeries.C lam * degInvLog lam) := by
              rw [one_add_X_mul_deriv_degInvLog, ih]
        _ = (PowerSeries.C ((k + 1 : ℕ) : R) * PowerSeries.C (k.factorial : R)) * F k +
              PowerSeries.C (((k + 1 : ℕ) : R) * lam) *
                (((k.factorial : R) • F k) * degInvLog lam) := by
              rw [PowerSeries.smul_eq_C_mul, map_mul]; ring
        _ = (((k + 1).factorial : R) • F k) + (((k + 1 : ℕ) : R) * lam) • f := by
              have hfac : ((k + 1 : ℕ) : R) * (k.factorial : R) = ((k + 1).factorial : R) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
              rw [← ih, ← pow_succ, ← map_mul, hfac, ← PowerSeries.smul_eq_C_mul,
                ← PowerSeries.smul_eq_C_mul]
    have hg_ode : (1 + PowerSeries.X) * d⁄dX g =
        (((k + 1).factorial : R) • F k) + (((k + 1 : ℕ) : R) * lam) • g := by
      dsimp only [g]
      rw [Derivation.map_smul, mul_smul_comm, hF_ode, smul_add, smul_smul, smul_smul,
        Nat.factorial_succ]
      congr 1
      · congr 1; push_cast; ring
    have hdiff_ode : (1 + PowerSeries.X) * d⁄dX (f - g) =
        PowerSeries.C (((k + 1 : ℕ) : R) * lam) * (f - g) := by
      rw [map_sub, mul_sub, hf_ode, hg_ode]
      simp only [PowerSeries.smul_eq_C_mul]
      ring
    have hdiff_const : PowerSeries.constantCoeff (f - g) = 0 := by
      simp [f, g, hF_const]
    exact sub_eq_zero.mp
      (eq_zero_of_one_add_X_mul_deriv_eq_mul_of_constantCoeff_zero _ hdiff_ode hdiff_const)

end Section1Generating

end Papers.arxiv_2206_10194

end
