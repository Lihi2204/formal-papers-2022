module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   r-associated Stirling numbers", arXiv:2206.10194 (v1), https://arxiv.org/abs/2206.10194v1.
   Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import Papers.arxiv_2206_10194.Prelims

import PaperLib.Combinatorics.Enumerative.AssociatedStirlingSeries
import Papers.arxiv_2206_10194.Section1Series
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Section 2: Degenerate $r$-Associated Stirling Numbers of the First Kind

Formalization of $S_{1, \lambda}^{(r)}(n, k)$ from Section 2 of Taekyun Kim and Dae San Kim,
*Degenerate $r$-associated Stirling numbers* (`arXiv:2206.10194v1`), built on canonical
`Mathlib` and `PaperLib` carriers (`degenerateDescFactorial`, `degenerateStirlingFirstInv`,
`Nat.stirlingFirstAssoc2`, and `PowerSeries.coeff_log_sub_X_pow`).

## Main declarations

- `degInvLogTrunc`, `coeff_degInvLogTrunc`, `constantCoeff_degInvLogTrunc`,
  `map_degInvLogTrunc`, `degInvLogTrunc_zero`, `degInvLogTrunc_one`,
  `X_pow_dvd_degInvLogTrunc`, `degInvLogTrunc_eq_of_ne_zero`: truncated inverse degenerate
  logarithm in $R\llbracket X \rrbracket$.
- `degAssocStirlingFirst`, `RingHom.map_degAssocStirlingFirst`, `degAssocStirlingFirstPow`,
  `degInvLogTrunc_pow_eq_factorial_smul`, `degAssocStirlingFirst_eq_zero_of_lt_mul`:
  repaired eq. (21) formal EGF and vanishing below $k r$.
- `erratum_eq21_literal_counterexample`: counterexample to the literal $(1)_{r, 1/\lambda}$ typo.
- `Real.hasSum_degAssocStirlingFirst_div_factorial`,
  `Real.hasSum_degAssocStirlingFirst_div_factorial_from_mul`,
  `Real.hasSum_degAssocStirlingFirst_div_factorial_of_ne_zero`: real EGFs on $|t| < 1$.
- `one_add_X_mul_deriv_degInvLogTrunc`, `degAssocStirlingFirst_succ_succ`,
  `degAssocStirlingFirst_succ`, `degAssocStirlingFirst_rec_field_succ`,
  `degAssocStirlingFirst_rec_field`: formal ODE and Theorem 4 recurrences.
- `degAssocStirlingFirst_one_left`, `degAssocStirlingFirst_one_rec_succ`,
  `degAssocStirlingFirst_one_rec`, `degAssocStirlingFirst_zero_one`,
  `degAssocStirlingFirst_zero_two`, `continuous_degAssocStirlingFirst`,
  `tendsto_degAssocStirlingFirst_zero_one`, `tendsto_degAssocStirlingFirst_zero_two`,
  `exists_degAssocStirlingFirst_witness`: $r = 1$ reduction (Remark 5), $\lambda = 0$
  reductions, continuity, and witnesses.

## Source correspondence & errata

- `main.tex` (`main.tex:204-261`): eq. (21)
  (`degInvLogTrunc`, `degAssocStirlingFirstPow`,
  `Real.hasSum_degAssocStirlingFirst_div_factorial`), eq. (22)--(25) & Theorem 4
  (`one_add_X_mul_deriv_degInvLogTrunc`, `degAssocStirlingFirst_succ_succ`,
  `degAssocStirlingFirst_rec_field`), Remark 5 (`degAssocStirlingFirst_one_left`,
  `degAssocStirlingFirst_one_rec`).
- Erratum at `main.tex:206` (eq. (21)): $(1)_{r, 1/\lambda}$ in place of $(1)_{l, 1/\lambda}$
  (`erratum_eq21_literal_counterexample`); `main.tex:212-234` already use $(1)_{l, 1/\lambda}$.
-/

public section

namespace Papers.arxiv_2206_10194

open Finset Combinatorics
open scoped Topology PowerSeries

/-! ### Truncated degenerate logarithm and repaired generating series -/

section FormalDegAssocFirst

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Truncated formal inverse degenerate logarithm
$\log_\lambda(1 + X) - \sum_{l=1}^{r-1} \frac{\prod_{j=1}^{l-1} (\lambda - j)}{l!} X^l$
in $R\llbracket X \rrbracket$. -/
@[expose] noncomputable def degInvLogTrunc (lam : R) (r : ℕ) : R⟦X⟧ :=
  degInvLog lam -
    ∑ l ∈ Finset.Ico 1 r,
      algebraMap ℚ R (1 / (l.factorial : ℚ)) •
        (degenerateDescFactorial (1 : R) (lam - 1) (l - 1) • (PowerSeries.X : R⟦X⟧) ^ l)

/-- Definitional unfolding of `degInvLogTrunc`. -/
theorem degInvLogTrunc_def (lam : R) (r : ℕ) :
    degInvLogTrunc lam r =
      degInvLog lam -
        ∑ l ∈ Finset.Ico 1 r,
          algebraMap ℚ R (1 / (l.factorial : ℚ)) •
            (degenerateDescFactorial (1 : R) (lam - 1) (l - 1) • (PowerSeries.X : R⟦X⟧) ^ l) :=
  rfl

@[simp] theorem coeff_degInvLogTrunc (lam : R) (r n : ℕ) :
    PowerSeries.coeff n (degInvLogTrunc lam r) =
      if n < r then 0 else PowerSeries.coeff n (degInvLog lam) := by
  rw [degInvLogTrunc_def, map_sub, map_sum]
  have hterm : ∀ l ∈ Finset.Ico 1 r,
      PowerSeries.coeff n (algebraMap ℚ R (1 / (l.factorial : ℚ)) •
        (degenerateDescFactorial (1 : R) (lam - 1) (l - 1) • (PowerSeries.X : R⟦X⟧) ^ l)) =
        if l = n then PowerSeries.coeff n (degInvLog lam) else 0 := by
    intro l hl
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul,
      smul_eq_mul]
    by_cases hln : l = n
    · subst hln
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hl).1
      simp [add_tsub_cancel_right]
    · simp [Ne.symm hln, hln]
  have hsum : ∑ l ∈ Finset.Ico 1 r,
      PowerSeries.coeff n (algebraMap ℚ R (1 / (l.factorial : ℚ)) •
        (degenerateDescFactorial (1 : R) (lam - 1) (l - 1) • (PowerSeries.X : R⟦X⟧) ^ l)) =
      if 1 ≤ n ∧ n < r then PowerSeries.coeff n (degInvLog lam) else 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_Ico]
  rw [hsum]
  cases n with
  | zero =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega)), sub_zero, coeff_degInvLog_zero]
    split_ifs <;> rfl
  | succ m => by_cases hmr : m + 1 < r <;> simp [hmr]

@[simp] theorem constantCoeff_degInvLogTrunc (lam : R) (r : ℕ) :
    PowerSeries.constantCoeff (degInvLogTrunc lam r) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degInvLogTrunc]; split_ifs <;> simp

@[simp] theorem map_degInvLogTrunc {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (r : ℕ) :
    PowerSeries.map f (degInvLogTrunc lam r) = degInvLogTrunc (f lam) r := by
  ext n
  rw [PowerSeries.coeff_map, coeff_degInvLogTrunc, coeff_degInvLogTrunc, apply_ite f, map_zero,
    ← PowerSeries.coeff_map, map_degInvLog]

@[simp] theorem degInvLogTrunc_zero (lam : R) : degInvLogTrunc lam 0 = degInvLog lam := by
  ext n; simp

@[simp] theorem degInvLogTrunc_one (lam : R) : degInvLogTrunc lam 1 = degInvLog lam := by
  ext n; cases n <;> simp

/-- `X ^ r` divides `degInvLogTrunc lam r` in `R⟦X⟧`. -/
theorem X_pow_dvd_degInvLogTrunc (lam : R) (r : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ r ∣ degInvLogTrunc lam r := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd; simp [hd]

/-- Truncated inverse degenerate logarithm over a characteristic-zero field for $\lambda \neq 0$,
written with $\frac{(1)_{l, 1/\lambda} \lambda^{l-1}}{l!} X^l$. -/
theorem degInvLogTrunc_eq_of_ne_zero {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 0) (r : ℕ) :
    degInvLogTrunc lam r =
      degInvLog lam -
        ∑ l ∈ Finset.Ico 1 r,
          PowerSeries.C (degenerateDescFactorial lam⁻¹ 1 l * lam ^ (l - 1) / (l.factorial : K)) *
            (PowerSeries.X : K⟦X⟧) ^ l := by
  rw [degInvLogTrunc_def]; congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
    ← pow_mul_degenerateDescFactorial_one_inv hlam (Finset.mem_Ico.mp hl).1, eq_ratCast]
  congr 2; push_cast; ring

/-- Degenerate $r$-associated Stirling numbers of the first kind $S_{1, \lambda}^{(r)}(n, k)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def degAssocStirlingFirst (lam : R) (r n k : ℕ) : R :=
  (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((degInvLogTrunc lam r) ^ k)

/-- Definitional unfolding of `degAssocStirlingFirst`. -/
theorem degAssocStirlingFirst_def (lam : R) (r n k : ℕ) :
    degAssocStirlingFirst lam r n k =
      (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((degInvLogTrunc lam r) ^ k) := rfl

theorem RingHom.map_degAssocStirlingFirst {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (r n k : ℕ) :
    f (degAssocStirlingFirst lam r n k) = degAssocStirlingFirst (f lam) r n k := by
  rw [degAssocStirlingFirst_def, degAssocStirlingFirst_def, map_mul, map_mul, map_natCast,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map, map_pow, map_degInvLogTrunc]

@[simp] theorem degAssocStirlingFirst_zero_zero (lam : R) (r : ℕ) :
    degAssocStirlingFirst lam r 0 0 = 1 := by simp [degAssocStirlingFirst_def]

@[simp] theorem degAssocStirlingFirst_zero_succ (lam : R) (r k : ℕ) :
    degAssocStirlingFirst lam r 0 (k + 1) = 0 := by
  rw [degAssocStirlingFirst_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_degInvLogTrunc, zero_pow (Nat.succ_ne_zero k), mul_zero]

@[simp] theorem degAssocStirlingFirst_succ_zero (lam : R) (r n : ℕ) :
    degAssocStirlingFirst lam r (n + 1) 0 = 0 := by simp [degAssocStirlingFirst_def, pow_zero]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} S_{1, \lambda}^{(r)}(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def degAssocStirlingFirstPow (lam : R) (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingFirst lam r n k

/-- Definitional unfolding of `degAssocStirlingFirstPow`. -/
theorem degAssocStirlingFirstPow_def (lam : R) (r k : ℕ) :
    degAssocStirlingFirstPow lam r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingFirst lam r n k := rfl

@[simp] theorem coeff_degAssocStirlingFirstPow (lam : R) (r k n : ℕ) :
    PowerSeries.coeff n (degAssocStirlingFirstPow lam r k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degAssocStirlingFirst lam r n k := by
  simp [degAssocStirlingFirstPow_def]

@[simp] theorem constantCoeff_degAssocStirlingFirstPow (lam : R) (r k : ℕ) :
    PowerSeries.constantCoeff (degAssocStirlingFirstPow lam r k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degAssocStirlingFirstPow]
  cases k <;> simp

@[simp] theorem map_degAssocStirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (r k : ℕ) :
    PowerSeries.map f (degAssocStirlingFirstPow lam r k) =
      degAssocStirlingFirstPow (f lam) r k := by
  ext n
  rw [PowerSeries.coeff_map, coeff_degAssocStirlingFirstPow, coeff_degAssocStirlingFirstPow,
    map_mul, RingHom.map_rat_algebraMap, RingHom.map_degAssocStirlingFirst]

private lemma algebraMap_inv_factorial_mul_factorial (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma algebraMap_inv_factorial_succ_mul (m : ℕ) :
    algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : R) =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
  rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul]; congr 1
  rw [Nat.factorial_succ]; push_cast
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm10 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hm0, hm10]

/-- Formal exponential generating series for `degAssocStirlingFirst`:
$\left(\log_\lambda(1 + X) - \sum_{l=1}^{r-1} \frac{\prod_{j=1}^{l-1}(\lambda - j)}{l!}
X^l\right)^k = k!\, \sum_{n=0}^{\infty} S_{1, \lambda}^{(r)}(n, k) \frac{X^n}{n!}$. -/
theorem degInvLogTrunc_pow_eq_factorial_smul (lam : R) (r k : ℕ) :
    (degInvLogTrunc lam r) ^ k = (k.factorial : R) • degAssocStirlingFirstPow lam r k := by
  ext n
  rw [PowerSeries.coeff_smul, coeff_degAssocStirlingFirstPow, smul_eq_mul,
    degAssocStirlingFirst_def]
  calc
    PowerSeries.coeff n ((degInvLogTrunc lam r) ^ k)
        = (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
            (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
            PowerSeries.coeff n ((degInvLogTrunc lam r) ^ k) := by
          simp only [algebraMap_inv_factorial_mul_factorial, one_mul]
    _ = (k.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            PowerSeries.coeff n ((degInvLogTrunc lam r) ^ k))) := by ring

/-- Vanishing below the threshold $k r$: $S_{1, \lambda}^{(r)}(n, k) = 0$ whenever $n < k r$. -/
theorem degAssocStirlingFirst_eq_zero_of_lt_mul (lam : R) {r n k : ℕ} (h : n < k * r) :
    degAssocStirlingFirst lam r n k = 0 := by
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (k * r) ∣ (degInvLogTrunc lam r) ^ k := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (X_pow_dvd_degInvLogTrunc lam r) k
  rw [PowerSeries.X_pow_dvd_iff] at hdvd
  rw [degAssocStirlingFirst_def, hdvd n h, mul_zero]

end FormalDegAssocFirst

/-! ### Erratum: literal typo in the truncated sum -/

section LiteralErratum

/-- Counterexample to the literal truncated sum using $(1)_{r, 1/\lambda}$ instead of
$(1)_{l, 1/\lambda}$: at $r = 3$, $k = 1$, and $\lambda = 2$, $(1)_{3, 1/2} = 0$, so the
$X^1$ coefficient and the $n = 1$ Taylor coefficient equal $1 \neq 0$ despite $1 < 1 \cdot 3$,
and the real evaluation at $t = 1 / 2$ equals $5 / 8 \neq 0$. -/
theorem erratum_eq21_literal_counterexample :
    (1 : ℕ) < 1 * 3 ∧
      PowerSeries.coeff 1 ((degInvLog (2 : ℝ) - ∑ l ∈ Finset.Ico 1 3,
        PowerSeries.C (degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) /
          (l.factorial : ℝ)) * (PowerSeries.X : ℝ⟦X⟧) ^ l) ^ 1) = 1 ∧
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ) * PowerSeries.coeff n ((degInvLog (2 : ℝ) -
          ∑ l ∈ Finset.Ico 1 3,
            PowerSeries.C (degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) /
              (l.factorial : ℝ)) * (PowerSeries.X : ℝ⟦X⟧) ^ l) ^ 1)) *
          ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ))) (5 / 8) ∧
      (realDegInvLog 2 (1 / 2) - ∑ l ∈ Finset.Ico 1 3,
        degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) *
          ((1 / 2 : ℝ) ^ l / (l.factorial : ℝ))) ^ 1 / ((1 : ℕ).factorial : ℝ) = 5 / 8 ∧
      (realDegInvLog 2 (1 / 2) - ∑ l ∈ Finset.Ico 1 3,
        degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) *
          ((1 / 2 : ℝ) ^ l / (l.factorial : ℝ))) ^ 1 / ((1 : ℕ).factorial : ℝ) ≠
        ∑' n : ℕ, if 1 * 3 ≤ n then
          degAssocStirlingFirst (2 : ℝ) 3 n 1 * ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
        else 0 := by
  have hdesc3 : degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 = 0 := by
    rw [degenerateDescFactorial_def, Finset.prod_range_succ]; norm_num
  have hlit_series : degInvLog (2 : ℝ) - ∑ l ∈ Finset.Ico 1 3,
      PowerSeries.C (degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) /
        (l.factorial : ℝ)) * (PowerSeries.X : ℝ⟦X⟧) ^ l = degInvLog (2 : ℝ) := by simp [hdesc3]
  have hlit_real : (realDegInvLog 2 (1 / 2) - ∑ l ∈ Finset.Ico 1 3,
      degenerateDescFactorial (2 : ℝ)⁻¹ 1 3 * (2 : ℝ) ^ (l - 1) *
        ((1 / 2 : ℝ) ^ l / (l.factorial : ℝ))) ^ 1 / ((1 : ℕ).factorial : ℝ) =
      realDegInvLog 2 (1 / 2) := by simp [hdesc3]
  have hval : realDegInvLog 2 (1 / 2) = 5 / 8 := by
    rw [realDegInvLog_of_ne_zero (by norm_num)]; norm_num
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ) * PowerSeries.coeff n
      ((degInvLog (2 : ℝ)) ^ 1)) * ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ))) (5 / 8) := by
    rw [← hval]
    refine (hasSum_realDegInvLog (2 : ℝ) (t := 1 / 2) (by norm_num)).congr_fun fun n ↦ ?_
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [pow_one]; field_simp [hn0]
  have htrunc3 : degInvLogTrunc (2 : ℝ) 3 = 0 := by
    ext n; rw [coeff_degInvLogTrunc, map_zero]; split_ifs with hlt
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hlt)
      rw [coeff_degInvLog_succ, show degenerateDescFactorial (1 : ℝ) ((2 : ℝ) - 1) (m + 2) = 0 from
        by rw [degenerateDescFactorial_def, Finset.prod_eq_zero_iff]
           exact ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩, mul_zero]
  have htsum_zero : (∑' n : ℕ, if 1 * 3 ≤ n then degAssocStirlingFirst (2 : ℝ) 3 n 1 *
      ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) else 0) = 0 := by
    simp [degAssocStirlingFirst_def, htrunc3]
  refine ⟨by decide, by simp [hlit_series], by simpa only [hlit_series] using hsum,
    by rw [hlit_real, hval], by rw [hlit_real, hval, htsum_zero]; norm_num⟩

end LiteralErratum

/-! ### Convergent real generating series on `|t| < 1` -/

section RealDegAssocFirst

/-- Convergent real exponential generating series for `degAssocStirlingFirst` on $|t| < 1$,
valid for all $\lambda \in \mathbb{R}$ including $\lambda = 0$. -/
theorem Real.hasSum_degAssocStirlingFirst_div_factorial (lam : ℝ) (r k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degAssocStirlingFirst lam r n k * (t ^ n / (n.factorial : ℝ)))
      ((realDegInvLog lam t -
        ∑ l ∈ Finset.Ico 1 r,
          degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) * (t ^ l / (l.factorial : ℝ))) ^ k /
        (k.factorial : ℝ)) := by
  let P : Polynomial ℂ := ∑ l ∈ Finset.Ico 1 r,
    Polynomial.C (algebraMap ℝ ℂ (algebraMap ℚ ℝ (1 / (l.factorial : ℚ)) *
      degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1))) * Polynomial.X ^ l
  let g : ℂ → ℂ := fun w ↦ (complexDegInvLog (lam : ℂ) w - P.eval w) ^ k
  let S : ℝ⟦X⟧ := (degInvLogTrunc lam r) ^ k
  have hp_diff : Differentiable ℂ (fun w : ℂ ↦ P.eval w) := Polynomial.differentiable P
  have hp_analytic : AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) 0 := hp_diff.analyticAt 0
  have ha0 : AnalyticAt ℂ (complexDegInvLog (lam : ℂ)) 0 :=
    analyticAt_complexDegInvLog (lam : ℂ) (by simp)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (((analyticAt_complexDegInvLog (lam : ℂ)
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)).sub
      (hp_diff.analyticAt w)).pow k).differentiableAt.differentiableWithinAt
  have hp_ts : TauCeti.taylorSeries (fun w : ℂ ↦ P.eval w) 0 =
      ∑ l ∈ Finset.Ico 1 r, algebraMap ℚ ℂ (1 / (l.factorial : ℚ)) •
        (degenerateDescFactorial (1 : ℂ) ((lam : ℂ) - 1) (l - 1) •
          (PowerSeries.X : ℂ⟦X⟧) ^ l) := by
    rw [taylorSeries_poly_zero]; ext m
    rw [Polynomial.coeff_coe, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.lcoeff_apply, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow, smul_eq_mul, smul_eq_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, map_mul, RingHom.map_rat_algebraMap,
      RingHom.map_degenerateDescFactorial, map_sub, map_one, Complex.coe_algebraMap]
    split_ifs <;> ring
  have hneg_ts : TauCeti.taylorSeries (-fun w : ℂ ↦ P.eval w) 0 =
      -TauCeti.taylorSeries (fun w : ℂ ↦ P.eval w) 0 := by
    have hneg : (-fun w : ℂ ↦ P.eval w) = (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ P.eval w) := by
      ext w; simp
    rw [hneg, TauCeti.taylorSeries_mul analyticAt_const hp_analytic, TauCeti.taylorSeries_const]
    simp
  have hsub_ts : TauCeti.taylorSeries (complexDegInvLog (lam : ℂ) - fun w : ℂ ↦ P.eval w) 0 =
      degInvLogTrunc (lam : ℂ) r := by
    have hfn : (complexDegInvLog (lam : ℂ) - fun w : ℂ ↦ P.eval w) =
        complexDegInvLog (lam : ℂ) + (-fun w : ℂ ↦ P.eval w) := by ext w; simp [sub_eq_add_neg]
    rw [hfn, TauCeti.taylorSeries_add ha0 hp_analytic.neg, taylorSeries_complexDegInvLog_zero,
      hneg_ts, hp_ts, degInvLogTrunc_def]; ring
  have hts : TauCeti.taylorSeries g 0 = PowerSeries.map (algebraMap ℝ ℂ) S := by
    change TauCeti.taylorSeries ((complexDegInvLog (lam : ℂ) - fun w : ℂ ↦ P.eval w) ^ k) 0 = _
    rw [TauCeti.taylorSeries_pow (ha0.sub hp_analytic) k, hsub_ts]
    dsimp only [S]; rw [map_pow, map_degInvLogTrunc]; rfl
  have hre := (hasSum_real_of_complex_taylorSeries g S hg_diff hts ht).div_const (k.factorial : ℝ)
  have hpos : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have hp_re : P.eval (t : ℂ) = ((∑ l ∈ Finset.Ico 1 r,
      degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) * (t ^ l / (l.factorial : ℝ)) : ℝ) :
      ℂ) := by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc : algebraMap ℝ ℂ (algebraMap ℚ ℝ (1 / (l.factorial : ℚ)) *
          degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1)) =
        ((degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) / (l.factorial : ℝ) : ℝ) : ℂ) := by
      rw [Complex.coe_algebraMap]; congr 1; rw [eq_ratCast]; push_cast; ring
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; ring
  have hg_eq : g (t : ℂ) = (((realDegInvLog lam t - ∑ l ∈ Finset.Ico 1 r,
      degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) * (t ^ l / (l.factorial : ℝ))) ^ k :
      ℝ) : ℂ) := by
    dsimp only [g]; rw [complexDegInvLog_ofReal lam hpos, hp_re]; push_cast; rfl
  rw [hg_eq, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [S]; rw [degAssocStirlingFirst_def, eq_ratCast]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp [hn0, hk0]

/-- Convergent real exponential generating series for `degAssocStirlingFirst` summed from
$n = k r$ on $|t| < 1$. -/
theorem Real.hasSum_degAssocStirlingFirst_div_factorial_from_mul (lam : ℝ) (r k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ if k * r ≤ n then degAssocStirlingFirst lam r n k *
          (t ^ n / (n.factorial : ℝ)) else 0)
      ((realDegInvLog lam t -
        ∑ l ∈ Finset.Ico 1 r,
          degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) * (t ^ l / (l.factorial : ℝ))) ^ k /
        (k.factorial : ℝ)) := by
  refine (Real.hasSum_degAssocStirlingFirst_div_factorial lam r k ht).congr_fun fun n ↦ ?_
  by_cases hn : k * r ≤ n
  · simp [hn]
  · simp [hn, degAssocStirlingFirst_eq_zero_of_lt_mul lam (Nat.lt_of_not_ge hn)]

/-- Convergent real exponential generating series for `degAssocStirlingFirst` on $|t| < 1$
when $\lambda \neq 0$, written with $(1)_{l, 1/\lambda} \lambda^{l-1}$. -/
theorem Real.hasSum_degAssocStirlingFirst_div_factorial_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degAssocStirlingFirst lam r n k * (t ^ n / (n.factorial : ℝ)))
      ((realDegInvLog lam t -
        ∑ l ∈ Finset.Ico 1 r,
          degenerateDescFactorial lam⁻¹ 1 l * lam ^ (l - 1) * (t ^ l / (l.factorial : ℝ))) ^ k /
        (k.factorial : ℝ)) := by
  have h := Real.hasSum_degAssocStirlingFirst_div_factorial lam r k ht
  have hsum :
      ∑ l ∈ Finset.Ico 1 r,
          degenerateDescFactorial (1 : ℝ) (lam - 1) (l - 1) * (t ^ l / (l.factorial : ℝ)) =
        ∑ l ∈ Finset.Ico 1 r,
          degenerateDescFactorial lam⁻¹ 1 l * lam ^ (l - 1) * (t ^ l / (l.factorial : ℝ)) :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [← pow_mul_degenerateDescFactorial_one_inv hlam (Finset.mem_Ico.mp hl).1,
        mul_comm (lam ^ (l - 1))]
  rwa [hsum] at h

end RealDegAssocFirst

/-! ### Formal ODE and Theorem 4 recurrence relations -/

section Recurrences

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Unified formal ODE for the truncated inverse degenerate logarithm ($r \ge 1$):
$(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} L_{\lambda, r}(X) = \lambda\, L_{\lambda, r}(X) +
\frac{\prod_{j=1}^{r-1} (\lambda - j)}{(r - 1)!} X^{r - 1}$. -/
theorem one_add_X_mul_deriv_degInvLogTrunc (lam : R) {r : ℕ} (hr : 1 ≤ r) :
    (1 + PowerSeries.X) * d⁄dX (degInvLogTrunc lam r) =
      PowerSeries.C lam * degInvLogTrunc lam r +
        PowerSeries.C (algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) *
            degenerateDescFactorial (1 : R) (lam - 1) (r - 1)) *
          (PowerSeries.X : R⟦X⟧) ^ (r - 1) := by
  have hlog : ∀ m : ℕ,
      (((m : R) + 1 + 1) * PowerSeries.coeff (m + 2) (degInvLog lam) +
          ((m : R) + 1) * PowerSeries.coeff (m + 1) (degInvLog lam)) =
        lam * PowerSeries.coeff (m + 1) (degInvLog lam) := fun m ↦ by
    have hode := congrArg (PowerSeries.coeff (m + 1)) (one_add_X_mul_deriv_degInvLog lam)
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul] at hode
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add] at hode
    push_cast at hode ⊢; linear_combination hode
  ext n
  rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative,
      coeff_degInvLogTrunc, coeff_degInvLogTrunc]
    have hr0 : (0 : ℕ) < r := hr
    simp only [zero_add, hr0, ↓reduceIte, mul_zero, zero_add]
    by_cases h1r : 1 < r
    · simp [h1r, show (0 : ℕ) ≠ r - 1 by omega]
    · have hr1 : r = 1 := by omega
      subst hr1; simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      coeff_degInvLogTrunc, coeff_degInvLogTrunc]
    rcases lt_trichotomy (m + 1) (r - 1) with hlt | heq | hgt
    · simp [show m + 2 < r by omega, show m + 1 < r by omega, hlt.ne]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h), zero_mul, add_zero, mul_zero, zero_add,
        mul_one, show m + 2 = (r - 1) + 1 by omega, coeff_degInvLog_succ, ← Nat.cast_add_one,
        heq, mul_right_comm, algebraMap_inv_factorial_succ_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), mul_zero, add_zero]
      push_cast; rw [mul_comm _ (((m : R) + 1) + 1), mul_comm _ ((m : R) + 1)]; exact hlog m

/-- Recurrence relation (Theorem 4) for $S_{1, \lambda}^{(r)}(n, k)$ over any commutative
$\mathbb{Q}$-algebra $R$ for $r \ge 1$ and all $n, k \in \mathbb{N}$:
$S_{1, \lambda}^{(r)}(n + 1, k + 1) + n\, S_{1, \lambda}^{(r)}(n, k + 1) =
(k + 1) \lambda\, S_{1, \lambda}^{(r)}(n, k + 1) +
\left(\prod_{j=1}^{r-1} (\lambda - j)\right) \binom{n}{r - 1}
S_{1, \lambda}^{(r)}(n + 1 - r, k)$. -/
theorem degAssocStirlingFirst_succ_succ (lam : R) {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingFirst lam r (n + 1) (k + 1) +
        (n : R) * degAssocStirlingFirst lam r n (k + 1) =
      ((k + 1 : ℕ) : R) * lam * degAssocStirlingFirst lam r n (k + 1) +
        degenerateDescFactorial (1 : R) (lam - 1) (r - 1) * (n.choose (r - 1) : R) *
          degAssocStirlingFirst lam r (n + 1 - r) k := by
  let T : R⟦X⟧ := degInvLogTrunc lam r
  let d_r : R := degenerateDescFactorial (1 : R) (lam - 1) (r - 1)
  let c_r : R := algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) * d_r
  have hode_pow : (1 + PowerSeries.X) * d⁄dX (T ^ (k + 1)) =
      PowerSeries.C (((k + 1 : ℕ) : R) * lam) * T ^ (k + 1) +
        PowerSeries.C (((k + 1 : ℕ) : R) * c_r) * ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * T ^ k) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
    calc
      (1 + PowerSeries.X) * (((k + 1 : ℕ) : R⟦X⟧) * T ^ k * d⁄dX T)
          = PowerSeries.C ((k + 1 : ℕ) : R) * T ^ k * ((1 + PowerSeries.X) * d⁄dX T) := by
            rw [← map_natCast (PowerSeries.C (R := R))]; ring
      _ = PowerSeries.C ((k + 1 : ℕ) : R) * T ^ k *
            (PowerSeries.C lam * T + PowerSeries.C c_r * (PowerSeries.X : R⟦X⟧) ^ (r - 1)) := by
            rw [one_add_X_mul_deriv_degInvLogTrunc lam hr]
      _ = PowerSeries.C (((k + 1 : ℕ) : R) * lam) * T ^ (k + 1) +
            PowerSeries.C (((k + 1 : ℕ) : R) * c_r) *
              ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * T ^ k) := by
            simp only [map_mul, pow_succ]; ring
  have hcoeff := congrArg (PowerSeries.coeff n) hode_pow
  rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at hcoeff
  have hlhs_coeff : PowerSeries.coeff n (d⁄dX (T ^ (k + 1))) +
      PowerSeries.coeff n (PowerSeries.X * d⁄dX (T ^ (k + 1))) =
      ((n : R) + 1) * PowerSeries.coeff (n + 1) (T ^ (k + 1)) +
        (n : R) * PowerSeries.coeff n (T ^ (k + 1)) := by
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative]
      simp [mul_comm]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative]
      push_cast; ring
  rw [hlhs_coeff] at hcoeff
  have hscaled := congrArg
    (fun x : R ↦ (n.factorial : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * x) hcoeff
  have hlhs_eq : (n.factorial : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) *
      (((n : R) + 1) * PowerSeries.coeff (n + 1) (T ^ (k + 1)) +
        (n : R) * PowerSeries.coeff n (T ^ (k + 1))) =
      degAssocStirlingFirst lam r (n + 1) (k + 1) +
        (n : R) * degAssocStirlingFirst lam r n (k + 1) := by
    rw [degAssocStirlingFirst_def, degAssocStirlingFirst_def, Nat.factorial_succ n, Nat.cast_mul,
      Nat.cast_add_one]
    dsimp only [T]; ring
  rw [hlhs_eq, mul_add] at hscaled
  rw [hscaled]
  have htail : (n.factorial : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) *
      (((k + 1 : ℕ) : R) * c_r *
        (if r - 1 ≤ n then PowerSeries.coeff (n - (r - 1)) (T ^ k) else 0)) =
      d_r * (n.choose (r - 1) : R) * degAssocStirlingFirst lam r (n + 1 - r) k := by
    by_cases hnr : r - 1 ≤ n
    · have hsub : n - (r - 1) = n + 1 - r := by omega
      have hnat : n.choose (r - 1) * (r - 1).factorial * (n + 1 - r).factorial = n.factorial := by
        rw [← hsub]; exact Nat.choose_mul_factorial_mul_factorial hnr
      have hn_cast : (n.factorial : R) =
          (n.choose (r - 1) : R) * ((r - 1).factorial : R) * ((n + 1 - r).factorial : R) := by
        simpa only [Nat.cast_mul] using congrArg ((↑) : ℕ → R) hnat.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnr h), hsub, degAssocStirlingFirst_def]
      calc
        (n.factorial : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) *
            (((k + 1 : ℕ) : R) * c_r * PowerSeries.coeff (n + 1 - r) (T ^ k))
            = (n.choose (r - 1) : R) * ((n + 1 - r).factorial : R) *
                (algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) * ((r - 1).factorial : R)) *
                (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k + 1 : ℕ) : R)) * d_r *
                PowerSeries.coeff (n + 1 - r) (T ^ k) := by rw [hn_cast]; dsimp only [c_r]; ring
        _ = d_r * (n.choose (r - 1) : R) *
              (((n + 1 - r).factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
                PowerSeries.coeff (n + 1 - r) (T ^ k)) := by
              rw [algebraMap_inv_factorial_mul_factorial, algebraMap_inv_factorial_succ_mul]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr),
        Nat.choose_eq_zero_of_lt (lt_of_not_ge hnr)]
      simp
  rw [htail]; congr 1; rw [degAssocStirlingFirst_def]; dsimp only [T]; ring

/-- Guarded-$k$ form of the Theorem 4 recurrence relation for $S_{1, \lambda}^{(r)}(n, k)$ over
any commutative $\mathbb{Q}$-algebra $R$ for $r \ge 1$ and all $n, k \in \mathbb{N}$. -/
theorem degAssocStirlingFirst_succ (lam : R) {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    degAssocStirlingFirst lam r (n + 1) k + (n : R) * degAssocStirlingFirst lam r n k =
      if k = 0 then 0
      else
        (k : R) * lam * degAssocStirlingFirst lam r n k +
          degenerateDescFactorial (1 : R) (lam - 1) (r - 1) * (n.choose (r - 1) : R) *
            degAssocStirlingFirst lam r (n + 1 - r) (k - 1) := by
  cases k with
  | zero => simp only [↓reduceIte, degAssocStirlingFirst_succ_zero]; cases n <;> simp
  | succ k => simpa using degAssocStirlingFirst_succ_succ lam hr n k

private lemma degenerateDescFactorial_one_sub_one_eq_field {K : Type*} [Field K] {lam : K}
    (hlam : lam ≠ 0) {r : ℕ} (hr : 2 ≤ r) :
    degenerateDescFactorial (1 : K) (lam - 1) (r - 1) =
      lam ^ (r - 1) * degenerateDescFactorial lam⁻¹ 1 (r - 1) -
        ((r - 1 : ℕ) : K) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * lam ^ (r - 2) := by
  have hpow := pow_mul_degenerateDescFactorial_one_inv hlam (by omega : 1 ≤ r - 1)
  have hsucc : r - 1 = (r - 2) + 1 := by omega
  rw [show r - 1 - 1 = r - 2 by omega] at hpow
  rw [hsucc, degenerateDescFactorial_succ, ← hsucc, ← hpow]
  have hcast : ((r - 2 : ℕ) : K) + 1 = ((r - 1 : ℕ) : K) := by
    rw [← Nat.cast_one, ← Nat.cast_add, show r - 2 + 1 = r - 1 by omega]
  calc
    lam ^ (r - 2) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * (lam - 1 - ((r - 2 : ℕ) : K) * 1)
        = (lam ^ (r - 2) * lam) * degenerateDescFactorial lam⁻¹ 1 (r - 1) -
            (((r - 2 : ℕ) : K) + 1) * degenerateDescFactorial lam⁻¹ 1 (r - 1) *
              lam ^ (r - 2) := by ring
    _ = lam ^ (r - 1) * degenerateDescFactorial lam⁻¹ 1 (r - 1) -
          ((r - 1 : ℕ) : K) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * lam ^ (r - 2) := by
        rw [hcast, ← pow_succ, ← hsucc]

/-- Literal field form of Theorem 4 for `k + 1` over a characteristic-zero field $K$ with
$r \ge 2$ and $\lambda \neq 0$. -/
theorem degAssocStirlingFirst_rec_field_succ {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 0) {r : ℕ} (hr : 2 ≤ r) (n k : ℕ) :
    degAssocStirlingFirst lam r (n + 1) (k + 1) +
        (n : K) * degAssocStirlingFirst lam r n (k + 1) =
      ((k + 1 : ℕ) : K) * lam * degAssocStirlingFirst lam r n (k + 1) +
        lam ^ (r - 1) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * (n.choose (r - 1) : K) *
          degAssocStirlingFirst lam r (n + 1 - r) k -
        ((r - 1 : ℕ) : K) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * lam ^ (r - 2) *
          (n.choose (r - 1) : K) * degAssocStirlingFirst lam r (n + 1 - r) k := by
  have h := degAssocStirlingFirst_succ_succ lam (by omega : 1 ≤ r) n k
  rw [degenerateDescFactorial_one_sub_one_eq_field hlam hr] at h
  linear_combination h

/-- Literal field form of Theorem 4 for guarded $k \in \mathbb{N}$ over a characteristic-zero
field $K$ with $r \ge 2$ and $\lambda \neq 0$. -/
theorem degAssocStirlingFirst_rec_field {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ 0) {r : ℕ} (hr : 2 ≤ r) (n k : ℕ) :
    degAssocStirlingFirst lam r (n + 1) k + (n : K) * degAssocStirlingFirst lam r n k =
      if k = 0 then 0
      else
        (k : K) * lam * degAssocStirlingFirst lam r n k +
          lam ^ (r - 1) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * (n.choose (r - 1) : K) *
            degAssocStirlingFirst lam r (n + 1 - r) (k - 1) -
          ((r - 1 : ℕ) : K) * degenerateDescFactorial lam⁻¹ 1 (r - 1) * lam ^ (r - 2) *
            (n.choose (r - 1) : K) * degAssocStirlingFirst lam r (n + 1 - r) (k - 1) := by
  cases k with
  | zero => simp only [↓reduceIte, degAssocStirlingFirst_succ_zero]; cases n <;> simp
  | succ k => simpa using degAssocStirlingFirst_rec_field_succ hlam hr n k

end Recurrences

/-! ### Specialization ($r = 1$), $\lambda = 0$ reduction ($r = 2$), and witnesses -/

section SpecializationsAndWitnesses

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Specialization at $r = 1$:
$S_{1, \lambda}^{(1)}(n, k) = S_{1, \lambda}^{\mathrm{inv}}(n, k)$. -/
@[simp] theorem degAssocStirlingFirst_one_left (lam : R) (n k : ℕ) :
    degAssocStirlingFirst lam 1 n k = degenerateStirlingFirstInv lam n k := by
  rw [degAssocStirlingFirst_def, degInvLogTrunc_one, degInvLog_pow_eq_factorial_smul,
    PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
  calc
    (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) * ((k.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingFirstInv lam n k))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
            degenerateStirlingFirstInv lam n k := by ring
    _ = degenerateStirlingFirstInv lam n k := by
          rw [algebraMap_inv_factorial_mul_factorial, algebraMap_inv_factorial_mul_factorial,
            one_mul, one_mul]

/-- Recurrence at $r = 1$ for `k + 1` (Remark 5), agreeing with `degenerateStirlingFirstInv`. -/
theorem degAssocStirlingFirst_one_rec_succ (lam : R) (n k : ℕ) :
    degAssocStirlingFirst lam 1 (n + 1) (k + 1) =
      (((k + 1 : ℕ) : R) * lam - (n : R)) * degAssocStirlingFirst lam 1 n (k + 1) +
        degAssocStirlingFirst lam 1 n k := by
  have h := degAssocStirlingFirst_succ_succ lam le_rfl n k
  simp only [tsub_self, degenerateDescFactorial_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, one_mul, Nat.add_sub_cancel] at h
  linear_combination h

/-- Guarded-$k$ recurrence at $r = 1$ (Remark 5). -/
theorem degAssocStirlingFirst_one_rec (lam : R) (n k : ℕ) :
    degAssocStirlingFirst lam 1 (n + 1) k =
      if k = 0 then 0
      else
        ((k : R) * lam - (n : R)) * degAssocStirlingFirst lam 1 n k +
          degAssocStirlingFirst lam 1 n (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simpa using degAssocStirlingFirst_one_rec_succ lam n k

/-- Reduction at $\lambda = 0$ and $r = 1$:
$S_{1, 0}^{(1)}(n, k) = s(n, k)$ in terms of `Nat.signedStirlingFirst`. -/
theorem degAssocStirlingFirst_zero_one (n k : ℕ) :
    degAssocStirlingFirst (0 : R) 1 n k = (Nat.signedStirlingFirst n k : R) := by
  rw [degAssocStirlingFirst_one_left, degenerateStirlingFirstInv_zero_left]

/-- Reduction at $\lambda = 0$ and $r = 2$:
$S_{1, 0}^{(2)}(n, k) = (-1)^{n + k} S_1^{(2)}(n, k)$ in terms of `Nat.stirlingFirstAssoc2`. -/
@[simp] theorem degAssocStirlingFirst_zero_two (n k : ℕ) :
    degAssocStirlingFirst (0 : R) 2 n k =
      (-1 : R) ^ (n + k) * (Nat.stirlingFirstAssoc2 n k : R) := by
  have htrunc : degInvLogTrunc (0 : R) 2 = PowerSeries.log R - PowerSeries.X := by
    rw [degInvLogTrunc_def, degInvLog_zero, show Finset.Ico 1 2 = {1} by decide]; simp
  rw [degAssocStirlingFirst_def, htrunc, PowerSeries.coeff_log_sub_X_pow,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrat : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
      ((-1 : ℚ) ^ (n + k) * (k.factorial : ℚ) * (Nat.stirlingFirstAssoc2 n k : ℚ) /
        (n.factorial : ℚ)) = (-1 : ℚ) ^ (n + k) * (Nat.stirlingFirstAssoc2 n k : ℚ) := by
    field_simp [hn0, hk0]
  rw [hrat, map_mul, map_pow, map_neg, map_one, map_natCast]

/-- Continuity of `fun lam : ℝ ↦ degAssocStirlingFirst lam r n k`. -/
theorem continuous_degAssocStirlingFirst (r n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degAssocStirlingFirst lam r n k) := by
  have hdesc : ∀ m : ℕ, Continuous (fun lam : ℝ ↦ degenerateDescFactorial (1 : ℝ) (lam - 1) m) :=
    fun m ↦ by simp_rw [degenerateDescFactorial_def]; fun_prop
  have hcoeff1 : ∀ m : ℕ,
      Continuous (fun lam : ℝ ↦ PowerSeries.coeff m (degInvLogTrunc lam r)) := by
    intro m; simp_rw [coeff_degInvLogTrunc]
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte]; exact continuous_const
    · simp only [hmr, ↓reduceIte]
      cases m with
      | zero => simp only [coeff_degInvLog_zero]; exact continuous_const
      | succ j => simp only [coeff_degInvLog_succ]; exact continuous_const.mul (hdesc j)
  have hcoeff_pow : ∀ j m : ℕ,
      Continuous (fun lam : ℝ ↦ PowerSeries.coeff m ((degInvLogTrunc lam r) ^ j)) := by
    intro j; induction j with
    | zero => intro m; simp only [pow_zero, PowerSeries.coeff_one]; exact continuous_const
    | succ j _ => intro m; simp_rw [pow_succ, PowerSeries.coeff_mul]; fun_prop
  simp_rw [degAssocStirlingFirst_def]
  exact continuous_const.mul (hcoeff_pow k n)

/-- Classical limit at $\lambda \to 0$ for $r = 1$:
$\lim_{\lambda \to 0} S_{1, \lambda}^{(1)}(n, k) = s(n, k)$. -/
theorem tendsto_degAssocStirlingFirst_zero_one (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degAssocStirlingFirst lam 1 n k) (𝓝 0)
      (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  simpa [degAssocStirlingFirst_zero_one] using
    (continuous_degAssocStirlingFirst 1 n k).tendsto 0

/-- Classical limit at $\lambda \to 0$ for $r = 2$:
$\lim_{\lambda \to 0} S_{1, \lambda}^{(2)}(n, k) = (-1)^{n + k} S_1^{(2)}(n, k)$. -/
theorem tendsto_degAssocStirlingFirst_zero_two (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degAssocStirlingFirst lam 2 n k) (𝓝 0)
      (𝓝 ((-1 : ℝ) ^ (n + k) * (Nat.stirlingFirstAssoc2 n k : ℝ))) := by
  simpa [degAssocStirlingFirst_zero_two] using
    (continuous_degAssocStirlingFirst 2 n k).tendsto 0

/-- Joint non-vacuity and concrete evaluation witness for Section 2: verifies nontrivial ambient
structures, explicit nonzero values, separation across $\lambda = 2, 3, 0$, agreement with
`Nat.stirlingFirstAssoc2`, and Theorem 4 on $(r, \lambda, n, k) = (2, 3, 1, 0)$ and
$(2, 2, 3, 1)$. -/
theorem exists_degAssocStirlingFirst_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧ Nontrivial ℝ ∧
      degAssocStirlingFirst (2 : ℚ) 2 2 1 = 1 ∧
      degAssocStirlingFirst (2 : ℚ) 2 3 1 = 0 ∧
      degAssocStirlingFirst (2 : ℚ) 2 4 2 = 3 ∧
      degAssocStirlingFirst (3 : ℚ) 2 2 1 = 2 ∧
      degAssocStirlingFirst (3 : ℚ) 2 3 1 = 2 ∧
      degAssocStirlingFirst (0 : ℚ) 2 2 1 = -1 ∧
      degAssocStirlingFirst (0 : ℚ) 2 3 1 = 2 ∧
      degAssocStirlingFirst (2 : ℚ) 2 2 1 ≠ degAssocStirlingFirst (0 : ℚ) 2 2 1 ∧
      degAssocStirlingFirst (2 : ℚ) 2 3 1 ≠ degAssocStirlingFirst (0 : ℚ) 2 3 1 ∧
      degAssocStirlingFirst (3 : ℚ) 2 2 1 + (1 : ℚ) * degAssocStirlingFirst (3 : ℚ) 2 1 1 =
        (1 : ℚ) * 3 * degAssocStirlingFirst (3 : ℚ) 2 1 1 +
          (3 : ℚ) ^ 1 * degenerateDescFactorial (3 : ℚ)⁻¹ 1 1 * (Nat.choose 1 1 : ℚ) *
            degAssocStirlingFirst (3 : ℚ) 2 0 0 -
          (1 : ℚ) * degenerateDescFactorial (3 : ℚ)⁻¹ 1 1 * (3 : ℚ) ^ 0 * (Nat.choose 1 1 : ℚ) *
            degAssocStirlingFirst (3 : ℚ) 2 0 0 ∧
      degAssocStirlingFirst (2 : ℚ) 2 4 2 + (3 : ℚ) * degAssocStirlingFirst (2 : ℚ) 2 3 2 =
        (2 : ℚ) * 2 * degAssocStirlingFirst (2 : ℚ) 2 3 2 +
          (2 : ℚ) ^ 1 * degenerateDescFactorial (2 : ℚ)⁻¹ 1 1 * (Nat.choose 3 1 : ℚ) *
            degAssocStirlingFirst (2 : ℚ) 2 2 1 -
          (1 : ℚ) * degenerateDescFactorial (2 : ℚ)⁻¹ 1 1 * (2 : ℚ) ^ 0 * (Nat.choose 3 1 : ℚ) *
            degAssocStirlingFirst (2 : ℚ) 2 2 1 := by
  have hc2 : ∀ m : ℕ, PowerSeries.coeff m (degInvLogTrunc (2 : ℚ) 2) =
      if m = 2 then (1 / 2 : ℚ) else 0 := by
    intro m; rw [coeff_degInvLogTrunc]
    rcases lt_trichotomy m 2 with hm | rfl | hm
    · simp [hm, hm.ne]
    · norm_num [degenerateDescFactorial_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        coeff_degInvLog_succ, show degenerateDescFactorial (1 : ℚ) ((2 : ℚ) - 1) (j + 2) = 0 from
          by rw [degenerateDescFactorial_def, Finset.prod_eq_zero_iff]
             exact ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩, mul_zero]
  have h2_21 : degAssocStirlingFirst (2 : ℚ) 2 2 1 = 1 := by
    rw [degAssocStirlingFirst_def, pow_one, hc2]; norm_num
  have h2_31 : degAssocStirlingFirst (2 : ℚ) 2 3 1 = 0 := by
    rw [degAssocStirlingFirst_def, pow_one, hc2]; norm_num
  have h2_42 : degAssocStirlingFirst (2 : ℚ) 2 4 2 = 3 := by
    rw [degAssocStirlingFirst_def, pow_two, PowerSeries.coeff_mul, Finset.sum_eq_single (2, 2)]
    · norm_num [hc2]
    · intro x _ hne
      by_cases h1 : x.1 = 2
      · rw [hc2 x.2, ite_eq_right_iff.mpr (fun h2 ↦ absurd (Prod.ext h1 h2) hne), mul_zero]
      · rw [hc2 x.1, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by decide)) hmem
  have h3_21 : degAssocStirlingFirst (3 : ℚ) 2 2 1 = 2 := by
    rw [degAssocStirlingFirst_def, pow_one, coeff_degInvLogTrunc]
    norm_num [degenerateDescFactorial_one]
  have h3_31 : degAssocStirlingFirst (3 : ℚ) 2 3 1 = 2 := by
    rw [degAssocStirlingFirst_def, pow_one, coeff_degInvLogTrunc]
    norm_num [degenerateDescFactorial_two]
  have h0_21 : degAssocStirlingFirst (0 : ℚ) 2 2 1 = -1 := by
    rw [degAssocStirlingFirst_zero_two, Nat.stirlingFirstAssoc2_one_right (by decide)]; norm_num
  have h0_31 : degAssocStirlingFirst (0 : ℚ) 2 3 1 = 2 := by
    rw [degAssocStirlingFirst_zero_two, Nat.stirlingFirstAssoc2_one_right (by decide)]; norm_num
  refine ⟨inferInstance, inferInstance, inferInstance, h2_21, h2_31, h2_42, h3_21, h3_31,
    h0_21, h0_31, by rw [h2_21, h0_21]; norm_num, by rw [h2_31, h0_31]; norm_num,
    degAssocStirlingFirst_rec_field_succ (lam := (3 : ℚ)) (by norm_num) (by decide : 2 ≤ 2) 1 0,
    degAssocStirlingFirst_rec_field_succ (lam := (2 : ℚ)) (by norm_num) (by decide : 2 ≤ 2) 3 1⟩

end SpecializationsAndWitnesses

end Papers.arxiv_2206_10194

end
