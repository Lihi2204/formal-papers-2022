module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Petrov, "Asymptotics of Landau--Okhotin
   function", arXiv:2209.07362 (v1), https://arxiv.org/abs/2209.07362. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07362.Defs
public import Papers.arxiv_2209_07362.PrimeAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the Landau--Okhotin Function and Classical Landau Asymptotics

This module formalizes Petrov's sharp asymptotic upper bound on the Landau--Okhotin function
$\tilde{g}(n)$ and Landau's classical logarithmic asymptotic $\log g(n) \sim \sqrt{n \log n}$,
proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_07362.monotoneOn_mul_log_div_sq`,
  `Papers.arxiv_2209_07362.monotoneOn_mul_log_div_sq_Icc_rpow_one_third`,
  `Papers.arxiv_2209_07362.monotoneOn_mul_log_div`: monotonicity of $x \mapsto x \log(y / x^2)$
  and $x \mapsto x \log(y / x)$.
- `Papers.arxiv_2209_07362.sq_sum_sqrt_coprimeQuotient_le`,
  `Papers.arxiv_2209_07362.prod_coprimeQuotient_le_div_sq_pow`,
  `Papers.arxiv_2209_07362.log_prod_coprimeQuotient_pow_three_le`: pointwise Cauchy--Schwarz and
  arithmetic-geometric mean bounds on the coprime quotients $q_1, \dots, q_k$.
- `Papers.arxiv_2209_07362.eventually_log_prod_coprimeQuotient_le`,
  `Papers.arxiv_2209_07362.eventually_log_prod_coprimeQuotient_pow_three_le`: uniform asymptotic
  upper bounds on $\log(q_1 \cdots q_k)$ across reduced Landau--Okhotin tuples.
- `Papers.arxiv_2209_07362.dvd_lcmUpto_lcm_sharedFactor_small`,
  `Papers.arxiv_2209_07362.mul_rpow_one_third_sq_log_le_of_isLandauOkhotinTuple`,
  `Papers.arxiv_2209_07362.eventually_log_lcm_sharedFactor_le`: $n^{1/3}$-threshold splitting and
  subleading upper bound $\log \mathrm{lcm}(w_1, \dots, w_k) = o(n^{1/3} (\log n)^{2/3})$.
- `Papers.arxiv_2209_07362.asymptoticallyLE_log_landauOkhotin`,
  `Papers.arxiv_2209_07362.asymptoticallyLE_log_pow_three_landauOkhotin`: sharp asymptotic upper
  bound $\log^3 \tilde{g}(n) \preccurlyeq \frac{1}{4} n \log^2 n$.
- `Papers.arxiv_2209_07362.isEquivalent_log_landau`,
  `Papers.arxiv_2209_07362.tendsto_log_landau_div`: Landau's classical asymptotic
  $\log g(n) \sim \sqrt{n \log n}$.

## Source correspondence

- Classical Landau asymptotic $\log g(n) \sim \sqrt{n \log n}$ (`main.tex`, lines 71--78):
  `asymptoticallyGE_log_landau`, `asymptoticallyLE_log_landau`, `isEquivalent_log_landau`,
  `tendsto_log_landau_div`.
- Cauchy--Schwarz, arithmetic-geometric mean, and monotonicity bounds on $q_1 \cdots q_k$
  (`main.tex`, lines 226--238): `monotoneOn_mul_log_div_sq`,
  `monotoneOn_mul_log_div_sq_Icc_rpow_one_third`, `sq_sum_sqrt_coprimeQuotient_le`,
  `prod_coprimeQuotient_le_div_sq_pow`, `log_prod_coprimeQuotient_pow_three_le`,
  `eventually_log_prod_coprimeQuotient_le`, `eventually_log_prod_coprimeQuotient_pow_three_le`.
- Splitting $w_1, \dots, w_k$ at $n^{1/3}$, bounding $\log \mathrm{lcm}(w_1, \dots, w_k)$, and
  deducing $\log^3 \tilde{g}(n) \preccurlyeq \frac{1}{4} n \log^2 n$ (`main.tex`, lines 240--271):
  `dvd_lcmUpto_lcm_sharedFactor_small`, `mul_rpow_one_third_sq_log_le_of_isLandauOkhotinTuple`,
  `log_lcm_sharedFactor_large_le_card_mul_log`, `eventually_log_lcm_sharedFactor_le`,
  `asymptoticallyLE_log_landauOkhotin`, `asymptoticallyLE_log_pow_three_landauOkhotin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07362

open Asymptotics Filter
open scoped Topology

/-! ### Monotonicity of $x \mapsto x \log(y / x^2)$ and $x \mapsto x \log(y / x)$ -/

private lemma hasDerivAt_mul_log_div_sq {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log (y / t ^ 2)) (Real.log y - 2 * Real.log x - 2) x := by
  have heq : (fun t : ℝ ↦ t * Real.log (y / t ^ 2)) =ᶠ[nhds x]
      fun t : ℝ ↦ t * (Real.log y - 2 * Real.log t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    rw [Real.log_div hy.ne' (pow_ne_zero 2 ht0), Real.log_pow]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log y - 2 * Real.log t) (0 - 2 * x⁻¹) x :=
    (hasDerivAt_const x (Real.log y)).sub ((Real.hasDerivAt_log hx.ne').const_mul 2)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * (Real.log y - 2 * Real.log t))
      (1 * (Real.log y - 2 * Real.log x) + x * (0 - 2 * x⁻¹)) x :=
    (hasDerivAt_id x).mul hd1
  refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- For $y > 0$, the function $x \mapsto x \log(y / x^2)$ is monotone increasing on
$(0, \sqrt{y} / e]$. -/
theorem monotoneOn_mul_log_div_sq {y : ℝ} (hy : 0 < y) :
    MonotoneOn (fun x : ℝ ↦ x * Real.log (y / x ^ 2))
      (Set.Ioc 0 (Real.sqrt y / Real.exp 1)) := by
  have hconv : Convex ℝ (Set.Ioc 0 (Real.sqrt y / Real.exp 1)) := convex_Ioc _ _
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log (y / x ^ 2))
      (Set.Ioc 0 (Real.sqrt y / Real.exp 1)) :=
    fun x hx ↦ (hasDerivAt_mul_log_div_sq hy hx.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x * Real.log (y / x ^ 2))
      (interior (Set.Ioc 0 (Real.sqrt y / Real.exp 1))) := by
    intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_mul_log_div_sq hy hx.1).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg hconv hcont hdiff ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_mul_log_div_sq hy hx.1).deriv]
  have hx_le : x ≤ Real.sqrt y / Real.exp 1 := hx.2.le
  have hlog_le : Real.log x ≤ Real.log (Real.sqrt y / Real.exp 1) :=
    Real.log_le_log hx.1 hx_le
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rw [Real.log_div hsqrt_pos.ne' (Real.exp_pos 1).ne', Real.log_sqrt hy.le, Real.log_exp] at hlog_le
  linarith

/-- Whenever $e^6 \le y$, the function $x \mapsto x \log(y / x^2)$ is monotone increasing on
$[1, y^{1 / 3}]$. -/
theorem monotoneOn_mul_log_div_sq_Icc_rpow_one_third {y : ℝ} (hy : Real.exp 6 ≤ y) :
    MonotoneOn (fun x : ℝ ↦ x * Real.log (y / x ^ 2)) (Set.Icc 1 (y ^ (1 / 3 : ℝ))) := by
  have hy_pos : 0 < y := (Real.exp_pos 6).trans_le hy
  refine (monotoneOn_mul_log_div_sq hy_pos).mono ?_
  intro x hx
  refine ⟨zero_lt_one.trans_le hx.1, hx.2.trans ?_⟩
  rw [le_div_iff₀ (Real.exp_pos 1), Real.sqrt_eq_rpow]
  have hexp1 : Real.exp 1 = (Real.exp 6) ^ (1 / 6 : ℝ) := by
    rw [← Real.exp_mul]; norm_num
  have hle_exp : Real.exp 1 ≤ y ^ (1 / 6 : ℝ) := by
    rw [hexp1]
    exact Real.rpow_le_rpow (Real.exp_pos 6).le hy (by norm_num)
  calc
    y ^ (1 / 3 : ℝ) * Real.exp 1 ≤ y ^ (1 / 3 : ℝ) * y ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left hle_exp (Real.rpow_nonneg hy_pos.le _)
    _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num

private lemma hasDerivAt_mul_log_div {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log (y / t)) (Real.log y - Real.log x - 1) x := by
  have heq : (fun t : ℝ ↦ t * Real.log (y / t)) =ᶠ[nhds x]
      fun t : ℝ ↦ t * (Real.log y - Real.log t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Real.log_div hy.ne' ht.ne']
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log y - Real.log t) (0 - x⁻¹) x :=
    (hasDerivAt_const x (Real.log y)).sub (Real.hasDerivAt_log hx.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * (Real.log y - Real.log t))
      (1 * (Real.log y - Real.log x) + x * (0 - x⁻¹)) x :=
    (hasDerivAt_id x).mul hd1
  refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- For $y > 0$, the function $x \mapsto x \log(y / x)$ is monotone increasing on $(0, y / e]$. -/
theorem monotoneOn_mul_log_div {y : ℝ} (hy : 0 < y) :
    MonotoneOn (fun x : ℝ ↦ x * Real.log (y / x)) (Set.Ioc 0 (y / Real.exp 1)) := by
  have hconv : Convex ℝ (Set.Ioc 0 (y / Real.exp 1)) := convex_Ioc _ _
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log (y / x)) (Set.Ioc 0 (y / Real.exp 1)) :=
    fun x hx ↦ (hasDerivAt_mul_log_div hy hx.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x * Real.log (y / x))
      (interior (Set.Ioc 0 (y / Real.exp 1))) := by
    intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_mul_log_div hy hx.1).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg hconv hcont hdiff ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_mul_log_div hy hx.1).deriv]
  have hlog_le : Real.log x ≤ Real.log (y / Real.exp 1) := Real.log_le_log hx.1 hx.2.le
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_le
  linarith

/-! ### Pointwise Cauchy--Schwarz and AM--GM bounds on $q_1 \cdots q_k$ -/

/-- For any admissible Landau--Okhotin tuple $\pi$ for `n`, Cauchy--Schwarz combined with the
density bound $\sum_{i=1}^k 1 / w_i \le 1$ gives $(\sum_{i=1}^k \sqrt{q_i})^2 \le n$. -/
theorem sq_sum_sqrt_coprimeQuotient_le {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) :
    (∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ)) ^ 2 ≤ (n : ℝ) := by
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  have hπ_sum : ∑ i, π i ≤ n := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).2
  let a : Fin k → ℝ := fun i ↦ Real.sqrt (π i : ℝ)
  let b : Fin k → ℝ := fun i ↦ 1 / Real.sqrt (sharedFactor π i : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hlhs : ∑ i : Fin k, a i * b i = ∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]
    have hmul : (π i : ℝ) = (coprimeQuotient π i : ℝ) * (sharedFactor π i : ℝ) := by
      exact_mod_cast (coprimeQuotient_mul_sharedFactor hπ_pos i).symm
    have hw_pos : 0 < Real.sqrt (sharedFactor π i : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (sharedFactor_pos hπ_pos i))
    rw [hmul, Real.sqrt_mul (by positivity)]
    field_simp
  have ha_sq : ∑ i : Fin k, a i ^ 2 = ∑ i : Fin k, (π i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (by positivity)
  have hb_sq : ∑ i : Fin k, b i ^ 2 = ∑ i : Fin k, (1 : ℝ) / (sharedFactor π i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hlhs, ha_sq, hb_sq] at hcs
  have hsum_le : ∑ i : Fin k, (π i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hπ_sum
  have hw_le : ∑ i : Fin k, (1 : ℝ) / (sharedFactor π i : ℝ) ≤ 1 := sum_inv_sharedFactor_le_one h
  calc
    (∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ)) ^ 2 ≤
        (∑ i : Fin k, (π i : ℝ)) * (∑ i : Fin k, (1 : ℝ) / (sharedFactor π i : ℝ)) := hcs
    _ ≤ (n : ℝ) * 1 := mul_le_mul hsum_le hw_le
        (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
    _ = (n : ℝ) := mul_one _

/-- For any admissible Landau--Okhotin tuple $\pi$ for `n` of positive length $k \ge 1$, the
product of its coprime quotients satisfies $\prod_{i=1}^k q_i \le (n / k^2)^k$. -/
theorem prod_coprimeQuotient_le_div_sq_pow {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) (hk : 1 ≤ k) :
    ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) ≤ ((n : ℝ) / (k : ℝ) ^ 2) ^ k := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  let w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / (k : ℝ)
  let z : Fin k → ℝ := fun i ↦ Real.sqrt (coprimeQuotient π i : ℝ)
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin k)), w i = 1 := by
    simp [w, hk_pos.ne']
  have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ z i := fun i _ ↦ Real.sqrt_nonneg _
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  have hprod_nn : 0 ≤ ∏ i : Fin k, z i ^ w i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hpow2k := pow_le_pow_left₀ hprod_nn hamgm (2 * k)
  have hlhs : (∏ i : Fin k, z i ^ w i) ^ (2 * k) =
      ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) := by
    rw [← Finset.prod_pow, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [z, w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
    have hexp : (1 : ℝ) / (k : ℝ) * ((2 * k : ℕ) : ℝ) = (2 : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_two, Real.sq_sqrt (by positivity)]
  have hrhs_sum : ∑ i : Fin k, w i * z i =
      (∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ)) / (k : ℝ) := by
    rw [← Finset.mul_sum]
    dsimp only [w, z]
    ring
  rw [hlhs, hrhs_sum] at hpow2k
  have hsq_sum := sq_sum_sqrt_coprimeQuotient_le h
  have hsq_div : ((∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ)) / (k : ℝ)) ^ 2 ≤
      (n : ℝ) / (k : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hsq_sum (by positivity)
  calc
    ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) ≤
        (((∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ)) / (k : ℝ)) ^ 2) ^ k := by
      simpa [pow_mul] using hpow2k
    _ ≤ ((n : ℝ) / (k : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hsq_div k

/-- For any admissible Landau--Okhotin tuple $\pi$ for `n` with $k \ge 1$, one has $k^2 \le n$
and $\log(q_1 \cdots q_k) \le k \log(n / k^2)$. -/
theorem log_prod_coprimeQuotient_le {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) (hk : 1 ≤ k) :
    Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) ≤
      (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ) ^ 2) := by
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  have hprod_pos : 0 < ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦ coprimeQuotient_pos hπ_pos i
  have hk_le_sum : (k : ℝ) ≤ ∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ) := by
    calc
      (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast coprimeQuotient_pos hπ_pos i)
  have hk_sq_le_n : (k : ℝ) ^ 2 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hk_le_sum 2).trans (sq_sum_sqrt_coprimeQuotient_le h)
  have hdiv_ge_one : 1 ≤ (n : ℝ) / (k : ℝ) ^ 2 := by
    have hk_sq_pos : 0 < (k : ℝ) ^ 2 := by positivity
    exact (one_le_div hk_sq_pos).mpr hk_sq_le_n
  have hlog := Real.log_le_log hprod_pos (prod_coprimeQuotient_le_div_sq_pow h hk)
  rwa [Real.log_pow] at hlog

/-- For any admissible Landau--Okhotin tuple $\pi$ for `n`,
$(\log(q_1 \cdots q_k))^3 \le k^3 (\log(n / k^2))^3$. -/
theorem log_prod_coprimeQuotient_pow_three_le {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) :
    (Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ)) ^ 3 ≤
      (k : ℝ) ^ 3 * (Real.log ((n : ℝ) / (k : ℝ) ^ 2)) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
    have hprod_ge_one : (1 : ℝ) ≤ ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) := by
      exact_mod_cast Finset.one_le_prod fun i _ ↦ coprimeQuotient_pos hπ_pos i
    have hlog_nn : 0 ≤ Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) :=
      Real.log_nonneg hprod_ge_one
    have hpow := pow_le_pow_left₀ hlog_nn (log_prod_coprimeQuotient_le h hk) 3
    rwa [mul_pow] at hpow

/-! ### Uniform asymptotic bound on $\log(q_1 \cdots q_k)$ across reduced tuples -/

private lemma isLittleO_log_rpow_mul_log_rpow :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
  have h1 : (fun x : ℝ ↦ (Real.log x) ^ (1 / 3 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 / 3 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) (by norm_num)
  have h2 := (h1.comp_tendsto tendsto_natCast_atTop_atTop).mul_isBigO
    (isBigO_refl (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) atTop)
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_add hlog]
  norm_num

/-- Uniformly over all reduced admissible Landau--Okhotin tuples $\pi : \mathrm{Fin}\ k \to
\mathbb{N}$ for `n` (satisfying $1 < q_i$ for every $i$), one has eventually
$\log(q_1 \cdots q_k) \le ((1 / 4)^{1 / 3} + \varepsilon) n^{1 / 3} (\log n)^{2 / 3}$. -/
theorem eventually_log_prod_coprimeQuotient_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (π : Fin k → ℕ),
      IsLandauOkhotinTuple n π → (∀ i, 1 < coprimeQuotient π i) →
        Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) ≤
          ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε) * (n : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  let Cδ : ℝ := 27 / (4 * (1 - δ) ^ 3)
  have hCδ_gt6 : 6 < Cδ := by
    have hcube : (1 - δ) ^ 3 ≤ 1 := pow_le_one₀ h1δ_pos.le (by linarith)
    have hcube_pos : 0 < (1 - δ) ^ 3 := pow_pos h1δ_pos 3
    rw [show Cδ = 27 / (4 * (1 - δ) ^ 3) from rfl, lt_div_iff₀ (by positivity)]
    linarith
  have hCδ_pos : 0 < Cδ := by linarith
  have hlogCδ_pos : 0 < Real.log Cδ := Real.log_pos (by linarith)
  have hprim := tendsto_sum_sqrt_nthPrimeOne_div.eventually
    (Ioi_mem_nhds (by linarith : 1 - δ < 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hprim
  let K₀ : ℕ := max N₀ 2
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have hsmall_o : ((fun n : ℕ ↦ (K₀ : ℝ) * Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) :=
    isLittleO_log_rpow_mul_log_rpow.const_mul_left (K₀ : ℝ)
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hreal : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
      have hlo : Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
        isLittleO_log_rpow_atTop (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hlo.bound zero_lt_one, eventually_ge_atTop (3 : ℝ)] with x hx hx3
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [one_mul, Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hx
      rw [le_div_iff₀ hlog_pos]
      calc
        x ^ (1 / 2 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
    exact hreal.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max Cδ 6),
    hdiv_atTop.eventually_ge_atTop 1,
    hloglog.eventually (Iio_mem_nhds (half_pos hδ_pos)),
    hsmall_o.bound hε] with n _ hlogn_big hn_div_ge1 hll hK₀_bound k π hπ hq
  have hlogn_ge6 : 6 ≤ Real.log (n : ℝ) := (le_max_right Cδ 6).trans hlogn_big
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hn0
    have hn_eq0 : n = 0 := by exact_mod_cast le_antisymm hn0 (Nat.cast_nonneg n)
    subst hn_eq0
    simp at hlogn_pos
  have hrhs_nn : 0 ≤ ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε) * (n : ℝ) ^ (1 / 3 : ℝ) *
      (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using hrhs_nn
  · rcases le_or_gt k K₀ with hk_le | hk_gt
    · have h1 := log_prod_coprimeQuotient_le hπ hk1
      have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp hπ).1).1
      have hk_le_sum : (k : ℝ) ≤ ∑ i : Fin k, Real.sqrt (coprimeQuotient π i : ℝ) :=
        (show (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) by simp).trans_le
          (Finset.sum_le_sum fun i _ ↦ Real.sqrt_one ▸
            Real.sqrt_le_sqrt (by exact_mod_cast coprimeQuotient_pos hπ_pos i))
      have hk_sq_le_n : (k : ℝ) ^ 2 ≤ (n : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hk_le_sum 2).trans (sq_sum_sqrt_coprimeQuotient_le hπ)
      have hlog_le : Real.log ((n : ℝ) / (k : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (div_pos hn_pos (by positivity))
          (div_le_self hn_pos.le (by exact_mod_cast Nat.one_le_pow 2 k hk1))
      have h2 : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ) ^ 2) ≤ (K₀ : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul (by exact_mod_cast hk_le) hlog_le
          (Real.log_nonneg ((one_le_div (by positivity)).mpr hk_sq_le_n)) (by positivity)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hK₀_bound
      linarith [h1.trans h2, show 0 ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
          (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) by positivity]
    · have hk2 : 2 ≤ k := (le_max_right N₀ 2).trans hk_gt.le
      have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp hπ).1).1
      have hsum_ge_primes :=
        sum_sqrt_nthPrimeOne_le_of_pairwise_coprime hq (pairwise_coprime_coprimeQuotient hπ_pos)
      have hprim_k := hN₀ k ((le_max_left N₀ 2).trans hk_gt.le)
      rw [lt_div_iff₀ (mul_pos (by positivity)
        (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hk2)) _))] at hprim_k
      have hsq_k : (1 - δ) ^ 2 * (4 / 9 : ℝ) * (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ (n : ℝ) := by
        have hsq := (pow_le_pow_left₀ (by positivity) (hprim_k.le.trans hsum_ge_primes) 2).trans
          (sq_sum_sqrt_coprimeQuotient_le hπ)
        have hr1 : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
        have hr2 : ((Real.log (k : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = Real.log (k : ℝ) := by
          rw [← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (Real.log_pos (by exact_mod_cast hk2)).le]; norm_num
        rwa [show ((1 - δ) * ((2 / 3 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) *
            (Real.log (k : ℝ)) ^ (1 / 2 : ℝ))) ^ 2 =
            (1 - δ) ^ 2 * (4 / 9 : ℝ) * ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 *
              ((Real.log (k : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 by ring, hr1, hr2] at hsq
      let B : ℝ := (Cδ * ((n : ℝ) / Real.log (n : ℝ))) ^ (1 / 3 : ℝ)
      have hbase_ge1 : 1 ≤ Cδ * ((n : ℝ) / Real.log (n : ℝ)) := by nlinarith [hn_div_ge1, hCδ_gt6]
      have hbase_pos : 0 < Cδ * ((n : ℝ) / Real.log (n : ℝ)) := zero_lt_one.trans_le hbase_ge1
      have hB_ge1 : 1 ≤ B := by
        simpa [B] using Real.rpow_le_rpow zero_le_one hbase_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
      have hB_cube : B ^ 3 = Cδ * ((n : ℝ) / Real.log (n : ℝ)) := by
        dsimp only [B]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]; norm_num
      have hB_le_n13 : B ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have hC_le_log : Cδ ≤ Real.log (n : ℝ) := (le_max_left Cδ 6).trans hlogn_big
        refine Real.rpow_le_rpow hbase_pos.le ?_ (by norm_num)
        rw [mul_div_assoc', div_le_iff₀ hlogn_pos]; nlinarith
      have h3logB : 3 * Real.log B =
          Real.log Cδ + Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
        have h1 : Real.log (B ^ 3) = 3 * Real.log B := by rw [Real.log_pow]; ring
        rw [← h1, hB_cube, Real.log_mul hCδ_pos.ne' (div_pos hn_pos hlogn_pos).ne',
          Real.log_div hn_pos.ne' hlogn_pos.ne']; ring
      have hll_le : Real.log (Real.log (n : ℝ)) < (δ / 2) * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlogn_pos).mp hll
      have hk_le_B : (k : ℝ) ≤ B := by
        by_contra! hgt_B
        have hlogB_lt : 3 * Real.log B < 3 * Real.log (k : ℝ) :=
          mul_lt_mul_of_pos_left (Real.log_lt_log hB_pos hgt_B) (by norm_num)
        have hlogk_gt : (1 - δ) * (1 / 3 : ℝ) * Real.log (n : ℝ) < Real.log (k : ℝ) := by
          linarith [h3logB, hlogCδ_pos, hll_le,
            mul_lt_mul_of_pos_right (half_lt_self hδ_pos) hlogn_pos]
        have hk3_gt : Cδ * ((n : ℝ) / Real.log (n : ℝ)) < (k : ℝ) ^ 3 :=
          hB_cube ▸ pow_lt_pow_left₀ hgt_B hB_pos.le (by decide)
        have hprod_gt := mul_lt_mul'' hk3_gt hlogk_gt hbase_pos.le (by positivity)
        have hlhs_simp :
            (Cδ * ((n : ℝ) / Real.log (n : ℝ))) * ((1 - δ) * (1 / 3 : ℝ) * Real.log (n : ℝ)) =
              (9 / (4 * (1 - δ) ^ 2)) * (n : ℝ) := by
          dsimp only [Cδ]
          have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; have h2 : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
          field_simp; ring
        rw [hlhs_simp] at hprod_gt
        have hmul := mul_lt_mul_of_pos_left hprod_gt (by positivity : 0 < (1 - δ) ^ 2 * (4 / 9))
        have hcancel :
            ((1 - δ) ^ 2 * (4 / 9 : ℝ)) * ((9 / (4 * (1 - δ) ^ 2)) * (n : ℝ)) = (n : ℝ) := by
          have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; field_simp
        linarith
      have hmono := monotoneOn_mul_log_div_sq_Icc_rpow_one_third
        ((Real.le_log_iff_exp_le hn_pos).mp hlogn_ge6)
        ⟨by exact_mod_cast hk1, hk_le_B.trans hB_le_n13⟩ ⟨hB_ge1, hB_le_n13⟩ hk_le_B
      have hlog_nB2 : Real.log ((n : ℝ) / B ^ 2) ≤ (1 / 3 : ℝ) * (1 + δ) * Real.log (n : ℝ) := by
        rw [Real.log_div hn_pos.ne' (pow_ne_zero 2 hB_pos.ne'), Real.log_pow]
        linarith [h3logB, hlogCδ_pos, hll_le,
          show (δ / 2) * Real.log (n : ℝ) < (3 / 4 : ℝ) * δ * Real.log (n : ℝ) by
            nlinarith [hδ_pos, hlogn_pos]]
      have hB_eq : B = 3 * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) / (1 - δ) *
          ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) := by
        dsimp only [B, Cδ]
        have hc_eq : (27 / (4 * (1 - δ) ^ 3)) ^ (1 / 3 : ℝ) =
            3 * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) / (1 - δ) := by
          have hrew : 27 / (4 * (1 - δ) ^ 3) = (3 / (1 - δ)) ^ 3 * (1 / 4 : ℝ) := by
            have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; field_simp; ring
          rw [hrew, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (3 / (1 - δ)) 3, ← Real.rpow_mul (by positivity)]
          norm_num; ring
        rw [Real.mul_rpow hCδ_pos.le (div_pos hn_pos hlogn_pos).le, hc_eq,
          Real.div_rpow hn_pos.le hlogn_pos.le]
      have hlog_div_rpow :
          Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) =
            (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (Real.log (n : ℝ))]; rw [← Real.rpow_sub hlogn_pos]; norm_num
      have hB_prod_le : B * Real.log ((n : ℝ) / B ^ 2) ≤
          ((1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) *
            (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
        calc
          B * Real.log ((n : ℝ) / B ^ 2) ≤
              B * ((1 / 3 : ℝ) * (1 + δ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_nB2 hB_pos.le
          _ = ((1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) *
                (Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 3 : ℝ)) := by rw [hB_eq]; ring
          _ = ((1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) *
                (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by rw [hlog_div_rpow]
      have hcoef_le : (1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) ≤
          (1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε := by
        have hc_le1 : (1 / 4 : ℝ) ^ (1 / 3 : ℝ) ≤ 1 :=
          Real.rpow_le_one (by positivity) (by norm_num) (by norm_num)
        have hfrac : (1 + δ) / (1 - δ) ≤ 1 + ε := by
          rw [div_le_iff₀ h1δ_pos]
          have hδ_ε : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
          linarith [mul_nonneg hε.le (by linarith [hδ_le] : 0 ≤ 1 / 4 - δ)]
        calc
          (1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) ≤
              (1 + ε) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg (by norm_num) _)
          _ = (1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := by ring
          _ ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε * 1 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hc_le1 hε.le) _
          _ = (1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε := by ring
      calc
        Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) ≤
            (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ) ^ 2) := log_prod_coprimeQuotient_le hπ hk1
        _ ≤ B * Real.log ((n : ℝ) / B ^ 2) := hmono
        _ ≤ ((1 + δ) / (1 - δ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) *
              (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := hB_prod_le
        _ ≤ ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε) * (n : ℝ) ^ (1 / 3 : ℝ) *
              (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hn_pos.le _))
            (Real.rpow_nonneg hlogn_pos.le _)

/-- Cubed uniform asymptotic bound on $\log(q_1 \cdots q_k)$ across all reduced admissible
Landau--Okhotin tuples: eventually $(\log(q_1 \cdots q_k))^3 \le (1 / 4 + \varepsilon) n \log^2 n$.
-/
theorem eventually_log_prod_coprimeQuotient_pow_three_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (π : Fin k → ℕ),
      IsLandauOkhotinTuple n π → (∀ i, 1 < coprimeQuotient π i) →
        (Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ)) ^ 3 ≤
          (1 / 4 + ε) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  let c : ℝ := (1 / 4 : ℝ) ^ (1 / 3 : ℝ)
  have hc_cube : c ^ 3 = 1 / 4 := by
    dsimp only [c]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 3) c := (continuous_pow 3).continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let η' : ℝ := η / 2
  have hη'_pos : 0 < η' := half_pos hη_pos
  have hcube_lt : (c + η') ^ 3 < 1 / 4 + ε := by
    have hd : dist (c + η') c < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη'_pos]
      exact half_lt_self hη_pos
    have hlt := hη hd
    rw [hc_cube, Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  filter_upwards [eventually_log_prod_coprimeQuotient_le hη'_pos, eventually_ge_atTop 2] with
    n hn hn2 k π hπ hq
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp hπ).1).1
  have hlog_nn : 0 ≤ Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Finset.one_le_prod fun i _ ↦ coprimeQuotient_pos hπ_pos i)
  have hpow := pow_le_pow_left₀ hlog_nn (hn k π hπ hq) 3
  have hn_nn : 0 ≤ (n : ℝ) := by positivity
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn2)).le
  have hr1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_nn]; norm_num
  have hr2 : ((Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlogn_nn]
    norm_num
  calc
    (Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ)) ^ 3 ≤
        ((c + η') * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := hpow
    _ = (c + η') ^ 3 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 *
          ((Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := by ring
    _ = (c + η') ^ 3 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hr1, hr2]
    _ ≤ (1 / 4 + ε) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by gcongr

/-! ### Threshold splitting of $w_1, \dots, w_k$ at $n^{1 / 3}$ and Landau--Okhotin upper bound -/

/-- The least common multiple of shared factors $w_i \le n^{1 / 3}$ divides
`Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊`. -/
theorem dvd_lcmUpto_lcm_sharedFactor_small {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) :
    ((Finset.univ.filter fun i : Fin k ↦ (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)).lcm
        (sharedFactor π) : ℕ) ∣
      Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  refine Finset.lcm_dvd fun i hi ↦ ?_
  have hle : (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := (Finset.mem_filter.mp hi).2
  exact Nat.dvd_lcmUpto (sharedFactor_pos hπ_pos i) (Nat.le_floor hle)

/-- Logarithmic upper bound on the least common multiple of small shared factors $w_i \le n^{1 / 3}$
by $\log \mathrm{lcm}(1, \dots, \lfloor n^{1 / 3} \rfloor_+)$. -/
theorem log_lcm_sharedFactor_small_le {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) :
    Real.log (((Finset.univ.filter fun i : Fin k ↦
          (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)).lcm (sharedFactor π) : ℕ) : ℝ) ≤
      Real.log (Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  have hlcm_pos : 0 < (Finset.univ.filter fun i : Fin k ↦
      (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)).lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hu_pos : 0 < Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)
  have hle : (Finset.univ.filter fun i : Fin k ↦
      (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)).lcm (sharedFactor π) ≤
      Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.le_of_dvd hu_pos (dvd_lcmUpto_lcm_sharedFactor_small h)
  exact Real.log_le_log (Nat.cast_pos.mpr hlcm_pos) (Nat.cast_le.mpr hle)

/-- For any reduced admissible Landau--Okhotin tuple $\pi$ for `n`, if $S_{\mathrm{large}}$ is the
set of indices with $w_i > n^{1 / 3}$ of cardinality $l$, then
$n^{1 / 3} \sum_{j=1}^l p_j \le n$. -/
theorem rpow_one_third_mul_sum_nthPrimeOne_le {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) (hq : ∀ i, 1 < coprimeQuotient π i) :
    (n : ℝ) ^ (1 / 3 : ℝ) *
        (∑ j ∈ Finset.Icc 1
            (Finset.univ.filter fun i : Fin k ↦
              (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card,
          (Nat.nthPrimeOne j : ℝ)) ≤
      (n : ℝ) := by
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  have hπ_sum : ∑ i, π i ≤ n := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).2
  let S : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)
  let l : ℕ := S.card
  let e : S ≃ Fin l := S.equivFin
  let qS : Fin l → ℕ := fun j ↦ coprimeQuotient π (e.symm j).val
  have hqS_gt1 : ∀ j : Fin l, 1 < qS j := fun j ↦ hq (e.symm j).val
  have hqS_cop : Pairwise (Function.onFun Nat.Coprime qS) := by
    intro j₁ j₂ hj
    have hne : (e.symm j₁).val ≠ (e.symm j₂).val :=
      Subtype.val_injective.ne (e.symm.injective.ne hj)
    exact pairwise_coprime_coprimeQuotient hπ_pos hne
  have hsum_primes : ∑ j ∈ Finset.Icc 1 l, (Nat.nthPrimeOne j : ℝ) ≤ ∑ j : Fin l, (qS j : ℝ) := by
    exact_mod_cast sum_nthPrimeOne_le_of_pairwise_coprime hqS_gt1 hqS_cop
  have hsum_qS : ∑ j : Fin l, (qS j : ℝ) = ∑ i ∈ S, (coprimeQuotient π i : ℝ) := by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e.symm (fun j ↦ (qS j : ℝ))
      (fun x ↦ (coprimeQuotient π x.val : ℝ)) fun _ ↦ rfl
  have hmul_le : (n : ℝ) ^ (1 / 3 : ℝ) * ∑ i ∈ S, (coprimeQuotient π i : ℝ) ≤
      ∑ i ∈ S, (π i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hw_gt : (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ) := (Finset.mem_filter.mp hi).2
    have hpi_eq : (π i : ℝ) = (coprimeQuotient π i : ℝ) * (sharedFactor π i : ℝ) := by
      exact_mod_cast (coprimeQuotient_mul_sharedFactor hπ_pos i).symm
    rw [hpi_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hw_gt.le (Nat.cast_nonneg _)
  have hS_le_n : ∑ i ∈ S, (π i : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.sum_le_univ_sum_of_nonneg fun i ↦ Nat.zero_le (π i)).trans hπ_sum
  calc
    (n : ℝ) ^ (1 / 3 : ℝ) * (∑ j ∈ Finset.Icc 1 l, (Nat.nthPrimeOne j : ℝ)) ≤
        (n : ℝ) ^ (1 / 3 : ℝ) * ∑ j : Fin l, (qS j : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_primes (by positivity)
    _ = (n : ℝ) ^ (1 / 3 : ℝ) * ∑ i ∈ S, (coprimeQuotient π i : ℝ) := by rw [hsum_qS]
    _ ≤ ∑ i ∈ S, (π i : ℝ) := hmul_le
    _ ≤ (n : ℝ) := hS_le_n

/-- Universal constant bound $c_0 n^{1 / 3} l^2 \log l \le n$ on the number $l$ of large shared
factors $w_i > n^{1 / 3}$ in any reduced admissible Landau--Okhotin tuple. -/
theorem mul_rpow_one_third_sq_log_le_of_isLandauOkhotinTuple :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ⦃n k : ℕ⦄ ⦃π : Fin k → ℕ⦄,
      IsLandauOkhotinTuple n π → (∀ i, 1 < coprimeQuotient π i) →
        c₀ * (n : ℝ) ^ (1 / 3 : ℝ) *
            ((Finset.univ.filter fun i : Fin k ↦
              (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card : ℝ) ^ 2 *
            Real.log ((Finset.univ.filter fun i : Fin k ↦
              (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card : ℝ) ≤
          (n : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_mul_sq_log_le_sum_nthPrimeOne
  refine ⟨c₀, hc₀_pos, fun {n k π} h hq ↦ ?_⟩
  have h1 := rpow_one_third_mul_sum_nthPrimeOne_le h hq
  generalize (Finset.univ.filter fun i : Fin k ↦
    (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card = l at h1 ⊢
  calc
    c₀ * (n : ℝ) ^ (1 / 3 : ℝ) * (l : ℝ) ^ 2 * Real.log (l : ℝ) =
        (n : ℝ) ^ (1 / 3 : ℝ) * (c₀ * (l : ℝ) ^ 2 * Real.log (l : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * ∑ j ∈ Finset.Icc 1 l, (Nat.nthPrimeOne j : ℝ) :=
      mul_le_mul_of_nonneg_left (hc₀ l) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ (n : ℝ) := h1

/-- For $n \ge 1$ and any admissible Landau--Okhotin tuple $\pi$, the least common multiple over
any subset $S$ of indices satisfies $\log \mathrm{lcm}_{i \in S} w_i \le |S| \log n$. -/
theorem log_lcm_sharedFactor_subset_le_card_mul_log {n k : ℕ} {π : Fin k → ℕ}
    (hn : 1 ≤ n) (h : IsLandauOkhotinTuple n π) (S : Finset (Fin k)) :
    Real.log ((S.lcm (sharedFactor π) : ℕ) : ℝ) ≤ (S.card : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).1
  have hπ_sum : ∑ i, π i ≤ n := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp h).1).2
  have hlcm_dvd_prod : S.lcm (sharedFactor π) ∣ ∏ i ∈ S, sharedFactor π i :=
    Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem (sharedFactor π) hi
  have hprod_pos : 0 < ∏ i ∈ S, sharedFactor π i :=
    Finset.prod_pos fun i _ ↦ sharedFactor_pos hπ_pos i
  have hlcm_pos : 0 < S.lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hprod_le_pow : ∏ i ∈ S, sharedFactor π i ≤ n ^ S.card := by
    rw [← Finset.prod_const n]
    exact Finset.prod_le_prod fun i _ ↦ (sharedFactor_le_self hπ_pos i).trans
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (π j)) (Finset.mem_univ i)).trans hπ_sum)
  have hlcm_le : S.lcm (sharedFactor π) ≤ n ^ S.card :=
    (Nat.le_of_dvd hprod_pos hlcm_dvd_prod).trans hprod_le_pow
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hlcm_pos) (Nat.cast_le.mpr hlcm_le)
  rwa [Nat.cast_pow, ← Real.rpow_natCast, Real.log_rpow hn_pos] at hlog

/-- Specialization to the subset of large shared factors $w_i > n^{1 / 3}$: for $n \ge 1$,
$\log \mathrm{lcm}_{w_i > n^{1 / 3}} w_i \le l \log n$. -/
theorem log_lcm_sharedFactor_large_le_card_mul_log {n k : ℕ} {π : Fin k → ℕ}
    (hn : 1 ≤ n) (h : IsLandauOkhotinTuple n π) :
    Real.log (((Finset.univ.filter fun i : Fin k ↦
          (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).lcm (sharedFactor π) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun i : Fin k ↦
          (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card : ℝ) * Real.log (n : ℝ) :=
  log_lcm_sharedFactor_subset_le_card_mul_log hn h _

/-- Uniform $O(n^{1 / 3} (\log n)^{1 / 2})$ upper bound on the least common multiple of large
shared factors $w_i > n^{1 / 3}$ across all reduced admissible Landau--Okhotin tuples. -/
theorem exists_const_log_lcm_sharedFactor_large_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n k : ℕ⦄ ⦃π : Fin k → ℕ⦄,
      1 ≤ n → IsLandauOkhotinTuple n π → (∀ i, 1 < coprimeQuotient π i) →
        Real.log (((Finset.univ.filter fun i : Fin k ↦
              (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).lcm (sharedFactor π) : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := mul_rpow_one_third_sq_log_le_of_isLandauOkhotinTuple
  let C : ℝ := max (Real.sqrt 6) (2 / Real.sqrt c₀)
  have hC_pos : 0 < C := (Real.sqrt_pos.mpr (by norm_num)).trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n k π} hn1 hπ hq ↦ ?_⟩
  have hlog_lcm_le := log_lcm_sharedFactor_large_le_card_mul_log hn1 hπ
  have hc₀_bound := hc₀ hπ hq
  generalize (Finset.univ.filter fun i : Fin k ↦
    (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).card = l at hlog_lcm_le hc₀_bound
  generalize ((Finset.univ.filter fun i : Fin k ↦
    (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)).lcm (sharedFactor π) : ℕ) = M at hlog_lcm_le ⊢
  rcases eq_or_lt_of_le hn1 with rfl | hn2_lt
  · exact hlog_lcm_le.trans (by simp)
  · have hn2 : 2 ≤ n := hn2_lt
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    rcases le_or_gt (l : ℝ) ((n : ℝ) ^ (1 / 4 : ℝ)) with hl_le | hl_gt
    · have hlog_le_rpow : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
        rw [Real.log_rpow hn_pos] at h1; linarith
      have hsqrt_log :
          (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt 6 * (n : ℝ) ^ (1 / 12 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine (Real.sqrt_le_sqrt hlog_le_rpow).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
        norm_num
      calc
        Real.log (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
          hlog_lcm_le.trans (mul_le_mul_of_nonneg_right hl_le hlogn_pos.le)
        _ = (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) *
              (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
          congr 1; rw [← Real.rpow_add hlogn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.sqrt 6 * (n : ℝ) ^ (1 / 12 : ℝ)) *
              (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
        _ = Real.sqrt 6 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) *
              (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by ring
        _ = Real.sqrt 6 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
          congr 2; rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
            (Real.rpow_nonneg hlogn_pos.le _)
    · have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hlogl_gt : (1 / 4 : ℝ) * Real.log (n : ℝ) < Real.log (l : ℝ) := by
        have hlt := Real.log_lt_log hn14_pos hl_gt
        rwa [Real.log_rpow hn_pos] at hlt
      have hn_split : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hl_sq_bound :
          c₀ * (l : ℝ) ^ 2 * ((1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have hn13_pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        refine le_of_mul_le_mul_left ?_ hn13_pos
        calc
          (n : ℝ) ^ (1 / 3 : ℝ) * (c₀ * (l : ℝ) ^ 2 * ((1 / 4 : ℝ) * Real.log (n : ℝ))) ≤
              (n : ℝ) ^ (1 / 3 : ℝ) * (c₀ * (l : ℝ) ^ 2 * Real.log (l : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlogl_gt.le (by positivity)) hn13_pos.le
          _ = c₀ * (n : ℝ) ^ (1 / 3 : ℝ) * (l : ℝ) ^ 2 * Real.log (l : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := hn_split ▸ hc₀_bound
      have hsq_le :
          ((l : ℝ) * Real.log (n : ℝ)) ^ 2 ≤
            ((2 / Real.sqrt c₀) * (n : ℝ) ^ (1 / 3 : ℝ) *
              (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hl_sq_bound
          (by positivity : 0 ≤ (4 / c₀) * Real.log (n : ℝ))
        have hlhs_eq :
            ((4 / c₀) * Real.log (n : ℝ)) *
                (c₀ * (l : ℝ) ^ 2 * ((1 / 4 : ℝ) * Real.log (n : ℝ))) =
              ((l : ℝ) * Real.log (n : ℝ)) ^ 2 := by
          have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'; field_simp
        have hrhs_eq :
            ((4 / c₀) * Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) =
              ((2 / Real.sqrt c₀) * (n : ℝ) ^ (1 / 3 : ℝ) *
                (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
          have hr1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
          have hr2 : ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = Real.log (n : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogn_pos.le]; norm_num
          have hc_sq : (2 / Real.sqrt c₀) ^ 2 = 4 / c₀ := by
            rw [div_pow, Real.sq_sqrt hc₀_pos.le]; norm_num
          calc
            ((4 / c₀) * Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) =
                (2 / Real.sqrt c₀) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
                  ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by rw [hc_sq, hr1, hr2]; ring
            _ = ((2 / Real.sqrt c₀) * (n : ℝ) ^ (1 / 3 : ℝ) *
                  (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by ring
        rwa [hlhs_eq, hrhs_eq] at hmul
      have hroot : (l : ℝ) * Real.log (n : ℝ) ≤
          (2 / Real.sqrt c₀) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        have h1 : 0 ≤ (l : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg l) hlogn_pos.le
        have h2 : 0 ≤ (2 / Real.sqrt c₀) * (n : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by positivity
        rwa [Real.sqrt_sq h1, Real.sqrt_sq h2] at hsqrt
      refine hlog_lcm_le.trans (hroot.trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hlogn_pos.le _)

/-- Uniformly over all reduced admissible Landau--Okhotin tuples $\pi$ for `n`,
$\log \mathrm{lcm}(w_1, \dots, w_k) = o(n^{1 / 3} (\log n)^{2 / 3})$. -/
theorem eventually_log_lcm_sharedFactor_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (π : Fin k → ℕ),
      IsLandauOkhotinTuple n π → (∀ i, 1 < coprimeQuotient π i) →
        Real.log ((Finset.univ.lcm (sharedFactor π) : ℕ) : ℝ) ≤
          ε * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC_pos, hlarge_C⟩ := exists_const_log_lcm_sharedFactor_large_le
  have hfloor_atTop : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) atTop atTop := by
    have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop_atTop] at hseq ⊢
    exact fun b ↦ let ⟨N, hN⟩ := hseq b; ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩
  have hpsi_ev : ∀ᶠ m : ℕ in atTop, Real.log (Nat.lcmUpto m : ℝ) ≤ 2 * (m : ℝ) := by
    filter_upwards [tendsto_log_lcmUpto_div.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop 1] with m hm hm1
    exact ((div_lt_iff₀ (by positivity : 0 < (m : ℝ))).mp hm).le
  have hlog23_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog16_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hfloor_atTop.eventually hpsi_ev,
    hlog23_atTop.eventually_ge_atTop (4 / ε),
    hlog16_atTop.eventually_ge_atTop (2 * C / ε)] with n hn2 hsmall_lcm hlog23 hlog16 k π hπ hq
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp hπ).1).1
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  let S_small : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ (sharedFactor π i : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)
  let S_large : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ (n : ℝ) ^ (1 / 3 : ℝ) < (sharedFactor π i : ℝ)
  have hunion : S_small ∪ S_large = Finset.univ := by
    ext i
    simp only [S_small, S_large, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt (sharedFactor π i : ℝ) ((n : ℝ) ^ (1 / 3 : ℝ)))
  have hlcm_split :
      Finset.univ.lcm (sharedFactor π) =
        Nat.lcm (S_small.lcm (sharedFactor π)) (S_large.lcm (sharedFactor π)) := by
    rw [← hunion, Finset.lcm_union]
    rfl
  have hs_pos : 0 < S_small.lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hl_pos : 0 < S_large.lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hu_pos : 0 < Finset.univ.lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hlcm_le_mul :
      Finset.univ.lcm (sharedFactor π) ≤
        S_small.lcm (sharedFactor π) * S_large.lcm (sharedFactor π) := by
    rw [hlcm_split]
    exact Nat.le_of_dvd (mul_pos hs_pos hl_pos) (Nat.lcm_dvd_mul _ _)
  have hlog_sum :
      Real.log ((Finset.univ.lcm (sharedFactor π) : ℕ) : ℝ) ≤
        Real.log ((S_small.lcm (sharedFactor π) : ℕ) : ℝ) +
          Real.log ((S_large.lcm (sharedFactor π) : ℕ) : ℝ) := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hu_pos) (Nat.cast_le.mpr hlcm_le_mul)
    rwa [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hs_pos.ne')
      (Nat.cast_ne_zero.mpr hl_pos.ne')] at hlog
  have hsmall_bound :
      Real.log ((S_small.lcm (sharedFactor π) : ℕ) : ℝ) ≤
        (ε / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
    have hfl_le : (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    have h4 : 2 ≤ (ε / 2) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog23 (by positivity : 0 ≤ ε / 2)
      have hcancel : (ε / 2) * (4 / ε) = 2 := by field_simp; ring
      linarith
    calc
      Real.log ((S_small.lcm (sharedFactor π) : ℕ) : ℝ) ≤
          Real.log (Nat.lcmUpto ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := log_lcm_sharedFactor_small_le hπ
      _ ≤ 2 * (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := hsmall_lcm
      _ ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hfl_le (by norm_num)
      _ ≤ ((ε / 2) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (ε / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by ring
  have hlarge_bound :
      Real.log ((S_large.lcm (sharedFactor π) : ℕ) : ℝ) ≤
        (ε / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
    have hC_le : C ≤ (ε / 2) * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog16 (by positivity : 0 ≤ ε / 2)
      have hcancel : (ε / 2) * (2 * C / ε) = C := by field_simp
      linarith
    calc
      Real.log ((S_large.lcm (sharedFactor π) : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
        hlarge_C (by omega) hπ hq
      _ ≤ ((ε / 2) * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _))
          (Real.rpow_nonneg hlogn_pos.le _)
      _ = (ε / 2) * (n : ℝ) ^ (1 / 3 : ℝ) *
            ((Real.log (n : ℝ)) ^ (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ = (ε / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
        congr 1; rw [← Real.rpow_add hlogn_pos]; norm_num
  linarith

/-- Sharp asymptotic upper bound on $\log \tilde{g}(n)$:
$\log \tilde{g}(n) \preccurlyeq (1 / 4)^{1 / 3} n^{1 / 3} (\log n)^{2 / 3}$ as $n \to +\infty$. -/
theorem asymptoticallyLE_log_landauOkhotin :
    AsymptoticallyLE atTop (fun n : ℕ ↦ Real.log (landauOkhotin n : ℝ))
      (fun n : ℕ ↦
        (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) := by
  have hY : ∀ᶠ n : ℕ in atTop,
      0 ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
        (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  rw [asymptoticallyLE_iff_forall_pos hY]
  intro ε hε
  let c : ℝ := (1 / 4 : ℝ) ^ (1 / 3 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hεc_half : 0 < (ε / 2) * c := by positivity
  filter_upwards [eventually_log_prod_coprimeQuotient_le hεc_half,
    eventually_log_lcm_sharedFactor_le hεc_half] with n hq_ev hw_ev
  obtain ⟨hmem, _⟩ := isGreatest_landauOkhotin n
  obtain ⟨k₀, π₀, hπ₀, hlcm₀⟩ := mem_landauOkhotinSet_iff.mp hmem
  obtain ⟨k, π, hπ, hlcm_eq, hq_gt1⟩ := exists_reduced_isLandauOkhotinTuple hπ₀
  have hπ_pos : ∀ i, 0 < π i := (isLandauTuple_iff.mp (isLandauOkhotinTuple_iff.mp hπ).1).1
  have hg_eq : landauOkhotin n =
      (∏ i : Fin k, coprimeQuotient π i) * Finset.univ.lcm (sharedFactor π) := by
    rw [← hlcm₀, ← hlcm_eq, lcm_eq_prod_coprimeQuotient_mul_lcm_sharedFactor hπ_pos]
  have hprod_pos : 0 < ∏ i : Fin k, coprimeQuotient π i :=
    Finset.prod_pos fun i _ ↦ coprimeQuotient_pos hπ_pos i
  have hlcmw_pos : 0 < Finset.univ.lcm (sharedFactor π) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ_pos i).ne')
  have hlog_g :
      Real.log (landauOkhotin n : ℝ) =
        Real.log ((∏ i : Fin k, coprimeQuotient π i : ℕ) : ℝ) +
          Real.log ((Finset.univ.lcm (sharedFactor π) : ℕ) : ℝ) := by
    rw [hg_eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hprod_pos.ne')
      (Nat.cast_ne_zero.mpr hlcmw_pos.ne')]
  have h1 := hq_ev k π hπ hq_gt1
  have h2 := hw_ev k π hπ hq_gt1
  rw [hlog_g]
  dsimp only [c] at h1 h2
  linarith [show ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) + ε / 2 * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) *
      (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) +
      ε / 2 * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
      (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) =
      (1 + ε) * ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
        (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) by ring]

/-- Sharp cubed asymptotic upper bound on $\tilde{g}(n)$:
$(\log \tilde{g}(n))^3 \preccurlyeq \frac{1}{4} n \log^2 n$ as $n \to +\infty$. -/
theorem asymptoticallyLE_log_pow_three_landauOkhotin :
    AsymptoticallyLE atTop (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3)
      (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have hX : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (landauOkhotin n : ℝ) :=
    Eventually.of_forall fun n ↦ Real.log_nonneg (by exact_mod_cast one_le_landauOkhotin n)
  have hY : ∀ᶠ n : ℕ in atTop,
      0 ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
        (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hpow := asymptoticallyLE_log_landauOkhotin.pow hX hY 3
  refine hpow.trans (AsymptoticallyLE.of_eventually_le ?_) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_nn : 0 ≤ (n : ℝ) := by positivity
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hc : ((1 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
    have hr1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_nn]; norm_num
    have hr2 : ((Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlogn_nn]; norm_num
    calc
      ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
          (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
          ((1 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 *
            ((Real.log (n : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := by ring
      _ = (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hc, hr1, hr2]
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := le_rfl
  · filter_upwards with n
    positivity

/-! ### Landau's classical asymptotic $\log g(n) \sim \sqrt{n \log n}$ -/

private lemma sqrt_div_mul_self {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (a * b) := by
  rw [Real.sqrt_div ha, Real.sqrt_mul ha, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr hb).ne']
  calc
    Real.sqrt a * b = Real.sqrt a * (Real.sqrt b * Real.sqrt b) := by rw [Real.mul_self_sqrt hb.le]
    _ = Real.sqrt a * Real.sqrt b * Real.sqrt b := by ring

private noncomputable def primePartialSum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, Nat.nthPrimeOne i

private lemma self_le_primePartialSum (k : ℕ) : k ≤ primePartialSum k :=
  (show k = ∑ _i ∈ Finset.Icc 1 k, 1 by simp).trans_le
    (Finset.sum_le_sum fun i _ ↦ Nat.nthPrimeOne_pos i)

private lemma zero_mem_landauCutoffFilter (n : ℕ) :
    0 ∈ (Finset.range (n + 1)).filter fun k ↦ primePartialSum k ≤ n :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp [primePartialSum]⟩

private noncomputable def landauCutoff (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ primePartialSum k ≤ n).max'
    ⟨0, zero_mem_landauCutoffFilter n⟩

private lemma primePartialSum_landauCutoff_le (n : ℕ) :
    primePartialSum (landauCutoff n) ≤ n :=
  (Finset.mem_filter.mp (Finset.max'_mem _ ⟨0, zero_mem_landauCutoffFilter n⟩)).2

private lemma le_landauCutoff_of_primePartialSum_le {k n : ℕ} (h : primePartialSum k ≤ n) :
    k ≤ landauCutoff n :=
  Finset.le_max' _ k (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((self_le_primePartialSum k).trans h)), h⟩)

private lemma lt_primePartialSum_landauCutoff_succ (n : ℕ) :
    n < primePartialSum (landauCutoff n + 1) := by
  by_contra! hle
  have := le_landauCutoff_of_primePartialSum_le hle
  omega

private lemma tendsto_landauCutoff_atTop : Tendsto landauCutoff atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨primePartialSum b, fun _ hn ↦
    le_landauCutoff_of_primePartialSum_le hn⟩

private lemma prod_coprime_dvd_of_dvd {α : Type*} (s : Finset α) (f : α → ℕ) {m : ℕ}
    (hcop : Set.Pairwise (↑s) (Function.onFun Nat.Coprime f)) (hdvd : ∀ x ∈ s, f x ∣ m) :
    (∏ x ∈ s, f x) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdvd_s := ih (hcop.mono (Finset.subset_insert a s))
      fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx)
    have hcop_prod := Nat.Coprime.prod_right fun x hx ↦
      hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) fun h ↦ ha (h ▸ hx)
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_s

private lemma prod_nthPrimeOne_le_landau (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (landauCutoff n), Nat.nthPrimeOne j ≤ landau n := by
  let m : ℕ := landauCutoff n
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simpa [m, hm0] using one_le_landau n
  · let π : Fin m → ℕ := fun i ↦ Nat.nthPrimeOne (i.val + 1)
    have hsum_eq : ∑ i : Fin m, π i = primePartialSum m := by
      rw [primePartialSum]
      refine Finset.sum_nbij' (fun i ↦ i.val + 1) (fun j ↦ ⟨(j - 1) % m, Nat.mod_lt _ hm_pos⟩)
        (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ by ext; simp [Nat.mod_eq_of_lt i.isLt]) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_Icc] at hj
      simp only [Nat.mod_eq_of_lt (by omega : j - 1 < m)]; omega
    have hπ_adm : IsLandauTuple n π :=
      isLandauTuple_iff.mpr ⟨fun _ ↦ Nat.nthPrimeOne_pos _,
        hsum_eq.trans_le (primePartialSum_landauCutoff_le n)⟩
    have hdvd_lcm : (∏ j ∈ Finset.Icc 1 m, Nat.nthPrimeOne j) ∣ Finset.univ.lcm π := by
      refine prod_coprime_dvd_of_dvd (Finset.Icc 1 m) Nat.nthPrimeOne (fun j₁ hj₁ j₂ hj₂ hj ↦ ?_)
        (fun j hj ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        have hne_p : Nat.nthPrimeOne j₁ ≠ Nat.nthPrimeOne j₂ :=
          fun heq ↦ hj (Nat.strictMonoOn_nthPrimeOne.injOn hj₁.1 hj₂.1 heq)
        exact (Nat.nthPrimeOne_prime j₁).coprime_iff_not_dvd.mpr fun hdvd ↦
          hne_p ((Nat.prime_dvd_prime_iff_eq (Nat.nthPrimeOne_prime j₁)
            (Nat.nthPrimeOne_prime j₂)).mp hdvd)
      · rw [Finset.mem_Icc] at hj
        have hπ_j : π ⟨j - 1, by omega⟩ = Nat.nthPrimeOne j := by dsimp only [π]; congr 1; omega
        exact hπ_j ▸ Finset.dvd_lcm (Finset.mem_univ (⟨j - 1, by omega⟩ : Fin m))
    have hlcm_pos : 0 < Finset.univ.lcm π :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ ↦ (Nat.nthPrimeOne_pos _).ne')
    exact (Nat.le_of_dvd hlcm_pos hdvd_lcm).trans (lcm_le_landau hπ_adm)

private lemma isEquivalent_natCast_landauCutoff_primeSum :
    (fun n : ℕ ↦ (n : ℝ)) ~[atTop]
      fun n : ℕ ↦
        (1 / 2 : ℝ) * (landauCutoff n : ℝ) ^ (2 : ℝ) *
          (Real.log (landauCutoff n : ℝ)) ^ (1 : ℝ) := by
  have hk_atTop : Tendsto (fun n : ℕ ↦ (landauCutoff n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_landauCutoff_atTop
  have hsucc_id : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) ~[atTop] fun k : ℕ ↦ (k : ℝ) := by
    have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun k : ℕ ↦ (k : ℝ) :=
      isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))
    exact (IsEquivalent.refl.add_isLittleO h1).congr_left
      (Eventually.of_forall fun k ↦ by dsimp only [Pi.add_apply]; push_cast; ring)
  have hsucc_log := isEquivalent_log_of_isEquivalent hsucc_id tendsto_natCast_atTop_atTop
  have hP_eq : (fun k : ℕ ↦ (primePartialSum k : ℝ)) ~[atTop]
      fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.log (k : ℝ) :=
    isEquivalent_sum_nthPrimeOne.congr_left (Eventually.of_forall fun k ↦ by simp [primePartialSum])
  have hP_succ : (fun k : ℕ ↦ (primePartialSum (k + 1) : ℝ)) ~[atTop]
      fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.log (k : ℝ) :=
    (hP_eq.comp_tendsto (tendsto_add_atTop_nat 1)).trans
      (((IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 2 : ℝ))).mul (hsucc_id.pow 2)).mul hsucc_log)
  let target : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) * (landauCutoff n : ℝ) ^ 2 * Real.log (landauCutoff n : ℝ)
  have htarget_pos : ∀ᶠ n : ℕ in atTop, 0 < target n := by
    filter_upwards [tendsto_landauCutoff_atTop.eventually_ge_atTop 2] with n hn2
    exact mul_pos (mul_pos (by norm_num) (pow_pos (by positivity) 2))
      (Real.log_pos (by exact_mod_cast hn2))
  have hge : AsymptoticallyGE atTop (fun n : ℕ ↦ (n : ℝ)) target :=
    (AsymptoticallyGE.of_eventually_ge (Eventually.of_forall fun n ↦
      Nat.cast_le.mpr (primePartialSum_landauCutoff_le n))).trans
      (AsymptoticallyGE.of_isEquivalent (hP_eq.comp_tendsto tendsto_landauCutoff_atTop))
      (htarget_pos.mono fun _ h ↦ h.le)
  have hle : AsymptoticallyLE atTop (fun n : ℕ ↦ (n : ℝ)) target :=
    (AsymptoticallyLE.of_eventually_le (Eventually.of_forall fun n ↦
      Nat.cast_le.mpr (lt_primePartialSum_landauCutoff_succ n).le)).trans
      (AsymptoticallyLE.of_isEquivalent (hP_succ.comp_tendsto tendsto_landauCutoff_atTop))
      (htarget_pos.mono fun _ h ↦ h.le)
  refine ((isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE htarget_pos).mpr
    ⟨hle, hge⟩).congr_right ?_
  filter_upwards [hk_atTop.eventually_ge_atTop 1] with n _
  dsimp only [target]; rw [Real.rpow_two, Real.rpow_one]

/-- Asymptotic lower bound for Landau's classical function:
$\log g(n) \succcurlyeq \sqrt{n \log n}$ as $n \to +\infty$. -/
theorem asymptoticallyGE_log_landau :
    AsymptoticallyGE atTop (fun n : ℕ ↦ Real.log (landau n : ℝ))
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  have hk_atTop : Tendsto (fun n : ℕ ↦ (landauCutoff n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_landauCutoff_atTop
  have hn_equiv := isEquivalent_natCast_landauCutoff_primeSum
  have hlog_inv := isEquivalent_log_of_isEquivalent_mul_rpow_log
    tendsto_natCast_atTop_atTop hk_atTop (by norm_num : (0 : ℝ) < 2) hn_equiv
  have hk_sq := isEquivalent_rpow_of_isEquivalent_mul_rpow_log
    tendsto_natCast_atTop_atTop hk_atTop (by norm_num : (0 : ℝ) < 2) hn_equiv
  have hrhs_pos : ∀ᶠ n : ℕ in atTop,
      0 < (1 / 2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact div_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn2)) 1)
  have hk_rpow := isEquivalent_rpow_of_isEquivalent hk_sq hrhs_pos (1 / 2 : ℝ)
  have hk_asymp : (fun n : ℕ ↦ (landauCutoff n : ℝ)) ~[atTop]
      fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    refine (hk_rpow.congr_left ?_).congr_right ?_
    · filter_upwards with n; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hcoef : (1 / 2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 : ℝ) = 4 := by norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hcoef, Real.rpow_one, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, h4]
  have hlogk_asymp : (fun n : ℕ ↦ Real.log (landauCutoff n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
    ((IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 2 : ℝ))).mul hlog_inv.symm).congr_left
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hk_logk : (fun n : ℕ ↦ (landauCutoff n : ℝ) * Real.log (landauCutoff n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    refine (hk_asymp.mul hlogk_asymp).congr_right ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    dsimp only [Pi.mul_apply]
    calc
      2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) =
          Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) := by ring
      _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := sqrt_div_mul_self (Nat.cast_nonneg n) hlog_pos
  have hprod_asymp :=
    (isEquivalent_log_prod_nthPrimeOne.comp_tendsto tendsto_landauCutoff_atTop).trans hk_logk
  refine (AsymptoticallyGE.of_eventually_ge ?_).trans
    (AsymptoticallyGE.of_isEquivalent hprod_asymp)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
  filter_upwards with n
  exact Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ Nat.nthPrimeOne_pos j))
    (Nat.cast_le.mpr (prod_nthPrimeOne_le_landau n))

private lemma sum_le_prod_of_two_le {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 2 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 2 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hprod_ge2 : 2 ≤ ∏ x ∈ s, f x := (hfs b hb).trans
        (Finset.single_le_prod (fun x hx ↦ by have := hfs x hx; omega) hb)
      exact (Nat.add_le_add_left (ih hfs) _).trans (by nlinarith)

private lemma exists_mem_dvd_of_prime_mem_primeFactors_lcm {k : ℕ} {π : Fin k → ℕ}
    (hπ : ∀ i, 0 < π i) {p : ℕ} (hp : p ∈ (Finset.univ.lcm π).primeFactors) :
    ∃ i : Fin k, p ^ ((Finset.univ.lcm π).factorization p) ∣ π i := by
  let L : ℕ := Finset.univ.lcm π
  obtain ⟨hp_prime, hp_dvd, hL_ne⟩ := Nat.mem_primeFactors.mp hp
  by_contra! hnot
  let M : ℕ := L / p
  have hL_eq : p * M = L := Nat.mul_div_cancel' hp_dvd
  have hM_ne : M ≠ 0 := fun h0 ↦ hL_ne (by dsimp only [L] at hL_eq; rw [← hL_eq, h0, mul_zero])
  have hall_dvd : ∀ i : Fin k, π i ∣ M := by
    intro i
    rw [← Nat.factorization_le_iff_dvd (hπ i).ne' hM_ne]
    intro r
    have hpi_le_L : (π i).factorization r ≤ L.factorization r :=
      ((Nat.factorization_le_iff_dvd (hπ i).ne' hL_ne).mpr (Finset.dvd_lcm (Finset.mem_univ i))) r
    by_cases hrp : r = p
    · subst hrp
      have hlt_e : (π i).factorization r < L.factorization r := by
        by_contra! hge
        exact hnot i ((hp_prime.pow_dvd_iff_le_factorization (hπ i).ne').mpr hge)
      have hL_fac : L.factorization r = M.factorization r + 1 := by
        rw [← hL_eq, Nat.factorization_mul hp_prime.ne_zero hM_ne, Finsupp.add_apply,
          hp_prime.factorization_self]
        omega
      omega
    · have hL_fac : L.factorization r = M.factorization r := by
        rw [← hL_eq, Nat.factorization_mul hp_prime.ne_zero hM_ne, Finsupp.add_apply,
          hp_prime.factorization, Finsupp.single_apply]
        simp [Ne.symm hrp]
      exact hpi_le_L.trans_eq hL_fac
  have hL_le_M : L ≤ M :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hM_ne) (Finset.univ.lcm_dvd fun i _ ↦ hall_dvd i)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  nlinarith [hL_eq]

private lemma exists_coprime_tuple_of_landau {n : ℕ} (hL2 : 2 ≤ landau n) :
    ∃ (m : ℕ) (q : Fin m → ℕ),
      1 ≤ m ∧ (∀ j, 1 < q j) ∧ Pairwise (Function.onFun Nat.Coprime q) ∧
        ∑ j, q j ≤ n ∧ ∏ j, q j = landau n := by
  classical
  obtain ⟨hmem, _⟩ := isGreatest_landau n
  obtain ⟨k, π, hπ, hlcm⟩ := mem_landauSet_iff.mp hmem
  obtain ⟨hπ_pos, hπ_sum⟩ := isLandauTuple_iff.mp hπ
  let L : ℕ := Finset.univ.lcm π
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [L] at hL_ge2
    · exact hk
  let S : Finset ℕ := L.primeFactors
  let m : ℕ := S.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hL_ge2)
  let a : ℕ → ℕ := fun p ↦ p ^ (L.factorization p)
  have ha_ge2 : ∀ p ∈ S, 2 ≤ a p := fun p hp ↦ by
    obtain ⟨hp_prime, hp_dvd, hL_ne⟩ := Nat.mem_primeFactors.mp hp
    dsimp only [a]
    exact (pow_one p ▸ hp_prime.two_le).trans (Nat.pow_le_pow_right hp_prime.pos
      ((hp_prime.dvd_iff_one_le_factorization hL_ne).mp hp_dvd))
  have ha_cop : Set.Pairwise (↑S) (Function.onFun Nat.Coprime a) := fun p hp q hq hpq ↦
    ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
  let idx : ℕ → Fin k := fun p ↦
    if hp : p ∈ S then (exists_mem_dvd_of_prime_mem_primeFactors_lcm hπ_pos hp).choose
    else ⟨0, hk_pos⟩
  have hidx_dvd : ∀ p ∈ S, a p ∣ π (idx p) := fun p hp ↦ by
    simp only [idx, dite_eq_left hp]
    exact (exists_mem_dvd_of_prime_mem_primeFactors_lcm hπ_pos hp).choose_spec
  have hsum_a_le_n : ∑ p ∈ S, a p ≤ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := idx)
      (fun _ _ ↦ Finset.mem_univ _) a]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hπ_sum
    let T : Finset ℕ := S.filter fun p ↦ idx p = i
    have hT_sub : T ⊆ S := Finset.filter_subset _ S
    have hprod_dvd : (∏ p ∈ T, a p) ∣ π i :=
      prod_coprime_dvd_of_dvd T a (ha_cop.mono hT_sub) fun p hp ↦ by
        obtain ⟨hpS, hidx_eq⟩ := Finset.mem_filter.mp hp
        exact hidx_eq ▸ hidx_dvd p hpS
    exact (sum_le_prod_of_two_le T a fun p hp ↦ ha_ge2 p (hT_sub hp)).trans
      (Nat.le_of_dvd (hπ_pos i) hprod_dvd)
  let e : S ≃ Fin m := S.equivFin
  let q : Fin m → ℕ := fun j ↦ a (e.symm j).val
  refine ⟨m, q, hm1, fun j ↦ lt_of_lt_of_le one_lt_two (ha_ge2 _ (e.symm j).property),
    fun j₁ j₂ hj ↦ ha_cop (e.symm j₁).property (e.symm j₂).property
      (Subtype.val_injective.ne (e.symm.injective.ne hj)), ?_, ?_⟩
  · have hq_sum : ∑ j : Fin m, q j = ∑ p ∈ S, a p := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv e.symm q (fun x ↦ a x.val) fun _ ↦ rfl
    exact hq_sum.trans_le hsum_a_le_n
  · have hq_prod : ∏ j : Fin m, q j = ∏ p ∈ S, a p := by
      rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv e.symm q (fun x ↦ a x.val) fun _ ↦ rfl
    exact hq_prod.trans
      ((Nat.prod_primeFactors_pow_factorization (by omega : L ≠ 0)).symm.trans hlcm)

private lemma log_landau_le_mul_log_div {n m : ℕ} {q : Fin m → ℕ} (hm : 1 ≤ m)
    (hsum : ∑ j, q j ≤ n) (hprod : ∏ j, q j = landau n) :
    Real.log (landau n : ℝ) ≤ (m : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  let w : Fin m → ℝ := fun _ ↦ (1 : ℝ) / (m : ℝ)
  let z : Fin m → ℝ := fun j ↦ (q j : ℝ)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w
    z (fun _ _ ↦ by positivity) (by simp [w, hm_pos.ne']) (fun _ _ ↦ Nat.cast_nonneg _)
  have hpowm := pow_le_pow_left₀
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hamgm m
  have hlhs : (∏ j : Fin m, z j ^ w j) ^ m = (landau n : ℝ) := by
    rw [← hprod, ← Finset.prod_pow, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [z, w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 by field_simp, Real.rpow_one]
  have hrhs_sum : ∑ j : Fin m, w j * z j ≤ (n : ℝ) / (m : ℝ) := by
    rw [← Finset.mul_sum, show (1 : ℝ) / (m : ℝ) * ∑ j : Fin m, z j =
      (∑ j : Fin m, (q j : ℝ)) / (m : ℝ) by dsimp only [z]; ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) hm_pos.le
  have hL_le : (landau n : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ m :=
    hlhs ▸ hpowm.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hrhs_sum m)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (one_le_landau n)) hL_le
  rwa [Real.log_pow] at hlog

/-- Asymptotic upper bound for Landau's classical function:
$\log g(n) \preccurlyeq \sqrt{n \log n}$ as $n \to +\infty$. -/
theorem asymptoticallyLE_log_landau :
    AsymptoticallyLE atTop (fun n : ℕ ↦ Real.log (landau n : ℝ))
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  have hY : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [asymptoticallyLE_iff_forall_pos hY]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  let Cδ : ℝ := 4 / (1 - δ) ^ 2
  have hCδ_gt1 : 1 < Cδ := by
    rw [show Cδ = 4 / (1 - δ) ^ 2 from rfl, one_lt_div (pow_pos h1δ_pos 2)]
    linarith [pow_le_one₀ (n := 2) h1δ_pos.le (by linarith : 1 - δ ≤ 1)]
  have hCδ_pos : 0 < Cδ := zero_lt_one.trans hCδ_gt1
  have hlogCδ_pos : 0 < Real.log Cδ := Real.log_pos hCδ_gt1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_sum_nthPrimeOne_div.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1)))
  let K₀ : ℕ := max N₀ 2
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have hsmall_o : (fun n : ℕ ↦ (K₀ : ℝ) * Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : (fun x : ℝ ↦ (Real.log x) ^ (1 / 2 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
      isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ) (by norm_num)
    have h2 := ((h1.comp_tendsto tendsto_natCast_atTop_atTop).mul_isBigO
      (isBigO_refl (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) atTop)).const_mul_left (K₀ : ℝ)
    refine h2.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      dsimp only [Function.comp_apply]; rw [← Real.rpow_add hlog]; norm_num
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg n) hlog.le]
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    hdiv_atTop.eventually_ge_atTop (Cδ * (Real.exp 1) ^ 2),
    hloglog.eventually (Iio_mem_nhds (half_pos hδ_pos)),
    hsmall_o.bound hε] with n _ hlogn_ge2 hnlog_big hll hK₀_bound
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_two.trans_le hlogn_ge2
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hn0
    have hn_eq0 : n = 0 := by exact_mod_cast le_antisymm hn0 (Nat.cast_nonneg n)
    subst hn_eq0; simp at hlogn_pos
  rcases lt_or_ge (landau n) 2 with hL1 | hL2
  · rw [le_antisymm (by omega) (one_le_landau n), Nat.cast_one, Real.log_one]; positivity
  · obtain ⟨m, q, hm1, hq_gt1, hq_cop, hq_sum, hq_prod⟩ := exists_coprime_tuple_of_landau hL2
    have hlogL_le := log_landau_le_mul_log_div hm1 hq_sum hq_prod
    rcases le_or_gt m K₀ with hm_le | hm_gt
    · have hm_le_n : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
        ((show m = ∑ _j : Fin m, 1 by simp).trans_le
          ((Finset.sum_le_sum fun j _ ↦ (hq_gt1 j).le).trans hq_sum))
      have h2 : (m : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) ≤ (K₀ : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul (by exact_mod_cast hm_le)
          (Real.log_le_log (div_pos hn_pos (by positivity))
            (div_le_self hn_pos.le (by exact_mod_cast hm1)))
          (Real.log_nonneg ((one_le_div (by positivity)).mpr hm_le_n)) (Nat.cast_nonneg K₀)
      rw [Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hK₀_bound
      linarith [hlogL_le.trans h2, Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
    · have hm2 : 2 ≤ m := (le_max_right N₀ 2).trans hm_gt.le
      have hsum_primes : ∑ j ∈ Finset.Icc 1 m, (Nat.nthPrimeOne j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (sum_nthPrimeOne_le_of_pairwise_coprime hq_gt1 hq_cop).trans hq_sum
      have hprim_m := hN₀ m ((le_max_left N₀ 2).trans hm_gt.le)
      rw [lt_div_iff₀ (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hm2)))] at hprim_m
      have hsq_m : (1 - δ) * ((1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ)) ≤ (n : ℝ) :=
        hprim_m.le.trans hsum_primes
      let B : ℝ := (2 / (1 - δ)) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
      have hB_pos : 0 < B := mul_pos (div_pos zero_lt_two h1δ_pos)
        (Real.sqrt_pos.mpr (div_pos hn_pos hlogn_pos))
      have hB_sq : B ^ 2 = Cδ * ((n : ℝ) / Real.log (n : ℝ)) := by
        dsimp only [B, Cδ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hlogn_pos.le)]
        have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; field_simp; ring
      have hB_le_ne : B ≤ (n : ℝ) / Real.exp 1 := by
        have hsq_le_ne : B ^ 2 ≤ ((n : ℝ) / Real.exp 1) ^ 2 := by
          rw [hB_sq, div_pow, mul_div_assoc',
            div_le_div_iff₀ hlogn_pos (pow_pos (Real.exp_pos 1) 2)]
          calc
            Cδ * (n : ℝ) * Real.exp 1 ^ 2 = (Cδ * Real.exp 1 ^ 2) * (n : ℝ) := by ring
            _ ≤ ((n : ℝ) * Real.log (n : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hnlog_big hn_pos.le
            _ = (n : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
        have hsqrt := Real.sqrt_le_sqrt hsq_le_ne
        rwa [Real.sqrt_sq hB_pos.le,
          Real.sqrt_sq (div_nonneg hn_pos.le (Real.exp_pos 1).le)] at hsqrt
      have h2logB : 2 * Real.log B =
          Real.log Cδ + Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
        have h1 : Real.log (B ^ 2) = 2 * Real.log B := by rw [Real.log_pow]; ring
        rw [← h1, hB_sq, Real.log_mul hCδ_pos.ne' (div_pos hn_pos hlogn_pos).ne',
          Real.log_div hn_pos.ne' hlogn_pos.ne']; ring
      have hll_le : Real.log (Real.log (n : ℝ)) < (δ / 2) * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlogn_pos).mp hll
      have hδ_log : (δ / 2) * Real.log (n : ℝ) < δ * Real.log (n : ℝ) :=
        mul_lt_mul_of_pos_right (half_lt_self hδ_pos) hlogn_pos
      have hm_le_B : (m : ℝ) ≤ B := by
        by_contra! hgt_B
        have hlogB_lt : 2 * Real.log B < 2 * Real.log (m : ℝ) :=
          mul_lt_mul_of_pos_left (Real.log_lt_log hB_pos hgt_B) zero_lt_two
        have hlogm_gt : (1 - δ) * (1 / 2 : ℝ) * Real.log (n : ℝ) < Real.log (m : ℝ) := by
          linarith [h2logB, hlogCδ_pos, hll_le, hδ_log]
        have hm2_gt : Cδ * ((n : ℝ) / Real.log (n : ℝ)) < (m : ℝ) ^ 2 :=
          hB_sq ▸ pow_lt_pow_left₀ hgt_B hB_pos.le (by decide)
        have hprod_gt := mul_lt_mul'' hm2_gt hlogm_gt (by positivity) (by positivity)
        have hlhs_simp :
            (Cδ * ((n : ℝ) / Real.log (n : ℝ))) * ((1 - δ) * (1 / 2 : ℝ) * Real.log (n : ℝ)) =
              (2 / (1 - δ)) * (n : ℝ) := by
          dsimp only [Cδ]
          have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; have h2 : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
          field_simp; ring
        rw [hlhs_simp] at hprod_gt
        have hmul := mul_lt_mul_of_pos_left hprod_gt (by positivity : 0 < (1 - δ) * (1 / 2))
        have hcancel : ((1 - δ) * (1 / 2 : ℝ)) * ((2 / (1 - δ)) * (n : ℝ)) = (n : ℝ) := by
          have h1 : 1 - δ ≠ 0 := h1δ_pos.ne'; field_simp
        linarith
      have hmono := monotoneOn_mul_log_div hn_pos
        ⟨by exact_mod_cast hm1, hm_le_B.trans hB_le_ne⟩ ⟨hB_pos, hB_le_ne⟩ hm_le_B
      have hlog_nB : Real.log ((n : ℝ) / B) ≤ (1 / 2 : ℝ) * (1 + δ) * Real.log (n : ℝ) := by
        rw [Real.log_div hn_pos.ne' hB_pos.ne']
        linarith [h2logB, hlogCδ_pos, hll_le, hδ_log]
      have hfrac : (1 + δ) / (1 - δ) ≤ 1 + ε := by
        rw [div_le_iff₀ h1δ_pos]
        have hδ_ε : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
        linarith [mul_nonneg hε.le (by linarith [hδ_le] : 0 ≤ 1 / 4 - δ)]
      calc
        Real.log (landau n : ℝ) ≤ B * Real.log ((n : ℝ) / B) := hlogL_le.trans hmono
        _ ≤ B * ((1 / 2 : ℝ) * (1 + δ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_nB hB_pos.le
        _ = ((1 + δ) / (1 - δ)) *
              (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) := by
          dsimp only [B]; ring
        _ = ((1 + δ) / (1 - δ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [sqrt_div_mul_self hn_pos.le hlogn_pos]
        _ ≤ (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)

/-- Landau's classical logarithmic asymptotic:
$\log g(n) \sim \sqrt{n \log n}$ as $n \to +\infty$. -/
theorem isEquivalent_log_landau :
    (fun n : ℕ ↦ Real.log (landau n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  refine (isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE ?_).mpr
    ⟨asymptoticallyLE_log_landau, asymptoticallyGE_log_landau⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hn2)))

/-- Ratio-limit form of Landau's classical logarithmic asymptotic:
$\log g(n) / \sqrt{n \log n} \to 1$ as $n \to +\infty$. -/
theorem tendsto_log_landau_div :
    Tendsto (fun n : ℕ ↦ Real.log (landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_landau
  filter_upwards [eventually_ge_atTop 2] with n hn2
  exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hn2)))).ne'

end Papers.arxiv_2209_07362
