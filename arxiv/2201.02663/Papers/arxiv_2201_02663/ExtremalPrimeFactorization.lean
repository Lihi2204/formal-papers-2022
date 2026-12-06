module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Kalyabin, "Remainder in Modified
   Mertens Formula and Ramanujan Inequality", arXiv:2201.02663 (v1),
   https://arxiv.org/abs/2201.02663. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2201_02663.PrimePowerTail

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand

/-!
# Extremal Prime Factorizations for Robin Quotients (Construction, Log, and MVT)

This module formalizes the construction `(2.8)`–`(2.10)`, the logarithm asymptotic `(2.11)`,
the Robin-quotient decomposition `(2.12)`, and the mean-value asymptotic `(2.13)` from
Section 2 of Gennadiy Kalyabin, *Remainder in Modified Mertens Formula and Ramanujan Inequality*
(`arXiv:2201.02663v1`). The tail sum $U_k$ (`(2.14)`–`(2.20)`) and the Main Lemma (`(2.21)`,
`(2.7)`) are completed in `Papers.arxiv_2201_02663.ExtremalPrimeFactorizationTail`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_02663`:
* Construction `(2.8)`–`(2.10)`: `extremalR`, `extremalQ`, `extremalNu`, `extremalExp`,
  `extremalNumber`, `extremalQ_succ_lt`, `exists_extremalQ_uniform_gap_bound`,
  `eventually_extremalQ_uniform_asymptotic`, `exists_rpow_le_exp_mul_extremalQ_pow`,
  `greatestPrimeFactor_extremalNumber`, `three_le_extremalNumber`,
  `extremalNumber_eq_prod_primorial`.
* Logarithm asymptotic `(2.11)`: `log_extremalNumber_eq`,
  `tendsto_log_extremalNumber_sub_theta_div_sqrt`.
* Decomposition `(2.12)` and MVT asymptotic `(2.13)`: `extremalTailSum`,
  `log_robinQuotient_extremalNumber_eq`,
  `tendsto_log_log_log_extremalNumber_sub_log_log_theta_mul`.

## Formalization Notes

Two minor clerical slips in `(2.8)`–`(2.9)` of `arXiv:2201.02663v1` are corrected:
1. Line 379 prints `$q_{m-1} < q_m$` instead of the strictly decreasing order $q_{m+1} < q_m$
   (`extremalQ_succ_lt`).
2. Line 390 prints `$\alpha_\nu = \alpha_{\nu+1} = r$` whereas $\alpha_\nu = r$ and
   $\alpha_{\nu+1} < r$ (`extremalExp_extremalNu`, `extremalExp_lt_extremalR`).
-/

public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2201_02663

/-! ### Section 2 `(2.8)`–`(2.10)`: Construction of $r_k$, $q_{m,k}$, $\nu_k$, $\alpha_{j,k}$,
and $N_k^*$ -/

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
    (le_max_left b 0).trans (by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx)⟩

private lemma max_getD_eq_max' {s : Finset ℕ} (hs : s.Nonempty) (d : ℕ) :
    s.max.getD d = s.max' hs := by
  rw [← Finset.coe_max' hs]
  rfl

/-- The scale parameter $r_k := \lfloor \sqrt{\log(2 p_k)} \rfloor$ from `(2.8)`. -/
noncomputable def extremalR (k : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))⌋₊

/-- Definitional unfolding of `extremalR`. -/
theorem extremalR_def (k : ℕ) :
    extremalR k = ⌊Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))⌋₊ := by rfl

/-- The real-valued prime sequence $p_k$ diverges to $+\infty$. -/
theorem tendsto_nth_prime_real :
    Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k : ℕ ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  simp only [Function.comp_apply]
  exact_mod_cast Nat.add_two_le_nth_prime k

/-- For every $k \in \mathbb{N}$, $1 < \log(2 p_k)$. -/
theorem one_lt_log_two_mul_nth_prime (k : ℕ) :
    1 < Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) :=
    Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime k).two_le
  have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith)

/-- The scale parameter $r_k$ diverges to $+\infty$. -/
theorem tendsto_extremalR : Tendsto extremalR atTop atTop := by
  have h1 : Tendsto (fun k : ℕ ↦ 2 * (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real
  exact tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h1))

/-- For every $k$ and every $m \le r_k$, one has $m^2 \le \log(2 p_k)$. -/
theorem sq_le_log_two_mul_nth_prime {k m : ℕ} (hm : m ≤ extremalR k) :
    (m : ℝ) ^ 2 ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
  have hL : 0 ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    (zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)).le
  have hm_le : (m : ℝ) ≤ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.sqrt_nonneg _))
  calc (m : ℝ) ^ 2
      ≤ (Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    _ = Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := Real.sq_sqrt hL

/-- For every $k$, $(r_k : \mathbb{R}) \le \log(2 p_k)$. -/
theorem extremalR_le_log_two_mul_nth_prime (k : ℕ) :
    (extremalR k : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
  have hL := one_lt_log_two_mul_nth_prime k
  exact (Nat.floor_le (Real.sqrt_nonneg _)).trans
    (le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith))

/-- For every $k$ and every $m \le r_k$, one has $2^m \le 2 p_k$. -/
theorem two_pow_le_two_mul_nth_prime (k : ℕ) {m : ℕ} (hm : m ≤ extremalR k) :
    2 ^ m ≤ 2 * Nat.nth Nat.Prime k := by
  have hm_le : (m : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    (Nat.cast_le.mpr hm).trans (extremalR_le_log_two_mul_nth_prime k)
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
  have hreal : ((2 ^ m : ℕ) : ℝ) ≤ ((2 * Nat.nth Nat.Prime k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    calc (2 : ℝ) ^ m
        = Real.exp ((m : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
      _ ≤ Real.exp (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Real.log_pos one_lt_two])
      _ = 2 * (Nat.nth Nat.Prime k : ℝ) := Real.exp_log h2pk_pos
  exact_mod_cast hreal

/-- The prime threshold $q_{m,k}$ from `(2.8)`: $q_{1,k} = p_k$, and for $m \ge 2$ the greatest
prime $q$ satisfying $q^m \le 2 p_k$ (defaulting to $2$ when no such prime exists). -/
noncomputable def extremalQ (k m : ℕ) : ℕ :=
  if m = 1 then Nat.nth Nat.Prime k
  else ((Finset.Icc 2 (2 * Nat.nth Nat.Prime k)).filter
    (fun q ↦ q.Prime ∧ q ^ m ≤ 2 * Nat.nth Nat.Prime k)).max.getD 2

/-- Definitional unfolding of `extremalQ`. -/
theorem extremalQ_def (k m : ℕ) :
    extremalQ k m =
      if m = 1 then Nat.nth Nat.Prime k
      else ((Finset.Icc 2 (2 * Nat.nth Nat.Prime k)).filter
        (fun q ↦ q.Prime ∧ q ^ m ≤ 2 * Nat.nth Nat.Prime k)).max.getD 2 := by rfl

@[simp]
theorem extremalQ_one (k : ℕ) : extremalQ k 1 = Nat.nth Nat.Prime k := by
  simp [extremalQ_def]

private lemma extremalQ_filter_nonempty {k m : ℕ} (hm : m ≤ extremalR k) :
    ((Finset.Icc 2 (2 * Nat.nth Nat.Prime k)).filter
      (fun q ↦ q.Prime ∧ q ^ m ≤ 2 * Nat.nth Nat.Prime k)).Nonempty := by
  refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, Nat.prime_two,
    two_pow_le_two_mul_nth_prime k hm⟩⟩
  have := (Nat.prime_nth_prime k).two_le
  omega

private lemma extremalQ_eq_max' {k m : ℕ} (hm2 : 2 ≤ m) (hmr : m ≤ extremalR k) :
    extremalQ k m =
      ((Finset.Icc 2 (2 * Nat.nth Nat.Prime k)).filter
        (fun q ↦ q.Prime ∧ q ^ m ≤ 2 * Nat.nth Nat.Prime k)).max'
        (extremalQ_filter_nonempty hmr) := by
  rw [extremalQ_def, ite_eq_right (by omega), max_getD_eq_max']

/-- For $1 \le m \le r_k$, the threshold $q_{m,k}$ is prime. -/
theorem extremalQ_prime {k m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ extremalR k) :
    (extremalQ k m).Prime := by
  by_cases h1 : m = 1
  · subst h1; simp [Nat.prime_nth_prime]
  · rw [extremalQ_eq_max' (by omega) hmr]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ (extremalQ_filter_nonempty hmr))).2.1

/-- For $2 \le m \le r_k$, one has $q_{m,k}^m \le 2 p_k$. -/
theorem extremalQ_pow_le {k m : ℕ} (hm2 : 2 ≤ m) (hmr : m ≤ extremalR k) :
    (extremalQ k m) ^ m ≤ 2 * Nat.nth Nat.Prime k := by
  rw [extremalQ_eq_max' hm2 hmr]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (extremalQ_filter_nonempty hmr))).2.2

/-- Exact characterization of `extremalQ k m` for $2 \le m \le r_k$: a prime $p$ satisfies
$p^m \le 2 p_k$ if and only if $p \le q_{m,k}$. -/
theorem pow_le_two_mul_nth_prime_iff_le_extremalQ {k m p : ℕ}
    (hm2 : 2 ≤ m) (hmr : m ≤ extremalR k) (hp : p.Prime) :
    p ^ m ≤ 2 * Nat.nth Nat.Prime k ↔ p ≤ extremalQ k m := by
  constructor
  · intro hle
    rw [extremalQ_eq_max' hm2 hmr]
    refine Finset.le_max' _ p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩,
      hp, hle⟩)
    exact (Nat.le_self_pow (by omega : m ≠ 0) p).trans hle
  · intro hle
    exact (Nat.pow_le_pow_left hle m).trans (extremalQ_pow_le hm2 hmr)

/-- Real-valued characterization of `extremalQ k m` for $2 \le m \le r_k$. -/
theorem cast_pow_le_two_mul_nth_prime_iff_le_extremalQ {k m p : ℕ}
    (hm2 : 2 ≤ m) (hmr : m ≤ extremalR k) (hp : p.Prime) :
    (p : ℝ) ^ m ≤ 2 * (Nat.nth Nat.Prime k : ℝ) ↔ p ≤ extremalQ k m := by
  rw [← pow_le_two_mul_nth_prime_iff_le_extremalQ hm2 hmr hp]
  exact_mod_cast Iff.rfl

/-- For $2 \le m \le r_k$, $q_{m,k} \le (2 p_k)^{1/m}$. -/
theorem extremalQ_le_rpow {k m : ℕ} (hm2 : 2 ≤ m) (hmr : m ≤ extremalR k) :
    (extremalQ k m : ℝ) ≤ (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℝ) ≤ (extremalQ k m : ℝ) := Nat.cast_nonneg _
  have hpow : (extremalQ k m : ℝ) ^ (m : ℝ) ≤ 2 * (Nat.nth Nat.Prime k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast extremalQ_pow_le hm2 hmr
  calc (extremalQ k m : ℝ)
      = ((extremalQ k m : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
        rw [← Real.rpow_mul hq0, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    _ ≤ (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) hpow (by positivity)

/-- Strict antitonicity $q_{m+1,k} < q_{m,k}$ for all $1 \le m < r_k$ (correcting the reversed
inequality `$q_{m-1} < q_m$` in `arXiv:2201.02663v1`). -/
theorem extremalQ_succ_lt {k m : ℕ} (hm1 : 1 ≤ m) (hmr : m < extremalR k) :
    extremalQ k (m + 1) < extremalQ k m := by
  have h2r : 2 ≤ extremalR k := by omega
  by_cases h1 : m = 1
  · subst h1
    rw [extremalQ_one]
    have hL4 : (4 : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
      have := sq_le_log_two_mul_nth_prime h2r; norm_num at this; exact this
    have hpk_gt2 : 2 < Nat.nth Nat.Prime k := by
      by_contra hle
      have hpk2 : Nat.nth Nat.Prime k = 2 :=
        le_antisymm (not_lt.mp hle) (Nat.prime_nth_prime k).two_le
      have h4 : (2 * (Nat.nth Nat.Prime k : ℝ)) = 4 := by rw [hpk2]; norm_num
      rw [h4] at hL4
      have hexp4 : (4 : ℝ) < Real.exp 4 := by
        linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
      linarith [(Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).mp hL4]
    have hq2 : (extremalQ k 2) ^ 2 ≤ 2 * Nat.nth Nat.Prime k := extremalQ_pow_le le_rfl h2r
    nlinarith
  · have hm2 : 2 ≤ m := by omega
    have hq_pos : extremalQ k (m + 1) ≠ 0 := (extremalQ_prime (by omega) hmr).ne_zero
    obtain ⟨p, hp, hqlt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul (extremalQ k (m + 1)) hq_pos
    suffices hpm : p ^ m ≤ 2 * Nat.nth Nat.Prime k by
      exact hqlt.trans_le ((pow_le_two_mul_nth_prime_iff_le_extremalQ hm2 hmr.le hp).mp hpm)
    have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
      mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
    have hL : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
      sq_le_log_two_mul_nth_prime hmr
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog2_lt : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log zero_lt_two
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hreal : ((p ^ m : ℕ) : ℝ) ≤ ((2 * Nat.nth Nat.Prime k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      have hp_le : (p : ℝ) ≤ 2 * (extremalQ k (m + 1) : ℝ) := by exact_mod_cast hple
      have hq_le : (extremalQ k (m + 1) : ℝ) ≤
          (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
        extremalQ_le_rpow (by omega) hmr
      calc (p : ℝ) ^ m
          ≤ (2 * (extremalQ k (m + 1) : ℝ)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le m
        _ = (2 : ℝ) ^ m * (extremalQ k (m + 1) : ℝ) ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ m := by
            gcongr
        _ = Real.exp ((m : ℝ) * Real.log 2 +
              (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
            rw [Real.exp_add, mul_comm (m : ℝ) (Real.log 2), Real.exp_mul,
              Real.exp_log zero_lt_two, Real.rpow_natCast,
              ← Real.rpow_natCast ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / ((m + 1 : ℕ) : ℝ))),
              ← Real.rpow_mul h2pk_pos.le, Real.rpow_def_of_pos h2pk_pos]
            congr 2
            ring
        _ ≤ Real.exp (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have h1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            have h2 : (m : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
                Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
              rw [hcast] at hL ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have h3 : (m : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / ((m + 1 : ℕ) : ℝ) :=
              (le_div_iff₀ hm1_pos).mpr h2
            have h4 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) =
                Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) -
                  Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
              field_simp [hm1_pos.ne']; rw [hcast]; ring
            linarith
        _ = 2 * (Nat.nth Nat.Prime k : ℝ) := Real.exp_log h2pk_pos
    exact_mod_cast hreal

/-- The threshold sequence $m \mapsto q_{m,k}$ is strictly decreasing on $[1, r_k]$. -/
theorem extremalQ_strictAntiOn (k : ℕ) :
    StrictAntiOn (extremalQ k) (Set.Icc 1 (extremalR k)) := by
  intro a ha b hb hab
  have ha1 := ha.1; have hb2 := hb.2
  have hstep : ∀ d : ℕ, a + d + 1 ≤ extremalR k → extremalQ k (a + d + 1) < extremalQ k a := by
    intro d
    induction d with
    | zero => intro h; exact extremalQ_succ_lt ha1 (by omega)
    | succ d ih => intro h; exact (extremalQ_succ_lt (by omega) (by omega)).trans (ih (by omega))
  have hd : b = a + (b - a - 1) + 1 := by omega
  rw [hd]
  exact hstep (b - a - 1) (by omega)

/-- Uniform prime-gap lower bound for all $2 \le m \le r_k$ derived from the prime-gap bound
$p_{k+1} - p_k < C_1 p_k / \log p_k$. -/
theorem exists_extremalQ_uniform_gap_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ k : ℕ in atTop, ∀ m ∈ Finset.Icc 2 (extremalR k),
      (1 / 2 : ℝ) * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (m : ℝ)) ≤
        Real.log (extremalQ k m : ℝ) ∧
      (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) <
        (extremalQ k m : ℝ) * (1 + C₁ / Real.log (extremalQ k m : ℝ)) := by
  obtain ⟨C₁, hC₁, hgap⟩ := PaperLib.Nat.exists_nth_prime_succ_sub_lt_div_log
  refine ⟨C₁, hC₁, ?_⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  set K : ℝ := Real.log (1 + C₁ / Real.log 2)
  have hsqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))))
      atTop atTop :=
    tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real))
  filter_upwards [hsqrt_top.eventually_ge_atTop (2 * max K 0)] with k hk m hm
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmr : m ≤ extremalR k := (Finset.mem_Icc.mp hm).2
  have hq_prime : (extremalQ k m).Prime := extremalQ_prime (by omega) hmr
  have hq_ge2 : (2 : ℝ) ≤ (extremalQ k m : ℝ) := Nat.ofNat_le_cast.mpr hq_prime.two_le
  have hq_pos : 0 < (extremalQ k m : ℝ) := by linarith
  have hlogq_ge : Real.log 2 ≤ Real.log (extremalQ k m : ℝ) :=
    Real.log_le_log zero_lt_two hq_ge2
  let idx := Nat.count Nat.Prime (extremalQ k m)
  have hq_eq : Nat.nth Nat.Prime idx = extremalQ k m := Nat.nth_count hq_prime
  have hq'_prime : (Nat.nth Nat.Prime (idx + 1)).Prime := Nat.prime_nth_prime (idx + 1)
  have hq_lt_q' : extremalQ k m < Nat.nth Nat.Prime (idx + 1) := by
    rw [← hq_eq]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self idx)
  have hq'_pow : 2 * Nat.nth Nat.Prime k < (Nat.nth Nat.Prime (idx + 1)) ^ m := by
    by_contra hle
    exact (not_le.mpr hq_lt_q')
      ((pow_le_two_mul_nth_prime_iff_le_extremalQ hm2 hmr hq'_prime).mp (not_lt.mp hle))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
  have hu_lt_q' : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) <
      (Nat.nth Nat.Prime (idx + 1) : ℝ) := by
    have hcast : 2 * (Nat.nth Nat.Prime k : ℝ) < (Nat.nth Nat.Prime (idx + 1) : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hq'_pow
    calc (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ))
        < ((Nat.nth Nat.Prime (idx + 1) : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) :=
          Real.rpow_lt_rpow h2pk_pos.le hcast (by positivity)
      _ = (Nat.nth Nat.Prime (idx + 1) : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have hq'_lt : (Nat.nth Nat.Prime (idx + 1) : ℝ) <
      (extremalQ k m : ℝ) * (1 + C₁ / Real.log (extremalQ k m : ℝ)) := by
    have hg := hgap idx; rw [hq_eq] at hg
    linarith [show (extremalQ k m : ℝ) * (1 + C₁ / Real.log (extremalQ k m : ℝ)) =
      (extremalQ k m : ℝ) + C₁ * (extremalQ k m : ℝ) / Real.log (extremalQ k m : ℝ) by ring]
  have hu_lt := hu_lt_q'.trans hq'_lt
  refine ⟨?_, hu_lt⟩
  have hfac_le : 1 + C₁ / Real.log (extremalQ k m : ℝ) ≤ 1 + C₁ / Real.log 2 := by gcongr
  have hu_le : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) ≤
      (extremalQ k m : ℝ) * (1 + C₁ / Real.log 2) :=
    hu_lt.le.trans (mul_le_mul_of_nonneg_left hfac_le hq_pos.le)
  have hlog_u : Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (m : ℝ) ≤
      Real.log (extremalQ k m : ℝ) + K := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos h2pk_pos _) hu_le
    rw [Real.log_rpow h2pk_pos, Real.log_mul hq_pos.ne' (by positivity)] at h1
    simpa [K, div_eq_mul_inv, mul_comm] using h1
  have hL_ge : Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ≤
      Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hm_le : (m : ℝ) ≤ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
      (Nat.cast_le.mpr hmr).trans (Nat.floor_le (Real.sqrt_nonneg _))
    calc Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) * (m : ℝ)
        ≤ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) *
            Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
          mul_le_mul_of_nonneg_left hm_le (Real.sqrt_nonneg _)
      _ = Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
          Real.mul_self_sqrt (zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)).le
  have hKmax : K ≤ max K 0 := le_max_left K 0
  linarith

/-- Uniform asymptotic for $q_{m,k}$ across all $2 \le m \le r_k$ (`(2.8)`). -/
theorem eventually_extremalQ_uniform_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m ∈ Finset.Icc 2 (extremalR k),
      (1 - ε) * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) ≤ (extremalQ k m : ℝ) ∧
      (extremalQ k m : ℝ) ≤ (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) := by
  obtain ⟨C₁, hC₁, hgap⟩ := exists_extremalQ_uniform_gap_bound
  have hsqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))))
      atTop atTop :=
    tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real))
  filter_upwards [hgap, hsqrt_top.eventually_ge_atTop (2 * (C₁ / ε))] with k hgk hk m hm
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmr : m ≤ extremalR k := (Finset.mem_Icc.mp hm).2
  refine ⟨?_, extremalQ_le_rpow hm2 hmr⟩
  have hq0 : 0 ≤ (extremalQ k m : ℝ) := Nat.cast_nonneg _
  have hu0 : 0 ≤ (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) := by positivity
  by_cases h1e : 0 ≤ 1 - ε
  · obtain ⟨hlogq, hu_lt⟩ := hgk m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ge : Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ≤
        Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hm_le : (m : ℝ) ≤ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
        (Nat.cast_le.mpr hmr).trans (Nat.floor_le (Real.sqrt_nonneg _))
      calc Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) * (m : ℝ)
          ≤ Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) *
              Real.sqrt (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
            mul_le_mul_of_nonneg_left hm_le (Real.sqrt_nonneg _)
        _ = Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
            Real.mul_self_sqrt (zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)).le
    have hlogq_ge : C₁ / ε ≤ Real.log (extremalQ k m : ℝ) := by linarith
    have hlogq_pos : 0 < Real.log (extremalQ k m : ℝ) := (div_pos hC₁ hε).trans_le hlogq_ge
    have ht_le : C₁ / Real.log (extremalQ k m : ℝ) ≤ ε :=
      (div_le_iff₀ hlogq_pos).mpr (by have := (div_le_iff₀ hε).mp hlogq_ge; linarith)
    have h1 : (1 - ε) * (1 + C₁ / Real.log (extremalQ k m : ℝ)) ≤ 1 := by
      nlinarith [div_nonneg hC₁.le hlogq_pos.le]
    calc (1 - ε) * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ))
        ≤ (1 - ε) * ((extremalQ k m : ℝ) * (1 + C₁ / Real.log (extremalQ k m : ℝ))) :=
          mul_le_mul_of_nonneg_left hu_lt.le h1e
      _ = (extremalQ k m : ℝ) * ((1 - ε) * (1 + C₁ / Real.log (extremalQ k m : ℝ))) := by ring
      _ ≤ (extremalQ k m : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hq0
      _ = (extremalQ k m : ℝ) := mul_one _
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1e) hu0).trans hq0

/-- Uniform power bound $(2 p_k)^{(n-1)/n} \le e^{2 C_1} q_{n,k}^{n-1}$ holding simultaneously for
all $2 \le n \le r_k$, used for both $2 \le m < r_k$ (`(2.17)`) and $m = r_k$ (`(2.18)`). -/
theorem exists_rpow_le_exp_mul_extremalQ_pow :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.Icc 2 (extremalR k),
      (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.exp (2 * C₁) * (extremalQ k n : ℝ) ^ (n - 1) := by
  obtain ⟨C₁, hC₁, hgap⟩ := exists_extremalQ_uniform_gap_bound
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [hgap] with k hgk n hn
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnr : n ≤ extremalR k := (Finset.mem_Icc.mp hn).2
  obtain ⟨hlogq, hu_lt⟩ := hgk n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
  have hL_pos : 0 < Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)
  have hlogq_pos : 0 < Real.log (extremalQ k n : ℝ) := by
    have : 0 < (1 / 2 : ℝ) * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (n : ℝ)) := by positivity
    linarith
  have hu_le : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (n : ℝ)) ≤
      (extremalQ k n : ℝ) * Real.exp (C₁ / Real.log (extremalQ k n : ℝ)) :=
    hu_lt.le.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (C₁ / Real.log (extremalQ k n : ℝ))]) (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg h2pk_pos.le _) hu_le (n - 1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2pk_pos.le, mul_comm (1 / (n : ℝ)),
    mul_one_div, mul_pow, ← Real.exp_nat_mul] at hpow
  refine hpow.trans ?_
  rw [mul_comm ((extremalQ k n : ℝ) ^ (n - 1))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnsq : (n : ℝ) ^ 2 ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    sq_le_log_two_mul_nth_prime hnr
  calc ((n - 1 : ℕ) : ℝ) * (C₁ / Real.log (extremalQ k n : ℝ))
      ≤ (n : ℝ) * (C₁ / Real.log (extremalQ k n : ℝ)) := by gcongr
    _ ≤ (n : ℝ) * (C₁ / ((1 / 2 : ℝ) *
          (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (n : ℝ)))) := by
        gcongr
    _ = 2 * C₁ * ((n : ℝ) ^ 2 / Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
        field_simp [hn_pos.ne', hL_pos.ne']
    _ ≤ 2 * C₁ * 1 := by gcongr; exact (div_le_one hL_pos).mpr hnsq
    _ = 2 * C₁ := mul_one _

/-- For $m = 2$, $q_{2,k} / \sqrt{2 p_k} \to 1$ as $k \to \infty$. -/
theorem tendsto_extremalQ_two_div_sqrt :
    Tendsto (fun k : ℕ ↦
      (extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((eventually_extremalQ_uniform_asymptotic (half_pos hε)).and
      (tendsto_extremalR.eventually_ge_atTop 2))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨huni, hr2⟩ := hK k hk
  obtain ⟨hlo, hhi⟩ := huni 2 (Finset.mem_Icc.mpr ⟨le_rfl, hr2⟩)
  have hsqrt_pos : 0 < Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos))
  rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  have hdiv_lo : 1 - ε / 2 ≤ (extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    (le_div_iff₀ hsqrt_pos).mpr hlo
  have hdiv_hi : (extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) ≤ 1 :=
    (div_le_one hsqrt_pos).mpr hhi
  constructor <;> linarith

/-- The second prime threshold $q_{2,k}$ diverges to $+\infty$. -/
theorem tendsto_extremalQ_two_atTop :
    Tendsto (fun k : ℕ ↦ (extremalQ k 2 : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real)
  refine (tendsto_extremalQ_two_div_sqrt.pos_mul_atTop zero_lt_one hsqrt).congr' ?_
  filter_upwards with k
  exact div_mul_cancel₀ _
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos))).ne'

/-- $\log q_{2,k} / \log p_k \to 1 / 2$ as $k \to \infty$. -/
theorem tendsto_log_extremalQ_two_div_log_nth_prime :
    Tendsto (fun k : ℕ ↦
      Real.log (extremalQ k 2 : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlogq_ratio : Tendsto (fun k : ℕ ↦
      Real.log ((extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_extremalQ_two_div_sqrt
    simpa [Function.comp_def, Real.log_one] using h
  have hlogp : Tendsto (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_nth_prime_real
  have h1 : Tendsto (fun k : ℕ ↦
      Real.log ((extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) /
        Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_zero] using
      hlogq_ratio.mul (tendsto_inv_atTop_zero.comp hlogp)
  have h2 : Tendsto (fun k : ℕ ↦
      (Real.log 2 / 2) / Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := Real.log 2 / 2)).mul (tendsto_inv_atTop_zero.comp hlogp)
  have hsum : Tendsto (fun k : ℕ ↦
      Real.log ((extremalQ k 2 : ℝ) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) /
        Real.log (Nat.nth Nat.Prime k : ℝ) +
      (Real.log 2 / 2) / Real.log (Nat.nth Nat.Prime k : ℝ) + (1 / 2 : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (h1.add h2).add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
  have hpk_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hlogp_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 :=
    (Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)).ne'
  have hq2_pos : 0 < (extremalQ k 2 : ℝ) :=
    Nat.cast_pos.mpr (extremalQ_prime (by norm_num) hr2).pos
  have hsqrt_pos : 0 < Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two hpk_pos)
  rw [Real.log_div hq2_pos.ne' hsqrt_pos.ne', Real.log_sqrt (by positivity),
    Real.log_mul two_ne_zero hpk_pos.ne']
  field_simp [hlogp_ne]
  ring

/-- The cutoff prime index $\nu_k$ such that $p_{\nu_k} = q_{r_k, k}$ from `(2.9)`. -/
noncomputable def extremalNu (k : ℕ) : ℕ :=
  Nat.count Nat.Prime (extremalQ k (extremalR k))

/-- Definitional unfolding of `extremalNu`. -/
theorem extremalNu_def (k : ℕ) :
    extremalNu k = Nat.count Nat.Prime (extremalQ k (extremalR k)) := by rfl

/-- When $1 \le r_k$, the $\nu_k$-th prime equals $q_{r_k, k}$. -/
theorem nth_prime_extremalNu {k : ℕ} (hr : 1 ≤ extremalR k) :
    Nat.nth Nat.Prime (extremalNu k) = extremalQ k (extremalR k) :=
  Nat.nth_count (extremalQ_prime hr le_rfl)

/-- When $2 \le r_k$, $\nu_k < k$. -/
theorem extremalNu_lt {k : ℕ} (hr : 2 ≤ extremalR k) : extremalNu k < k := by
  have hlt : extremalQ k (extremalR k) < Nat.nth Nat.Prime k := by
    rw [← extremalQ_one k]
    exact extremalQ_strictAntiOn k ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  rw [← nth_prime_extremalNu (by omega)] at hlt
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hlt

/-- When $1 \le r_k$, $\nu_k + 2 \le q_{r_k, k}$. -/
theorem extremalNu_add_two_le_extremalQ {k : ℕ} (hr : 1 ≤ extremalR k) :
    extremalNu k + 2 ≤ extremalQ k (extremalR k) := by
  rw [← nth_prime_extremalNu hr]
  exact Nat.add_two_le_nth_prime (extremalNu k)

/-- The prime exponent $\alpha_{j,k}$ from `(2.9)`. -/
noncomputable def extremalExp (k j : ℕ) : ℕ :=
  if j < extremalNu k then
    ⌊((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
      Real.log (Nat.nth Nat.Prime j : ℝ)⌋₊ - 1
  else
    ((Finset.Icc 1 (extremalR k)).filter
      (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)).max.getD 1

/-- Definitional unfolding of `extremalExp`. -/
theorem extremalExp_def (k j : ℕ) :
    extremalExp k j =
      if j < extremalNu k then
        ⌊((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
          Real.log (Nat.nth Nat.Prime j : ℝ)⌋₊ - 1
      else
        ((Finset.Icc 1 (extremalR k)).filter
          (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)).max.getD 1 := by rfl

/-- At the boundary index $j = \nu_k$, $\alpha_{\nu_k, k} = r_k$ (correcting the slip
`$\alpha_{\nu+1} = r$` in `arXiv:2201.02663v1`). -/
theorem extremalExp_extremalNu {k : ℕ} (hr : 2 ≤ extremalR k) :
    extremalExp k (extremalNu k) = extremalR k := by
  rw [extremalExp_def, ite_eq_right (lt_irrefl _)]
  have hfilt : (Finset.Icc 1 (extremalR k)).filter
      (fun m ↦ Nat.nth Nat.Prime (extremalNu k) ≤ extremalQ k m) =
      Finset.Icc 1 (extremalR k) := by
    rw [Finset.filter_eq_self]
    intro m hm
    rw [nth_prime_extremalNu (by omega)]
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hlt
    · exact le_rfl
    · exact (extremalQ_strictAntiOn k ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
        ⟨by omega, le_rfl⟩ hlt).le
  rw [hfilt, max_getD_eq_max' (Finset.nonempty_Icc.mpr (by omega))]
  exact (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
    fun m hm ↦ (Finset.mem_Icc.mp hm).2⟩

/-- For every $j < \nu_k$, $\alpha_{j,k} \ge r_k$. -/
theorem extremalR_le_extremalExp_of_lt {k j : ℕ} (hr : 2 ≤ extremalR k)
    (hj : j < extremalNu k) :
    extremalR k ≤ extremalExp k j := by
  rw [extremalExp_def, ite_eq_left hj]
  have hpj_lt : Nat.nth Nat.Prime j < extremalQ k (extremalR k) := by
    rw [← nth_prime_extremalNu (by omega)]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
  have hlogj : 0 < Real.log (Nat.nth Nat.Prime j : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime j).one_lt)
  have hlogq : Real.log (Nat.nth Nat.Prime j : ℝ) < Real.log (extremalQ k (extremalR k) : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos) (Nat.cast_lt.mpr hpj_lt)
  have hge : ((extremalR k + 1 : ℕ) : ℝ) ≤
      ((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
        Real.log (Nat.nth Nat.Prime j : ℝ) := by
    rw [le_div_iff₀ hlogj, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hlogq.le (by positivity)
  have hfl := Nat.le_floor hge
  omega

/-- For every $\nu_k < j \le k$, $\alpha_{j,k} < r_k$. -/
theorem extremalExp_lt_extremalR {k j : ℕ} (hr : 2 ≤ extremalR k)
    (hj1 : extremalNu k < j) (hj2 : j ≤ k) :
    extremalExp k j < extremalR k := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [extremalExp_def, ite_eq_right (by omega)]
  set S := (Finset.Icc 1 (extremalR k)).filter
    (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)
  have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [extremalQ_one]; exact hmono.monotone hj2⟩⟩
  rw [max_getD_eq_max' hne]
  have hmax_mem := Finset.max'_mem S hne
  have hle_r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2
  have hne_r : S.max' hne ≠ extremalR k := by
    intro heq
    have hp_le := (Finset.mem_filter.mp hmax_mem).2
    rw [heq, ← nth_prime_extremalNu (by omega), hmono.le_iff_le] at hp_le
    omega
  exact lt_of_le_of_ne hle_r hne_r

/-- Band characterization `(2.9)`(3): for $1 \le m < r_k$ and $j \le k$, $\alpha_{j,k} = m$
holds if and only if $q_{m+1, k} < p_j \le q_{m, k}$. -/
theorem extremalExp_eq_iff {k j m : ℕ} (hr : 2 ≤ extremalR k)
    (hm1 : 1 ≤ m) (hmr : m < extremalR k) (hj : j ≤ k) :
    extremalExp k j = m ↔
      extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j ≤ extremalQ k m := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  by_cases hjnu : j < extremalNu k
  · have hge := extremalR_le_extremalExp_of_lt hr hjnu
    have hpj_lt : Nat.nth Nat.Prime j < extremalQ k (m + 1) := by
      have h1 : Nat.nth Nat.Prime j < extremalQ k (extremalR k) := by
        rw [← nth_prime_extremalNu (by omega)]; exact hmono hjnu
      have h2 : extremalQ k (extremalR k) ≤ extremalQ k (m + 1) := by
        rcases eq_or_lt_of_le (show m + 1 ≤ extremalR k by omega) with h | h
        · rw [h]
        · exact (extremalQ_strictAntiOn k ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ h).le
      exact h1.trans_le h2
    constructor <;> intro h <;> omega
  · rw [extremalExp_def, ite_eq_right hjnu]
    set S := (Finset.Icc 1 (extremalR k)).filter
      (fun n ↦ Nat.nth Nat.Prime j ≤ extremalQ k n)
    have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [extremalQ_one]; exact hmono.monotone hj⟩⟩
    rw [max_getD_eq_max' hne, Finset.max'_eq_iff S hne m]
    constructor
    · rintro ⟨hmS, hmax⟩
      refine ⟨?_, (Finset.mem_filter.mp hmS).2⟩
      by_contra hle
      have := hmax (m + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩)
      omega
    · rintro ⟨hlt, hle⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmr.le⟩, hle⟩, fun n hn ↦ ?_⟩
      obtain ⟨hnIcc, hpn⟩ := Finset.mem_filter.mp hn
      by_contra hgt
      have hqn_le : extremalQ k n ≤ extremalQ k (m + 1) := by
        rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with rfl | hlt'
        · exact le_rfl
        · exact (extremalQ_strictAntiOn k ⟨by omega, by omega⟩
            ⟨(Finset.mem_Icc.mp hnIcc).1, (Finset.mem_Icc.mp hnIcc).2⟩ hlt').le
      omega

/-- At the top index $j = k$, $\alpha_{k, k} = 1$. -/
theorem extremalExp_self {k : ℕ} (hr : 2 ≤ extremalR k) : extremalExp k k = 1 :=
  (extremalExp_eq_iff hr le_rfl (by omega) le_rfl).mpr
    ⟨by simpa [extremalQ_one] using extremalQ_succ_lt le_rfl (by omega), by simp⟩

/-- The exponent sequence $j \mapsto \alpha_{j,k}$ is antitone on $0 \le j \le k$. -/
theorem extremalExp_antitone_step {k j : ℕ} (hr : 2 ≤ extremalR k) (hj : j < k) :
    extremalExp k (j + 1) ≤ extremalExp k j := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  by_cases h1 : j + 1 < extremalNu k
  · rw [extremalExp_def, ite_eq_left h1, extremalExp_def, ite_eq_left (by omega)]
    have hlogj : 0 < Real.log (Nat.nth Nat.Prime j : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime j).one_lt)
    have hlog_le : Real.log (Nat.nth Nat.Prime j : ℝ) ≤
        Real.log (Nat.nth Nat.Prime (j + 1) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos)
        (Nat.cast_le.mpr (hmono (Nat.lt_succ_self j)).le)
    have hnum_nonneg : 0 ≤ (extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ) :=
      mul_nonneg (by positivity)
        (Real.log_nonneg (Nat.one_le_cast.mpr (extremalQ_prime (by omega) le_rfl).one_lt.le))
    exact Nat.sub_le_sub_right
      (Nat.floor_mono (div_le_div_of_nonneg_left hnum_nonneg hlogj hlog_le)) 1
  · by_cases h2 : j < extremalNu k
    · have hjnu : j + 1 = extremalNu k := by omega
      rw [hjnu, extremalExp_extremalNu hr]
      exact extremalR_le_extremalExp_of_lt hr h2
    · rw [extremalExp_def, ite_eq_right h1, extremalExp_def, ite_eq_right h2]
      set S₁ := (Finset.Icc 1 (extremalR k)).filter
        (fun m ↦ Nat.nth Nat.Prime (j + 1) ≤ extremalQ k m)
      set S₀ := (Finset.Icc 1 (extremalR k)).filter
        (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)
      have hne₁ : S₁.Nonempty := ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
          rw [extremalQ_one]; exact hmono.monotone (by omega)⟩⟩
      have hsub : S₁ ⊆ S₀ := fun m hm ↦ by
        obtain ⟨hmI, hle⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hmI, (hmono (Nat.lt_succ_self j)).le.trans hle⟩
      have hne₀ : S₀.Nonempty := hne₁.mono hsub
      rw [max_getD_eq_max' hne₁, max_getD_eq_max' hne₀]
      exact Finset.max'_subset hne₁ hsub

/-- Every exponent $\alpha_{j,k}$ for $j \le k$ is at least $1$. -/
theorem extremalExp_pos {k j : ℕ} (hr : 2 ≤ extremalR k) (hj : j ≤ k) :
    1 ≤ extremalExp k j := by
  have hanti : ∀ d : ℕ, j + d ≤ k → extremalExp k (j + d) ≤ extremalExp k j := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      have hlt : j + d < k := by omega
      exact (extremalExp_antitone_step hr hlt).trans (ih hlt.le)
  have h1 := hanti (k - j) (by omega)
  rw [Nat.add_sub_of_le hj, extremalExp_self hr] at h1
  exact h1

/-- The extremal integer $N_k^*$ from `(2.10)`, falling back to $p_k$ for small $k$ with
$r_k < 2$ so that $\mathrm{gpf}(N_k^*) = p_k$ holds for every $k \in \mathbb{N}$. -/
noncomputable def extremalNumber (k : ℕ) : ℕ :=
  if 2 ≤ extremalR k ∧ 2 ^ extremalR k ≤ 2 * Nat.nth Nat.Prime k then
    ∏ j ∈ Finset.range (k + 1), (Nat.nth Nat.Prime j) ^ (extremalExp k j)
  else
    Nat.nth Nat.Prime k

/-- Definitional unfolding of `extremalNumber`. -/
theorem extremalNumber_def (k : ℕ) :
    extremalNumber k =
      if 2 ≤ extremalR k ∧ 2 ^ extremalR k ≤ 2 * Nat.nth Nat.Prime k then
        ∏ j ∈ Finset.range (k + 1), (Nat.nth Nat.Prime j) ^ (extremalExp k j)
      else
        Nat.nth Nat.Prime k := by rfl

/-- Whenever $2 \le r_k$, `extremalNumber k` equals the prime-power product
$\prod_{j=0}^k p_j^{\alpha_{j,k}}$. -/
theorem extremalNumber_eq_prod {k : ℕ} (hr : 2 ≤ extremalR k) :
    extremalNumber k = ∏ j ∈ Finset.range (k + 1), (Nat.nth Nat.Prime j) ^ (extremalExp k j) := by
  rw [extremalNumber_def, ite_eq_left ⟨hr, two_pow_le_two_mul_nth_prime k le_rfl⟩]

/-- For every $k \in \mathbb{N}$, the greatest prime factor of $N_k^*$ is $p_k$. -/
theorem greatestPrimeFactor_extremalNumber (k : ℕ) :
    (extremalNumber k).greatestPrimeFactor = Nat.nth Nat.Prime k := by
  by_cases hr : 2 ≤ extremalR k
  · have hprod := extremalNumber_eq_prod hr
    have hpos : 0 < extremalExp k k := by rw [extremalExp_self hr]; exact zero_lt_one
    exact (greatestPrimeFactor_and_factorization_eq_of_eq_prod_range_nth_prime hpos hprod).1
  · rw [extremalNumber_def, ite_eq_right (fun h ↦ hr h.1)]
    exact (Nat.prime_nth_prime k).greatestPrimeFactor

/-- For every $k \ge 1$, $3 \le N_k^*$. -/
theorem three_le_extremalNumber {k : ℕ} (hk : 1 ≤ k) : 3 ≤ extremalNumber k := by
  have h3 : 3 ≤ Nat.nth Nat.Prime k := by have := Nat.add_two_le_nth_prime k; omega
  by_cases hr : 2 ≤ extremalR k
  · have hprod := extremalNumber_eq_prod hr
    have hN_pos : 0 < extremalNumber k := by
      rw [hprod]; exact Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_nth_prime j).pos _
    have hpk_dvd : Nat.nth Nat.Prime k ∣ extremalNumber k := by
      rw [hprod]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      rw [extremalExp_self hr, pow_one]
    exact h3.trans (Nat.le_of_dvd hN_pos hpk_dvd)
  · rw [extremalNumber_def, ite_eq_right (fun h ↦ hr h.1)]
    exact h3

private lemma primorial_extremalQ_eq_prod {k m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ extremalR k) :
    primorial (extremalQ k m) =
      ∏ j ∈ Finset.range (k + 1), if Nat.nth Nat.Prime j ≤ extremalQ k m then
        Nat.nth Nat.Prime j else 1 := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq_le : extremalQ k m ≤ Nat.nth Nat.Prime k := by
    rw [← extremalQ_one k]
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact le_rfl
    · exact (extremalQ_strictAntiOn k ⟨le_rfl, by omega⟩ ⟨hm1, hmr⟩ hlt).le
  rw [primorial, ← Finset.prod_filter]
  refine Finset.prod_bij (fun p _ ↦ Nat.count Nat.Prime p) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp_ran, hpr⟩ := Finset.mem_filter.mp hp
    have hp_le : p ≤ extremalQ k m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_ran)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [Nat.nth_count hpr]⟩
    have hle : p ≤ Nat.nth Nat.Prime k := hp_le.trans hq_le
    rw [← Nat.nth_count hpr, hmono.le_iff_le] at hle
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [← Nat.nth_count (Finset.mem_filter.mp hp₁).2,
      ← Nat.nth_count (Finset.mem_filter.mp hp₂).2, h]
  · intro j hj
    obtain ⟨_, hle⟩ := Finset.mem_filter.mp hj
    exact ⟨Nat.nth Nat.Prime j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Nat.prime_nth_prime j⟩,
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j⟩
  · intro p hp; exact (Nat.nth_count (Finset.mem_filter.mp hp).2).symm

/-- Exact primorial factorization `(2.10)` of $N_k^*$ whenever $2 \le r_k$. -/
theorem extremalNumber_eq_prod_primorial {k : ℕ} (hr : 2 ≤ extremalR k) :
    extremalNumber k =
      (∏ m ∈ Finset.Icc 1 (extremalR k), primorial (extremalQ k m)) *
      (∏ j ∈ Finset.range (extremalNu k),
        (Nat.nth Nat.Prime j) ^ (extremalExp k j - extremalR k)) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnu_lt : extremalNu k < k := extremalNu_lt hr
  rw [extremalNumber_eq_prod hr]
  have h1 : ∏ m ∈ Finset.Icc 1 (extremalR k), primorial (extremalQ k m) =
      ∏ j ∈ Finset.range (k + 1),
        (Nat.nth Nat.Prime j) ^
          ((Finset.Icc 1 (extremalR k)).filter
            (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)).card := by
    calc ∏ m ∈ Finset.Icc 1 (extremalR k), primorial (extremalQ k m)
        = ∏ m ∈ Finset.Icc 1 (extremalR k),
            ∏ j ∈ Finset.range (k + 1),
              if Nat.nth Nat.Prime j ≤ extremalQ k m then Nat.nth Nat.Prime j else 1 :=
          Finset.prod_congr rfl fun m hm ↦
            primorial_extremalQ_eq_prod (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      _ = ∏ j ∈ Finset.range (k + 1),
            ∏ m ∈ Finset.Icc 1 (extremalR k),
              if Nat.nth Nat.Prime j ≤ extremalQ k m then Nat.nth Nat.Prime j else 1 :=
          Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun j _ ↦ by rw [← Finset.prod_filter, Finset.prod_const]
  have h2 : ∏ j ∈ Finset.range (extremalNu k),
        (Nat.nth Nat.Prime j) ^ (extremalExp k j - extremalR k) =
      ∏ j ∈ Finset.range (k + 1),
        if j < extremalNu k then
          (Nat.nth Nat.Prime j) ^ (extremalExp k j - extremalR k) else 1 := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjnu : j < extremalNu k
  · rw [ite_eq_left hjnu, ← pow_add]
    have hfilt : (Finset.Icc 1 (extremalR k)).filter
        (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m) = Finset.Icc 1 (extremalR k) := by
      rw [Finset.filter_eq_self]
      intro m hm
      have hlt : Nat.nth Nat.Prime j < extremalQ k (extremalR k) := by
        rw [← nth_prime_extremalNu (by omega)]; exact hmono hjnu
      have hqm : extremalQ k (extremalR k) ≤ extremalQ k m := by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hlt'
        · exact le_rfl
        · exact (extremalQ_strictAntiOn k ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
            ⟨by omega, le_rfl⟩ hlt').le
      exact hlt.le.trans hqm
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.add_sub_of_le (extremalR_le_extremalExp_of_lt hr hjnu)]
  · rw [ite_eq_right hjnu, mul_one]
    congr 1
    set S := (Finset.Icc 1 (extremalR k)).filter (fun m ↦ Nat.nth Nat.Prime j ≤ extremalQ k m)
    have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [extremalQ_one]; exact hmono.monotone hjk⟩⟩
    have hexp_eq : extremalExp k j = S.max' hne := by
      rw [extremalExp_def, ite_eq_right hjnu, max_getD_eq_max' hne]
    have hSeq : S = Finset.Icc 1 (extremalExp k j) := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm
        exact ⟨hm.1.1, hexp_eq ▸ Finset.le_max' S m (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr hm.1, hm.2⟩)⟩
      · intro hm
        have hmem_max : extremalExp k j ∈ S := hexp_eq ▸ Finset.max'_mem S hne
        have hmax_le_r : extremalExp k j ≤ extremalR k :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem_max).1).2
        refine ⟨⟨hm.1, hm.2.trans hmax_le_r⟩, (Finset.mem_filter.mp hmem_max).2.trans ?_⟩
        rcases eq_or_lt_of_le hm.2 with rfl | hlt
        · exact le_rfl
        · exact (extremalQ_strictAntiOn k ⟨hm.1, hm.2.trans hmax_le_r⟩
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmem_max).1).1, hmax_le_r⟩ hlt).le
    rw [hSeq, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### Section 2 `(2.11)`: Logarithm Asymptotic for $N_k^*$ -/

/-- Exact logarithm identity `(2.11)` whenever $2 \le r_k$. -/
theorem log_extremalNumber_eq {k : ℕ} (hr : 2 ≤ extremalR k) :
    Real.log (extremalNumber k : ℝ) =
      (∑ m ∈ Finset.Icc 1 (extremalR k), Chebyshev.theta (extremalQ k m)) +
      (∑ j ∈ Finset.range (extremalNu k),
        ((extremalExp k j - extremalR k : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)) := by
  rw [extremalNumber_eq_prod_primorial hr, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have h1ne : (∏ m ∈ Finset.Icc 1 (extremalR k), (primorial (extremalQ k m) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (primorial_ne_zero _)
  have h2ne : (∏ j ∈ Finset.range (extremalNu k),
      (((Nat.nth Nat.Prime j) ^ (extremalExp k j - extremalR k) : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_nth_prime j).ne_zero)
  rw [Real.log_mul h1ne h2ne,
    Real.log_prod (fun m _ ↦ Nat.cast_ne_zero.mpr (primorial_ne_zero _)),
    Real.log_prod (fun j _ ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_nth_prime j).ne_zero))]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]

/-- Asymptotic `(2.11)`: $(\log N_k^* - \theta(p_k)) / \sqrt{2 p_k} \to 1$ as $k \to \infty$. -/
theorem tendsto_log_extremalNumber_sub_theta_div_sqrt :
    Tendsto (fun k : ℕ ↦
      (Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 1) := by
  have htwo_pk : Tendsto (fun k : ℕ ↦ 2 * (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real
  have hm2 : Tendsto (fun k : ℕ ↦
      Chebyshev.theta (extremalQ k 2) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 1) := by
    have hprod := (Chebyshev.tendsto_theta_div_self_atTop.comp tendsto_extremalQ_two_atTop).mul
      tendsto_extremalQ_two_div_sqrt
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
    simp only [Function.comp_apply]
    have hq_ne : (extremalQ k 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (extremalQ_prime (by norm_num) hr2).ne_zero
    field_simp [hq_ne]
  have hlog_div : ∀ α : ℝ, 0 < α →
      Tendsto (fun k : ℕ ↦
        Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ α)
        atTop (𝓝 0) := fun α hα ↦
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp htwo_pk
  have hrest : Tendsto (fun k : ℕ ↦
      (∑ m ∈ Finset.Icc 3 (extremalR k), Chebyshev.theta (extremalQ k m)) /
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 0) := by
    have hub : Tendsto (fun k : ℕ ↦
        Real.log 4 * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
          (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (hlog_div (1 / 6) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards with k
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Chebyshev.theta_nonneg _) (Real.sqrt_nonneg _)
    · filter_upwards with k
      have h2pk_ge1 : (1 : ℝ) ≤ 2 * (Nat.nth Nat.Prime k : ℝ) := by
        have := Nat.ofNat_le_cast (α := ℝ).mpr (Nat.prime_nth_prime k).two_le; linarith
      have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) := by linarith
      have hsum_le : ∑ m ∈ Finset.Icc 3 (extremalR k), Chebyshev.theta (extremalQ k m) ≤
          (extremalR k : ℝ) * (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ)) := by
        calc _ ≤ ∑ _m ∈ Finset.Icc 3 (extremalR k),
                Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
              have hmr : m ≤ extremalR k := (Finset.mem_Icc.mp hm).2
              calc Chebyshev.theta (extremalQ k m)
                  ≤ Real.log 4 * (extremalQ k m : ℝ) :=
                    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
                _ ≤ Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / (m : ℝ)) := by
                    gcongr; exact extremalQ_le_rpow (by omega) hmr
                _ ≤ Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ) := by
                    gcongr
                    exact_mod_cast hm3
          _ = ((Finset.Icc 3 (extremalR k)).card : ℝ) *
                (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (extremalR k : ℝ) *
                (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ)) := by
              have hcard : (Finset.Icc 3 (extremalR k)).card ≤ extremalR k := by
                rw [Nat.card_Icc]; omega
              gcongr
      have hr_le := extremalR_le_log_two_mul_nth_prime k
      calc _ ≤ ((extremalR k : ℝ) *
              (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ))) /
              Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
        _ ≤ (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) *
              (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ))) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]; gcongr
        _ = Real.log 4 * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ)) := by
            have hdiv : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ) /
                (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) =
                1 / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_sub h2pk_pos, show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6) by norm_num,
                Real.rpow_neg h2pk_pos.le, ← one_div]
            calc (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) *
                    (Real.log 4 * (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ))) /
                    (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ)
                = Real.log 4 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) *
                    ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 3 : ℝ) /
                      (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ)) := by ring
              _ = _ := by rw [hdiv]; ring
  have hF : Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.range (extremalNu k),
        ((extremalExp k j - extremalR k : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)) /
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 0) := by
    have hub : Tendsto (fun k : ℕ ↦
        2 * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
          (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (hlog_div (1 / 4) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards with k
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime j).one_lt.le)))
        (Real.sqrt_nonneg _)
    · filter_upwards [tendsto_extremalR.eventually_ge_atTop 4] with k hr4
      have h2pk_ge1 : (1 : ℝ) ≤ 2 * (Nat.nth Nat.Prime k : ℝ) := by
        have := Nat.ofNat_le_cast (α := ℝ).mpr (Nat.prime_nth_prime k).two_le; linarith
      have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) := by linarith
      have hr_pos : (0 : ℝ) < (extremalR k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqr_pos : 0 < (extremalQ k (extremalR k) : ℝ) :=
        Nat.cast_pos.mpr (extremalQ_prime (by omega) le_rfl).pos
      have hqr_le := extremalQ_le_rpow (k := k) (m := extremalR k) (by omega) le_rfl
      have hlog_qr : Real.log (extremalQ k (extremalR k) : ℝ) ≤
          Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (extremalR k : ℝ) := by
        have h := Real.log_le_log hqr_pos hqr_le
        rw [Real.log_rpow h2pk_pos] at h
        simpa [div_eq_mul_inv, mul_comm] using h
      have hH_le : (extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ) ≤
          2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
        have h1 : (extremalR k + 1 : ℝ) / (extremalR k : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hr_pos]
          have : (1 : ℝ) ≤ (extremalR k : ℝ) := by exact_mod_cast (by omega : 1 ≤ extremalR k)
          linarith
        calc (extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)
            ≤ (extremalR k + 1 : ℝ) *
                (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) / (extremalR k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_qr (by positivity)
          _ = ((extremalR k + 1 : ℝ) / (extremalR k : ℝ)) *
                Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by ring
          _ ≤ 2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
              mul_le_mul_of_nonneg_right h1
                (zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)).le
      have hsum_le : ∑ j ∈ Finset.range (extremalNu k),
            ((extremalExp k j - extremalR k : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) ≤
          (extremalNu k : ℝ) * (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
        calc _ ≤ ∑ _j ∈ Finset.range (extremalNu k),
                (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjnu : j < extremalNu k := Finset.mem_range.mp hj
              have hlogj : 0 < Real.log (Nat.nth Nat.Prime j : ℝ) :=
                Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime j).one_lt)
              have hexp_le : ((extremalExp k j - extremalR k : ℕ) : ℝ) ≤
                  ((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
                    Real.log (Nat.nth Nat.Prime j : ℝ) := by
                have hnat : extremalExp k j - extremalR k ≤
                    ⌊((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
                      Real.log (Nat.nth Nat.Prime j : ℝ)⌋₊ := by
                  rw [extremalExp_def, ite_eq_left hjnu]; omega
                refine (Nat.cast_le.mpr hnat).trans (Nat.floor_le ?_)
                exact div_nonneg (mul_nonneg (by positivity)
                  (Real.log_nonneg (Nat.one_le_cast.mpr
                    (extremalQ_prime (by omega) le_rfl).one_lt.le))) hlogj.le
              calc _ ≤ (((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
                      Real.log (Nat.nth Nat.Prime j : ℝ)) * Real.log (Nat.nth Nat.Prime j : ℝ) :=
                    mul_le_mul_of_nonneg_right hexp_le hlogj.le
                _ = (extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ) :=
                    div_mul_cancel₀ _ hlogj.ne'
                _ ≤ 2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := hH_le
          _ = (extremalNu k : ℝ) * (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnu_q : extremalNu k ≤ extremalQ k (extremalR k) := by
        have := extremalNu_add_two_le_extremalQ (k := k) (by omega); omega
      have hnu_le : (extremalNu k : ℝ) ≤ (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) :=
        ((Nat.cast_le.mpr hnu_q).trans hqr_le).trans (Real.rpow_le_rpow_of_exponent_le h2pk_ge1
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hr4)))
      calc _ ≤ ((extremalNu k : ℝ) * (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))) /
              Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
        _ ≤ ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) *
              (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            gcongr
            exact mul_nonneg zero_le_two (zero_lt_one.trans (one_lt_log_two_mul_nth_prime k)).le
        _ = 2 * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ)) := by
            have hdiv : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) /
                (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) =
                1 / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_sub h2pk_pos, show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4) by norm_num,
                Real.rpow_neg h2pk_pos.le, ← one_div]
            calc ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) *
                    (2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))) /
                    (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ)
                = 2 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) *
                    ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 4 : ℝ) /
                      (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ)) := by ring
              _ = _ := by rw [hdiv]; ring
  have hcomb : Tendsto (fun k : ℕ ↦
      Chebyshev.theta (extremalQ k 2) / Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) +
      (∑ m ∈ Finset.Icc 3 (extremalR k), Chebyshev.theta (extremalQ k m)) /
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) +
      (∑ j ∈ Finset.range (extremalNu k),
        ((extremalExp k j - extremalR k : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)) /
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 1) := by
    simpa using (hm2.add hrest).add hF
  refine hcomb.congr' ?_
  filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
  rw [log_extremalNumber_eq hr2]
  have hsplit : ∑ m ∈ Finset.Icc 1 (extremalR k), Chebyshev.theta (extremalQ k m) =
      Chebyshev.theta (Nat.nth Nat.Prime k) + Chebyshev.theta (extremalQ k 2) +
        ∑ m ∈ Finset.Icc 3 (extremalR k), Chebyshev.theta (extremalQ k m) := by
    have hIcc1 : Finset.Icc 1 (extremalR k) = insert 1 (Finset.Icc 2 (extremalR k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 2 (extremalR k) = insert 2 (Finset.Icc 3 (extremalR k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp), extremalQ_one]
    ring
  rw [hsplit]
  ring

/-! ### Section 2 `(2.12)`–`(2.13)`: Decomposition of $\log G(N_k^*)$ and MVT for $V_k$ -/

/-- The prime-power correction sum $U_k := \sum_{j=0}^k \log(p_j^{\alpha_{j,k}+1} /
(p_j^{\alpha_{j,k}+1} - 1))$ from `(2.12)`. -/
noncomputable def extremalTailSum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
      ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1))

/-- Definitional unfolding of `extremalTailSum`. -/
theorem extremalTailSum_def (k : ℕ) :
    extremalTailSum k =
      ∑ j ∈ Finset.range (k + 1),
        Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1)) := by rfl

/-- Exact decomposition `(2.12)` of $\log G(N_k^*)$ whenever $2 \le r_k$. -/
theorem log_robinQuotient_extremalNumber_eq {k : ℕ} (hr : 2 ≤ extremalR k) :
    Real.log (extremalNumber k).robinQuotient =
      PaperLib.EulerProduct.mertensLogSum (Nat.nth Nat.Prime k) - extremalTailSum k -
        Real.log (Real.log (Real.log (extremalNumber k : ℝ))) := by
  have hprod := extremalNumber_eq_prod hr
  have hN_pos : 0 < extremalNumber k := by
    rw [hprod]; exact Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_nth_prime j).pos _
  have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
  have hN_gt_e : Real.exp 1 < (extremalNumber k : ℝ) := by
    have hL4 : (4 : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
      have := sq_le_log_two_mul_nth_prime hr; norm_num at this; exact this
    have h2pk : Real.exp 4 ≤ 2 * (Nat.nth Nat.Prime k : ℝ) :=
      (Real.le_log_iff_exp_le h2pk_pos).mp hL4
    have hexp3 : (2 : ℝ) < Real.exp 3 := by
      linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
    have hexp4 : 2 * Real.exp 1 < Real.exp 4 := by
      have : Real.exp 4 = Real.exp 3 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hpk_dvd : Nat.nth Nat.Prime k ∣ extremalNumber k := by
      rw [hprod]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      rw [extremalExp_self hr, pow_one]
    have hpk_le : (Nat.nth Nat.Prime k : ℝ) ≤ (extremalNumber k : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hN_pos hpk_dvd)
    linarith
  have hlogN_gt1 : 1 < Real.log (extremalNumber k : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hN_gt_e
  have hloglogN_pos : 0 < Real.log (Real.log (extremalNumber k : ℝ)) := Real.log_pos hlogN_gt1
  have hab_pos : 0 < ((extremalNumber k).abundancyIndex : ℝ) := by
    exact_mod_cast Nat.abundancyIndex_pos hN_pos
  rw [Nat.robinQuotient_def, Real.log_div hab_pos.ne' hloglogN_pos.ne']
  congr 1
  have hN_gt1 : 1 < extremalNumber k := by
    have h1 : (1 : ℝ) < (extremalNumber k : ℝ) :=
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (1 : ℝ) < Real.exp 1).trans
        hN_gt_e
    exact_mod_cast h1
  have hfact := greatestPrimeFactor_and_factorization_eq_of_eq_prod_range_nth_prime
    (by rw [extremalExp_self hr]; exact zero_lt_one) hprod
  have hsig := cast_sigma_one_eq_prod_range_nth_prime_pow_sub_div hN_gt1 hfact.1
  have hsig' : (ArithmeticFunction.sigma 1 (extremalNumber k) : ℝ) =
      ∏ j ∈ Finset.range (k + 1),
        (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1) /
          ((Nat.nth Nat.Prime j : ℝ) - 1)) := by
    rw [hsig]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [← hfact.2 j hj]
  have hab_eq : ((extremalNumber k).abundancyIndex : ℝ) =
      ∏ j ∈ Finset.range (k + 1),
        (((Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) /
          (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
            ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1))) := by
    rw [Nat.abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      hsig', hprod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_pow]
    have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hp_pos : 0 < (Nat.nth Nat.Prime j : ℝ) := by linarith
    have hp1_ne : (Nat.nth Nat.Prime j : ℝ) - 1 ≠ 0 := by linarith
    have hpow_gt1 : 1 < (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) :=
      one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _)
    have hpow_ne : (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    have hpow1_ne : (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1 ≠ 0 := by linarith
    rw [pow_succ]
    field_simp [hp_pos.ne', hp1_ne, hpow_ne, hpow1_ne]
  rw [hab_eq, Real.log_prod, PaperLib.EulerProduct.mertensLogSum_nth_prime, extremalTailSum_def,
    ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hpow_gt1 : 1 < (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) :=
      one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _)
    exact Real.log_div (div_pos (by linarith) (by linarith)).ne'
      (div_pos (by linarith) (by linarith)).ne'
  · intro j _
    have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hpow_gt1 : 1 < (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) :=
      one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _)
    exact (div_pos (div_pos (by linarith) (by linarith))
      (div_pos (by linarith) (by linarith))).ne'

/-- Mean-value asymptotic `(2.13)` for $V_k - \log\log\theta(p_k)$. -/
theorem tendsto_log_log_log_extremalNumber_sub_log_log_theta_mul :
    Tendsto (fun k : ℕ ↦
      (Real.log (Real.log (Real.log (extremalNumber k : ℝ))) -
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)))) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by
  have htheta_div : Tendsto (fun k : ℕ ↦
      Chebyshev.theta (Nat.nth Nat.Prime k) / (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_self_atTop.comp tendsto_nth_prime_real
  have hdiff_sqrt : Tendsto (fun k : ℕ ↦
      (Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    have h := tendsto_log_extremalNumber_sub_theta_div_sqrt.mul_const (Real.sqrt 2)
    rw [one_mul] at h
    refine h.congr fun k ↦ ?_
    rw [Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hsqrt_div : Tendsto (fun k : ℕ ↦
      Real.sqrt (Nat.nth Nat.Prime k : ℝ) / (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).comp tendsto_nth_prime_real).congr
      fun k ↦ ?_
    have hp_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hs_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := Real.sqrt_pos.mpr hp_pos
    rw [Function.comp_apply, Function.comp_apply, inv_eq_one_div, eq_div_iff hp_pos.ne',
      one_div_mul_eq_div, div_eq_iff hs_pos.ne', Real.mul_self_sqrt hp_pos.le]
  have hlogN_div : Tendsto (fun k : ℕ ↦
      Real.log (extremalNumber k : ℝ) / (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) := by
    have h := htheta_div.add (hdiff_sqrt.mul hsqrt_div)
    rw [mul_zero, add_zero] at h
    refine h.congr fun k ↦ ?_
    have hp_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hs_ne : Real.sqrt (Nat.nth Nat.Prime k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    field_simp [hp_pos.ne', hs_ne]
    ring
  have hlog_ratio : ∀ f : ℕ → ℝ,
      Tendsto (fun k ↦ f k / (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) →
      Tendsto (fun k ↦ Real.log (f k) / Real.log (Nat.nth Nat.Prime k : ℝ)) atTop (𝓝 1) := by
    intro f hf
    have hlogp : Tendsto (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_nth_prime_real
    have h1 : Tendsto (fun k ↦ Real.log (f k / (Nat.nth Nat.Prime k : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hf
    have h2 : Tendsto (fun k ↦
        Real.log (f k / (Nat.nth Nat.Prime k : ℝ)) / Real.log (Nat.nth Nat.Prime k : ℝ) + 1)
        atTop (𝓝 1) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (h1.mul (tendsto_inv_atTop_zero.comp hlogp)).add tendsto_const_nhds
    refine h2.congr' ?_
    filter_upwards [hf.eventually (Ioi_mem_nhds zero_lt_one)] with k hfk
    have hp_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hfk_pos : 0 < f k := (div_pos_iff_of_pos_right hp_pos).mp hfk
    have hlogp_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 :=
      (Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)).ne'
    rw [Real.log_div hfk_pos.ne' hp_pos.ne']
    field_simp [hlogp_ne]
    ring
  have hlog_theta_ratio := hlog_ratio (fun k ↦ Chebyshev.theta (Nat.nth Nat.Prime k)) htheta_div
  have hlog_logN_ratio := hlog_ratio (fun k ↦ Real.log (extremalNumber k : ℝ)) hlogN_div
  have hlo_lim : Tendsto (fun k : ℕ ↦
      ((Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (Nat.nth Nat.Prime k : ℝ)) /
      ((Real.log (extremalNumber k : ℝ) / (Nat.nth Nat.Prime k : ℝ)) *
        (Real.log (Real.log (extremalNumber k : ℝ)) / Real.log (Nat.nth Nat.Prime k : ℝ))))
      atTop (𝓝 (Real.sqrt 2)) := by
    simpa [Pi.div_def, mul_one, div_one] using
      hdiff_sqrt.div (hlogN_div.mul hlog_logN_ratio) (by norm_num : (1 : ℝ) * 1 ≠ 0)
  have hhi_lim : Tendsto (fun k : ℕ ↦
      ((Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (Nat.nth Nat.Prime k : ℝ)) /
      ((Chebyshev.theta (Nat.nth Nat.Prime k) / (Nat.nth Nat.Prime k : ℝ)) *
        (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)) / Real.log (Nat.nth Nat.Prime k : ℝ))))
      atTop (𝓝 (Real.sqrt 2)) := by
    simpa [Pi.div_def, mul_one, div_one] using
      hdiff_sqrt.div (htheta_div.mul hlog_theta_ratio) (by norm_num : (1 : ℝ) * 1 ≠ 0)
  have hmvt_bounds : ∀ᶠ k : ℕ in atTop,
      ((Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (Nat.nth Nat.Prime k : ℝ)) /
      ((Real.log (extremalNumber k : ℝ) / (Nat.nth Nat.Prime k : ℝ)) *
        (Real.log (Real.log (extremalNumber k : ℝ)) / Real.log (Nat.nth Nat.Prime k : ℝ))) ≤
      (Real.log (Real.log (Real.log (extremalNumber k : ℝ))) -
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)))) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) ∧
      (Real.log (Real.log (Real.log (extremalNumber k : ℝ))) -
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)))) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) ≤
      ((Real.log (extremalNumber k : ℝ) - Chebyshev.theta (Nat.nth Nat.Prime k)) /
        Real.sqrt (Nat.nth Nat.Prime k : ℝ)) /
      ((Chebyshev.theta (Nat.nth Nat.Prime k) / (Nat.nth Nat.Prime k : ℝ)) *
        (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)) /
          Real.log (Nat.nth Nat.Prime k : ℝ))) := by
    have htheta_top :
        Tendsto (fun k : ℕ ↦ Chebyshev.theta (Nat.nth Nat.Prime k)) atTop atTop := by
      have h := htheta_div.pos_mul_atTop zero_lt_one tendsto_nth_prime_real
      exact h.congr fun k ↦ div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos).ne'
    filter_upwards [htheta_top.eventually_gt_atTop 1,
      hdiff_sqrt.eventually (Ioi_mem_nhds (Real.sqrt_pos.mpr zero_lt_two))] with k ha1 hdiff_pos
    set a := Chebyshev.theta (Nat.nth Nat.Prime k)
    set b := Real.log (extremalNumber k : ℝ)
    have hp_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hs_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
    have hab : a < b := by have := (div_pos_iff_of_pos_right hs_pos).mp hdiff_pos; linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (Real.log t)) (Set.Icc a b) :=
      ContinuousOn.log (Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0))
        fun t ht ↦ (Real.log_pos (ha1.trans_le ht.1)).ne'
    have hderiv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) (1 / (t * Real.log t)) t := by
      intro t ht
      have ht1 : 1 < t := ha1.trans ht.1
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith)
      have h2 : HasDerivAt Real.log (Real.log t)⁻¹ (Real.log t) :=
        Real.hasDerivAt_log (Real.log_pos ht1).ne'
      have hc := h2.comp t h1
      simpa [Function.comp_def, one_div, mul_inv, mul_comm] using hc
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.log (Real.log t))
      (fun t ↦ 1 / (t * Real.log t)) hab hcont hderiv
    have hc1 : 1 < c := ha1.trans hc.1
    have hba : 0 < b - a := sub_pos.mpr hab
    have hdiff_eq : Real.log (Real.log b) - Real.log (Real.log a) =
        (b - a) / (c * Real.log c) := by
      have := (div_eq_iff hba.ne').mp hslope.symm
      rw [this]; ring
    have haloga : 0 < a * Real.log a := mul_pos (by linarith) (Real.log_pos ha1)
    have hclogc : 0 < c * Real.log c := mul_pos (by linarith) (Real.log_pos hc1)
    have hac : a * Real.log a ≤ c * Real.log c :=
      mul_le_mul hc.1.le (Real.log_le_log (by linarith) hc.1.le)
        (Real.log_pos ha1).le (by linarith)
    have hcb : c * Real.log c ≤ b * Real.log b :=
      mul_le_mul hc.2.le (Real.log_le_log (by linarith) hc.2.le)
        (Real.log_pos hc1).le (by linarith)
    have hrewrite : ∀ x : ℝ, 0 < x → 0 < Real.log x →
        ((b - a) / (x * Real.log x)) * (Real.sqrt (Nat.nth Nat.Prime k : ℝ) *
          Real.log (Nat.nth Nat.Prime k : ℝ)) =
        ((b - a) / Real.sqrt (Nat.nth Nat.Prime k : ℝ)) /
          ((x / (Nat.nth Nat.Prime k : ℝ)) *
            (Real.log x / Real.log (Nat.nth Nat.Prime k : ℝ))) := by
      intro x hx hlogx
      field_simp [hx.ne', hlogx.ne', hp_pos.ne', hs_pos.ne', hlogp_pos.ne']
      exact Real.sq_sqrt hp_pos.le
    rw [hdiff_eq]
    exact ⟨by
        rw [← hrewrite b (by linarith) (Real.log_pos (ha1.trans hab))]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hba.le hclogc hcb) (by positivity),
      by
        rw [← hrewrite a (by linarith) (Real.log_pos ha1)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hba.le haloga hac) (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hmvt_bounds.mono fun _ h ↦ h.1) (hmvt_bounds.mono fun _ h ↦ h.2)

end Papers.arxiv_2201_02663
