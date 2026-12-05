module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_15355.Jacobsthal

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics and Line-96 Stirling-Deduction Errata

This module formalizes the factorial bounds and logarithmic asymptotic for $\rho_p(n)$ from
Section 1.1 (`main.tex`, lines 92–96), together with formal
disproofs of the line-96 claim $\rho_p(n) \sim n^{-n/p}$ (for both $\rho_p(n)$ and the stated
Moser–Wyman expression).

## Main declarations

- `Papers.arxiv_2210_15355.inv_factorial_mul_le_primeOrderProp`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_two_pow_div_factorial`:
  explicit Jacobsthal factorial bounds for $\rho_p(n)$.
- `Papers.arxiv_2210_15355.tendsto_primeOrderProp_div_rpow_atTop`,
  `Papers.arxiv_2210_15355.tendsto_log_primeOrderProp_div`:
  $\rho_p(n) / n^{-n/p} \to +\infty$ and $\log \rho_p(n) / \bigl(-\frac{n}{p}\log n\bigr) \to 1$.
- `Papers.arxiv_2210_15355.not_tendsto_primeOrderProp_div_rpow_one`,
  `Papers.arxiv_2210_15355.not_isEquivalent_primeOrderProp_rpow`,
  `Papers.arxiv_2210_15355.moserWymanRHS`, `Papers.arxiv_2210_15355.moserWymanRHS_def`,
  `Papers.arxiv_2210_15355.tendsto_moserWymanRHS_div_rpow_atTop`,
  `Papers.arxiv_2210_15355.not_isEquivalent_moserWymanRHS_rpow`:
  disproofs of the line-96 Stirling deduction.

## Source correspondence

References `main.tex` (`arXiv:2210.15355v1`), Section 1.1
(`\label{sec:review}`, lines 92–96); see `Papers/arxiv_2210_15355/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_15355

open Filter Topology
open scoped Asymptotics

section FactorialBoundsAndLogAsymptotic

/-- Explicit Jacobsthal lower bound for $\rho_p(n)$ when $n \ge p$:
$\bigl((n \bmod p)!\, \lfloor n/p \rfloor!\, p^{\lfloor n/p \rfloor}\bigr)^{-1} \le \rho_p(n)$. -/
theorem inv_factorial_mul_le_primeOrderProp {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (((n % p).factorial : ℚ) * ((n / p).factorial : ℚ) * (p : ℚ) ^ (n / p))⁻¹ ≤
      primeOrderProp p n := by
  rw [primeOrderProp_eq_sum_jacobsthal hp n]
  have hmem : n / p ∈ Finset.Icc 1 (n / p) := Finset.mem_Icc.mpr ⟨Nat.div_pos hpn hp.pos, le_rfl⟩
  have hle := Finset.single_le_sum (fun i _ ↦ (jacobsthalTerm_pos hp.pos n i).le) hmem
  have hrem : n - (n / p) * p = n % p := by
    have := Nat.div_add_mod n p; rw [mul_comm p (n / p)] at this; omega
  rwa [jacobsthalTerm_def, hrem] at hle

private lemma inv_pfac_mul_le_primeOrderProp_real {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    ((p.factorial : ℝ) * ((n / p).factorial : ℝ) * (p : ℝ) ^ (n / p))⁻¹ ≤
      (primeOrderProp p n : ℝ) := by
  have hmod : (n % p).factorial ≤ p.factorial := Nat.factorial_le (Nat.mod_lt n hp.pos).le
  have hp0 := hp.pos
  have hq : (((p.factorial : ℚ) * ((n / p).factorial : ℚ) * (p : ℚ) ^ (n / p))⁻¹) ≤
      (((n % p).factorial : ℚ) * ((n / p).factorial : ℚ) * (p : ℚ) ^ (n / p))⁻¹ := by
    apply inv_anti₀ (by positivity); gcongr
  simpa using (Rat.cast_le (K := ℝ)).mpr (hq.trans (inv_factorial_mul_le_primeOrderProp hp hpn))

private lemma factorial_add_le_two_pow_mul (x y : ℕ) :
    (x + y).factorial ≤ 2 ^ (x + y) * (x.factorial * y.factorial) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
  rw [Nat.add_sub_cancel_left] at hc
  have h2 : Nat.choose (x + y) x ≤ 2 ^ (x + y) := by
    rw [← Nat.sum_range_choose (x + y)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc (x + y).factorial = Nat.choose (x + y) x * (x.factorial * y.factorial) := by linarith [hc]
    _ ≤ 2 ^ (x + y) * (x.factorial * y.factorial) := Nat.mul_le_mul_right _ h2

/-- Explicit Jacobsthal upper bound for $\rho_p(n)$:
$$\rho_p(n) \le \frac{\lfloor n/p \rfloor \cdot 2^n}{\lfloor n/p \rfloor!}.$$ -/
theorem primeOrderProp_le_two_pow_div_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    primeOrderProp p n ≤ ((n / p : ℕ) : ℚ) * (2 : ℚ) ^ n / ((n / p).factorial : ℚ) := by
  rw [primeOrderProp_eq_sum_jacobsthal hp n]
  have hterm : ∀ i ∈ Finset.Icc 1 (n / p),
      jacobsthalTerm p n i ≤ (2 : ℚ) ^ n / ((n / p).factorial : ℚ) := by
    intro i hi
    obtain ⟨_, hid⟩ := Finset.mem_Icc.mp hi
    have hdiv : (n / p) * p ≤ n := Nat.div_mul_le_self n p
    have hip : i * p ≤ n := (Nat.mul_le_mul_right p hid).trans hdiv
    have hsub : n / p - i ≤ (n / p) * p - i * p := by
      rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_right _ hp.pos
    have hsum_le_n : (n - i * p) + i ≤ n := by
      have : i ≤ i * p := Nat.le_mul_of_pos_right i hp.pos; omega
    have hfac : ((n / p).factorial : ℚ) ≤
        (2 : ℚ) ^ n * (((n - i * p).factorial : ℚ) * (i.factorial : ℚ)) := by
      exact_mod_cast (Nat.factorial_le (by omega : n / p ≤ (n - i * p) + i)).trans
        ((factorial_add_le_two_pow_mul _ _).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_le_n)))
    have hp_pow : (1 : ℚ) ≤ (p : ℚ) ^ i := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have hp0 := hp.pos
    rw [jacobsthalTerm_def, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc ((n / p).factorial : ℚ)
      _ ≤ (2 : ℚ) ^ n * (((n - i * p).factorial : ℚ) * (i.factorial : ℚ)) * 1 := by simpa using hfac
      _ ≤ (2 : ℚ) ^ n * (((n - i * p).factorial : ℚ) * (i.factorial : ℚ)) * (p : ℚ) ^ i := by
        gcongr
      _ = _ := by ring
  simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc] using
    Finset.sum_le_sum hterm

private lemma two_pow_pred_mul_factorial_le_pow (a : ℕ) (ha : 1 ≤ a) :
    2 ^ (a - 1) * a.factorial ≤ a ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hknn : (0 : ℚ) ≤ (k : ℚ)⁻¹ := by positivity
      have hq := one_add_mul_le_pow (R := ℚ) (by linarith) k
      rw [mul_inv_cancel₀ hk0, one_add_one_eq_two] at hq
      have hbern : 2 * k ^ k ≤ (k + 1) ^ k := by
        exact_mod_cast calc (2 : ℚ) * (k : ℚ) ^ k
          _ ≤ (1 + (k : ℚ)⁻¹) ^ k * (k : ℚ) ^ k := by gcongr
          _ = ((1 + (k : ℚ)⁻¹) * (k : ℚ)) ^ k := (mul_pow _ _ _).symm
          _ = ((k + 1 : ℕ) : ℚ) ^ k := by congr 1; push_cast; field_simp [hk0]
      rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ, Nat.factorial_succ]
      calc 2 ^ (k - 1) * 2 * ((k + 1) * k.factorial)
        _ = (k + 1) * (2 * (2 ^ (k - 1) * k.factorial)) := by ring
        _ ≤ (k + 1) * (2 * k ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih hk))
        _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ hbern
        _ = (k + 1) ^ (k + 1) := (pow_succ' _ _).symm

/-- **Divergence of $\rho_p(n) / n^{-n/p}$**: for every prime $p$,
$$\frac{\rho_p(n)}{n^{-n/p}} \longrightarrow +\infty \qquad (n \to \infty).$$
In particular, $\rho_p(n) \not\sim n^{-n/p}$ (cf. `main.tex`, Section 1.1, line 96). -/
theorem tendsto_primeOrderProp_div_rpow_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ (primeOrderProp p n : ℝ) / (n : ℝ) ^ (-(n : ℝ) / p)) atTop atTop := by
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_fac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hlower : ∀ n : ℕ, p ≤ n →
      (p.factorial : ℝ)⁻¹ * (2 : ℝ) ^ (n / p - 1) ≤
        (primeOrderProp p n : ℝ) / (n : ℝ) ^ (-(n : ℝ) / p) := by
    intro n hpn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hp.pos hpn)
    have hjac := inv_pfac_mul_le_primeOrderProp_real hp hpn
    have hpow_le : (((n / p * p : ℕ) : ℝ)) ^ ((n / p : ℕ) : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / p) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_mul_le_self n p)
        (Nat.cast_nonneg _)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := hp.two_le; omega : 1 ≤ n))
          ((le_div_iff₀ hp_pos_r).mpr (by exact_mod_cast Nat.div_mul_le_self n p)))
    have hpow_nat : (((n / p * p : ℕ) : ℝ)) ^ ((n / p : ℕ) : ℝ) =
        ((n / p : ℕ) : ℝ) ^ (n / p) * (p : ℝ) ^ (n / p) := by
      rw [Real.rpow_natCast, Nat.cast_mul, mul_pow]
    have h2pow : (2 : ℝ) ^ (n / p - 1) * ((n / p).factorial : ℝ) ≤
        ((n / p : ℕ) : ℝ) ^ (n / p) := by
      exact_mod_cast two_pow_pred_mul_factorial_le_pow (n / p) (Nat.div_pos hpn hp.pos)
    have hrho_nn : (0 : ℝ) ≤ (primeOrderProp p n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (primeOrderProp_nonneg p n)
    have hfac_ne : ((n / p).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [neg_div, Real.rpow_neg hn_pos.le, div_inv_eq_mul]
    calc (p.factorial : ℝ)⁻¹ * (2 : ℝ) ^ (n / p - 1)
      _ = ((p.factorial : ℝ) * ((n / p).factorial : ℝ) * (p : ℝ) ^ (n / p))⁻¹ *
            ((2 : ℝ) ^ (n / p - 1) * ((n / p).factorial : ℝ) * (p : ℝ) ^ (n / p)) := by
        field_simp [hp_fac_pos.ne', hfac_ne, hp_pos_r.ne']
      _ ≤ (primeOrderProp p n : ℝ) * (((n / p * p : ℕ) : ℝ)) ^ ((n / p : ℕ) : ℝ) := by
        rw [hpow_nat]; gcongr
      _ ≤ (primeOrderProp p n : ℝ) * (n : ℝ) ^ ((n : ℝ) / p) := by gcongr
  have ht_div : Tendsto (fun n : ℕ ↦ n / p - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(b + 1) * p, fun n hn ↦ by
      have : b + 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hn; omega⟩
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨p, hlower⟩)
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ht_div).const_mul_atTop
      (inv_pos.mpr hp_fac_pos))

private lemma tendsto_log_factorial_div :
    Tendsto (fun a : ℕ ↦ Real.log (a.factorial : ℝ) / ((a : ℝ) * Real.log a)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun a : ℕ ↦ (1 : ℝ) - (Real.log a)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with a ha
    have hlog : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
    have hden : 0 < (a : ℝ) * Real.log a := mul_pos (Nat.cast_pos.mpr (by omega)) hlog
    have hst := Stirling.le_log_factorial_stirling (Nat.ne_of_gt (by omega : 0 < a))
    have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    rw [le_div_iff₀ hden, show (1 - (Real.log a)⁻¹) * ((a : ℝ) * Real.log a) =
      (a : ℝ) * Real.log a - a by field_simp [hlog.ne']]
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a) : (1 : ℝ) ≤ a)]
  · filter_upwards [eventually_ge_atTop 2] with a ha
    have hden : 0 < (a : ℝ) * Real.log a :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast ha))
    rw [div_le_one hden, ← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos a))
      (by exact_mod_cast Nat.factorial_le_pow a)

/-- **Logarithmic asymptotic for $\rho_p(n)$** (repaired asymptotic of `main.tex`, Section 1.1,
line 96): for every prime $p$,
$$\frac{\log \rho_p(n)}{-\frac{n}{p} \log n} \longrightarrow 1 \qquad (n \to \infty).$$ -/
theorem tendsto_log_primeOrderProp_div {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun n : ℕ ↦ Real.log (primeOrderProp p n : ℝ) / (-(n : ℝ) / p * Real.log n))
      atTop (𝓝 1) := by
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_div_atTop : Tendsto (fun n : ℕ ↦ n / p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * p, fun n hn ↦ (Nat.le_div_iff_mul_le hp.pos).mpr hn⟩
  have ht_div_ratio : Tendsto (fun n : ℕ ↦ ((n / p : ℕ) : ℝ) / n) atTop (𝓝 (p : ℝ)⁻¹) := by
    have hsub : Tendsto (fun n : ℕ ↦ (p : ℝ)⁻¹ - (n : ℝ)⁻¹) atTop (𝓝 (p : ℝ)⁻¹) := by
      simpa using (tendsto_const_nhds (x := (p : ℝ)⁻¹)).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlt : (n : ℝ) ≤ ((n / p : ℕ) : ℝ) * p + p := by
        exact_mod_cast (Nat.lt_div_mul_add hp.pos (a := n)).le
      rw [show (p : ℝ)⁻¹ - (n : ℝ)⁻¹ = ((n : ℝ) - p) / (p * n) by
          field_simp [hp_pos_r.ne', hn0.ne'], div_le_div_iff₀ (by positivity) hn0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm (p : ℝ)⁻¹, ← div_eq_mul_inv,
        le_div_iff₀ hp_pos_r]
      exact_mod_cast Nat.div_mul_le_self n p
  have ht_log_div_ratio :
      Tendsto (fun n : ℕ ↦ Real.log ((n / p : ℕ) : ℝ) / Real.log n) atTop (𝓝 1) := by
    have hq := (Real.continuousAt_log (inv_ne_zero hp_pos_r.ne')).tendsto.comp ht_div_ratio
    have h1 : Tendsto (fun n : ℕ ↦ 1 + Real.log (((n / p : ℕ) : ℝ) / n) / Real.log n)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hq.div_atTop hlog_n)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max p 2)] with n hn
    have ha0 : (0 : ℝ) < ((n / p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (le_trans (le_max_left p 2) hn) hp.pos)
    have hln : Real.log n ≠ 0 :=
      (Real.log_pos (by exact_mod_cast le_trans (le_max_right p 2) hn)).ne'
    rw [Real.log_div ha0.ne' (Nat.cast_pos.mpr (by omega : 0 < n)).ne']; field_simp [hln]; ring
  have ht_fac_n : Tendsto
      (fun n : ℕ ↦ Real.log ((n / p).factorial : ℝ) / ((n : ℝ) / p * Real.log n))
      atTop (𝓝 1) := by
    have h2 := (tendsto_log_factorial_div.comp ht_div_atTop).mul
      ((ht_div_ratio.mul (tendsto_const_nhds (x := (p : ℝ)))).mul ht_log_div_ratio)
    rw [show (1 : ℝ) * ((p : ℝ)⁻¹ * p * 1) = 1 by field_simp [hp_pos_r.ne']] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (max (2 * p) 2)] with n hn
    have ha2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (le_trans (le_max_left _ _) hn)
    have hlog_a : Real.log ((n / p : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast ha2)).ne'
    have hlog_n_ne : Real.log n ≠ 0 :=
      (Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn)).ne'
    dsimp only [Function.comp_apply]
    field_simp [(Nat.cast_pos.mpr (by omega : 0 < n / p)).ne', hlog_a,
      (Nat.cast_pos.mpr (by omega : 0 < n)).ne', hlog_n_ne, hp_pos_r.ne']
  have hlo : ∀ᶠ n : ℕ in atTop,
      (Real.log ((n / p).factorial : ℝ) - Real.log ((n / p : ℕ) : ℝ) - n * Real.log 2) /
          ((n : ℝ) / p * Real.log n) ≤
        Real.log (primeOrderProp p n : ℝ) / (-(n : ℝ) / p * Real.log n) := by
    filter_upwards [eventually_ge_atTop (max p 2)] with n hn
    have hpn : p ≤ n := le_trans (le_max_left _ _) hn
    have ha_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hpn hp.pos)
    have hden_pos : 0 < (n : ℝ) / p * Real.log n := mul_pos
      (div_pos (Nat.cast_pos.mpr (by omega)) hp_pos_r)
      (Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn))
    have hub : (primeOrderProp p n : ℝ) ≤
        ((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n / ((n / p).factorial : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (primeOrderProp_le_two_pow_div_factorial hp n)
    have hlog_ub : Real.log (primeOrderProp p n : ℝ) ≤
        Real.log ((n / p : ℕ) : ℝ) + n * Real.log 2 - Real.log ((n / p).factorial : ℝ) :=
      (Real.log_le_log (by exact_mod_cast primeOrderProp_pos hp hpn) hub).trans_eq (by
        rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
          Real.log_mul ha_pos.ne' (by positivity), Real.log_pow])
    rw [show -(n : ℝ) / p * Real.log n = -((n : ℝ) / p * Real.log n) by ring, div_neg, ← neg_div,
      div_le_div_iff_of_pos_right hden_pos]; linarith
  have hhi : ∀ᶠ n : ℕ in atTop,
      Real.log (primeOrderProp p n : ℝ) / (-(n : ℝ) / p * Real.log n) ≤
        (Real.log (p.factorial : ℝ) + Real.log ((n / p).factorial : ℝ) +
          ((n / p : ℕ) : ℝ) * Real.log p) / ((n : ℝ) / p * Real.log n) := by
    filter_upwards [eventually_ge_atTop (max p 2)] with n hn
    have hpn : p ≤ n := le_trans (le_max_left _ _) hn
    have hden_pos : 0 < (n : ℝ) / p * Real.log n := mul_pos
      (div_pos (Nat.cast_pos.mpr (by omega)) hp_pos_r)
      (Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn))
    have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha_ne : ((n / p).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlb := Real.log_le_log (by positivity) (inv_pfac_mul_le_primeOrderProp_real hp hpn)
    rw [Real.log_inv, Real.log_mul (mul_ne_zero hp_ne ha_ne) (by positivity),
      Real.log_mul hp_ne ha_ne, Real.log_pow] at hlb
    rw [show -(n : ℝ) / p * Real.log n = -((n : ℝ) / p * Real.log n) by ring, div_neg, ← neg_div,
      div_le_div_iff_of_pos_right hden_pos]; linarith
  have ht_lo_err : Tendsto (fun n : ℕ ↦
      (Real.log ((n / p : ℕ) : ℝ) + n * Real.log 2) / ((n : ℝ) / p * Real.log n))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ (p : ℝ) * (n : ℝ)⁻¹ + p * Real.log 2 / Real.log n)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (p : ℝ))).mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)).add
        ((tendsto_const_nhds (x := (p : ℝ) * Real.log 2)).div_atTop hlog_n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop (max p 2)] with n hn
      have hpn : p ≤ n := le_trans (le_max_left _ _) hn
      have ha1 : (1 : ℝ) ≤ ((n / p : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hpn hp.pos
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn)
      exact div_nonneg (add_nonneg (Real.log_nonneg ha1) (by positivity)) (by positivity)
    · filter_upwards [eventually_ge_atTop (max p 2)] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have ha_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos (le_trans (le_max_left _ _) hn) hp.pos)
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have ha_le : ((n / p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n p
      calc (Real.log ((n / p : ℕ) : ℝ) + n * Real.log 2) / ((n : ℝ) / p * Real.log n)
        _ ≤ (Real.log n + n * Real.log 2) / ((n : ℝ) / p * Real.log n) := by gcongr
        _ = (p : ℝ) * (n : ℝ)⁻¹ + p * Real.log 2 / Real.log n := by
          field_simp [hn0.ne', hp_pos_r.ne', hln.ne']
  have ht_hi_err : Tendsto (fun n : ℕ ↦
      (Real.log (p.factorial : ℝ) + ((n / p : ℕ) : ℝ) * Real.log p) /
        ((n : ℝ) / p * Real.log n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds
        (x := Real.log (p.factorial : ℝ) + Real.log p)).div_atTop hlog_n) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max p 2)] with n hn
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hpf : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
      exact div_nonneg (add_nonneg (Real.log_nonneg hpf)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1))) (by positivity)
    · filter_upwards [eventually_ge_atTop (max p 2)] with n hn
      have hpn : p ≤ n := le_trans (le_max_left _ _) hn
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hnp : (1 : ℝ) ≤ (n : ℝ) / p := (one_le_div hp_pos_r).mpr (by exact_mod_cast hpn)
      have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p :=
        (le_div_iff₀ hp_pos_r).mpr (by exact_mod_cast Nat.div_mul_le_self n p)
      have hpf : 0 ≤ Real.log (p.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos p)
      have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
      calc (Real.log (p.factorial : ℝ) + ((n / p : ℕ) : ℝ) * Real.log p) /
            ((n : ℝ) / p * Real.log n)
        _ ≤ (Real.log (p.factorial : ℝ) * ((n : ℝ) / p) + ((n : ℝ) / p) * Real.log p) /
              ((n : ℝ) / p * Real.log n) := by
          gcongr; exact le_mul_of_one_le_right hpf hnp
        _ = (Real.log (p.factorial : ℝ) + Real.log p) / Real.log n := by
          field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne', hp_pos_r.ne', hln.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (ht_fac_n.sub ht_lo_err).congr fun n ↦ by ring)
    (by simpa using (ht_fac_n.add ht_hi_err).congr fun n ↦ by ring) hlo hhi

end FactorialBoundsAndLogAsymptotic

section Line96Errata

private lemma not_tendsto_nhds_one_of_tendsto_atTop {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) : ¬ Tendsto f atTop (𝓝 1) := by
  intro h
  obtain ⟨n, hn1, hn2⟩ := ((h.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    (hf.eventually (eventually_ge_atTop 2))).exists
  linarith

/-- Refutation of the Section 1.1 (`main.tex`, line 96) claim that
$\rho_p(n) / n^{-n/p} \to 1$: the ratio diverges to $+\infty$ by
`tendsto_primeOrderProp_div_rpow_atTop`. -/
theorem not_tendsto_primeOrderProp_div_rpow_one {p : ℕ} (hp : p.Prime) :
    ¬ Tendsto (fun n : ℕ ↦ (primeOrderProp p n : ℝ) / (n : ℝ) ^ (-(n : ℝ) / p)) atTop (𝓝 1) :=
  not_tendsto_nhds_one_of_tendsto_atTop (tendsto_primeOrderProp_div_rpow_atTop hp)

/-- Disproof of the Section 1.1 (`main.tex`, line 96) asymptotic equivalence
$\rho_p(n) \sim n^{-n/p}$ for every prime $p$. -/
theorem not_isEquivalent_primeOrderProp_rpow {p : ℕ} (hp : p.Prime) :
    ¬ ((fun n : ℕ ↦ (primeOrderProp p n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(n : ℝ) / p)) := by
  intro heq
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(n : ℝ) / p) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  exact not_tendsto_primeOrderProp_div_rpow_one hp
    ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp heq)

/-- The right-hand side $\frac{1}{\sqrt{p}\, n!} (n/e)^{n(1 - 1/p)} e^{n^{1/p}}$ written in
`main.tex`, Section 1.1, line 94. -/
noncomputable def moserWymanRHS (p n : ℕ) : ℝ :=
  (Real.sqrt p * (n.factorial : ℝ))⁻¹ *
    ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)

/-- Definitional expansion of `moserWymanRHS`. -/
lemma moserWymanRHS_def (p n : ℕ) :
    moserWymanRHS p n =
      (Real.sqrt p * (n.factorial : ℝ))⁻¹ *
        ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := by
  rfl

/-- **Divergence of the Moser–Wyman right-hand side divided by $n^{-n/p}$**: substituting
Stirling's bound into `moserWymanRHS p n` shows that `moserWymanRHS p n / n^(-n/p) → +∞`,
refuting the deduction on `main.tex`, line 96. -/
theorem tendsto_moserWymanRHS_div_rpow_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ moserWymanRHS p n / (n : ℝ) ^ (-(n : ℝ) / p)) atTop atTop := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlower : ∀ n : ℕ, 1 ≤ n →
      (Real.exp 1 * Real.sqrt p * p)⁻¹ * Real.sqrt n ≤
        moserWymanRHS p n / (n : ℝ) ^ (-(n : ℝ) / p) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hst : (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hant := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
      dsimp only [Function.comp_apply] at hant
      rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity),
        Real.sqrt_mul (by norm_num)] at hant
      calc ((m + 1).factorial : ℝ)
        _ ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := hant
        _ = _ := by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hpow_eq : ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) / (n : ℝ) ^ (-(n : ℝ) / p) =
        ((n : ℝ) / Real.exp 1) ^ n * Real.exp ((n : ℝ) / p) := by
      rw [show (n : ℝ) * (1 - (p : ℝ)⁻¹) = (n : ℝ) - (n : ℝ) / p by ring,
        Real.rpow_sub (div_pos hn_pos (Real.exp_pos 1)), Real.rpow_natCast,
        Real.div_rpow hn_pos.le (Real.exp_pos 1).le, neg_div, Real.rpow_neg hn_pos.le,
        ← Real.exp_mul 1 ((n : ℝ) / p), one_mul]
      field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', (Real.exp_pos _).ne']
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := Real.one_le_exp (by positivity)
    have hexp_np : (n : ℝ) / p ≤ Real.exp ((n : ℝ) / p) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / p)]
    have hinv_le : (Real.sqrt p * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n))⁻¹ ≤
        (Real.sqrt p * (n.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    rw [moserWymanRHS_def, mul_right_comm _ _ (Real.exp _), mul_div_assoc, hpow_eq]
    calc (Real.exp 1 * Real.sqrt p * p)⁻¹ * Real.sqrt n
      _ = (Real.exp 1 * Real.sqrt p)⁻¹ * ((n : ℝ) / p / Real.sqrt n) := by
        rw [div_right_comm, Real.div_sqrt]; ring
      _ ≤ (Real.exp 1 * Real.sqrt p)⁻¹ * (Real.exp ((n : ℝ) / p) / Real.sqrt n) := by gcongr
      _ = (Real.sqrt p * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n))⁻¹ *
            1 * (((n : ℝ) / Real.exp 1) ^ n * Real.exp ((n : ℝ) / p)) := by
        field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
          (div_pos hn_pos (Real.exp_pos 1)).ne', (Real.exp_pos 1).ne']
      _ ≤ (Real.sqrt p * (n.factorial : ℝ))⁻¹ * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) *
            (((n : ℝ) / Real.exp 1) ^ n * Real.exp ((n : ℝ) / p)) := by gcongr
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ (Real.exp 1 * Real.sqrt p * p)⁻¹ * Real.sqrt n)
      atTop atTop :=
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦
      le_trans (le_max_left b 0)
        (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn)))⟩).const_mul_atTop
      (by positivity)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hlower⟩) hsqrt_atTop

/-- Disproof of the asymptotic equivalence `moserWymanRHS p ~[atTop] fun n ↦ n ^ (-(n : ℝ) / p)`
implicit in the line-96 Stirling deduction of `main.tex`. -/
theorem not_isEquivalent_moserWymanRHS_rpow {p : ℕ} (hp : p.Prime) :
    ¬ (moserWymanRHS p ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(n : ℝ) / p)) := by
  intro heq
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(n : ℝ) / p) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  exact not_tendsto_nhds_one_of_tendsto_atTop (tendsto_moserWymanRHS_div_rpow_atTop hp)
    ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp heq)

end Line96Errata
end Papers.arxiv_2210_15355
