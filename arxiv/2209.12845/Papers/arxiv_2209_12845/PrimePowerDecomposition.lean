module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12845.Defs
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.SumPrimePow

/-!
# Prime-Power Decomposition and Abel Summation Identities (`arXiv:2209.12845`)

This module formalizes the exact prime-power decomposition of the weighted Riemann prime-power
counting function $\Pi_k(x)$, the asymptotic estimates comparing $\Pi_k(x)$ to $\pi_k(x)$, and
the Abel summation identities relating $\pi_k(x) - \pi(x^{k+1})$ to the prime-counting error
$E(y) = \pi(y) - \mathrm{Li}(y)$ and $\Pi_k(x)$ to $\psi_k(x)$ in Lawrence C. Washington,
*"Sums of Powers of Primes II"* (`arXiv:2209.12845`).

## Main declarations

- `Papers.arxiv_2209_12845.primePowerCountingPow_eq_sum_piPow`: exact identity
  $\Pi_k(x) = \sum_{1 \le m \le \lfloor \log_2 x \rfloor} \frac{1}{m} \pi_{mk}(x^{1/m})$.
- `Papers.arxiv_2209_12845.lemma1_part1`: asymptotic expansion
  $\Pi_k(x) = \pi_k(x) + \frac{1}{2}\pi_{2k}(x^{1/2}) + O(x^{k+1/3}) + O(\log x)$ for $k > -1$.
- `Papers.arxiv_2209_12845.lemma1_part2`: asymptotic expansion
  $\Pi_k(x) = \pi_k(x) + O(x^{k+1/2}/\log x) + O(\log x)$ for $k > -1$.
- `Papers.arxiv_2209_12845.primePowerCountingPow_sub_piPow_asymptotic`: second-order term
  $\Pi_k(x) - \pi_k(x) = \frac{x^{k+1/2}}{(2k+1)\log x} + o\!\left(\frac{x^{k+1/2}}{\log x}\right)$
  for $k > 0$.
- `Papers.arxiv_2209_12845.piPow_sub_pi_rpow_eq_abel`: Abel summation identity
  $\pi_k(x) - \pi(x^{k+1}) = -E(x^{k+1}) + x^k E(x) - k \int_2^x t^{k-1} E(t)\,dt + O(1)$
  for $k > -1$.
- `Papers.arxiv_2209_12845.primePowerCountingPow_eq_abel_psiPow`: Abel summation decomposition
  $\Pi_k(x) = \frac{\psi_k(x)}{\log x} + \int_2^x \frac{\psi_k(t) - t^{k+1}/(k+1)}{t \log^2 t}\,dt
  + \frac{1}{k+1} \int_2^x \frac{t^k}{\log^2 t}\,dt$.

## Source correspondence

- `main.tex` (lines 131–134, `\eqref{Correct}`):
  `primePowerCountingPow_eq_sum_piPow`.
- `main.tex` (lines 137–169):
  `lemma1_part1`, `lemma1_part2`.
- `main.tex` (line 331):
  `primePowerCountingPow_sub_piPow_asymptotic`.
- `main.tex` (line 87):
  `piPow_sub_pi_rpow_eq_abel`.
- `main.tex` (lines 224–228):
  `primePowerCountingPow_eq_abel_psiPow`.

## Formalization Notes

None.
-/

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Exact Prime-Power Decomposition of $\Pi_k(x)$ -/

private lemma mem_primesLE_log_iff_mem_primesLE_rpow {p m : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hm : 1 ≤ m) :
    (p ∈ Nat.primesLE ⌊x⌋₊ ∧ m ≤ p.log ⌊x⌋₊) ↔
      (m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊) ∧ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / m)⌋₊) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · rintro ⟨hp, hmlog⟩
    have hprime := Nat.prime_of_mem_primesLE hp
    have hfl_ne : ⌊x⌋₊ ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hmlog; omega
    have hpm : p ^ m ≤ ⌊x⌋₊ := (Nat.le_log_iff_pow_le hprime.one_lt hfl_ne).mp hmlog
    have hpm_real : (p : ℝ) ^ m ≤ x := by exact_mod_cast (Nat.le_floor_iff hx).mp hpm
    have hp_rpow : (p : ℝ) ≤ x ^ ((1 : ℝ) / m) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) hx hm_pos]
      exact_mod_cast hpm_real
    refine ⟨Finset.mem_Icc.mpr ⟨hm, hmlog.trans (Nat.log_anti_left one_lt_two hprime.two_le)⟩, ?_⟩
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_nonneg hx _)).mpr hp_rpow, hprime⟩
  · rintro ⟨_, hp⟩
    have hprime := Nat.prime_of_mem_primesLE hp
    have hp_rpow : (p : ℝ) ≤ x ^ ((1 : ℝ) / m) :=
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mp (Nat.le_of_mem_primesLE hp)
    have hpm_real : ((p ^ m : ℕ) : ℝ) ≤ x := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) hx hm_pos] at hp_rpow
      rw [Nat.cast_pow]; exact_mod_cast hp_rpow
    have hpm : p ^ m ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hpm_real
    have hfl_ne : ⌊x⌋₊ ≠ 0 := by
      have : 2 ≤ p ^ m := le_trans hprime.two_le (Nat.le_self_pow (by omega) p); omega
    exact ⟨Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_self_pow (by omega) p) hpm, hprime⟩,
      (Nat.le_log_iff_pow_le hprime.one_lt hfl_ne).mpr hpm⟩

private lemma vonMangoldt_primePow_term (k : ℝ) {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ArithmeticFunction.vonMangoldt (p ^ m) * ((p ^ m : ℕ) : ℝ) ^ k /
        Real.log ((p ^ m : ℕ) : ℝ) =
      (1 / (m : ℝ)) * (p : ℝ) ^ ((m : ℝ) * k) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hvm : ArithmeticFunction.vonMangoldt (p ^ m) = Real.log (p : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog_pow : Real.log ((p ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hrpow : ((p ^ m : ℕ) : ℝ) ^ k = (p : ℝ) ^ ((m : ℝ) * k) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
  rw [hvm, hlog_pow, hrpow]
  field_simp [hm_ne, hlogp_pos.ne']

/-- **Prime-power decomposition of $\Pi_k(x)$** (`\eqref{Correct}`): for any $k \in \mathbb{R}$ and
$x \ge 0$,
$$\Pi_k(x) = \sum_{1 \le m \le \lfloor \log_2 x \rfloor} \frac{1}{m} \pi_{mk}(x^{1/m}).$$ -/
theorem primePowerCountingPow_eq_sum_piPow (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    primePowerCountingPow k x =
      ∑ m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊),
        (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) := by
  let f : ℕ → ℝ := fun n ↦
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k / Real.log (n : ℝ)
  have h1 : primePowerCountingPow k x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
    rw [primePowerCountingPow_def]
    rcases eq_or_ne ⌊x⌋₊ 0 with h0 | h0
    · simp [h0]
    · have hsplit : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Icc 2 ⌊x⌋₊) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp [f]
  rw [h1, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log]
  · have hinner :
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f (p ^ m)) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊),
          if m ≤ p.log ⌊x⌋₊ then f (p ^ m) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlog_le : p.log ⌊x⌋₊ ≤ Nat.log 2 ⌊x⌋₊ :=
        Nat.log_anti_left one_lt_two (Nat.prime_of_mem_primesLE hp).two_le
      rw [← Finset.sum_filter, Finset.sum_congr ?_ fun _ _ ↦ rfl]
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter, piPow_def, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun p hp ↦
      vonMangoldt_primePow_term k (Nat.prime_of_mem_primesLE hp) hm1
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ((mem_primesLE_log_iff_mem_primesLE_rpow hx hm1).mp h).2,
      fun hp ↦ (mem_primesLE_log_iff_mem_primesLE_rpow hx hm1).mpr ⟨hm, hp⟩⟩
  · intro n hn; simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

/-! ### 2. Asymptotic Comparison Between $\Pi_k(x)$ and $\pi_k(x)$ -/

private lemma two_le_rpow_half {x : ℝ} (hx : 4 ≤ x) : 2 ≤ x ^ (1 / 2 : ℝ) := by
  have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact h4.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))

private lemma intervalIntegrable_continuousOn_mul_sum_Icc (c : ℕ → ℝ) (m : ℕ) {g : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t : ℝ ↦ g t * ∑ k ∈ Finset.Icc m ⌊t⌋₊, c k) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_mul_sum_Icc c ha hg.integrableOn_Icc)

private lemma continuousOn_intervalIntegral_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun u : ℝ ↦ ∫ t in a..u, f t) (Set.Icc a b) := by
  have hint_icc : IntegrableOn f (Set.Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  refine (intervalIntegral.continuousOn_primitive_Icc hint_icc).congr fun u hu ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hu.1, MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma exists_integral_rpow_mul_log_rpow_le (r : ℝ) {ℓ : ℝ} (hℓ : -1 < ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∫ t in (2 : ℝ)..y, t ^ ℓ * Real.log t ^ r ≤ C * (y ^ (ℓ + 1) * Real.log y ^ r) := by
  obtain ⟨M, hM⟩ := (isBigO_integral_rpow_mul_log_rpow_sub r hℓ).bound
  rw [eventually_atTop] at hM
  obtain ⟨T₁, hT₁⟩ := hM
  let T₂ : ℝ := max 2 T₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : ContinuousOn (fun y : ℝ ↦
      (∫ t in (2 : ℝ)..y, t ^ ℓ * Real.log t ^ r) / (y ^ (ℓ + 1) * Real.log y ^ r))
      (Set.Icc 2 T₂) := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
    have hint_cont : ContinuousOn (fun u : ℝ ↦ ∫ t in (2 : ℝ)..u, t ^ ℓ * Real.log t ^ r)
        (Set.Icc 2 T₂) :=
      continuousOn_intervalIntegral_right (le_max_left 2 T₁)
        (intervalIntegrable_rpow_mul_log_rpow ℓ r (by norm_num) (le_max_left 2 T₁))
    refine (hint_cont y hy).div ?_ (by positivity)
    exact ((Real.continuousAt_rpow_const y (ℓ + 1) (Or.inl hy_pos.ne')).mul
      ((Real.continuousAt_rpow_const (Real.log y) r (Or.inl hlogy.ne')).comp
        (Real.continuousAt_log hy_pos.ne'))).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont
  let C : ℝ := max 1 (max M₀ (1 / (ℓ + 1) + max M 0 / Real.log 2))
  refine ⟨C, by positivity, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hyT : y ≤ T₂
  · have hmem := hM₀ ⟨y, ⟨hy, hyT⟩, rfl⟩
    rw [div_le_iff₀ (by positivity)] at hmem
    exact hmem.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right 1 _)) (by positivity))
  · push Not at hyT
    have hb := hT₁ y ((le_max_right 2 T₁).trans hyT.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    have habs := (abs_le.mp hb).2
    have hpow_le : y ^ (ℓ + 1) * Real.log y ^ (r - 1) ≤
        (1 / Real.log 2) * (y ^ (ℓ + 1) * Real.log y ^ r) := by
      rw [sub_eq_add_neg, Real.rpow_add hlogy, Real.rpow_neg_one, ← mul_assoc,
        mul_comm _ (Real.log y)⁻¹]
      have hinv : (Real.log y)⁻¹ ≤ 1 / Real.log 2 := by
        rw [one_div]; exact inv_anti₀ hlog2 (Real.log_le_log (by norm_num) hy)
      exact mul_le_mul_of_nonneg_right hinv
        (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg hlogy.le _))
    have hM' : max M 0 * (y ^ (ℓ + 1) * Real.log y ^ (r - 1)) ≤
        (max M 0 / Real.log 2) * (y ^ (ℓ + 1) * Real.log y ^ r) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_le (le_max_right M 0)
      linarith [show max M 0 * ((1 / Real.log 2) * (y ^ (ℓ + 1) * Real.log y ^ r)) =
        (max M 0 / Real.log 2) * (y ^ (ℓ + 1) * Real.log y ^ r) by ring]
    have hle1 : ∫ t in (2 : ℝ)..y, t ^ ℓ * Real.log t ^ r ≤
        (1 / (ℓ + 1) + max M 0 / Real.log 2) * (y ^ (ℓ + 1) * Real.log y ^ r) := by
      have h1 : M * (y ^ (ℓ + 1) * Real.log y ^ (r - 1)) ≤
          max M 0 * (y ^ (ℓ + 1) * Real.log y ^ (r - 1)) := by
        gcongr; exact le_max_left _ _
      have hrew : y ^ (ℓ + 1) * Real.log y ^ r / (ℓ + 1) =
          (1 / (ℓ + 1)) * (y ^ (ℓ + 1) * Real.log y ^ r) := by ring
      linarith
    have hC_ge : 1 / (ℓ + 1) + max M 0 / Real.log 2 ≤ C :=
      (le_max_right _ _).trans (le_max_right 1 _)
    exact hle1.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))

private lemma exists_primeCounting_le_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C * (y / Real.log y) := by
  obtain ⟨C₀, _, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + C₀ / Real.log 2, by positivity, fun y hy ↦ ?_⟩
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hbd := (abs_le.mp (hpi y hy)).2
  have hsq : C₀ * y / Real.log y ^ 2 ≤ (C₀ / Real.log 2) * (y / Real.log y) := by
    rw [sq, ← div_div]
    calc (C₀ * y / Real.log y) / Real.log y
        ≤ (C₀ * y / Real.log y) / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2 (Real.log_le_log (by norm_num) hy)
      _ = (C₀ / Real.log 2) * (y / Real.log y) := by ring
  linarith [show y / Real.log y + (C₀ / Real.log 2) * (y / Real.log y) =
    (1 + C₀ / Real.log 2) * (y / Real.log y) by ring]

private lemma piPow_le_primeCounting_mul_rpow {α : ℝ} (hα : 0 ≤ α) {y : ℝ} (hy : 0 ≤ y) :
    piPow α y ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * y ^ α := by
  rw [piPow_def, ← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_le : (p : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Nat.le_of_mem_primesLE hp)
  exact Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le hα

private lemma piPow_neg_one_le {y : ℝ} (hy : 2 ≤ y) : piPow (-1) y ≤ 1 + Real.log y := by
  have hharm : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hlog_step : ((m + 1 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
        have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      rw [hsplit, Finset.sum_insert (by simp)]; linarith
  have hfl2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
  calc piPow (-1) y
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ)⁻¹ := by
        rw [piPow_eq_sum_Icc]
        refine (Finset.sum_le_sum fun p _ ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left one_le_two)
            fun _ _ _ ↦ by positivity)
        split_ifs
        · rw [Real.rpow_neg_one]
        · positivity
    _ ≤ 1 + Real.log (⌊y⌋₊ : ℝ) := hharm ⌊y⌋₊ (by omega)
    _ ≤ 1 + Real.log y := by
        have hfl_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
        gcongr
        exact Nat.floor_le (by linarith)

private lemma exists_piPow_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, piPow α y ≤ B := by
  have hsum : Summable fun n : ℕ ↦ (n : ℝ) ^ α := Real.summable_nat_rpow.mpr hα
  refine ⟨max 1 ((∑' n : ℕ, (n : ℝ) ^ α) + 1), by positivity, fun y ↦ ?_⟩
  rw [piPow_def]
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ α
      ≤ ∑' n : ℕ, (n : ℝ) ^ α :=
        hsum.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ α) + 1 := by linarith
    _ ≤ max 1 ((∑' n : ℕ, (n : ℝ) ^ α) + 1) := le_max_right _ _

private lemma piPow_abel_formula (α : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    piPow α y =
      y ^ α * (Nat.primeCounting ⌊y⌋₊ : ℝ) -
        α * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  have hpi (t : ℝ) : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime = Nat.primesLE ⌊t⌋₊ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩
    simp [hfilt]
  have hsum : piPow α y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) ^ α * c n := by
    rw [piPow_eq_sum_Icc]
    have hsplit : Finset.Icc 1 ⌊y⌋₊ = insert 1 (Finset.Icc 2 ⌊y⌋₊) := by
      have h2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Nat.not_prime_one, ↓reduceIte, mul_zero, zero_add, c]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  have hint_zero : ∫ t in (1 : ℝ)..(2 : ℝ), t ^ (α - 1) * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
    filter_upwards [(Set.countable_singleton (2 : ℝ)).ae_notMem volume] with t ht ht'
    rw [Set.uIoc_of_le one_le_two] at ht'
    have hfl : ⌊t⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr (lt_of_le_of_ne ht'.2 ht)
    have h0 : ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : n = 1 := by omega
      subst hn1; simp [c, Nat.not_prime_one]
    simp [h0]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Icc 1 y) := fun t ht ↦
    (Real.continuousAt_rpow_const t (α - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have h12 := intervalIntegrable_continuousOn_mul_sum_Icc c 1 zero_le_one one_le_two
    (hcont.mono (Set.Icc_subset_Icc le_rfl hy))
  have h2y := intervalIntegrable_continuousOn_mul_sum_Icc c 1 (by norm_num) hy
    (hcont.mono (Set.Icc_subset_Icc one_le_two le_rfl))
  rw [hsum, TauCeti.sum_Icc_rpow_mul_eq c α y,
    ← intervalIntegral.integral_add_adjacent_intervals h12 h2y, hint_zero, zero_add]
  simp_rw [hpi]

private lemma intervalIntegrable_rpow_mul_primeCounting (α : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ α * (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume 2 y := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc 2 y) := fun t ht ↦
    (Real.continuousAt_rpow_const t α (Or.inl (by linarith [ht.1]))).continuousWithinAt
  refine (intervalIntegrable_continuousOn_mul_sum_Icc c 1 (by norm_num) hy hcont).congr fun t _ ↦ ?_
  have hfilt : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime = Nat.primesLE ⌊t⌋₊ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩
  simp [c, hfilt, Nat.primesLE_card_eq_primeCounting]

private lemma exists_piPow_le_rpow_div_log {α : ℝ} (hα : -1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → piPow α y ≤ C * (y ^ (α + 1) / Real.log y) := by
  obtain ⟨C_π, hC_π, hpi⟩ := exists_primeCounting_le_mul_div_log
  rcases le_or_gt 0 α with hα0 | hα0
  · refine ⟨C_π, hC_π, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := by linarith
    calc piPow α y ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * y ^ α :=
          piPow_le_primeCounting_mul_rpow hα0 hy_pos.le
      _ ≤ (C_π * (y / Real.log y)) * y ^ α := by gcongr; exact hpi y hy
      _ = C_π * (y ^ (α + 1) / Real.log y) := by rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
  · obtain ⟨C_int, hC_int, hint_bd⟩ := exists_integral_rpow_mul_log_rpow_le (-1 : ℝ) hα
    have hneg_α : 0 < -α := by linarith
    refine ⟨C_π + (-α) * C_π * C_int, by positivity, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := by linarith
    have hterm1 : y ^ α * (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C_π * (y ^ (α + 1) / Real.log y) := by
      calc y ^ α * (Nat.primeCounting ⌊y⌋₊ : ℝ)
          ≤ y ^ α * (C_π * (y / Real.log y)) := by gcongr; exact hpi y hy
        _ = C_π * (y ^ (α + 1) / Real.log y) := by rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
    have hint_mono : ∫ t in (2 : ℝ)..y, t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤
        C_π * ∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ) := by
      have hi2 := (intervalIntegrable_rpow_mul_log_rpow α (-1) (by norm_num) hy).const_mul C_π
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hy
        (intervalIntegrable_rpow_mul_primeCounting (α - 1) hy) hi2 fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      calc t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ)
          ≤ t ^ (α - 1) * (C_π * (t / Real.log t)) := by gcongr; exact hpi t ht.1
        _ = C_π * (t ^ α * Real.log t ^ (-1 : ℝ)) := by
            rw [Real.rpow_sub_one ht_pos.ne', Real.rpow_neg_one]; field_simp [ht_pos.ne']
    rw [piPow_abel_formula α hy]
    have hterm2 : (-α) * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤
        ((-α) * C_π * C_int) * (y ^ (α + 1) / Real.log y) := by
      calc (-α) * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ)
          ≤ (-α) * (C_π * ∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_mono hneg_α.le
        _ ≤ (-α) * (C_π * (C_int * (y ^ (α + 1) * Real.log y ^ (-1 : ℝ)))) := by
            gcongr; exact hint_bd y hy
        _ = ((-α) * C_π * C_int) * (y ^ (α + 1) / Real.log y) := by rw [Real.rpow_neg_one]; ring
    linarith

private lemma natLog2_floor_le {x : ℝ} (hx : 8 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ Real.log x / Real.log 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2L : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
    have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 2 (by have : 8 ≤ ⌊x⌋₊ := Nat.le_floor hx; omega)
    exact_mod_cast (Nat.le_floor_iff hx_pos.le).mp h1
  have hlog := Real.log_le_log (by positivity) h2L
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  exact (le_div_iff₀ hlog2).mpr hlog

private lemma tail_term_rpow_div_log_le {k C x : ℝ} (hx : 8 ≤ x) (hC : 0 < C) {m : ℕ}
    (hm3 : 3 ≤ m)
    (hpi : ∀ y : ℝ, 2 ≤ y → piPow ((m : ℝ) * k) y ≤ C * (y ^ ((m : ℝ) * k + 1) / Real.log y)) :
    (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) ≤
      C * (x ^ (k + 1 / 3 : ℝ) / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℝ := x ^ ((1 : ℝ) / m)
  by_cases hy2 : y < 2
  · rw [piPow_of_lt_two hy2, mul_zero]; positivity
  · push Not at hy2
    have hlogy : Real.log y = ((1 : ℝ) / m) * Real.log x := Real.log_rpow hx_pos _
    have hy_pow : y ^ ((m : ℝ) * k + 1) = x ^ (k + (1 : ℝ) / m) := by
      dsimp only [y]; rw [← Real.rpow_mul hx_pos.le]; congr 1; field_simp [hm_pos.ne']
    have hexp_le : x ^ (k + (1 : ℝ) / m) ≤ x ^ (k + 1 / 3 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have : (1 : ℝ) / m ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    calc (1 / (m : ℝ)) * piPow ((m : ℝ) * k) y
        ≤ (1 / (m : ℝ)) * (C * (y ^ ((m : ℝ) * k + 1) / Real.log y)) := by gcongr; exact hpi y hy2
      _ = C * (x ^ (k + (1 : ℝ) / m) / Real.log x) := by
          rw [hy_pow, hlogy]; field_simp [hm_pos.ne', hlogx.ne']
      _ ≤ C * (x ^ (k + 1 / 3 : ℝ) / Real.log x) := by gcongr

/-- **Lemma 1, first estimate** (`\label{Lemma1}`, `main.tex:140`): for $k > -1$,
$$\Pi_k(x) - \left(\pi_k(x) + \frac{1}{2}\pi_{2k}(x^{1/2})\right) = O(x^{k+1/3}) + O(\log x)$$
as $x \to \infty$. -/
theorem lemma1_part1 {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ primePowerCountingPow k x -
      (piPow k x + (1 / 2 : ℝ) * piPow (2 * k) (x ^ (1 / 2 : ℝ)))) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 3 : ℝ) + Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff_eq : ∀ {x : ℝ}, 8 ≤ x →
      primePowerCountingPow k x -
        (piPow k x + (1 / 2 : ℝ) * piPow (2 * k) (x ^ (1 / 2 : ℝ))) =
      ∑ m ∈ Finset.Icc 3 (Nat.log 2 ⌊x⌋₊),
        (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) := by
    intro x hx
    have hL2 : 2 ≤ Nat.log 2 ⌊x⌋₊ :=
      Nat.le_log_of_pow_le one_lt_two (by have : 8 ≤ ⌊x⌋₊ := Nat.le_floor hx; omega)
    have hsplit : Finset.Icc 1 (Nat.log 2 ⌊x⌋₊) =
        insert 1 (insert 2 (Finset.Icc 3 (Nat.log 2 ⌊x⌋₊))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [primePowerCountingPow_eq_sum_piPow k (by linarith), hsplit,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, div_one, one_mul, Real.rpow_one, Nat.cast_ofNat]
    ring
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨C_π, hC_π, hpi⟩ := exists_primeCounting_le_mul_div_log
    refine IsBigO.of_bound (C_π / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [hdiff_eq hx, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (piPow_nonneg _ _)), Real.norm_of_nonneg (by positivity)]
    have hcard : ((Finset.Icc 3 (Nat.log 2 ⌊x⌋₊)).card : ℝ) ≤ Real.log x / Real.log 2 := by
      have hc : (Finset.Icc 3 (Nat.log 2 ⌊x⌋₊)).card ≤ Nat.log 2 ⌊x⌋₊ := by simp
      exact (Nat.cast_le.mpr hc).trans (natLog2_floor_le hx)
    calc ∑ m ∈ Finset.Icc 3 (Nat.log 2 ⌊x⌋₊),
            (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))
        ≤ ∑ _m ∈ Finset.Icc 3 (Nat.log 2 ⌊x⌋₊), C_π * (x ^ (k + 1 / 3 : ℝ) / Real.log x) := by
          refine Finset.sum_le_sum fun m hm ↦
            tail_term_rpow_div_log_le hx hC_π (Finset.mem_Icc.mp hm).1 fun y hy ↦ ?_
          have hy_pos : 0 < y := by linarith
          calc piPow ((m : ℝ) * k) y
              ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * y ^ ((m : ℝ) * k) :=
                piPow_le_primeCounting_mul_rpow (by positivity) hy_pos.le
            _ ≤ (C_π * (y / Real.log y)) * y ^ ((m : ℝ) * k) := by gcongr; exact hpi y hy
            _ = C_π * (y ^ ((m : ℝ) * k + 1) / Real.log y) := by
                rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
      _ = ((Finset.Icc 3 (Nat.log 2 ⌊x⌋₊)).card : ℝ) *
            (C_π * (x ^ (k + 1 / 3 : ℝ) / Real.log x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (C_π * (x ^ (k + 1 / 3 : ℝ) / Real.log x)) := by gcongr
      _ = (C_π / Real.log 2) * x ^ (k + 1 / 3 : ℝ) := by field_simp [hlog2.ne', hlogx.ne']
      _ ≤ (C_π / Real.log 2) * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by gcongr; linarith
  · let N : ℕ := ⌊-1 / k⌋₊
    have hinv_k_nn : 0 ≤ -1 / k := by
      rw [show -1 / k = 1 / (-k) by ring]; exact div_nonneg zero_le_one (by linarith)
    have hinv_k_mul : (-1 / k) * k = -1 := by field_simp [hk0.ne]
    have hNk_ge : -1 ≤ (N : ℝ) * k := by
      have h2 := mul_le_mul_of_nonpos_right (Nat.floor_le hinv_k_nn) hk0.le; linarith
    have hN1k_lt : ((N + 1 : ℕ) : ℝ) * k < -1 := by
      have h1 : -1 / k < ((N + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have h2 := mul_lt_mul_of_neg_right h1 hk0; linarith
    obtain ⟨B_tail, _, hpi_tail⟩ := exists_piPow_le_of_lt_neg_one hN1k_lt
    have hmid_exists : ∀ m ∈ Finset.Icc 3 N, ∃ C_m : ℝ, 0 < C_m ∧ ∀ x : ℝ, 8 ≤ x →
        (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) ≤
          C_m * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by
      intro m hm
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmk_ge : -1 ≤ (m : ℝ) * k := by
        have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        nlinarith
      by_cases hmk_eq : (m : ℝ) * k = -1
      · refine ⟨1 / Real.log 2 + 1, by positivity, fun x hx ↦ ?_⟩
        have hx_pos : 0 < x := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
        set y : ℝ := x ^ ((1 : ℝ) / m)
        by_cases hy2 : y < 2
        · rw [piPow_of_lt_two hy2, mul_zero]; positivity
        · push Not at hy2
          have hy_le_x : y ≤ x := Real.rpow_le_self_of_one_le (by linarith)
            (div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m by omega)))
          have hlogy_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hy_le_x
          have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]
            exact Real.log_le_log (by norm_num) (by linarith)
          rw [hmk_eq]
          calc (1 / (m : ℝ)) * piPow (-1) y
              ≤ 1 * (1 + Real.log y) := mul_le_mul
                (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m by omega)) hm_pos.le)
                (piPow_neg_one_le hy2) (piPow_nonneg _ _) zero_le_one
            _ ≤ (1 / Real.log 2 + 1) * Real.log x := by linarith
            _ ≤ (1 / Real.log 2 + 1) * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by
                gcongr; exact le_add_of_nonneg_left (by positivity)
      · have hmk_gt : -1 < (m : ℝ) * k := lt_of_le_of_ne hmk_ge (Ne.symm hmk_eq)
        obtain ⟨C_m, hC_m, hpi_m⟩ := exists_piPow_le_rpow_div_log hmk_gt
        refine ⟨C_m / Real.log 2, by positivity, fun x hx ↦ ?_⟩
        have hx_pos : 0 < x := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
        have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        calc (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))
            ≤ C_m * (x ^ (k + 1 / 3 : ℝ) / Real.log x) :=
              tail_term_rpow_div_log_le hx hC_m hm3 hpi_m
          _ = (C_m * x ^ (k + 1 / 3 : ℝ)) / Real.log x := by ring
          _ ≤ (C_m * x ^ (k + 1 / 3 : ℝ)) / Real.log 2 := by gcongr
          _ = (C_m / Real.log 2) * x ^ (k + 1 / 3 : ℝ) := by ring
          _ ≤ (C_m / Real.log 2) * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by gcongr; linarith
    choose C_fn _ hC_fn using hmid_exists
    let C_mid : ℝ := ∑ m ∈ (Finset.Icc 3 N).attach, C_fn m.1 m.2
    refine IsBigO.of_bound (C_mid + B_tail / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [hdiff_eq hx, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (piPow_nonneg _ _)), Real.norm_of_nonneg (by positivity)]
    let S := Finset.Icc 3 (Nat.log 2 ⌊x⌋₊)
    have hpart := (Finset.sum_filter_add_sum_filter_not S (fun m ↦ m ≤ N)
      (fun m ↦ (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)))).symm
    have hmid_le : (∑ m ∈ S.filter (fun m ↦ m ≤ N),
        (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))) ≤
        C_mid * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by
      have hsub : S.filter (fun m ↦ m ≤ N) ⊆ Finset.Icc 3 N := fun m hm ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
      calc ∑ m ∈ S.filter (fun m ↦ m ≤ N),
              (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))
          ≤ ∑ m ∈ Finset.Icc 3 N,
              (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              mul_nonneg (by positivity) (piPow_nonneg _ _)
        _ = ∑ m ∈ (Finset.Icc 3 N).attach,
              (1 / (m.1 : ℝ)) * piPow ((m.1 : ℝ) * k) (x ^ ((1 : ℝ) / m.1)) :=
            (Finset.sum_attach _ _).symm
        _ ≤ ∑ m ∈ (Finset.Icc 3 N).attach, C_fn m.1 m.2 * (x ^ (k + 1 / 3 : ℝ) + Real.log x) :=
            Finset.sum_le_sum fun m _ ↦ hC_fn m.1 m.2 x hx
        _ = C_mid * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := (Finset.sum_mul ..).symm
    have htail_le : (∑ m ∈ S.filter (fun m ↦ ¬m ≤ N),
        (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))) ≤
        (B_tail / Real.log 2) * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by
      have hcard : ((S.filter (fun m ↦ ¬m ≤ N)).card : ℝ) ≤ Real.log x / Real.log 2 := by
        have hc : (S.filter (fun m ↦ ¬m ≤ N)).card ≤ Nat.log 2 ⌊x⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp [S])
        exact (Nat.cast_le.mpr hc).trans (natLog2_floor_le hx)
      calc ∑ m ∈ S.filter (fun m ↦ ¬m ≤ N),
              (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))
          ≤ ∑ _m ∈ S.filter (fun m ↦ ¬m ≤ N), B_tail := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_Icc, not_le] at hm
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hmk_le : (m : ℝ) * k ≤ ((N + 1 : ℕ) : ℝ) * k := by
              have : ((N + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.2
              nlinarith
            have hpi_mono : piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m)) ≤
                piPow (((N + 1 : ℕ) : ℝ) * k) (x ^ ((1 : ℝ) / m)) :=
              Finset.sum_le_sum fun p hp ↦ Real.rpow_le_rpow_of_exponent_le
                (Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE hp).one_le) hmk_le
            calc (1 / (m : ℝ)) * piPow ((m : ℝ) * k) (x ^ ((1 : ℝ) / m))
                ≤ 1 * piPow (((N + 1 : ℕ) : ℝ) * k) (x ^ ((1 : ℝ) / m)) := mul_le_mul
                  (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m by omega)) hm_pos.le)
                  hpi_mono (piPow_nonneg _ _) zero_le_one
              _ ≤ B_tail := by linarith [hpi_tail (x ^ ((1 : ℝ) / m))]
        _ = ((S.filter (fun m ↦ ¬m ≤ N)).card : ℝ) * B_tail := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log x / Real.log 2) * B_tail := by gcongr
        _ = (B_tail / Real.log 2) * Real.log x := by ring
        _ ≤ (B_tail / Real.log 2) * (x ^ (k + 1 / 3 : ℝ) + Real.log x) := by
            gcongr; exact le_add_of_nonneg_left (by positivity)
    linarith

private lemma isBigO_rpow_one_third_div_log (k : ℝ) :
    (fun x : ℝ ↦ x ^ (k + 1 / 3 : ℝ)) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x := by
  have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 / 6 : ℝ) := by
    simpa using isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨C, hC⟩ := hlog_o.isBigO.bound
  refine IsBigO.of_bound (max 1 C) ?_
  filter_upwards [hC, eventually_ge_atTop (8 : ℝ)] with x hx hx8
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow : x ^ (k + 1 / 2 : ℝ) = x ^ (k + 1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have h1 : x ^ (k + 1 / 3 : ℝ) ≤ max 1 C * (x ^ (k + 1 / 2 : ℝ) / Real.log x) := by
    rw [mul_div_assoc', le_div_iff₀ hlogx]
    calc x ^ (k + 1 / 3 : ℝ) * Real.log x
        ≤ x ^ (k + 1 / 3 : ℝ) * (C * x ^ (1 / 6 : ℝ)) := by gcongr
      _ ≤ x ^ (k + 1 / 3 : ℝ) * (max 1 C * x ^ (1 / 6 : ℝ)) := by gcongr; exact le_max_right _ _
      _ = max 1 C * x ^ (k + 1 / 2 : ℝ) := by rw [hpow]; ring
  exact h1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (by positivity))

/-- **Lemma 1, second estimate** (`\label{Lemma1}`, `main.tex:144`): for $k > -1$,
$$\Pi_k(x) - \pi_k(x) = O\!\left(\frac{x^{k+1/2}}{\log x}\right) + O(\log x)$$
as $x \to \infty$. -/
theorem lemma1_part2 {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ primePowerCountingPow k x - piPow k x) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_bigO : (fun x : ℝ ↦ Real.log x) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hp1 := (lemma1_part1 hk).trans ((isBigO_rpow_one_third_div_log k).add hlog_bigO)
  have h2k : (fun x : ℝ ↦ (1 / 2 : ℝ) * piPow (2 * k) (x ^ (1 / 2 : ℝ))) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x := by
    rcases lt_trichotomy (2 * k) (-1) with hlt | heq | hgt
    · obtain ⟨B, _, hpi⟩ := exists_piPow_le_of_lt_neg_one hlt
      refine IsBigO.of_bound (B / Real.log 2) ?_
      filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (piPow_nonneg _ _)),
        Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * piPow (2 * k) (x ^ (1 / 2 : ℝ))
          ≤ 1 * B := mul_le_mul (by norm_num) (hpi _) (piPow_nonneg _ _) zero_le_one
        _ ≤ (B / Real.log 2) * Real.log x := by
            rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith))
              (by positivity)
        _ ≤ (B / Real.log 2) * (x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x) := by
            gcongr; exact le_add_of_nonneg_left (by positivity)
    · refine IsBigO.of_bound (1 / Real.log 2 + 1) ?_
      filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
      rw [heq, Real.norm_of_nonneg (mul_nonneg (by norm_num) (piPow_nonneg _ _)),
        Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * piPow (-1) (x ^ (1 / 2 : ℝ))
          ≤ 1 * (1 + Real.log (x ^ (1 / 2 : ℝ))) := mul_le_mul (by norm_num)
            (piPow_neg_one_le (two_le_rpow_half (by linarith))) (piPow_nonneg _ _) zero_le_one
        _ ≤ 1 + Real.log x := by linarith [Real.log_le_log (by positivity) hsqrt_le]
        _ ≤ (1 / Real.log 2 + 1) * Real.log x := by
            have : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]
              exact Real.log_le_log (by norm_num) (by linarith)
            linarith
        _ ≤ (1 / Real.log 2 + 1) * (x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x) := by
            gcongr; exact le_add_of_nonneg_left (by positivity)
    · obtain ⟨C, _, hpi⟩ := exists_piPow_le_rpow_div_log hgt
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hpow : (x ^ (1 / 2 : ℝ)) ^ (2 * k + 1) = x ^ (k + 1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
      have hlogy : Real.log (x ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hx_pos _
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (piPow_nonneg _ _)),
        Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * piPow (2 * k) (x ^ (1 / 2 : ℝ))
          ≤ (1 / 2 : ℝ) * (C * ((x ^ (1 / 2 : ℝ)) ^ (2 * k + 1) / Real.log (x ^ (1 / 2 : ℝ)))) := by
            gcongr; exact hpi _ (two_le_rpow_half (by linarith))
        _ = C * (x ^ (k + 1 / 2 : ℝ) / Real.log x) := by rw [hpow, hlogy]; field_simp [hlogx.ne']
        _ ≤ C * (x ^ (k + 1 / 2 : ℝ) / Real.log x + Real.log x) := by
            gcongr; exact le_add_of_nonneg_right (by positivity)
  refine (hp1.add h2k).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x ↦ by ring

private lemma isBigO_piPow_sub_rpow_div_log {α : ℝ} (hα : 0 < α) :
    (fun y : ℝ ↦ piPow α y - y ^ (α + 1) / ((α + 1) * Real.log y)) =O[atTop]
      fun y : ℝ ↦ y ^ (α + 1) / Real.log y ^ 2 := by
  obtain ⟨C₀, hC₀, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  obtain ⟨C₂, hC₂, hint2_bd⟩ := exists_integral_rpow_mul_log_rpow_le (-2 : ℝ) (by linarith : -1 < α)
  obtain ⟨M₁, hM₁⟩ := (isBigO_integral_rpow_mul_log_rpow_sub (-1 : ℝ) (by linarith : -1 < α)).bound
  rw [eventually_atTop] at hM₁
  obtain ⟨T₁, hT₁⟩ := hM₁
  have hα_ne : α + 1 ≠ 0 := by linarith
  refine IsBigO.of_bound (C₀ + α * M₁ + α * C₀ * C₂) ?_
  filter_upwards [eventually_ge_atTop (max 2 T₁)] with y hy
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hy_pos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  set R : ℝ → ℝ := fun t ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t
  have hi1 := intervalIntegrable_rpow_mul_log_rpow α (-1) (by norm_num) hy2
  have hi_all := intervalIntegrable_rpow_mul_primeCounting (α - 1) hy2
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1) * R t) volume 2 y := by
    refine (hi_all.sub hi1).congr fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [(Set.uIoc_of_le hy2 ▸ ht).1]
    dsimp only [R]; rw [Real.rpow_sub_one ht_pos.ne', Real.rpow_neg_one]; field_simp [ht_pos.ne']
  have hsplit_int :
      (∫ t in (2 : ℝ)..y, t ^ (α - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ)) =
        (∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) +
          ∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [(Set.uIcc_of_le hy2 ▸ ht).1]
    dsimp only [R]; rw [Real.rpow_sub_one ht_pos.ne', Real.rpow_neg_one]
    field_simp [ht_pos.ne']; ring
  have h_id :
      piPow α y - y ^ (α + 1) / ((α + 1) * Real.log y) =
        y ^ α * R y -
          α * ((∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) -
            y ^ (α + 1) * Real.log y ^ (-1 : ℝ) / (α + 1)) -
          α * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t := by
    rw [piPow_abel_formula α hy2, hsplit_int]
    have hpi_y : (Nat.primeCounting ⌊y⌋₊ : ℝ) = y / Real.log y + R y := by dsimp only [R]; ring
    rw [hpi_y, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_neg_one]
    field_simp [hy_pos.ne', hlogy.ne', hα_ne]; ring
  have hterm1 : |y ^ α * R y| ≤ C₀ * (y ^ (α + 1) / Real.log y ^ 2) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos α)]
    calc y ^ α * |R y| ≤ y ^ α * (C₀ * y / Real.log y ^ 2) := by gcongr; exact hpi y hy2
      _ = C₀ * (y ^ (α + 1) / Real.log y ^ 2) := by rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
  have hterm2 :
      |α * ((∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) -
        y ^ (α + 1) * Real.log y ^ (-1 : ℝ) / (α + 1))| ≤
      (α * M₁) * (y ^ (α + 1) / Real.log y ^ 2) := by
    have hb := hT₁ y ((le_max_right _ _).trans hy)
    have hlog_sq : Real.log y ^ (-2 : ℝ) = (Real.log y ^ 2)⁻¹ := by
      rw [Real.rpow_neg hlogy.le, Real.rpow_two]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      show (-1 : ℝ) - 1 = (-2 : ℝ) by norm_num, hlog_sq] at hb
    rw [abs_mul, abs_of_pos hα]
    calc α * |(∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) -
            y ^ (α + 1) * Real.log y ^ (-1 : ℝ) / (α + 1)|
        ≤ α * (M₁ * (y ^ (α + 1) * (Real.log y ^ 2)⁻¹)) := mul_le_mul_of_nonneg_left hb hα.le
      _ = (α * M₁) * (y ^ (α + 1) / Real.log y ^ 2) := by ring
  have hterm3 : |α * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t| ≤
      (α * C₀ * C₂) * (y ^ (α + 1) / Real.log y ^ 2) := by
    have hi_maj := (intervalIntegrable_rpow_mul_log_rpow α (-2) (by norm_num) hy2).const_mul C₀
    rw [abs_mul, abs_of_pos hα]
    calc α * |∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t|
        ≤ α * ∫ t in (2 : ℝ)..y, |t ^ (α - 1) * R t| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hy2) hα.le
      _ ≤ α * ∫ t in (2 : ℝ)..y, C₀ * (t ^ α * Real.log t ^ (-2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hy2 hi2.abs hi_maj fun t ht ↦ ?_) hα.le
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
          calc t ^ (α - 1) * |R t| ≤ t ^ (α - 1) * (C₀ * t / Real.log t ^ 2) := by
                gcongr; exact hpi t ht.1
            _ = C₀ * (t ^ α * Real.log t ^ (-2 : ℝ)) := by
                rw [Real.rpow_sub_one ht_pos.ne', Real.rpow_neg hlogt.le, Real.rpow_two]
                field_simp [ht_pos.ne', hlogt.ne']
      _ = α * (C₀ * ∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-2 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ α * (C₀ * (C₂ * (y ^ (α + 1) * Real.log y ^ (-2 : ℝ)))) := by gcongr; exact hint2_bd y hy2
      _ = (α * C₀ * C₂) * (y ^ (α + 1) / Real.log y ^ 2) := by
          rw [Real.rpow_neg hlogy.le, Real.rpow_two]; ring
  rw [h_id, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have htri : |y ^ α * R y -
      α * ((∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) -
        y ^ (α + 1) * Real.log y ^ (-1 : ℝ) / (α + 1)) -
      α * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t| ≤
      |y ^ α * R y| +
        |α * ((∫ t in (2 : ℝ)..y, t ^ α * Real.log t ^ (-1 : ℝ)) -
          y ^ (α + 1) * Real.log y ^ (-1 : ℝ) / (α + 1))| +
        |α * ∫ t in (2 : ℝ)..y, t ^ (α - 1) * R t| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

/-- **Second-order asymptotic for $\Pi_k(x) - \pi_k(x)$** (`main.tex:331`): for $k > 0$,
$$\Pi_k(x) - \pi_k(x) - \frac{x^{k+1/2}}{(2k+1)\log x} = o\!\left(\frac{x^{k+1/2}}{\log x}\right)$$
as $x \to \infty$. -/
theorem primePowerCountingPow_sub_piPow_asymptotic {k : ℝ} (hk : 0 < k) :
    (fun x : ℝ ↦ primePowerCountingPow k x - piPow k x -
      x ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log x)) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x := by
  have hrpow_o : (fun x : ℝ ↦ x ^ (k + 1 / 3 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x := by
    have hlog_o := isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 6)
    rw [isLittleO_iff] at hlog_o ⊢
    intro c hc
    filter_upwards [hlog_o hc, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    rw [Real.rpow_one, Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity)] at hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_div_assoc', le_div_iff₀ hlogx]
    have hpow : x ^ (k + 1 / 2 : ℝ) = x ^ (k + 1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc x ^ (k + 1 / 3 : ℝ) * Real.log x
        ≤ x ^ (k + 1 / 3 : ℝ) * (c * x ^ (1 / 6 : ℝ)) := by gcongr
      _ = c * x ^ (k + 1 / 2 : ℝ) := by rw [hpow]; ring
  have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x := by
    have hlog2_o := isLittleO_log_rpow_rpow_atTop 2 (by linarith : 0 < k + 1 / 2)
    rw [isLittleO_iff] at hlog2_o ⊢
    intro c hc
    filter_upwards [hlog2_o hc, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hx
    rw [Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity),
      mul_div_assoc', le_div_iff₀ hlogx, ← sq]
    exact hx
  have hpart1 := (lemma1_part1 (by linarith : -1 < k)).trans_isLittleO (hrpow_o.add hlog_o)
  have hpi2k_o :
      (fun y : ℝ ↦ piPow (2 * k) y - y ^ (2 * k + 1) / ((2 * k + 1) * Real.log y)) =o[atTop]
      fun y : ℝ ↦ y ^ (2 * k + 1) / Real.log y := by
    refine (isBigO_piPow_sub_rpow_div_log (by linarith : 0 < 2 * k)).trans_isLittleO ?_
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 / c))
    filter_upwards [eventually_ge_atTop (max 2 T)] with y hy
    have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      sq, ← div_div, div_le_iff₀ hlogy]
    have h1 : 1 ≤ Real.log y * c := (div_le_iff₀ hc).mp (hT y ((le_max_right _ _).trans hy))
    calc y ^ (2 * k + 1) / Real.log y = 1 * (y ^ (2 * k + 1) / Real.log y) := (one_mul _).symm
      _ ≤ (Real.log y * c) * (y ^ (2 * k + 1) / Real.log y) := by gcongr
      _ = (c * (y ^ (2 * k + 1) / Real.log y)) * Real.log y := by ring
  have hpart2 : (fun x : ℝ ↦ (1 / 2 : ℝ) *
      (piPow (2 * k) (x ^ (1 / 2 : ℝ)) -
        (x ^ (1 / 2 : ℝ)) ^ (2 * k + 1) / ((2 * k + 1) * Real.log (x ^ (1 / 2 : ℝ))))) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x := by
    have hcomp := (hpi2k_o.comp_tendsto
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul_left (1 / 2 : ℝ)
    refine hcomp.trans_isBigO (IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hpow : (x ^ (1 / 2 : ℝ)) ^ (2 * k + 1) = x ^ (k + 1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hlogy : Real.log (x ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hx_pos _
    dsimp only [Function.comp_def]
    rw [hpow, hlogy, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show x ^ (k + 1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.log x) =
        2 * (x ^ (k + 1 / 2 : ℝ) / Real.log x) by ring]
  refine (hpart1.add hpart2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hpow : (x ^ (1 / 2 : ℝ)) ^ (2 * k + 1) = x ^ (k + 1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hlogy : Real.log (x ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log x := Real.log_rpow hx_pos _
  rw [hpow, hlogy]
  field_simp [hlogx.ne', (by linarith : 2 * k + 1 ≠ 0)]; ring

/-! ### 3. Abel Summation Identities -/

private lemma hasDerivAt_logIntegral {u : ℝ} (hu1 : 1 < u) :
    HasDerivAt TauCeti.Real.logIntegral ((Real.log u)⁻¹) u := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (Real.log t)⁻¹) u :=
    (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hu1).ne'
  have hcont_on : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.Ioi 1) := by
    simpa using TauCeti.Real.continuousOn_inv_log_pow 1
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 u := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hu1
  have heq : TauCeti.Real.logIntegral = fun t : ℝ ↦ ∫ s in (2 : ℝ)..t, (Real.log s)⁻¹ :=
    funext TauCeti.Real.logIntegral_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_on.stronglyMeasurableAtFilter isOpen_Ioi u hu1) hcont

private lemma continuousOn_logIntegral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn TauCeti.Real.logIntegral (Set.Icc a b) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 b := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
  have heq : TauCeti.Real.logIntegral = fun u : ℝ ↦ ∫ t in (2 : ℝ)..u, (Real.log t)⁻¹ :=
    funext TauCeti.Real.logIntegral_def
  rw [heq]
  exact (continuousOn_intervalIntegral_right (ha.trans hab) hint).mono
    (Set.Icc_subset_Icc_left ha)

private lemma integral_rpow_mul_inv_log_eq_sub {k : ℝ} (hk : -1 < k) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, t ^ k * (Real.log t)⁻¹) =
      TauCeti.Real.logIntegral (x ^ (k + 1)) -
        TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) := by
  have hk1 : 0 < k + 1 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ TauCeti.Real.logIntegral (u ^ (k + 1)))
        (t ^ k * (Real.log t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hpow_gt1 : 1 < t ^ (k + 1) := Real.one_lt_rpow (by linarith [ht.1]) hk1
    have hcomp := (hasDerivAt_logIntegral hpow_gt1).comp t
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne'))
    refine hcomp.congr_deriv ?_
    rw [Real.log_rpow ht_pos, show (k + 1) - 1 = k by ring]
    field_simp [hk1.ne', hlogt.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ k * (Real.log t)⁻¹) volume 2 x := by
    simpa [Real.rpow_neg_one] using intervalIntegrable_rpow_mul_log_rpow k (-1) (by norm_num) hx
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma rpow_mul_logIntegral_sub_integral_eq (k : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    x ^ k * TauCeti.Real.logIntegral x -
      k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t =
    ∫ t in (2 : ℝ)..x, t ^ k * (Real.log t)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ k * TauCeti.Real.logIntegral u)
        (k * t ^ (k - 1) * TauCeti.Real.logIntegral t + t ^ k * (Real.log t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).mul
      (hasDerivAt_logIntegral (by linarith [ht.1]))
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * TauCeti.Real.logIntegral t)
      volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have hcont1 : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc 2 x) := fun t ht ↦
      (Real.continuousAt_rpow_const t (k - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
    exact (hcont1.mul (continuousOn_logIntegral le_rfl hx)).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ k * (Real.log t)⁻¹) volume 2 x := by
    simpa [Real.rpow_neg_one] using intervalIntegrable_rpow_mul_log_rpow k (-1) (by norm_num) hx
  have hint_all : IntervalIntegrable
      (fun t : ℝ ↦ k * t ^ (k - 1) * TauCeti.Real.logIntegral t + t ^ k * (Real.log t)⁻¹)
      volume 2 x :=
    ((hint1.const_mul k).add hint2).congr fun _ _ ↦ by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_all
  rw [intervalIntegral.integral_add
      ((hint1.const_mul k).congr fun _ _ ↦ by ring) hint2,
    show (∫ t in (2 : ℝ)..x, k * t ^ (k - 1) * TauCeti.Real.logIntegral t) =
      k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring,
    TauCeti.Real.logIntegral_two, mul_zero, sub_zero] at hftc
  linarith

/-- **Abel summation identity for $\pi_k(x) - \pi(x^{k+1})$** (`main.tex:87`): for any $k > -1$,
writing $E(y) = \pi(\lfloor y \rfloor_+) - \mathrm{Li}(y)$,
$$\pi_k(x) - \pi(x^{k+1}) = -E(x^{k+1}) + x^k E(x) - k \int_2^x t^{k-1} E(t)\,dt + O(1)$$
as $x \to \infty$. -/
theorem piPow_sub_pi_rpow_eq_abel {k : ℝ} (hk : -1 < k) :
    let E : ℝ → ℝ := fun y ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y
    (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (-E (x ^ (k + 1)) + x ^ k * E x - k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t)) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  intro E
  refine IsBigO.of_bound |TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1))| ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hint_li : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * TauCeti.Real.logIntegral t)
      volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have hcont1 : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc 2 x) := fun t ht ↦
      (Real.continuousAt_rpow_const t (k - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
    exact (hcont1.mul (continuousOn_logIntegral le_rfl hx)).integrableOn_Icc
  have hint_sub : (∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =
      (∫ t in (2 : ℝ)..x, t ^ (k - 1) * (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
        ∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_rpow_mul_primeCounting (k - 1) hx) hint_li]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [E]; ring
  have hsub_eq : (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (-E (x ^ (k + 1)) + x ^ k * E x - k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =
      (x ^ k * TauCeti.Real.logIntegral x -
        k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * TauCeti.Real.logIntegral t) -
        TauCeti.Real.logIntegral (x ^ (k + 1)) := by
    rw [piPow_abel_formula k hx, hint_sub]
    dsimp only [E]; ring
  have hcalc : (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (-E (x ^ (k + 1)) + x ^ k * E x - k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =
      -TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1)) := by
    rw [hsub_eq, rpow_mul_logIntegral_sub_integral_eq k hx, integral_rpow_mul_inv_log_eq_sub hk hx]
    ring
  rw [hcalc, Real.norm_eq_abs, abs_neg, norm_one, mul_one]

/-- **Abel summation decomposition of $\Pi_k(x)$ via $\psi_k(x)$** (`main.tex:224–228`): for any
$k \ne -1$ and $x \ge 2$,
$$\Pi_k(x) = \frac{\psi_k(x)}{\log x} + \int_2^x \frac{\psi_k(t) - t^{k+1}/(k+1)}{t \log^2 t}\,dt
+ \frac{1}{k+1} \int_2^x \frac{t^k}{\log^2 t}\,dt.$$ -/
theorem primePowerCountingPow_eq_abel_psiPow {k : ℝ} (hk : k ≠ -1) {x : ℝ} (hx : 2 ≤ x) :
    primePowerCountingPow k x =
      psiPow k x / Real.log x +
        (∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) +
        (1 / (k + 1)) * ∫ t in (2 : ℝ)..x, t ^ k / Real.log t ^ 2 := by
  have hk1 : k + 1 ≠ 0 := by intro h; exact hk (by linarith)
  let c : ℕ → ℝ := fun n ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hsum_c (t : ℝ) : ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n = psiPow k t := by
    rw [psiPow_def, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
      ← Finset.Icc_add_one_left_eq_Ioc, hc0, zero_add]
    simp [c]
  have hsum_pi : primePowerCountingPow k x =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (n : ℝ))⁻¹ * c n := by
    have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hsplit : Finset.Icc 0 ⌊x⌋₊ = insert 0 (insert 1 (Finset.Icc 2 ⌊x⌋₊)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [primePowerCountingPow_def, hsplit, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), hc0, hc1, mul_zero, mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [c]; ring
  have hderiv_inv : ∀ t : ℝ, 2 ≤ t →
      HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine ((Real.hasDerivAt_log ht0).inv hlogt).congr_deriv ?_
    field_simp [ht0, hlogt]
  have habel := sum_mul_eq_sub_integral_mul₁ (f := fun u : ℝ ↦ (Real.log u)⁻¹) c hc0 hc1 x
    (fun t ht ↦ (hderiv_inv t ht.1).differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      refine ContinuousWithinAt.congr ?_ (fun s hs ↦ (hderiv_inv s hs.1).deriv)
        (hderiv_inv t ht.1).deriv
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
        (mul_ne_zero ht0 hlogt)).neg.continuousWithinAt)
  have hint_abel : (∫ t in Set.Ioc 2 x, deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * psiPow k t) =
      -∫ t in (2 : ℝ)..x, psiPow k t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_ge : 2 ≤ t := (Set.uIcc_of_le hx ▸ ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [(hderiv_inv t ht_ge).deriv]
    field_simp [ht0, hlogt]
  have hpi_eq : primePowerCountingPow k x =
      psiPow k x / Real.log x + ∫ t in (2 : ℝ)..x, psiPow k t / (t * Real.log t ^ 2) := by
    rw [hsum_pi, habel, hsum_c x]
    simp_rw [hsum_c]
    rw [hint_abel, div_eq_inv_mul]
    ring
  have hi_psi : IntervalIntegrable (fun t : ℝ ↦ psiPow k t / (t * Real.log t ^ 2)) volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.Icc 2 x) := fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
        (mul_ne_zero ht0 hlogt)).continuousWithinAt
    refine (intervalIntegrable_continuousOn_mul_sum_Icc c 1 (by norm_num) hx hcont).congr
      fun t _ ↦ ?_
    rw [psiPow_def, div_eq_mul_inv, mul_comm]
  have hi_tk : IntervalIntegrable (fun t : ℝ ↦ t ^ k / Real.log t ^ 2) volume 2 x := by
    simpa [Real.rpow_neg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), Real.rpow_two,
      div_eq_mul_inv] using intervalIntegrable_rpow_mul_log_rpow k (-2) (by norm_num) hx
  have hi_diff : IntervalIntegrable
      (fun t : ℝ ↦ (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) volume 2 x := by
    refine (hi_psi.sub (hi_tk.const_mul (1 / (k + 1)))).congr fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [(Set.uIoc_of_le hx ▸ ht).1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [(Set.uIoc_of_le hx ▸ ht).1])).ne'
    rw [Real.rpow_add ht_pos, Real.rpow_one]
    field_simp [ht_pos.ne', hlogt, hk1]
  have hsum_int :
      (∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) +
        (1 / (k + 1)) * ∫ t in (2 : ℝ)..x, t ^ k / Real.log t ^ 2 =
      ∫ t in (2 : ℝ)..x, psiPow k t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_diff (hi_tk.const_mul (1 / (k + 1)))]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [(Set.uIcc_of_le hx ▸ ht).1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [(Set.uIcc_of_le hx ▸ ht).1])).ne'
    rw [Real.rpow_add ht_pos, Real.rpow_one]
    field_simp [ht_pos.ne', hlogt, hk1]; ring
  rw [hpi_eq, ← hsum_int]
  ring

end

end Papers.arxiv_2209_12845
