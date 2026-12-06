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

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2209_12845.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Improper Integral of Weighted Prime Counting Differences (`arXiv:2209.12845`)

This module formalizes Section 2 and Theorem 2 of Lawrence C. Washington, *"Sums of Powers of
Primes II"* (`arXiv:2209.12845`). For every real number $k > -1$, discrete Abel summation on
$[1, x]$ expresses both $\int_1^x \pi_k(t) t^{-(k+2)}\,dt$ and
$\int_1^x \pi(t^{k+1}) t^{-(k+2)}\,dt$ in terms of the prime reciprocal sum
$M_2(y) = \sum_{p \le y} 1 / p$. Combining Mertens' second theorem
$M_2(y) = \log\log y + B + o(1)$ with the Prime Number Theorem decay $\pi(y) / y \to 0$ yields
$$\lim_{x \to \infty} \int_1^x \frac{\pi_k(t) - \pi(t^{k+1})}{t^{k+2}}\,dt
  = -\frac{\log(k + 1)}{k + 1},$$
which is strictly negative for $k > 0$ and strictly positive for $-1 < k < 0$.

## Main declarations

- `Papers.arxiv_2209_12845.integral_piPow_div_rpow`: discrete Abel summation identity for
  $\int_1^x \pi_k(t) / t^{k+2}\,dt$.
- `Papers.arxiv_2209_12845.integral_primeCounting_rpow_div_rpow`: discrete Abel summation
  identity for $\int_1^x \pi(\lfloor t^{k+1} \rfloor_+) / t^{k+2}\,dt$.
- `Papers.arxiv_2209_12845.integral_piPow_sub_pi_rpow_div`: combined finite-interval identity
  for $\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)) / t^{k+2}\,dt$.
- `Papers.arxiv_2209_12845.tendsto_piPow_div_rpow_atTop`: decay
  $\pi_k(x) / x^{k+1} \to 0$ as $x \to \infty$ for $k > -1$.
- `Papers.arxiv_2209_12845.tendsto_primeCounting_rpow_div_rpow_atTop`: decay
  $\pi(\lfloor x^{k+1} \rfloor_+) / x^{k+1} \to 0$ as $x \to \infty$ for $k > -1$.
- `Papers.arxiv_2209_12845.tendsto_integral_piPow_sub_pi_rpow_div`: convergence of
  $\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)) / t^{k+2}\,dt$ to $-\log(k+1)/(k+1)$.
- `Papers.arxiv_2209_12845.theorem2_neg_of_pos`,
  `Papers.arxiv_2209_12845.theorem2_pos_of_neg`: sign determination of $-\log(k+1)/(k+1)$
  for $k > 0$ and $-1 < k < 0$.
- `Papers.arxiv_2209_12845.eventually_integral_piPow_sub_pi_rpow_div_neg`,
  `Papers.arxiv_2209_12845.eventually_integral_piPow_sub_pi_rpow_div_pos`: eventual strict sign
  of the truncated improper integral for large $x$.

## Source correspondence

- `main.tex` (lines 64–68, Theorem 2; lines 276–302, Section 2):
  all theorems in this module.

## Formalization Notes

None in this module.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Calculus and Step-Indicator Integration Helpers -/

private lemma integral_rpow_of_pos {s a b : ℝ} (hs : s ≠ -1) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ s) = (b ^ (s + 1) - a ^ (s + 1)) / (s + 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; rintro ⟨h1, _⟩; linarith
  exact integral_rpow (Or.inr ⟨hs, h0⟩)

private lemma intervalIntegrable_const_mul_rpow (c s : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ c * t ^ s) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  exact continuousWithinAt_const.mul
    ((Real.continuousAt_rpow_const t s (Or.inl ht_pos.ne')).continuousWithinAt)

private lemma intervalIntegrable_indicator_Ici {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable ((Set.Ici c).indicator f) volume a b :=
  ⟨hf.1.indicator measurableSet_Ici, hf.2.indicator measurableSet_Ici⟩

private lemma intervalIntegrable_congr_uIcc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (h : EqOn f g (Set.uIcc a b)) :
    IntervalIntegrable g volume a b :=
  ⟨hf.1.congr_fun (fun _ ht ↦ h (Set.uIoc_subset_uIcc (Set.mem_uIoc.mpr (Or.inl ht))))
      measurableSet_Ioc,
    hf.2.congr_fun (fun _ ht ↦ h (Set.uIoc_subset_uIcc (Set.mem_uIoc.mpr (Or.inr ht))))
      measurableSet_Ioc⟩

private lemma intervalIntegrable_ite_const_mul_rpow (c c₀ s : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ if c ≤ t then c₀ * t ^ s else 0) volume 1 x := by
  have h_eq : (fun t : ℝ ↦ if c ≤ t then c₀ * t ^ s else 0) =
      (Set.Ici c).indicator (fun t : ℝ ↦ c₀ * t ^ s) := by
    funext t; simp [Set.indicator_apply]
  rw [h_eq]
  exact intervalIntegrable_indicator_Ici c (intervalIntegrable_const_mul_rpow c₀ s zero_lt_one hx)

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum_aux s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_ite_le_eq {f : ℝ → ℝ} {c x : ℝ} (h1c : 1 ≤ c) (hcx : c ≤ x)
    (hf : IntervalIntegrable f volume 1 x) :
    (∫ t in (1 : ℝ)..x, if c ≤ t then f t else 0) = ∫ t in c..x, f t := by
  have h1x : 1 ≤ x := h1c.trans hcx
  let g : ℝ → ℝ := (Set.Ici c).indicator f
  have hg_eq : (fun t : ℝ ↦ if c ≤ t then f t else 0) = g := by
    funext t; simp [g, Set.indicator_apply]
  have hg_int : IntervalIntegrable g volume 1 x := intervalIntegrable_indicator_Ici c hf
  have hg_1c : IntervalIntegrable g volume 1 c :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le h1x]; exact ⟨h1c, hcx⟩))
  have hg_cx : IntervalIntegrable g volume c x :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le h1x]; exact ⟨h1c, hcx⟩))
  have h_left : (∫ t in (1 : ℝ)..c, g t) = 0 := by
    rw [intervalIntegral.integral_of_le h1c, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ioo (1 : ℝ) c, g t = ∫ _t in Set.Ioo (1 : ℝ) c, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        Set.indicator_of_notMem (not_le.mpr ht.2) f
    rw [hcongr, integral_zero]
  have h_right : (∫ t in c..x, g t) = ∫ t in c..x, f t := by
    rw [intervalIntegral.integral_of_le hcx, intervalIntegral.integral_of_le hcx]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Set.indicator_of_mem ht.1.le f
  rw [hg_eq, ← intervalIntegral.integral_add_adjacent_intervals hg_1c hg_cx, h_left, zero_add,
    h_right]

/-! ### 2. Discrete Abel Summation Identities on `[1, x]` -/

private lemma eqOn_piPow_mul_rpow (k s : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    EqOn (fun t : ℝ ↦ piPow k t * t ^ s)
      (fun t : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, if (p : ℝ) ≤ t then (p : ℝ) ^ k * t ^ s else 0)
      (Set.uIcc 1 x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  dsimp only
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hsub : Nat.primesLE ⌊t⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := Nat.primesLE_mono (Nat.floor_mono ht.2)
  rw [piPow_def, Finset.sum_mul, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : (p : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp (Nat.le_of_mem_primesLE hp)
    rw [ite_eq_left hp_le]
  · intro p hp hnot
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_not_le : ¬ (p : ℝ) ≤ t := fun hle ↦
      hnot (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff ht0).mpr hle, hp_prime⟩)
    rw [ite_eq_right hp_not_le]

/-- Exact discrete Abel summation identity for $\pi_k(t) / t^{k+2}$ on $[1, x]$:
for $k > -1$ and $x \ge 1$,
$$\int_1^x \frac{\pi_k(t)}{t^{k+2}}\,dt
  = -\frac{1}{k+1} \frac{\pi_k(x)}{x^{k+1}} + \frac{1}{k+1} \sum_{p \le x} \frac{1}{p}.$$ -/
theorem integral_piPow_div_rpow {k x : ℝ} (hk : -1 < k) (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, piPow k t / t ^ (k + 2)) =
      -(1 / (k + 1)) * (piPow k x / x ^ (k + 1)) +
        (1 / (k + 1)) * EulerProduct.mertensSecondSum x := by
  have hx0 : 0 ≤ x := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have hk1_ne : k + 1 ≠ 0 := hk1_pos.ne'
  have hdiv_eq : EqOn (fun t : ℝ ↦ piPow k t / t ^ (k + 2))
      (fun t : ℝ ↦ piPow k t * t ^ (-(k + 2))) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]; intro t ht; dsimp only
    rw [div_eq_mul_inv, Real.rpow_neg (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr hdiv_eq,
    intervalIntegral.integral_congr (eqOn_piPow_mul_rpow k (-(k + 2)) hx),
    integral_finset_sum_aux (Nat.primesLE ⌊x⌋₊) _ fun p _ ↦
      intervalIntegrable_ite_const_mul_rpow (p : ℝ) ((p : ℝ) ^ k) (-(k + 2)) hx]
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      (∫ t in (1 : ℝ)..x, if (p : ℝ) ≤ t then (p : ℝ) ^ k * t ^ (-(k + 2)) else 0) =
        (1 / (k + 1)) * (1 / (p : ℝ) - (p : ℝ) ^ k / x ^ (k + 1)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpx : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hx0)
    have hbase := intervalIntegrable_const_mul_rpow ((p : ℝ) ^ k) (-(k + 2)) zero_lt_one hx
    rw [integral_ite_le_eq hp1 hpx hbase, intervalIntegral.integral_const_mul,
      integral_rpow_of_pos (by linarith) hp_pos hpx]
    have hexp : -(k + 2) + 1 = -(k + 1) := by ring
    have hp_pow : (p : ℝ) ^ k * (p : ℝ) ^ (-(k + 1)) = 1 / (p : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      have hsub1 : k + -(k + 1) = (-1 : ℝ) := by ring
      rw [hsub1, Real.rpow_neg_one, inv_eq_one_div]
    have hx_pow : (p : ℝ) ^ k * x ^ (-(k + 1)) = (p : ℝ) ^ k / x ^ (k + 1) := by
      rw [Real.rpow_neg hx0, div_eq_mul_inv]
    rw [hexp]
    calc (p : ℝ) ^ k * ((x ^ (-(k + 1)) - (p : ℝ) ^ (-(k + 1))) / (-(k + 1)))
        = (1 / (k + 1)) * ((p : ℝ) ^ k * (p : ℝ) ^ (-(k + 1)) -
            (p : ℝ) ^ k * x ^ (-(k + 1))) := by
          field_simp [hk1_ne]; ring
      _ = (1 / (k + 1)) * (1 / (p : ℝ) - (p : ℝ) ^ k / x ^ (k + 1)) := by rw [hp_pow, hx_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← piPow_def, ← EulerProduct.mertensSecondSum_eq]
  ring

private lemma primeCounting_eq_sum_primesLE (N : ℕ) :
    (Nat.primeCounting N : ℝ) = ∑ _p ∈ Nat.primesLE N, (1 : ℝ) := by
  have hcard : (Nat.primesLE N).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]; rfl
  simp [hcard]

private lemma le_rpow_iff_rpow_inv_le {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 < s) :
    a ≤ t ^ s ↔ a ^ (1 / s) ≤ t := by
  have hinv_pos : 0 < 1 / s := one_div_pos.mpr hs
  constructor
  · intro h
    calc a ^ (1 / s) ≤ (t ^ s) ^ (1 / s) := Real.rpow_le_rpow ha h hinv_pos.le
      _ = t := by rw [← Real.rpow_mul ht, mul_one_div_cancel hs.ne', Real.rpow_one]
  · intro h
    calc a = (a ^ (1 / s)) ^ s := by
          rw [← Real.rpow_mul ha, one_div_mul_cancel hs.ne', Real.rpow_one]
      _ ≤ t ^ s := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hs.le

private lemma eqOn_primeCounting_rpow_mul_rpow {k : ℝ} (hk : -1 < k) (s : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    EqOn (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) * t ^ s)
      (fun t : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
        if (p : ℝ) ^ (1 / (k + 1)) ≤ t then (1 : ℝ) * t ^ s else 0)
      (Set.uIcc 1 x) := by
  have hk1_pos : 0 < k + 1 := by linarith
  rw [Set.uIcc_of_le hx]
  intro t ht
  dsimp only
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htk_nn : 0 ≤ t ^ (k + 1) := Real.rpow_nonneg ht0 _
  have htk_le : t ^ (k + 1) ≤ x ^ (k + 1) := Real.rpow_le_rpow ht0 ht.2 hk1_pos.le
  have hsub : Nat.primesLE ⌊t ^ (k + 1)⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 1)⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono htk_le)
  rw [primeCounting_eq_sum_primesLE, Finset.sum_mul, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : (p : ℝ) ≤ t ^ (k + 1) :=
      (Nat.le_floor_iff htk_nn).mp (Nat.le_of_mem_primesLE hp)
    have hp_rpow : (p : ℝ) ^ (1 / (k + 1)) ≤ t :=
      (le_rpow_iff_rpow_inv_le (Nat.cast_nonneg p) ht0 hk1_pos).mp hp_le
    rw [ite_eq_left hp_rpow]
  · intro p hp hnot
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_not_le : ¬ (p : ℝ) ^ (1 / (k + 1)) ≤ t := by
      intro hle
      have hle' : (p : ℝ) ≤ t ^ (k + 1) :=
        (le_rpow_iff_rpow_inv_le (Nat.cast_nonneg p) ht0 hk1_pos).mpr hle
      exact hnot (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff htk_nn).mpr hle', hp_prime⟩)
    rw [ite_eq_right hp_not_le]

private lemma intervalIntegrable_primeCounting_rpow_mul_rpow {k : ℝ} (hk : -1 < k) (s : ℝ)
    {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) * t ^ s) volume 1 x :=
  intervalIntegrable_congr_uIcc
    (intervalIntegrable_finset_sum_aux (Nat.primesLE ⌊x ^ (k + 1)⌋₊)
      (fun p t ↦ if (p : ℝ) ^ (1 / (k + 1)) ≤ t then (1 : ℝ) * t ^ s else 0) fun p _ ↦
        intervalIntegrable_ite_const_mul_rpow ((p : ℝ) ^ (1 / (k + 1))) 1 s hx)
    (eqOn_primeCounting_rpow_mul_rpow hk s hx).symm

/-- Exact discrete Abel summation identity for $\pi(t^{k+1}) / t^{k+2}$ on $[1, x]$:
for $k > -1$ and $x \ge 1$,
$$\int_1^x \frac{\pi(\lfloor t^{k+1} \rfloor_+)}{t^{k+2}}\,dt
  = -\frac{1}{k+1} \frac{\pi(\lfloor x^{k+1} \rfloor_+)}{x^{k+1}}
    + \frac{1}{k+1} \sum_{p \le x^{k+1}} \frac{1}{p}.$$ -/
theorem integral_primeCounting_rpow_div_rpow {k x : ℝ} (hk : -1 < k) (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) / t ^ (k + 2)) =
      -(1 / (k + 1)) * ((Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ) / x ^ (k + 1)) +
        (1 / (k + 1)) * EulerProduct.mertensSecondSum (x ^ (k + 1)) := by
  have hx0 : 0 ≤ x := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have hk1_ne : k + 1 ≠ 0 := hk1_pos.ne'
  have hxk_nn : 0 ≤ x ^ (k + 1) := Real.rpow_nonneg hx0 _
  have hdiv_eq : EqOn (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) / t ^ (k + 2))
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) * t ^ (-(k + 2))) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]; intro t ht; dsimp only
    rw [div_eq_mul_inv, Real.rpow_neg (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr hdiv_eq,
    intervalIntegral.integral_congr (eqOn_primeCounting_rpow_mul_rpow hk (-(k + 2)) hx),
    integral_finset_sum_aux (Nat.primesLE ⌊x ^ (k + 1)⌋₊) _ fun p _ ↦
      intervalIntegrable_ite_const_mul_rpow ((p : ℝ) ^ (1 / (k + 1))) 1 (-(k + 2)) hx]
  have hterm : ∀ p ∈ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
      (∫ t in (1 : ℝ)..x, if (p : ℝ) ^ (1 / (k + 1)) ≤ t then (1 : ℝ) * t ^ (-(k + 2)) else 0) =
        (1 / (k + 1)) * (1 / (p : ℝ) - (1 : ℝ) / x ^ (k + 1)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpxk : (p : ℝ) ≤ x ^ (k + 1) :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hxk_nn)
    have hc1 : 1 ≤ (p : ℝ) ^ (1 / (k + 1)) :=
      Real.one_le_rpow hp1 (one_div_nonneg.mpr hk1_pos.le)
    have hcx : (p : ℝ) ^ (1 / (k + 1)) ≤ x :=
      (le_rpow_iff_rpow_inv_le hp_pos.le hx0 hk1_pos).mp hpxk
    have hbase := intervalIntegrable_const_mul_rpow 1 (-(k + 2)) zero_lt_one hx
    rw [integral_ite_le_eq hc1 hcx hbase, intervalIntegral.integral_const_mul,
      integral_rpow_of_pos (by linarith) (by linarith) hcx, one_mul]
    have hexp : -(k + 2) + 1 = -(k + 1) := by ring
    have hexp1 : 1 / (k + 1) * -(k + 1) = (-1 : ℝ) := by field_simp [hk1_ne]
    have hc_pow : ((p : ℝ) ^ (1 / (k + 1))) ^ (-(k + 1)) = 1 / (p : ℝ) := by
      rw [← Real.rpow_mul hp_pos.le, hexp1, Real.rpow_neg_one, inv_eq_one_div]
    have hx_pow : x ^ (-(k + 1)) = 1 / x ^ (k + 1) := by rw [Real.rpow_neg hx0, inv_eq_one_div]
    rw [hexp]
    calc (x ^ (-(k + 1)) - ((p : ℝ) ^ (1 / (k + 1))) ^ (-(k + 1))) / (-(k + 1))
        = (1 / (k + 1)) * (((p : ℝ) ^ (1 / (k + 1))) ^ (-(k + 1)) - x ^ (-(k + 1))) := by
          field_simp [hk1_ne]; ring
      _ = (1 / (k + 1)) * (1 / (p : ℝ) - (1 : ℝ) / x ^ (k + 1)) := by rw [hc_pow, hx_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← primeCounting_eq_sum_primesLE, ← EulerProduct.mertensSecondSum_eq]
  ring

/-- Combined finite-interval Abel summation identity on `[1, x]` (`x ≥ 1`) for `k > -1`:
$$\int_1^x \frac{\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)}{t^{k+2}}\,dt
  = -\frac{1}{k+1} \frac{\pi_k(x)}{x^{k+1}}
    + \frac{1}{k+1} \frac{\pi(\lfloor x^{k+1} \rfloor_+)}{x^{k+1}}
    + \frac{1}{k+1} \left(M_2(x) - M_2(x^{k+1})\right).$$ -/
theorem integral_piPow_sub_pi_rpow_div {k x : ℝ} (hk : -1 < k) (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x,
      (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) / t ^ (k + 2)) =
      -(1 / (k + 1)) * (piPow k x / x ^ (k + 1)) +
        (1 / (k + 1)) * ((Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ) / x ^ (k + 1)) +
        (1 / (k + 1)) *
          (EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (x ^ (k + 1))) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ piPow k t / t ^ (k + 2)) volume 1 x := by
    refine intervalIntegrable_congr_uIcc
      (intervalIntegrable_congr_uIcc
        (intervalIntegrable_finset_sum_aux (Nat.primesLE ⌊x⌋₊) _ fun p _ ↦
          intervalIntegrable_ite_const_mul_rpow (p : ℝ) ((p : ℝ) ^ k) (-(k + 2)) hx)
        (eqOn_piPow_mul_rpow k (-(k + 2)) hx).symm) ?_
    rw [Set.uIcc_of_le hx]; intro t ht; dsimp only
    rw [div_eq_mul_inv, Real.rpow_neg (by linarith [ht.1])]
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) / t ^ (k + 2)) volume 1 x := by
    refine intervalIntegrable_congr_uIcc
      (intervalIntegrable_primeCounting_rpow_mul_rpow hk (-(k + 2)) hx) ?_
    rw [Set.uIcc_of_le hx]; intro t ht; dsimp only
    rw [div_eq_mul_inv, Real.rpow_neg (by linarith [ht.1])]
  have hsub : EqOn
      (fun t : ℝ ↦ (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) / t ^ (k + 2))
      (fun t : ℝ ↦ piPow k t / t ^ (k + 2) -
        (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) / t ^ (k + 2)) (Set.uIcc 1 x) :=
    fun t _ ↦ sub_div _ _ _
  rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_sub hint1 hint2,
    integral_piPow_div_rpow hk hx, integral_primeCounting_rpow_div_rpow hk hx]
  ring

/-! ### 3. Asymptotics as `x → ∞` and Proof of Theorem 2 -/

private lemma tendsto_primeCounting_div_atTop :
    Tendsto (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) / y) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hlim1 : Tendsto (fun y : ℝ ↦ 1 / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim2 : Tendsto (fun y : ℝ ↦ C / Real.log y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop)
  have hlim : Tendsto (fun y : ℝ ↦ 1 / Real.log y + C / Real.log y ^ 2) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy
  have hy0 : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hbd := (abs_le.mp (hC y (by linarith))).2
  have hpi_le : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ y / Real.log y + C * y / Real.log y ^ 2 := by
    linarith
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hy0.le)]
  calc (Nat.primeCounting ⌊y⌋₊ : ℝ) / y
      ≤ (y / Real.log y + C * y / Real.log y ^ 2) / y :=
        div_le_div_of_nonneg_right hpi_le hy0.le
    _ = 1 / Real.log y + C / Real.log y ^ 2 := by field_simp [hy0.ne', hlog_pos.ne']

/-- Decay $\pi(\lfloor x^{k+1} \rfloor_+) / x^{k+1} \to 0$ as $x \to \infty$ for $k > -1$. -/
theorem tendsto_primeCounting_rpow_div_rpow_atTop {k : ℝ} (hk : -1 < k) :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ) / x ^ (k + 1))
      atTop (𝓝 0) :=
  tendsto_primeCounting_div_atTop.comp (tendsto_rpow_atTop (by linarith : 0 < k + 1))

private lemma piPow_eq_primeCounting_mul_rpow_add_integral {k x : ℝ} (hk0 : k ≠ 0) (hx : 1 ≤ x) :
    piPow k x = (Nat.primeCounting ⌊x⌋₊ : ℝ) * x ^ k +
      (-k) * ∫ t in (1 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1) := by
  have hx0 : 0 ≤ x := by linarith
  have h0_eq : EqOn (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1))
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t ^ (0 + 1 : ℝ)⌋₊ : ℝ) * t ^ (k - 1)) (Set.uIcc 1 x) := by
    intro t _; simp
  rw [intervalIntegral.integral_congr h0_eq,
    intervalIntegral.integral_congr
      (eqOn_primeCounting_rpow_mul_rpow (by norm_num : (-1 : ℝ) < 0) (k - 1) hx),
    integral_finset_sum_aux (Nat.primesLE ⌊x ^ (0 + 1 : ℝ)⌋₊) _ fun p _ ↦
      intervalIntegrable_ite_const_mul_rpow ((p : ℝ) ^ (1 / (0 + 1 : ℝ))) 1 (k - 1) hx]
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      (∫ t in (1 : ℝ)..x, if (p : ℝ) ^ (1 / (0 + 1 : ℝ)) ≤ t then (1 : ℝ) * t ^ (k - 1) else 0) =
        (x ^ k - (p : ℝ) ^ k) / k := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpx : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hx0)
    have hbase := intervalIntegrable_const_mul_rpow 1 (k - 1) zero_lt_one hx
    have hrpow1 : (p : ℝ) ^ (1 / (0 + 1 : ℝ)) = (p : ℝ) := by simp
    simp only [hrpow1]
    have hk_sub_ne : k - 1 ≠ -1 := fun h ↦ hk0 (by linarith)
    rw [integral_ite_le_eq hp1 hpx hbase, intervalIntegral.integral_const_mul,
      integral_rpow_of_pos hk_sub_ne hp_pos hpx, one_mul, sub_add_cancel]
  have hfloor0 : ⌊x ^ (0 + 1 : ℝ)⌋₊ = ⌊x⌋₊ := by simp
  rw [hfloor0, Finset.sum_congr rfl hterm, Finset.mul_sum]
  have hterm' : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      (-k) * ((x ^ k - (p : ℝ) ^ k) / k) = (p : ℝ) ^ k - x ^ k := by
    intro p _; field_simp [hk0]; ring
  have hsum_const : (∑ _p ∈ Nat.primesLE ⌊x⌋₊, x ^ k) = (Nat.primeCounting ⌊x⌋₊ : ℝ) * x ^ k := by
    rw [primeCounting_eq_sum_primesLE, Finset.sum_mul, one_mul]
  rw [Finset.sum_congr rfl hterm', Finset.sum_sub_distrib, ← piPow_def, hsum_const]
  ring

/-- Decay $\pi_k(x) / x^{k+1} \to 0$ as $x \to \infty$ for $k > -1$. -/
theorem tendsto_piPow_div_rpow_atTop {k : ℝ} (hk : -1 < k) :
    Tendsto (fun x : ℝ ↦ piPow k x / x ^ (k + 1)) atTop (𝓝 0) := by
  by_cases hk_nonneg : 0 ≤ k
  · refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_ tendsto_primeCounting_div_atTop
    · by_cases hx : 0 ≤ x
      · exact div_nonneg (piPow_nonneg k x) (Real.rpow_nonneg hx _)
      · push Not at hx; rw [piPow_of_lt_two (by linarith), zero_div]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hsum_le : piPow k x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * x ^ k := by
        rw [piPow_def, primeCounting_eq_sum_primesLE, Finset.sum_mul, one_mul]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpx : (p : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hx_pos.le)
        exact Real.rpow_le_rpow (Nat.cast_nonneg p) hpx hk_nonneg
      calc piPow k x / x ^ (k + 1)
          ≤ ((Nat.primeCounting ⌊x⌋₊ : ℝ) * x ^ k) / (x ^ k * x) := by
            rw [Real.rpow_add hx_pos, Real.rpow_one]
            exact div_le_div_of_nonneg_right hsum_le
              (mul_nonneg (Real.rpow_nonneg hx_pos.le k) hx_pos.le)
        _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) / x := by
            field_simp [hx_pos.ne', (Real.rpow_pos_of_pos hx_pos k).ne']
  · push Not at hk_nonneg
    have hk_neg_pos : 0 < -k := neg_pos.mpr hk_nonneg
    have hk1_pos : 0 < k + 1 := by linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := (k + 1) * ε / (2 * (-k))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp tendsto_primeCounting_div_atTop δ hδ_pos
    let T : ℝ := max 1 T₀
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT_pos : 0 < T := by linarith
    let I₀ : ℝ := ∫ t in (1 : ℝ)..T, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)
    have hlim_rem : Tendsto
        (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / x + (-k) * I₀ / x ^ (k + 1))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ ↦ (-k) * I₀ / x ^ (k + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hk1_pos)
      simpa using tendsto_primeCounting_div_atTop.add h2
    obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlim_rem (ε / 2) (half_pos hε)
    refine ⟨max T X₁, fun x hx ↦ ?_⟩
    have hTx : T ≤ x := (le_max_left T X₁).trans hx
    have hX₁x : X₁ ≤ x := (le_max_right T X₁).trans hx
    have hx_pos : 0 < x := by linarith
    have hxk1_pos : 0 < x ^ (k + 1) := Real.rpow_pos_of_pos hx_pos _
    have hint_all : IntervalIntegrable
        (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) volume 1 x := by
      refine intervalIntegrable_congr_uIcc
        (intervalIntegrable_primeCounting_rpow_mul_rpow (by norm_num : (-1 : ℝ) < 0)
          (k - 1) (hT1.trans hTx)) ?_
      intro t _; simp
    have hint_1T : IntervalIntegrable
        (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) volume 1 T :=
      hint_all.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le (hT1.trans hTx)]; exact ⟨hT1, hTx⟩))
    have hint_Tx : IntervalIntegrable
        (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) volume T x :=
      hint_all.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le (hT1.trans hTx)]; exact ⟨hT1, hTx⟩))
    have htail_le : (∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) ≤
        (δ / (k + 1)) * x ^ (k + 1) := by
      have hrhs_int := intervalIntegrable_const_mul_rpow δ k hT_pos hTx
      have hmono := intervalIntegral.integral_mono_on hTx hint_Tx hrhs_int fun t ht ↦ ?_
      · rw [intervalIntegral.integral_const_mul,
          integral_rpow_of_pos (by linarith) hT_pos hTx] at hmono
        have hTk_nn : 0 ≤ T ^ (k + 1) := Real.rpow_nonneg hT_pos.le _
        calc ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)
            ≤ δ * ((x ^ (k + 1) - T ^ (k + 1)) / (k + 1)) := hmono
          _ ≤ δ * (x ^ (k + 1) / (k + 1)) := by gcongr; linarith
          _ = (δ / (k + 1)) * x ^ (k + 1) := by ring
      · have ht_pos : 0 < t := by linarith [ht.1]
        have hT₀t : T₀ ≤ t := (le_max_right 1 T₀).trans ht.1
        have hdist := hT₀ t hT₀t
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ht_pos.le)]
          at hdist
        have ht_pow : t ^ (k - 1) = t⁻¹ * t ^ k := by
          have hksub : k - 1 = (-1 : ℝ) + k := by ring
          rw [hksub, Real.rpow_add ht_pos, Real.rpow_neg_one]
        calc (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)
            = ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t) * t ^ k := by rw [ht_pow, div_eq_mul_inv]; ring
          _ ≤ δ * t ^ k := mul_le_mul_of_nonneg_right hdist.le (Real.rpow_nonneg ht_pos.le _)
    have hsplit : (∫ t in (1 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) =
        I₀ + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_1T hint_Tx).symm
    have hrem_bd := hX₁ x hX₁x
    rw [Real.dist_eq, sub_zero] at hrem_bd
    have hrem_lt : (Nat.primeCounting ⌊x⌋₊ : ℝ) / x + (-k) * I₀ / x ^ (k + 1) < ε / 2 :=
      (le_abs_self _).trans_lt hrem_bd
    have hnonneg : 0 ≤ piPow k x / x ^ (k + 1) := div_nonneg (piPow_nonneg k x) hxk1_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg,
      piPow_eq_primeCounting_mul_rpow_add_integral hk_nonneg.ne (hT1.trans hTx), hsplit]
    have h_alg : ((Nat.primeCounting ⌊x⌋₊ : ℝ) * x ^ k +
        (-k) * (I₀ + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1))) / x ^ (k + 1) =
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / x + (-k) * I₀ / x ^ (k + 1) +
          ((-k) * ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) / x ^ (k + 1) := by
      rw [Real.rpow_add hx_pos, Real.rpow_one]
      field_simp [hx_pos.ne', (Real.rpow_pos_of_pos hx_pos k).ne']; ring
    have htail_term :
        ((-k) * ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) / x ^ (k + 1) ≤
          ε / 2 := by
      calc ((-k) * ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) * t ^ (k - 1)) / x ^ (k + 1)
          ≤ ((-k) * ((δ / (k + 1)) * x ^ (k + 1))) / x ^ (k + 1) := by gcongr
        _ = (-k) * (δ / (k + 1)) := by rw [← mul_assoc, mul_div_cancel_right₀ _ hxk1_pos.ne']
        _ = ε / 2 := by dsimp only [δ]; field_simp [hk_nonneg.ne, hk1_pos.ne']
    rw [h_alg]; linarith

private lemma tendsto_mertensSecondSum_sub_rpow_atTop {k : ℝ} (hk : -1 < k) :
    Tendsto
      (fun x : ℝ ↦
        EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (x ^ (k + 1)))
      atTop (𝓝 (-Real.log (k + 1))) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have h1 := EulerProduct.tendsto_mertensSecondSum_sub_log_log
  have h2 := h1.comp (tendsto_rpow_atTop hk1_pos)
  have hdiff : Tendsto
      (fun x : ℝ ↦
        (EulerProduct.mertensSecondSum x - Real.log (Real.log x)) -
          (EulerProduct.mertensSecondSum (x ^ (k + 1)) - Real.log (Real.log (x ^ (k + 1)))))
      atTop (𝓝 0) := by simpa using h1.sub h2
  have hdiff' := hdiff.sub_const (Real.log (k + 1))
  rw [zero_sub] at hdiff'
  refine hdiff'.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  rw [Real.log_rpow hx_pos, Real.log_mul hk1_pos.ne' hlogx_pos.ne']; ring

/-- **Theorem 2 (Improper integral limit, `main.tex:64–68`, `276–302`)**:
for every real number $k > -1$,
$$\lim_{x \to \infty} \int_1^x \frac{\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)}{t^{k+2}}\,dt
  = -\frac{\log(k + 1)}{k + 1}.$$ -/
theorem tendsto_integral_piPow_sub_pi_rpow_div {k : ℝ} (hk : -1 < k) :
    Tendsto
      (fun x : ℝ ↦
        ∫ t in (1 : ℝ)..x,
          (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) / t ^ (k + 2))
      atTop (𝓝 (-Real.log (k + 1) / (k + 1))) := by
  have h1 := (tendsto_piPow_div_rpow_atTop hk).const_mul (-(1 / (k + 1)))
  have h2 := (tendsto_primeCounting_rpow_div_rpow_atTop hk).const_mul (1 / (k + 1))
  have h3 := (tendsto_mertensSecondSum_sub_rpow_atTop hk).const_mul (1 / (k + 1))
  have hsum := (h1.add h2).add h3
  have hlim_eq :
      -(1 / (k + 1)) * 0 + (1 / (k + 1)) * 0 + (1 / (k + 1)) * (-Real.log (k + 1)) =
        -Real.log (k + 1) / (k + 1) := by ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (integral_piPow_sub_pi_rpow_div hk hx).symm

/-- **Theorem 2 (Sign for $k > 0$, `main.tex:66`)**:
for $k > 0$, the limiting improper integral value $-\log(k + 1) / (k + 1)$ is strictly
negative. -/
theorem theorem2_neg_of_pos {k : ℝ} (hk : 0 < k) :
    -Real.log (k + 1) / (k + 1) < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos (by linarith))) (by linarith)

/-- **Theorem 2 (Sign for $-1 < k < 0$, `main.tex:66`)**:
for $-1 < k < 0$, the limiting improper integral value $-\log(k + 1) / (k + 1)$ is strictly
positive. -/
theorem theorem2_pos_of_neg {k : ℝ} (hk1 : -1 < k) (hk0 : k < 0) :
    0 < -Real.log (k + 1) / (k + 1) :=
  div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (by linarith)

/-- For $k > 0$, the truncated integral
$\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)) / t^{k+2}\,dt$ is strictly negative for all
sufficiently large $x$. -/
theorem eventually_integral_piPow_sub_pi_rpow_div_neg {k : ℝ} (hk : 0 < k) :
    ∀ᶠ x in atTop,
      (∫ t in (1 : ℝ)..x,
        (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) / t ^ (k + 2)) < 0 :=
  (tendsto_integral_piPow_sub_pi_rpow_div (by linarith)).eventually
    (gt_mem_nhds (theorem2_neg_of_pos hk))

/-- For $-1 < k < 0$, the truncated integral
$\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1} \rfloor_+)) / t^{k+2}\,dt$ is strictly positive for all
sufficiently large $x$. -/
theorem eventually_integral_piPow_sub_pi_rpow_div_pos {k : ℝ} (hk1 : -1 < k) (hk0 : k < 0) :
    ∀ᶠ x in atTop,
      0 < ∫ t in (1 : ℝ)..x,
        (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) / t ^ (k + 2) :=
  (tendsto_integral_piPow_sub_pi_rpow_div hk1).eventually
    (lt_mem_nhds (theorem2_pos_of_neg hk1 hk0))

end

end Papers.arxiv_2209_12845
