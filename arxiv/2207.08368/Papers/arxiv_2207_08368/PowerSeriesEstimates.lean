/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted Power-Series Summation Estimates

This module proves summability and two-sided asymptotic estimates
$\sum_{n=0}^\infty (n + 1)^p r^n \asymp (1 - r)^{-(p+1)}$ for weighted geometric power series
used in uniform test-function bounds and Carleson tail lower bounds on Dirichlet spaces, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08368.tsum_add_one_rpow_mul_pow_le`: upper bound
  $\sum_{n=0}^\infty (n + 1)^p r^n \le e^2 \Gamma(p + 1) (1 - r)^{-(p+1)}$ for $p \ge 0$ and
  $0 < r < 1$.
* `Papers.arxiv_2207_08368.summable_add_one_rpow_mul_pow`: summability of
  $n \mapsto (n + 1)^p r^n$ for all $p \in \mathbb{R}$ and $0 < r < 1$.
* `Papers.arxiv_2207_08368.tsum_add_one_rpow_mul_pow_ge`: lower bound
  $(2 \max(1, p + 1)\, 4^{p+1})^{-1} (1 - r)^{-(p+1)} \le \sum_{n=0}^\infty (n + 1)^p r^n$
  for $p > -1$ and $1/2 \le r < 1$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:220-244`): weighted power-series estimates used for the test-function norm
  and Carleson tail lower bound in the proof of $(iii) \Rightarrow (i)$ of Theorem 2.2.
- Section 2 (`main.tex:311-325`): weighted power-series estimates used for the test-function norm
  and Carleson tail lower bound in the proof of $(iii) \Rightarrow (i)$ of Theorem 2.3.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Real

namespace Papers.arxiv_2207_08368

private lemma integral_Ioi_rpow_mul_exp_neg_mul {p u : ℝ} (hp : -1 < p) (hu : 0 < u) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(u * x))) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-(u * x)) =
        Real.Gamma (p + 1) * u ^ (-(p + 1)) := by
  have hg_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ p) (Set.Ioi (0 : ℝ)) volume := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (s := p + 1) (by linarith)
  have hcomp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(u * x)) * (u * x) ^ p)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ Real.exp (-y) * y ^ p) (0 : ℝ) hu).mpr
    rw [mul_zero] at h
    exact h hg_int
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(u * x))) (Set.Ioi (0 : ℝ)) volume := by
    refine (hcomp_int.const_mul (u ^ (-p))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    rw [Real.mul_rpow hu.le hx.le]
    have hcancel : u ^ (-p) * u ^ p = 1 := by
      rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
    calc u ^ (-p) * (Real.exp (-(u * x)) * (u ^ p * x ^ p))
        = (u ^ (-p) * u ^ p) * (x ^ p * Real.exp (-(u * x))) := by ring
      _ = x ^ p * Real.exp (-(u * x)) := by rw [hcancel, one_mul]
  refine ⟨hint, ?_⟩
  have hscale : ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-(u * x)) =
      u ^ (-p) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(u * x)) * (u * x) ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [Real.mul_rpow hu.le hx.le]
    have hcancel : u ^ (-p) * u ^ p = 1 := by
      rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
    calc x ^ p * Real.exp (-(u * x))
        = 1 * (x ^ p * Real.exp (-(u * x))) := (one_mul _).symm
      _ = (u ^ (-p) * u ^ p) * (x ^ p * Real.exp (-(u * x))) := by rw [hcancel]
      _ = u ^ (-p) * (Real.exp (-(u * x)) * (u ^ p * x ^ p)) := by ring
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Real.exp (-y) * y ^ p) (0 : ℝ) hu
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hscale, hsub, Real.Gamma_eq_integral (by linarith : 0 < p + 1)]
  simp only [add_sub_cancel_right]
  rw [← mul_assoc]
  have hexp : u ^ (-p) * u⁻¹ = u ^ (-(p + 1)) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
    congr 1; ring
  rw [hexp, mul_comm]

/-- For $p \ge 0$ and $0 < r < 1$, the weighted power series $\sum_{n=0}^\infty (n + 1)^p r^n$
is summable and bounded above by $e^2 \Gamma(p + 1) (1 - r)^{-(p+1)}$. -/
theorem tsum_add_one_rpow_mul_pow_le {p r : ℝ} (hp : 0 ≤ p) (hr₀ : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * r ^ n) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ p * r ^ n ≤
        Real.exp 2 * Real.Gamma (p + 1) * (1 - r) ^ (-(p + 1)) := by
  set u : ℝ := 1 - r with hu_def
  have hu₀ : 0 < u := by rw [hu_def]; linarith
  have hu₁ : u < 1 := by rw [hu_def]; linarith
  obtain ⟨hint, hval⟩ := integral_Ioi_rpow_mul_exp_neg_mul (p := p) (u := u) (by linarith) hu₀
  have hterm_le : ∀ n : ℕ, ((n : ℝ) + 1) ^ p * r ^ n ≤
      Real.exp 2 * ∫ x in Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2), x ^ p * Real.exp (-(u * x)) := by
    intro n
    have hvol : volume.real (Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)) = 1 := by
      rw [Measure.real, Real.volume_Ioo]
      have hdiff : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
      rw [hdiff, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hconst : ∫ _ in Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2), ((n : ℝ) + 1) ^ p * r ^ n =
        ((n : ℝ) + 1) ^ p * r ^ n := by
      rw [setIntegral_const, hvol, one_smul]
    rw [← hconst, ← integral_const_mul]
    have hsub : Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2) ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
      lt_of_le_of_lt (by positivity) hx.1
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioo]))
      ((hint.mono_set hsub).const_mul (Real.exp 2)) measurableSet_Ioo fun x hx ↦ ?_
    have hr_exp : r ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      rw [hu_def] at h ⊢
      linarith
    have hr_pow : r ^ n ≤ Real.exp (-(u * (n : ℝ))) := by
      calc r ^ n
          ≤ (Real.exp (-u)) ^ n := pow_le_pow_left₀ hr₀.le hr_exp n
        _ = Real.exp ((n : ℝ) * (-u)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(u * (n : ℝ))) := by ring_nf
    have hx_pow : ((n : ℝ) + 1) ^ p ≤ x ^ p :=
      Real.rpow_le_rpow (by positivity) hx.1.le hp
    have hexp_le : Real.exp (-(u * (n : ℝ))) ≤ Real.exp 2 * Real.exp (-(u * x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hux : u * x ≤ u * ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left hx.2.le hu₀.le
      nlinarith
    calc ((n : ℝ) + 1) ^ p * r ^ n
        ≤ x ^ p * Real.exp (-(u * (n : ℝ))) :=
          mul_le_mul hx_pow hr_pow (pow_nonneg hr₀.le n) (Real.rpow_nonneg (by linarith [hx.1]) p)
      _ ≤ x ^ p * (Real.exp 2 * Real.exp (-(u * x))) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by linarith [hx.1]) p)
      _ = Real.exp 2 * (x ^ p * Real.exp (-(u * x))) := by ring
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ p * r ^ n ≤
      Real.exp 2 * Real.Gamma (p + 1) * u ^ (-(p + 1)) := by
    intro N
    have hdisj : Pairwise (Function.onFun Disjoint
        fun n : ℕ ↦ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        push_cast at hle
        linarith [hi.2, hj.1]
      · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        push_cast at hle
        linarith [hj.2, hi.1]
    calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ p * r ^ n
        ≤ ∑ n ∈ Finset.range N,
            Real.exp 2 * ∫ x in Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
              x ^ p * Real.exp (-(u * x)) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = Real.exp 2 * ∑ n ∈ Finset.range N,
            ∫ x in Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2), x ^ p * Real.exp (-(u * x)) := by
          rw [← Finset.mul_sum]
      _ = Real.exp 2 * ∫ x in ⋃ n ∈ Finset.range N, Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
            x ^ p * Real.exp (-(u * x)) := by
          congr 1
          symm
          exact integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioo)
            (fun i _ j _ hij ↦ hdisj hij)
            (fun n _ ↦ hint.mono_set fun x hx ↦ lt_of_le_of_lt (by positivity) hx.1)
      _ ≤ Real.exp 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-(u * x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
          refine setIntegral_mono_set hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
              mul_nonneg (Real.rpow_nonneg hx.le p) (Real.exp_pos _).le)
            (Eventually.of_forall ?_)
          exact Set.iUnion₂_subset fun n _ x hx ↦ lt_of_le_of_lt (by positivity) hx.1
      _ = Real.exp 2 * Real.Gamma (p + 1) * u ^ (-(p + 1)) := by
          rw [hval]; ring
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * r ^ n) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p)
      (pow_nonneg hr₀.le n)) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- For every real exponent $p$ and every $0 < r < 1$, the weighted geometric sequence
$n \mapsto (n + 1)^p r^n$ is summable. -/
theorem summable_add_one_rpow_mul_pow {p r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * r ^ n) := by
  have hmax : 0 ≤ max p 0 := le_max_right p 0
  have hsum := (tsum_add_one_rpow_mul_pow_le hmax hr₀ hr₁).1
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p) (pow_nonneg hr₀.le n))
    (fun n ↦ ?_) hsum
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₀.le n)
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_left p 0)

private lemma sum_range_add_one_rpow_ge {p : ℝ} {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ (p + 1) / max 1 (p + 1) ≤ ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  by_cases hp0 : p ≤ 0
  · have hterm : ∀ n ∈ Finset.range M, (M : ℝ) ^ p ≤ ((n : ℝ) + 1) ^ p := by
      intro n hn
      have hlt : n < M := Finset.mem_range.mp hn
      have hle : (n : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle hp0
    have hsum : (M : ℝ) ^ (p + 1) ≤ ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p := by
      calc (M : ℝ) ^ (p + 1)
          = (M : ℝ) * (M : ℝ) ^ p := by rw [Real.rpow_add_one hMpos.ne', mul_comm]
        _ = ∑ _ ∈ Finset.range M, (M : ℝ) ^ p := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p := Finset.sum_le_sum hterm
    have hdiv : (M : ℝ) ^ (p + 1) / max 1 (p + 1) ≤ (M : ℝ) ^ (p + 1) :=
      div_le_self (Real.rpow_nonneg hMpos.le _) (le_max_left 1 (p + 1))
    exact hdiv.trans hsum
  · push Not at hp0
    have hstep : ∀ n : ℕ, ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ p ≤ ((n : ℝ) + 1) ^ p := by
      intro n
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
      have hle1 : ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ p ≤
          ∫ _ in (n : ℝ)..((n : ℝ) + 1), ((n : ℝ) + 1) ^ p := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont.intervalIntegrable) intervalIntegrable_const fun x hx ↦ ?_
        exact Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n, hx.1]) hx.2 hp0.le
      simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hle1
    have hint_sum : ∑ n ∈ Finset.range M, ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ p =
        ∫ x in (0 : ℝ)..(M : ℝ), x ^ p := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ ↦ (n : ℝ))
        (f := fun x : ℝ ↦ x ^ p) (μ := volume) (n := M) fun k _ ↦ by
          have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
            continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
          exact hcont.intervalIntegrable
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h
    have hint_val : ∫ x in (0 : ℝ)..(M : ℝ), x ^ p = (M : ℝ) ^ (p + 1) / (p + 1) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < p)), Real.zero_rpow (by linarith), sub_zero]
    have hmax : max 1 (p + 1) = p + 1 := max_eq_right (by linarith)
    rw [hmax, ← hint_val, ← hint_sum]
    exact Finset.sum_le_sum fun n _ ↦ hstep n

/-- For $p > -1$ and $1/2 \le r < 1$, the weighted power series $\sum_{n=0}^\infty (n + 1)^p r^n$
satisfies the lower bound
$\bigl(2 \max(1, p + 1)\, 4^{p+1}\bigr)^{-1} (1 - r)^{-(p+1)} \le \sum_{n=0}^\infty (n + 1)^p r^n$.
-/
theorem tsum_add_one_rpow_mul_pow_ge {p r : ℝ} (hp : -1 < p) (hr_lo : 1 / 2 ≤ r)
    (hr₁ : r < 1) :
    (2 * max 1 (p + 1) * 4 ^ (p + 1))⁻¹ * (1 - r) ^ (-(p + 1)) ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ p * r ^ n := by
  have hr₀ : 0 < r := by linarith
  have hu₀ : 0 < 1 - r := by linarith
  have hsum := summable_add_one_rpow_mul_pow (p := p) hr₀ hr₁
  let M : ℕ := Nat.floor (1 / (2 * (1 - r)))
  have h1_le_div : (1 : ℝ) ≤ 1 / (2 * (1 - r)) := by
    rw [one_le_div (by linarith)]
    linarith
  have hM_ge_one : 1 ≤ M := Nat.le_floor (by simpa only [Nat.cast_one] using h1_le_div)
  have hM_le : (M : ℝ) ≤ 1 / (2 * (1 - r)) := Nat.floor_le (by positivity)
  have hM_lt : 1 / (2 * (1 - r)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_ge : 1 / (4 * (1 - r)) ≤ (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_one
    have h2M : 1 / (2 * (1 - r)) ≤ 2 * (M : ℝ) := by linarith
    have hdiv : (1 / (2 * (1 - r))) / 2 ≤ (M : ℝ) := by linarith
    calc 1 / (4 * (1 - r)) = (1 / (2 * (1 - r))) / 2 := by field_simp [hu₀.ne']; ring
      _ ≤ (M : ℝ) := hdiv
  have hpow_ge : ∀ n ∈ Finset.range M, (1 / 2 : ℝ) ≤ r ^ n := by
    intro n hn
    have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
    have hbern : 1 + (n : ℝ) * (-(1 - r)) ≤ (1 + (-(1 - r))) ^ n :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 - r)) n
    have hmul : (n : ℝ) * (1 - r) ≤ 1 / 2 := by
      calc (n : ℝ) * (1 - r)
          ≤ (M : ℝ) * (1 - r) := mul_le_mul_of_nonneg_right hnM hu₀.le
        _ ≤ (1 / (2 * (1 - r))) * (1 - r) := mul_le_mul_of_nonneg_right hM_le hu₀.le
        _ = 1 / 2 := by field_simp [hu₀.ne']
    have hr_eq : (1 + (-(1 - r))) = r := by ring
    rw [hr_eq] at hbern
    linarith
  have hfin : ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p * r ^ n ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ p * r ^ n :=
    hsum.sum_le_tsum (Finset.range M) fun n _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) p) (pow_nonneg hr₀.le n)
  have hM_pow : (4 ^ (p + 1))⁻¹ * (1 - r) ^ (-(p + 1)) ≤ (M : ℝ) ^ (p + 1) := by
    have h1 : (1 / (4 * (1 - r))) ^ (p + 1) ≤ (M : ℝ) ^ (p + 1) :=
      Real.rpow_le_rpow (by positivity) hM_ge (by linarith)
    refine le_trans ?_ h1
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hu₀.le,
      mul_inv, Real.rpow_neg hu₀.le]
  have hmax_pos : 0 < max 1 (p + 1) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (p + 1))
  have hstep1 : (2 * max 1 (p + 1) * 4 ^ (p + 1))⁻¹ * (1 - r) ^ (-(p + 1)) ≤
      (1 / 2 : ℝ) * ((M : ℝ) ^ (p + 1) / max 1 (p + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hM_pow
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) / max 1 (p + 1))
    calc (2 * max 1 (p + 1) * 4 ^ (p + 1))⁻¹ * (1 - r) ^ (-(p + 1))
        = ((1 / 2 : ℝ) / max 1 (p + 1)) * ((4 ^ (p + 1))⁻¹ * (1 - r) ^ (-(p + 1))) := by
            have h4 : (4 : ℝ) ^ (p + 1) ≠ 0 :=
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (p + 1)).ne'
            field_simp [hmax_pos.ne', h4]
      _ ≤ ((1 / 2 : ℝ) / max 1 (p + 1)) * (M : ℝ) ^ (p + 1) := hmul
      _ = (1 / 2 : ℝ) * ((M : ℝ) ^ (p + 1) / max 1 (p + 1)) := by ring
  have hstep2 : (1 / 2 : ℝ) * ((M : ℝ) ^ (p + 1) / max 1 (p + 1)) ≤
      ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p * r ^ n := by
    calc (1 / 2 : ℝ) * ((M : ℝ) ^ (p + 1) / max 1 (p + 1))
        ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p :=
          mul_le_mul_of_nonneg_left (sum_range_add_one_rpow_ge hM_ge_one) (by norm_num)
      _ = ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p * (1 / 2 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      _ ≤ ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ p * r ^ n :=
          Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (hpow_ge n hn) (Real.rpow_nonneg (by positivity) p)
  exact hstep1.trans (hstep2.trans hfin)

end Papers.arxiv_2207_08368
