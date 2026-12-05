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
public import Papers.arxiv_2207_08368.Defs
public import Papers.arxiv_2207_08368.WellDefined

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2207_08368.PowerSeriesEstimates

/-!
# Uniform Test Functions and Carleson Tail Lower Bounds on Dirichlet Spaces

This module constructs the uniform test-function family
$g_t(z) = (1 - t^2)^{2 - \alpha/2} \sum_{n=0}^\infty (n + 1) t^n z^n \in \mathcal{D}_\alpha$
valid up to the Bergman endpoint $\alpha = 2$, establishes the uniform norm bound
$\|g_t\|_{\mathcal{D}_\alpha} \lesssim 1$, and proves the Carleson tail lower bound
$\mu([t, 1)) \le C (1 - t)^{2 - (\beta - \alpha)/2} \|T(g_t)\|_{\mathcal{D}_\beta}$.
Weighted power-series summation estimates live in `Papers.arxiv_2207_08368.PowerSeriesEstimates`.

## Main declarations

* `Papers.arxiv_2207_08368.testFun`, `Papers.arxiv_2207_08368.coeff_testFun`: the uniform test
  function $g_t \in \mathcal{D}_\alpha$ and its Taylor coefficients.
* `Papers.arxiv_2207_08368.norm_testFun_le`: uniform $\mathcal{D}_\alpha$-norm bound for
  $g_t$ over $t \in (0, 1)$ when $\alpha \le 2$.
* `Papers.arxiv_2207_08368.tail_le_mul_norm_apply_testFun`: Carleson tail lower bound
  $\mu([t, 1)) \le C (1 - t)^{2 - (\beta - \alpha)/2} \|T(g_t)\|_{\mathcal{D}_\beta}$ for
  $t^2 \ge 1/2$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:220-244`): test-function construction and Carleson tail lower bound in the
  proof of $(iii) \Rightarrow (i)$ of Theorem 2.2.
- Section 2 (`main.tex:311-325`): test-function norm bound and Carleson tail lower bound in the
  proof of $(iii) \Rightarrow (i)$ of Theorem 2.3.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08368

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Uniform Test Functions $g_t$ and Carleson Tail Lower Bound -/

/-- Uniform test function
$g_t(z) = (1 - t^2)^{2 - \alpha/2} \sum_{n=0}^\infty (n + 1) t^n z^n \in \mathcal{D}_\alpha$
for $0 < t < 1$ and $\alpha \le 2$. Unlike $(1 - t^2)^{1 - \alpha/2} \sum t^n z^n$, this family
remains uniformly bounded in $\mathcal{D}_\alpha$ up to and including the Bergman endpoint
$\alpha = 2$. -/
def testFun (α : ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : DirichletSpace α :=
  Complex.WeightedHardySpace.ofCoeff
    (fun n : ℕ ↦ ((((1 - t ^ 2) ^ (2 - α / 2) * ((n : ℝ) + 1) * t ^ n : ℝ) : ℂ))) (by
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht₀
      have ht2_lt : t ^ 2 < 1 := pow_lt_one₀ ht₀.le ht₁ two_ne_zero
      have hsum := summable_add_one_rpow_mul_pow (p := 3 - α) ht2_pos ht2_lt
      refine (hsum.mul_left (((1 - t ^ 2) ^ (2 - α / 2)) ^ 2)).congr fun n ↦ ?_
      have h1t : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht2_lt.le
      have hnn : 0 ≤ (1 - t ^ 2) ^ (2 - α / 2) * ((n : ℝ) + 1) * t ^ n :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t _) (by positivity)) (pow_nonneg ht₀.le n)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn, dirichletWeight_apply, mul_pow, mul_pow,
        ← pow_mul, mul_comm 2 n, pow_mul]
      have hn_pow : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - α) = ((n : ℝ) + 1) ^ (3 - α) := by
        rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      calc (((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 * (((n : ℝ) + 1) ^ (3 - α) * (t ^ n) ^ 2))
          = ((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 *
              ((((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - α)) * (t ^ n) ^ 2) := by rw [hn_pow]
        _ = ((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 * ((n : ℝ) + 1) ^ 2 * (t ^ n) ^ 2 *
              ((n : ℝ) + 1) ^ (1 - α) := by ring)

/-- Taylor coefficients of `testFun`. -/
@[simp] theorem coeff_testFun (α : ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (n : ℕ) :
    (testFun α ht₀ ht₁).coeff n =
      ((((1 - t ^ 2) ^ (2 - α / 2) * ((n : ℝ) + 1) * t ^ n : ℝ) : ℂ)) := by
  rfl

/-- Uniform $\mathcal{D}_\alpha$-norm bound for `testFun` over all $t \in (0, 1)$ when
$\alpha \le 2$. -/
theorem norm_testFun_le {α : ℝ} (hα₂ : α ≤ 2) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    ‖testFun α ht₀ ht₁‖ ≤ Real.sqrt (Real.exp 2 * Real.Gamma (4 - α)) := by
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht₀
  have ht2_lt : t ^ 2 < 1 := pow_lt_one₀ ht₀.le ht₁ two_ne_zero
  have h1t : 0 < 1 - t ^ 2 := sub_pos.mpr ht2_lt
  have hsq : ‖testFun α ht₀ ht₁‖ ^ 2 ≤ Real.exp 2 * Real.Gamma (4 - α) := by
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
    have hrew : (fun n : ℕ ↦ ‖(testFun α ht₀ ht₁).coeff n‖ ^ 2 * dirichletWeight α n) =
        fun n : ℕ ↦ ((1 - t ^ 2) ^ (4 - α)) * (((n : ℝ) + 1) ^ (3 - α) * (t ^ 2) ^ n) := by
      ext n
      rw [coeff_testFun, dirichletWeight_apply]
      have hnn : 0 ≤ (1 - t ^ 2) ^ (2 - α / 2) * ((n : ℝ) + 1) * t ^ n :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _) (by positivity)) (pow_nonneg ht₀.le n)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow, mul_pow, ← pow_mul, mul_comm n 2,
        pow_mul]
      have h1t_sq : ((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 = (1 - t ^ 2) ^ (4 - α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul h1t.le]
        congr 1; ring
      have hn_pow : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - α) = ((n : ℝ) + 1) ^ (3 - α) := by
        rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      calc ((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 * ((n : ℝ) + 1) ^ 2 * (t ^ 2) ^ n *
            ((n : ℝ) + 1) ^ (1 - α)
          = ((1 - t ^ 2) ^ (2 - α / 2)) ^ 2 *
              ((((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - α)) * (t ^ 2) ^ n) := by ring
        _ = (1 - t ^ 2) ^ (4 - α) * (((n : ℝ) + 1) ^ (3 - α) * (t ^ 2) ^ n) := by
            rw [h1t_sq, hn_pow]
    rw [hrew, tsum_mul_left]
    have hle := (tsum_add_one_rpow_mul_pow_le (p := 3 - α) (r := t ^ 2) (by linarith)
      ht2_pos ht2_lt).2
    have h34 : (3 - α) + 1 = 4 - α := by ring
    rw [h34] at hle
    calc (1 - t ^ 2) ^ (4 - α) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (3 - α) * (t ^ 2) ^ n
        ≤ (1 - t ^ 2) ^ (4 - α) *
            (Real.exp 2 * Real.Gamma (4 - α) * (1 - t ^ 2) ^ (-(4 - α))) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg h1t.le _)
      _ = (Real.exp 2 * Real.Gamma (4 - α)) *
            ((1 - t ^ 2) ^ (4 - α) * (1 - t ^ 2) ^ (-(4 - α))) := by ring
      _ = Real.exp 2 * Real.Gamma (4 - α) := by
          rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
  exact Real.le_sqrt_of_sq_le hsq

private lemma testFun_coeff_ge_tail {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hμ : SatisfiesMomentDecay μ α) (T : DirichletSpace α →L[ℂ] DirichletSpace β)
    (hT : ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      T f z = derivHilbertOpFun μ f.coeff z)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (ht2_lo : 1 / 2 ≤ t ^ 2) (n : ℕ) :
    (2 * max (1 : ℝ) ((1 : ℝ) + 1) * 4 ^ ((1 : ℝ) + 1))⁻¹ *
        (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1) ≤
      ‖(T (testFun α ht₀ ht₁)).coeff n‖ := by
  let c₁ : ℝ := (2 * max (1 : ℝ) ((1 : ℝ) + 1) * 4 ^ ((1 : ℝ) + 1))⁻¹
  change c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1) ≤ _
  have ht2_lt : t ^ 2 < 1 := pow_lt_one₀ ht₀.le ht₁ two_ne_zero
  have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr ht2_lt
  have hwd : IsWellDefinedDerivHilbert μ α := derivHilbert_wellDefined hμ
  rw [isWellDefinedDerivHilbert_iff] at hwd
  have hbound_wd := (hwd (testFun α ht₀ ht₁)).1
  have hce := coeff_eq_derivHilbertCoeff_of_eqOn_ball hμ (testFun α ht₀ ht₁)
    (T (testFun α ht₀ ht₁)) (hT (testFun α ht₀ ht₁)) n
  rw [hce, derivHilbertCoeff_apply, hankelCoeff_apply]
  have hreal_sum : Summable (fun k : ℕ ↦
      hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k)) := by
    refine (hbound_wd n).congr fun k ↦ ?_
    rw [coeff_testFun, norm_mul, Complex.norm_real, Complex.norm_real]
    have hnn1 : 0 ≤ hankelEntry μ n k := by rw [hankelEntry_apply]; exact moment_nonneg μ _
    have hnn2 : 0 ≤ (1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t2.le _) (by positivity)) (pow_nonneg ht₀.le k)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
  have hrew : ((n : ℂ) + 1) * ∑' k : ℕ,
      (hankelEntry μ n k : ℂ) * (testFun α ht₀ ht₁).coeff k =
      ((((n : ℝ) + 1) * ∑' k : ℕ,
        hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) : ℝ) : ℂ) := by
    have h1 : ∀ k : ℕ, (hankelEntry μ n k : ℂ) * (testFun α ht₀ ht₁).coeff k =
        (((hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) : ℝ) : ℂ)) :=
      fun k ↦ by rw [coeff_testFun, ← Complex.ofReal_mul]
    simp_rw [h1]
    rw [← Complex.ofReal_tsum]
    push_cast
    rfl
  rw [hrew, Complex.norm_real]
  have htsum_nn : 0 ≤ ((n : ℝ) + 1) * ∑' k : ℕ,
      hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) :=
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦
      mul_nonneg (by rw [hankelEntry_apply]; exact moment_nonneg μ _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t2.le _) (by positivity))
          (pow_nonneg ht₀.le k)))
  rw [Real.norm_of_nonneg htsum_nn]
  have hsum_k := summable_add_one_rpow_mul_pow (p := (1 : ℝ)) (r := t ^ 2)
    (sq_pos_of_pos ht₀) ht2_lt
  have hsum_lo : Summable (fun k : ℕ ↦
      (t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
        (((k : ℝ) + 1) ^ (1 : ℝ) * (t ^ 2) ^ k)) :=
    hsum_k.mul_left _
  have hterm_ge : ∀ k : ℕ,
      (t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
        (((k : ℝ) + 1) ^ (1 : ℝ) * (t ^ 2) ^ k) ≤
      hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) := by
    intro k
    rw [hankelEntry_apply, Real.rpow_one]
    have hm := moment_ge_pow_mul_tail μ ht₀.le (n + k)
    have hpow_eq : t ^ (n + k) * t ^ k = t ^ n * (t ^ 2) ^ k := by
      rw [pow_add, ← pow_mul, mul_comm 2 k, pow_mul]; ring
    have hfac_nn : 0 ≤ (1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t2.le _) (by positivity))
        (pow_nonneg ht₀.le k)
    have hmul := mul_le_mul_of_nonneg_right hm hfac_nn
    calc (t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
          (((k : ℝ) + 1) * (t ^ 2) ^ k)
        = (t ^ n * (t ^ 2) ^ k) * μ.real (Set.Ico t 1) *
            ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1)) := by ring
      _ = (t ^ (n + k) * t ^ k) * μ.real (Set.Ico t 1) *
            ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1)) := by rw [hpow_eq]
      _ = (t ^ (n + k) * μ.real (Set.Ico t 1)) *
            ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) := by ring
      _ ≤ moment μ (n + k) * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) := hmul
  have htsum_ge : (t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
      (c₁ * (1 - t ^ 2) ^ (-((1 : ℝ) + 1))) ≤
      ∑' k : ℕ, hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) := by
    have h1 := hsum_lo.tsum_le_tsum hterm_ge hreal_sum
    rw [tsum_mul_left] at h1
    have h2 := tsum_add_one_rpow_mul_pow_ge (p := (1 : ℝ)) (r := t ^ 2)
      (by norm_num) ht2_lo ht2_lt
    exact (mul_le_mul_of_nonneg_left h2
      (mul_nonneg (mul_nonneg (pow_nonneg ht₀.le n) measureReal_nonneg)
        (Real.rpow_nonneg h1t2.le _))).trans h1
  have hexp : (1 - t ^ 2) ^ (2 - α / 2) * (1 - t ^ 2) ^ (-((1 : ℝ) + 1)) =
      (1 - t ^ 2) ^ (-(α / 2)) := by
    rw [← Real.rpow_add h1t2]
    congr 1; ring
  calc c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1)
      = ((n : ℝ) + 1) *
          ((t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
            (c₁ * (1 - t ^ 2) ^ (-((1 : ℝ) + 1)))) := by
        calc c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1)
            = c₁ * ((1 - t ^ 2) ^ (2 - α / 2) * (1 - t ^ 2) ^ (-((1 : ℝ) + 1))) *
                ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1) := by rw [hexp]
          _ = ((n : ℝ) + 1) *
                ((t ^ n * μ.real (Set.Ico t 1) * (1 - t ^ 2) ^ (2 - α / 2)) *
                  (c₁ * (1 - t ^ 2) ^ (-((1 : ℝ) + 1)))) := by ring
    _ ≤ ((n : ℝ) + 1) * ∑' k : ℕ,
          hankelEntry μ n k * ((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k) :=
        mul_le_mul_of_nonneg_left htsum_ge (by positivity)

private lemma testFun_norm_sq_ge_tail {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hβ₄ : β < 4) (hμ : SatisfiesMomentDecay μ α)
    (T : DirichletSpace α →L[ℂ] DirichletSpace β)
    (hT : ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      T f z = derivHilbertOpFun μ f.coeff z)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (ht2_lo : 1 / 2 ≤ t ^ 2) :
    ((2 * max (1 : ℝ) ((1 : ℝ) + 1) * 4 ^ ((1 : ℝ) + 1))⁻¹ ^ 2 *
        (2 * max (1 : ℝ) ((3 - β) + 1) * 4 ^ ((3 - β) + 1))⁻¹) *
        ((1 - t ^ 2) ^ (-(4 + α - β)) * (μ.real (Set.Ico t 1)) ^ 2) ≤
      ‖T (testFun α ht₀ ht₁)‖ ^ 2 := by
  let c₁ : ℝ := (2 * max (1 : ℝ) ((1 : ℝ) + 1) * 4 ^ ((1 : ℝ) + 1))⁻¹
  let c₂ : ℝ := (2 * max (1 : ℝ) ((3 - β) + 1) * 4 ^ ((3 - β) + 1))⁻¹
  change (c₁ ^ 2 * c₂) * ((1 - t ^ 2) ^ (-(4 + α - β)) * (μ.real (Set.Ico t 1)) ^ 2) ≤ _
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have hmax : 0 < max (1 : ℝ) ((1 : ℝ) + 1) := by positivity
    positivity
  have ht2_lt : t ^ 2 < 1 := pow_lt_one₀ ht₀.le ht₁ two_ne_zero
  have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr ht2_lt
  have hsum_n := summable_add_one_rpow_mul_pow (p := 3 - β) (r := t ^ 2) (sq_pos_of_pos ht₀) ht2_lt
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  have hterm_sq : ∀ n : ℕ,
      (c₁ ^ 2 * (1 - t ^ 2) ^ (-α) * (μ.real (Set.Ico t 1)) ^ 2) *
        (((n : ℝ) + 1) ^ (3 - β) * (t ^ 2) ^ n) ≤
      ‖(T (testFun α ht₀ ht₁)).coeff n‖ ^ 2 * dirichletWeight β n := by
    intro n
    have hge : c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n * μ.real (Set.Ico t 1) ≤
        ‖(T (testFun α ht₀ ht₁)).coeff n‖ :=
      testFun_coeff_ge_tail hμ T hT ht₀ ht₁ ht2_lo n
    have hnn : 0 ≤ c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n *
        μ.real (Set.Ico t 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg h1t2.le _))
        (by positivity)) (pow_nonneg ht₀.le n)) measureReal_nonneg
    have hsq := pow_le_pow_left₀ hnn hge 2
    have hmul := mul_le_mul_of_nonneg_right hsq (dirichletWeight_nonneg β n)
    refine le_trans (le_of_eq ?_) hmul
    rw [dirichletWeight_apply]
    have h1t_sq : ((1 - t ^ 2) ^ (-(α / 2))) ^ 2 = (1 - t ^ 2) ^ (-α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul h1t2.le]
      congr 1; ring
    have hn_pow : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - β) = ((n : ℝ) + 1) ^ (3 - β) := by
      rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have ht_sq : (t ^ n) ^ 2 = (t ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
    calc (c₁ ^ 2 * (1 - t ^ 2) ^ (-α) * (μ.real (Set.Ico t 1)) ^ 2) *
          (((n : ℝ) + 1) ^ (3 - β) * (t ^ 2) ^ n)
        = (c₁ ^ 2 * ((1 - t ^ 2) ^ (-(α / 2))) ^ 2 * (μ.real (Set.Ico t 1)) ^ 2) *
            ((((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (1 - β)) * (t ^ n) ^ 2) := by
          rw [h1t_sq, hn_pow, ht_sq]
      _ = (c₁ * (1 - t ^ 2) ^ (-(α / 2)) * ((n : ℝ) + 1) * t ^ n *
            μ.real (Set.Ico t 1)) ^ 2 * ((n : ℝ) + 1) ^ (1 - β) := by ring
  have htsum_ge := (hsum_n.mul_left _).tsum_le_tsum hterm_sq
    (T (testFun α ht₀ ht₁)).summable_norm_sq_mul
  rw [tsum_mul_left] at htsum_ge
  have hlow := tsum_add_one_rpow_mul_pow_ge (p := 3 - β) (r := t ^ 2)
    (by linarith) ht2_lo ht2_lt
  have hpow_comb : (1 - t ^ 2) ^ (-α) * (1 - t ^ 2) ^ (-((3 - β) + 1)) =
      (1 - t ^ 2) ^ (-(4 + α - β)) := by
    rw [← Real.rpow_add h1t2]
    congr 1; ring
  calc (c₁ ^ 2 * c₂) * ((1 - t ^ 2) ^ (-(4 + α - β)) * (μ.real (Set.Ico t 1)) ^ 2)
      = (c₁ ^ 2 * (1 - t ^ 2) ^ (-α) * (μ.real (Set.Ico t 1)) ^ 2) *
          (c₂ * (1 - t ^ 2) ^ (-((3 - β) + 1))) := by
        rw [← hpow_comb]; ring
    _ ≤ (c₁ ^ 2 * (1 - t ^ 2) ^ (-α) * (μ.real (Set.Ico t 1)) ^ 2) *
          ∑' n : ℕ, ((n : ℝ) + 1) ^ (3 - β) * (t ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left hlow
          (mul_nonneg (mul_nonneg (sq_nonneg c₁) (Real.rpow_nonneg h1t2.le _)) (sq_nonneg _))
    _ ≤ ∑' n : ℕ, ‖(T (testFun α ht₀ ht₁)).coeff n‖ ^ 2 * dirichletWeight β n := htsum_ge

/-- Lower bound relating the Carleson tail $\mu([t, 1))$ to
$\|\mathcal{DH}_\mu(g_t)\|_{\mathcal{D}_\beta}$: for $0 < \alpha \le 2$ and $2 \le \beta < 4$,
there is a constant $C > 0$ depending only on $\alpha, \beta$ such that for any bounded linear
operator $T : \mathcal{D}_\alpha \to \mathcal{D}_\beta$ realizing $\mathcal{DH}_\mu$ on
$\mathbb{D}$ and every $t \in (0, 1)$ with $t^2 \ge 1/2$,
$$\mu([t, 1)) \le C (1 - t)^{2 - (\beta - \alpha)/2} \|T(g_t)\|_{\mathcal{D}_\beta}.$$ -/
theorem tail_le_mul_norm_apply_testFun {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hβ₄ : β < 4) (hμ : SatisfiesMomentDecay μ α)
    (T : DirichletSpace α →L[ℂ] DirichletSpace β)
    (hT : ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      T f z = derivHilbertOpFun μ f.coeff z) :
    ∃ C > 0, ∀ {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1), 1 / 2 ≤ t ^ 2 →
      μ.real (Set.Ico t 1) ≤ C * (1 - t) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖ := by
  let c₁ : ℝ := (2 * max (1 : ℝ) ((1 : ℝ) + 1) * 4 ^ ((1 : ℝ) + 1))⁻¹
  let c₂ : ℝ := (2 * max (1 : ℝ) ((3 - β) + 1) * 4 ^ ((3 - β) + 1))⁻¹
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have hmax : 0 < max (1 : ℝ) ((1 : ℝ) + 1) := by positivity
    positivity
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]
    have hmax : 0 < max (1 : ℝ) ((3 - β) + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let C : ℝ := 2 ^ (2 - (β - α) / 2) / (c₁ * Real.sqrt c₂)
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos hc₁ (Real.sqrt_pos.mpr hc₂))
  refine ⟨C, hC, fun {t} ht₀ ht₁ ht2_lo ↦ ?_⟩
  have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr (pow_lt_one₀ ht₀.le ht₁ two_ne_zero)
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hnorm_sq_ge :
      (c₁ ^ 2 * c₂) * ((1 - t ^ 2) ^ (-(4 + α - β)) * (μ.real (Set.Ico t 1)) ^ 2) ≤
        ‖T (testFun α ht₀ ht₁)‖ ^ 2 :=
    testFun_norm_sq_ge_tail hβ₄ hμ T hT ht₀ ht₁ ht2_lo
  have h1t2_sq : ((1 - t ^ 2) ^ (2 - (β - α) / 2)) ^ 2 = (1 - t ^ 2) ^ (4 + α - β) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1t2.le]
    congr 1; ring
  have htail_sq : (c₁ * Real.sqrt c₂ * μ.real (Set.Ico t 1)) ^ 2 ≤
      ((1 - t ^ 2) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc₂.le, mul_pow, h1t2_sq]
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq_ge (Real.rpow_nonneg h1t2.le (4 + α - β))
    have hcancel : (1 - t ^ 2) ^ (4 + α - β) * (1 - t ^ 2) ^ (-(4 + α - β)) = 1 := by
      rw [← Real.rpow_add h1t2, add_neg_cancel, Real.rpow_zero]
    calc c₁ ^ 2 * c₂ * (μ.real (Set.Ico t 1)) ^ 2
        = (1 - t ^ 2) ^ (4 + α - β) *
            ((c₁ ^ 2 * c₂) * ((1 - t ^ 2) ^ (-(4 + α - β)) * (μ.real (Set.Ico t 1)) ^ 2)) := by
          calc c₁ ^ 2 * c₂ * (μ.real (Set.Ico t 1)) ^ 2
              = (c₁ ^ 2 * c₂) * (1 * (μ.real (Set.Ico t 1)) ^ 2) := by ring
            _ = (c₁ ^ 2 * c₂) *
                  (((1 - t ^ 2) ^ (4 + α - β) * (1 - t ^ 2) ^ (-(4 + α - β))) *
                    (μ.real (Set.Ico t 1)) ^ 2) := by rw [hcancel]
            _ = (1 - t ^ 2) ^ (4 + α - β) *
                  ((c₁ ^ 2 * c₂) * ((1 - t ^ 2) ^ (-(4 + α - β)) *
                    (μ.real (Set.Ico t 1)) ^ 2)) := by ring
      _ ≤ (1 - t ^ 2) ^ (4 + α - β) * ‖T (testFun α ht₀ ht₁)‖ ^ 2 := hmul
  have hlin : c₁ * Real.sqrt c₂ * μ.real (Set.Ico t 1) ≤
      (1 - t ^ 2) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖ := by
    have h1 : 0 ≤ c₁ * Real.sqrt c₂ * μ.real (Set.Ico t 1) :=
      mul_nonneg (mul_nonneg hc₁.le (Real.sqrt_nonneg c₂)) measureReal_nonneg
    have h2 : 0 ≤ (1 - t ^ 2) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖ :=
      mul_nonneg (Real.rpow_nonneg h1t2.le _) (norm_nonneg _)
    exact (sq_le_sq₀ h1 h2).mp htail_sq
  have h1t2_le : (1 - t ^ 2) ^ (2 - (β - α) / 2) ≤
      2 ^ (2 - (β - α) / 2) * (1 - t) ^ (2 - (β - α) / 2) := by
    rw [← Real.mul_rpow zero_le_two h1t.le]
    have hmul : 1 - t ^ 2 ≤ 2 * (1 - t) := by
      have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (by linarith) h1t.le
    exact Real.rpow_le_rpow h1t2.le hmul (by linarith)
  have hden : 0 < c₁ * Real.sqrt c₂ := mul_pos hc₁ (Real.sqrt_pos.mpr hc₂)
  calc μ.real (Set.Ico t 1)
      ≤ ((1 - t ^ 2) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖) / (c₁ * Real.sqrt c₂) :=
        (le_div_iff₀' hden).mpr hlin
    _ ≤ ((2 ^ (2 - (β - α) / 2) * (1 - t) ^ (2 - (β - α) / 2)) * ‖T (testFun α ht₀ ht₁)‖) /
          (c₁ * Real.sqrt c₂) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1t2_le (norm_nonneg _)) hden.le
    _ = C * (1 - t) ^ (2 - (β - α) / 2) * ‖T (testFun α ht₀ ht₁)‖ := by
        dsimp only [C]; ring

end Papers.arxiv_2207_08368
