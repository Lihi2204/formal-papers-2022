/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.Defs

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Möbius Kernel Series Expansions and Monomial-to-Test-Function Estimates

This module proves the analytic series-expansion and test-function estimates used in the
implications `(e) ⇒ (d)` of Theorem 1 and `(v) ⇒ (iv)` of Theorems 2 and 3 in Aakriti Sharma and
Ajay K. Sharma, *"Compact and order bounded sum of weighted differentiation composition
operators"* (`arXiv:2211.08845v1`):

1. **Binomial decomposition of $f_a \sigma_a^k$**: expresses
   $f_a(z) \sigma_a(z)^k = \sum_{j=0}^k \binom{k}{j} (-1)^j a^{k-j} f_a(z)(a - \sigma_a(z))^j$
   with $f_a(z)(a - \sigma_a(z))^j = (1 - |a|^2)^{\gamma + j} z^j (1 - \bar{a}z)^{-(2\gamma + j)}$.
2. **Termwise differentiation of $S_{\vec{u},\tau}^n(f_a (a - \sigma_a)^j)$**: expands
   $S_{\vec{u},\tau}^n(f_a (a - \sigma_a)^j)(z)$ into a convergent rising-factorial series in
   $S_{\vec{u},\tau}^n(p_{m+j})(z)$ via `Complex.hasSum_iteratedDeriv_of_summable_norm`.
3. **Pointwise test-function estimates**: bounds
   $\|S_{\vec{u},\tau}^n(f_a \sigma_a^k)(z)\|$ by $\sup_{m \in \mathbb{N}} m^\gamma
   \|S_{\vec{u},\tau}^n(p_m)(z)\|$ (for $\gamma = 0$ via
   `norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_zero`, and for $\gamma > 0$ via
   `norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_pos`). The corresponding
   boundary-vanishing limit as $|a| \to 1$ for $\gamma > 0$ is proved in `Compactness.lean`.

## Main declarations

* `Papers.arxiv_2211_08845.self_sub_diskMoebius`
* `Papers.arxiv_2211_08845.diskKernelPower_mul_self_sub_diskMoebius_pow`
* `Papers.arxiv_2211_08845.hasSum_sumWeightedDiffComp_kernelSubPow`
* `Papers.arxiv_2211_08845.norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_zero`
* `Papers.arxiv_2211_08845.norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_pos`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Theorem 1 `(e) ⇒ (d)` (, , , ,
    , , , lines 162–228).
  - Theorem 2 `(v) ⇒ (iv)` (, , lines 337–393).
  - Theorem 3 `(v) ⇒ (iv)` (lines 511–515).

## Formalization Notes

* For $\gamma = 0$ ($X = H^\infty$), $f_a \equiv 1$ and $\sigma_a(z)^k \to a^k$ locally uniformly
  on $\mathbb{D}$ as $|a| \to 1$, so $\|S_{\vec{u},\tau}^n(f_a \sigma_a^k)\|_{H_\nu^\infty}$ does
  not tend to $0$ even for $1 \le k \le n$ whenever $u_0 \not\equiv 0$; the quantity that
  vanishes as $|a| \to 1$ for $1 \le k \le n$ is $S_{\vec{u},\tau}^n(\sigma_a^k - a^k)$ (handled
  in `CompactnessHInfty.lean`), while the boundary-vanishing limit for $\gamma > 0$ is proved in
  `Compactness.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

private lemma one_sub_norm_sq_pos_ke {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma norm_le_of_hasSum_le {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    {g : ℕ → ℝ} {t : ℝ} (hg : HasSum g t) (hfg : ∀ m : ℕ, ‖f m‖ ≤ g m) :
    ‖s‖ ≤ t := by
  have hnorm_sum : Summable fun m ↦ ‖f m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfg hg.summable
  calc ‖s‖ = ‖∑' m : ℕ, f m‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, g m := hnorm_sum.tsum_le_tsum hfg hg.summable
    _ = t := hg.tsum_eq

/-- Identity $a - \sigma_a(z) = \frac{(1 - |a|^2) z}{1 - \bar{a} z}$ for $a, z \in \mathbb{D}$. -/
theorem self_sub_diskMoebius {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    a - diskMoebius a z = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z) / (1 - star a * z) := by
  have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  rw [diskMoebius_def, sub_div' hden]
  congr 1
  have ha_mul : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc a * (1 - star a * z) - (a - z)
      = z - (a * star a) * z := by ring
    _ = z - ((‖a‖ ^ 2 : ℝ) : ℂ) * z := by rw [ha_mul]
    _ = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z) := by push_cast; ring

/-- Exact power identity
$f_a(z)(a - \sigma_a(z))^j = (1 - |a|^2)^{\gamma + j} z^j (1 - \bar{a}z)^{-(2\gamma + j)}$
for all $\gamma \in \mathbb{R}$, $j \in \mathbb{N}$, and $a, z \in \mathbb{D}$. -/
theorem diskKernelPower_mul_self_sub_diskMoebius_pow (γ : ℝ) (j : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskKernelPower γ a z * (a - diskMoebius a z) ^ j =
      (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) * z ^ j *
        (1 - star a * z) ^ ((-(2 * γ + (j : ℝ)) : ℝ) : ℂ) := by
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_ke ha
  have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  rw [diskKernelPower_eq_ofReal_mul_cpow γ ha hz, self_sub_diskMoebius ha hz, div_pow, mul_pow]
  have hrpow :
      (((1 - ‖a‖ ^ 2 : ℝ) ^ γ : ℝ) : ℂ) * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j) =
        (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast (1 - ‖a‖ ^ 2) j, ← Real.rpow_add ha_pos]
  have hcpow :
      (1 - star a * z) ^ ((-2 * γ : ℝ) : ℂ) * ((1 - star a * z) ^ j)⁻¹ =
        (1 - star a * z) ^ ((-(2 * γ + (j : ℝ)) : ℝ) : ℂ) := by
    have hneg_nat : ((1 - star a * z) ^ j)⁻¹ =
        (1 - star a * z) ^ ((-((j : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, Complex.cpow_neg, Complex.ofReal_natCast, Complex.cpow_natCast]
    rw [hneg_nat, ← Complex.cpow_add _ _ hden]
    congr 1
    push_cast
    ring
  calc (((1 - ‖a‖ ^ 2 : ℝ) ^ γ : ℝ) : ℂ) * (1 - star a * z) ^ ((-2 * γ : ℝ) : ℂ) *
        ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j * z ^ j) / (1 - star a * z) ^ j)
      = ((((1 - ‖a‖ ^ 2 : ℝ) ^ γ : ℝ) : ℂ) * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)) * z ^ j *
          ((1 - star a * z) ^ ((-2 * γ : ℝ) : ℂ) * ((1 - star a * z) ^ j)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
    _ = (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) * z ^ j *
          (1 - star a * z) ^ ((-(2 * γ + (j : ℝ)) : ℝ) : ℂ) := by
          rw [hrpow, hcpow]

/-- Binomial decomposition of $f_a(z) \sigma_a(z)^k$ in powers of $a - \sigma_a(z)$. -/
theorem diskKernelMoebiusPow_eq_sum_sub (γ : ℝ) (k : ℕ) (a z : ℂ) :
    diskKernelMoebiusPow γ k a z =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j) *
          (diskKernelPower γ a z * (a - diskMoebius a z) ^ j) := by
  have hσ : diskMoebius a z = -(a - diskMoebius a z) + a := by ring
  rw [diskKernelMoebiusPow_def, hσ, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow]
  ring

/-- Series expansion of $S_{\vec{u},\tau}^n(f_a (a - \sigma_a)^j)(z)$ in terms of the monomial
images $S_{\vec{u},\tau}^n(p_{m+j})(z)$ for $\gamma \ge 0$, $j \in \mathbb{N}$, and
$a, z \in \mathbb{D}$. -/
theorem hasSum_sumWeightedDiffComp_kernelSubPow (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ)
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum
      (fun m : ℕ ↦
        (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
          (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
          sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z)
      (sumWeightedDiffComp u τ n
        (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z) := by
  have ha_lt : ‖star a‖ < 1 := by
    rw [norm_star]
    exact mem_ball_zero_iff.mp ha
  have hs_nonneg : 0 ≤ 2 * γ + (j : ℝ) := by positivity
  set c : ℂ := (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ)
  set F : ℕ → ℂ → ℂ := fun m w ↦
    c * (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m * w ^ (m + j)
  set M : ℕ → ℝ := fun m ↦
    (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m
  have hM_sum : Summable M := by
    have h1 := hasSum_one_sub_mul_rpow_real (norm_nonneg a) (mem_ball_zero_iff.mp ha)
      (2 * γ + (j : ℝ))
    exact (h1.mul_left ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)))).summable.congr fun m ↦ by
      dsimp only [M]; ring
  have hF_holo : ∀ m : ℕ, DifferentiableOn ℂ (F m) (ball (0 : ℂ) 1) := by
    intro m
    exact (((differentiableOn_id.pow (m + j)).const_mul ((star a) ^ m)).const_mul
      (risingCoeff (2 * γ + (j : ℝ)) m : ℂ)).const_mul c |>.congr fun w _ ↦ by
        simp only [F, Pi.pow_apply, id_eq, pow_add]
        ring
  have hF_bound : ∀ (m : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) 1 → ‖F m w‖ ≤ M m := by
    intro m w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_ke ha
    have hc_norm : ‖c‖ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le]
    have hrc_norm : ‖(risingCoeff (2 * γ + (j : ℝ)) m : ℂ)‖ =
        risingCoeff (2 * γ + (j : ℝ)) m := by
      rw [Complex.norm_real, Real.norm_of_nonneg (risingCoeff_nonneg hs_nonneg m)]
    have hM_nn : 0 ≤ M m :=
      mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le (risingCoeff_nonneg hs_nonneg m))
        (pow_nonneg (norm_nonneg a) m)
    simp only [F, M, norm_mul, norm_pow, norm_star, hc_norm, hrc_norm] at hM_nn ⊢
    calc (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m *
          ‖w‖ ^ (m + j)
        ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw1) hM_nn
      _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m :=
          mul_one _
  have hF_sum : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun m ↦ F m w) (diskKernelPower γ a w * (a - diskMoebius a w) ^ j) := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    have hbin := hasSum_one_sub_mul_cpow ha_lt hw1 (2 * γ + (j : ℝ))
    have hmul := hbin.mul_left (c * w ^ j)
    rw [← diskKernelPower_mul_self_sub_diskMoebius_pow γ j ha hw] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    simp only [F, pow_add]
    ring
  rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
  have hsum_terms : ∀ d ∈ Finset.range (n + 1),
      HasSum
        (fun m : ℕ ↦
          u d z * (c * (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
            iteratedDeriv d (fun w : ℂ ↦ w ^ (m + j)) (τ z)))
        (u d z * iteratedDeriv d
          (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) (τ z)) := by
    intro d _
    have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
    have hderiv := hasSum_iteratedDeriv_of_summable_norm hM_sum hF_holo isOpen_ball hF_bound d hτz
    have htsum_eq :
        iteratedDeriv d (fun w : ℂ ↦ ∑' m : ℕ, F m w) (τ z) =
          iteratedDeriv d
            (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) (τ z) :=
      Filter.EventuallyEq.iteratedDeriv_eq d
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hτz) fun w hw ↦
          (hF_sum w hw).tsum_eq)
    rw [htsum_eq] at hderiv
    have hderiv' : HasSum
        (fun m : ℕ ↦ c * (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
          iteratedDeriv d (fun w : ℂ ↦ w ^ (m + j)) (τ z))
        (iteratedDeriv d
          (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) (τ z)) := by
      refine hderiv.congr_fun fun m ↦ ?_
      have heq : F m = (c * (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m) •
          fun w : ℂ ↦ w ^ (m + j) := by
        ext w
        simp [F, smul_eq_mul, mul_assoc]
      rw [heq, iteratedDeriv_const_smul_field _ _, smul_eq_mul]
    exact hderiv'.mul_left (u d z)
  have htotal := hasSum_sum hsum_terms
  refine htotal.congr_fun fun m ↦ ?_
  rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [c]
  ring

private lemma one_sub_sq_mul_rpow_le_two_pow {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {s : ℝ}
    (hs : 0 ≤ s) :
    (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖) ^ (-s) ≤ (2 : ℝ) ^ s := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hfac : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
  calc (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖) ^ (-s)
      = ((1 - ‖a‖) * (1 + ‖a‖)) ^ s * (1 - ‖a‖) ^ (-s) := by rw [hfac]
    _ = ((1 - ‖a‖) ^ s * (1 + ‖a‖) ^ s) * (1 - ‖a‖) ^ (-s) := by
        rw [Real.mul_rpow h1a.le (by positivity)]
    _ = ((1 - ‖a‖) ^ s * (1 - ‖a‖) ^ (-s)) * (1 + ‖a‖) ^ s := by ring
    _ = (1 + ‖a‖) ^ s := by
        rw [← Real.rpow_add h1a, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs

/-- Pointwise bound for $\gamma = 0$:
$\|S_{\vec{u},\tau}^n(f_a \sigma_a^k)(z)\| \le
3^k \sup_{m \in \mathbb{N}} \|S_{\vec{u},\tau}^n(p_m)(z)\|$. -/
theorem norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_zero (u : ℕ → ℂ → ℂ)
    {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n k : ℕ)
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : ℕ, ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ B) :
    ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow 0 k a) z‖ ≤ (3 : ℝ) ^ k * B := by
  have hdecomp : diskKernelMoebiusPow 0 k a =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
          fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j := by
    ext w
    simp [diskKernelMoebiusPow_eq_sum_sub 0 k a w]
  have hterm_holo : ∀ j : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j)
        (ball (0 : ℂ) 1) := by
    intro j
    exact (differentiableOn_diskKernelPower 0 ha).mul
      ((differentiableOn_const a).sub (differentiableOn_diskMoebius ha) |>.pow j)
  have hS_sum : sumWeightedDiffComp u τ n (diskKernelMoebiusPow 0 k a) z =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
          sumWeightedDiffComp u τ n
            (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z := by
    rw [hdecomp]
    have hlin : ∀ m : ℕ,
        sumWeightedDiffComp u τ n
          (∑ j ∈ Finset.range (m + 1),
            ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
              fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z := by
      intro m
      induction m with
      | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_one]
        exact sumWeightedDiffComp_smul u τ n _ _ z
      | succ d ih =>
        have hsum_holo : DifferentiableOn ℂ
            (∑ j ∈ Finset.range (d + 1),
              ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
                fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j)
            (ball (0 : ℂ) 1) := by
          have h1 : DifferentiableOn ℂ
              (fun w : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
                ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
                  (diskKernelPower 0 a w * (a - diskMoebius a w) ^ j))
              (ball (0 : ℂ) 1) :=
            DifferentiableOn.fun_sum fun j _ ↦ (hterm_holo j).const_mul _
          exact h1.congr fun w _ ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1),
          sumWeightedDiffComp_add u hτ n hsum_holo ((hterm_holo (d + 1)).const_smul _) z,
          ih, sumWeightedDiffComp_smul u τ n _ _ z]
    exact hlin k
  have hj_bound : ∀ j : ℕ,
      ‖sumWeightedDiffComp u τ n
        (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z‖ ≤ (2 : ℝ) ^ j * B := by
    intro j
    have hseries := hasSum_sumWeightedDiffComp_kernelSubPow u hτ n le_rfl j ha hz
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_ke ha
    have hr_sum := (hasSum_one_sub_mul_rpow_real (norm_nonneg a) (mem_ball_zero_iff.mp ha)
      (2 * (0 : ℝ) + (j : ℝ))).mul_left ((1 - ‖a‖ ^ 2) ^ ((0 : ℝ) + (j : ℝ)) * B)
    have hnorm_le := norm_le_of_hasSum_le hseries hr_sum fun m ↦ by
      rw [zero_add, Real.rpow_natCast]
      have hrc_nn : 0 ≤ risingCoeff (2 * (0 : ℝ) + (j : ℝ)) m :=
        risingCoeff_nonneg (by positivity) m
      simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg ha_pos.le j), Real.norm_of_nonneg hrc_nn]
      calc (1 - ‖a‖ ^ 2) ^ j * risingCoeff (2 * (0 : ℝ) + (j : ℝ)) m * ‖a‖ ^ m *
            ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖
          ≤ (1 - ‖a‖ ^ 2) ^ j * risingCoeff (2 * (0 : ℝ) + (j : ℝ)) m * ‖a‖ ^ m * B := by
            gcongr
            exact hB (m + j)
        _ = (1 - ‖a‖ ^ 2) ^ j * B * (risingCoeff (2 * (0 : ℝ) + (j : ℝ)) m * ‖a‖ ^ m) := by
            ring
    simp only [zero_add, mul_zero] at hnorm_le
    calc ‖sumWeightedDiffComp u τ n
            (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z‖
        ≤ (1 - ‖a‖ ^ 2) ^ (j : ℝ) * B * (1 - ‖a‖) ^ (-(j : ℝ)) := hnorm_le
      _ = ((1 - ‖a‖ ^ 2) ^ (j : ℝ) * (1 - ‖a‖) ^ (-(j : ℝ))) * B := by ring
      _ ≤ (2 : ℝ) ^ (j : ℝ) * B := by
          gcongr
          exact one_sub_sq_mul_rpow_le_two_pow ha (Nat.cast_nonneg j)
      _ = (2 : ℝ) ^ j * B := by rw [Real.rpow_natCast]
  rw [hS_sum]
  calc ‖∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ‖((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          ((2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have ha1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.mp ha).le
        simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one, one_pow, mul_one]
        calc (Nat.choose k j : ℝ) * ‖a‖ ^ (k - j) *
              ‖sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ j) z‖
            ≤ (Nat.choose k j : ℝ) * 1 * ((2 : ℝ) ^ j * B) := by
              gcongr
              · exact pow_le_one₀ (norm_nonneg a) ha1
              · exact hj_bound j
          _ = ((2 : ℝ) ^ j * (Nat.choose k j : ℝ)) * B := by ring
    _ = (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) * B := by
        rw [Finset.sum_mul]
    _ = ((2 : ℝ) + 1) ^ k * B := by rw [← add_pow (2 : ℝ) (1 : ℝ) k]
    _ = (3 : ℝ) ^ k * B := by norm_num

private lemma risingCoeff_two_mul_add_le_of_pos {γ : ℝ} (hγ : 0 < γ) (j m : ℕ)
    (hmj : 1 ≤ m + j) :
    risingCoeff (2 * γ + (j : ℝ)) m ≤
      2 * Real.exp γ * ((m + j : ℕ) : ℝ) ^ γ * risingCoeff (γ + (j : ℝ)) m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [risingCoeff_zero, mul_one, zero_add]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hj_rpow : (1 : ℝ) ≤ (j : ℝ) ^ γ := Real.one_le_rpow hj1 hγ.le
    have hexp : (1 : ℝ) ≤ Real.exp γ := Real.one_le_exp hγ.le
    nlinarith
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h1 := risingCoeff_ratio_le hγ j m hm1
    have hmj_le : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m j
    have hrpow_le : (m : ℝ) ^ γ ≤ ((m + j : ℕ) : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hmj_le hγ.le
    have hrc_nn : 0 ≤ risingCoeff (γ + (j : ℝ)) m := risingCoeff_nonneg (by positivity) m
    calc risingCoeff (2 * γ + (j : ℝ)) m
        ≤ 2 * Real.exp γ * (m : ℝ) ^ γ * risingCoeff (γ + (j : ℝ)) m := h1
      _ ≤ 2 * Real.exp γ * ((m + j : ℕ) : ℝ) ^ γ * risingCoeff (γ + (j : ℝ)) m := by
          gcongr

private lemma norm_sumWeightedDiffComp_kernelSubPow_le_of_pos (u : ℕ → ℂ → ℂ)
    {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (j : ℕ)
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : ℕ, (m : ℝ) ^ γ * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ B) :
    ‖sumWeightedDiffComp u τ n
        (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖ ≤
      (if j = 0 then (1 - ‖a‖ ^ 2) ^ γ * ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖
        else 0) + (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * B := by
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_ke ha
  have hseries := hasSum_sumWeightedDiffComp_kernelSubPow u hτ n hγ.le j ha hz
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    set t0 : ℂ :=
      (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (risingCoeff (2 * γ + ((0 : ℕ) : ℝ)) 0 : ℂ) * (star a) ^ 0 *
        sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (0 + 0)) z
    set s0 : ℂ := sumWeightedDiffComp u τ n
      (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ 0) z
    have hseries' : HasSum
        (fun m : ℕ ↦
          (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (risingCoeff (2 * γ + ((0 : ℕ) : ℝ)) m : ℂ) * (star a) ^ m *
            sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 0)) z)
        ((s0 - t0) + t0) := by
      rw [sub_add_cancel]
      exact hseries
    have hseries_shift : HasSum
        (fun m : ℕ ↦
          (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (risingCoeff (2 * γ + ((0 : ℕ) : ℝ)) (m + 1) : ℂ) * (star a) ^ (m + 1) *
            sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 1 + 0)) z)
        (s0 - t0) :=
      (hasSum_nat_add_iff 1 (f := fun m : ℕ ↦
        (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (risingCoeff (2 * γ + ((0 : ℕ) : ℝ)) m : ℂ) * (star a) ^ m *
          sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 0)) z)).mpr
        (by rw [Finset.sum_range_one]; exact hseries')
    have htail_le : ‖s0 - t0‖ ≤ (2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ) + 1) * Real.exp γ * B := by
      have hr_shift : HasSum
          (fun m : ℕ ↦
            (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
              (risingCoeff γ (m + 1) * ‖a‖ ^ (m + 1)))
          ((1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
            ((1 - ‖a‖) ^ (-γ) - risingCoeff γ 0 * ‖a‖ ^ 0)) :=
        (hasSum_nat_add_iff 1 (f := fun m : ℕ ↦
          (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
            (risingCoeff γ m * ‖a‖ ^ m))).mpr
          (by
            rw [Finset.sum_range_one, ← mul_add, sub_add_cancel]
            exact (hasSum_one_sub_mul_rpow_real (norm_nonneg a)
              (mem_ball_zero_iff.mp ha) γ).mul_left
              ((1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B)))
      have hnorm_le :
          ‖s0 - t0‖ ≤
            (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
              ((1 - ‖a‖) ^ (-γ) - risingCoeff γ 0 * ‖a‖ ^ 0) := by
        refine norm_le_of_hasSum_le hseries_shift hr_shift fun m ↦ ?_
        simp only [Nat.cast_zero, add_zero]
        have hrpow_nn : 0 ≤ (1 - ‖a‖ ^ 2) ^ γ := (Real.rpow_pos_of_pos ha_pos γ).le
        have hrc_nn : 0 ≤ risingCoeff (2 * γ) (m + 1) :=
          risingCoeff_nonneg (by positivity) (m + 1)
        simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
          Real.norm_of_nonneg hrpow_nn, Real.norm_of_nonneg hrc_nn]
        have hratio := risingCoeff_two_mul_add_le_of_pos hγ 0 (m + 1) (by omega)
        simp only [Nat.cast_zero, add_zero] at hratio
        have hrc_nn' : 0 ≤ risingCoeff γ (m + 1) := risingCoeff_nonneg hγ.le (m + 1)
        calc (1 - ‖a‖ ^ 2) ^ γ * risingCoeff (2 * γ) (m + 1) * ‖a‖ ^ (m + 1) *
              ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 1)) z‖
            ≤ (1 - ‖a‖ ^ 2) ^ γ *
                (2 * Real.exp γ * ((m + 1 : ℕ) : ℝ) ^ γ * risingCoeff γ (m + 1)) *
                ‖a‖ ^ (m + 1) *
                ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 1)) z‖ := by gcongr
          _ = (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ) *
                (risingCoeff γ (m + 1) * ‖a‖ ^ (m + 1)) *
                (((m + 1 : ℕ) : ℝ) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + 1)) z‖) := by ring
          _ ≤ (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ) *
                (risingCoeff γ (m + 1) * ‖a‖ ^ (m + 1)) * B := by
              gcongr
              exact hB (m + 1)
          _ = (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
                (risingCoeff γ (m + 1) * ‖a‖ ^ (m + 1)) := by ring
      have hsub_nn : 0 ≤ (1 - ‖a‖) ^ (-γ) - risingCoeff γ 0 * ‖a‖ ^ 0 := by
        have h0_le := le_hasSum
          (hasSum_one_sub_mul_rpow_real (norm_nonneg a) (mem_ball_zero_iff.mp ha) γ) 0
          fun k _ ↦ mul_nonneg (risingCoeff_nonneg hγ.le k) (pow_nonneg (norm_nonneg a) k)
        linarith
      have h2 : (2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ γ * 2 := by
        simp only [Nat.cast_zero, add_zero]
        rw [Real.rpow_add two_pos, Real.rpow_one]
      calc ‖s0 - t0‖
          ≤ (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) *
              ((1 - ‖a‖) ^ (-γ) - risingCoeff γ 0 * ‖a‖ ^ 0) := hnorm_le
        _ ≤ (1 - ‖a‖ ^ 2) ^ γ * (2 * Real.exp γ * B) * (1 - ‖a‖) ^ (-γ) := by
            gcongr
            simp
        _ = ((1 - ‖a‖ ^ 2) ^ γ * (1 - ‖a‖) ^ (-γ)) * (2 * Real.exp γ * B) := by ring
        _ ≤ (2 : ℝ) ^ γ * (2 * Real.exp γ * B) := by
            gcongr
            exact one_sub_sq_mul_rpow_le_two_pow ha hγ.le
        _ = (2 : ℝ) ^ (γ + ((0 : ℕ) : ℝ) + 1) * Real.exp γ * B := by
            rw [h2]
            ring
    have hsplit_s : s0 = t0 + (s0 - t0) := by ring
    change ‖s0‖ ≤ _
    rw [hsplit_s]
    refine (norm_add_le _ _).trans (add_le_add ?_ htail_le)
    simp only [t0, Nat.cast_zero, add_zero, risingCoeff_zero, Complex.ofReal_one, pow_zero,
      mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le]
    rfl
  · simp only [hj0, ↓reduceIte, zero_add]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hr_sum := (hasSum_one_sub_mul_rpow_real (norm_nonneg a) (mem_ball_zero_iff.mp ha)
      (γ + (j : ℝ))).mul_left ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * B))
    have hnorm_le := norm_le_of_hasSum_le hseries hr_sum fun m ↦ by
      have hrc_nn : 0 ≤ risingCoeff (2 * γ + (j : ℝ)) m :=
        risingCoeff_nonneg (by positivity) m
      simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le, Real.norm_of_nonneg hrc_nn]
      have hratio := risingCoeff_two_mul_add_le_of_pos hγ j m (by omega)
      have hrc_nn' : 0 ≤ risingCoeff (γ + (j : ℝ)) m := risingCoeff_nonneg (by positivity) m
      calc (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m *
            ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖
          ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) *
              (2 * Real.exp γ * ((m + j : ℕ) : ℝ) ^ γ * risingCoeff (γ + (j : ℝ)) m) *
              ‖a‖ ^ m *
              ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖ := by gcongr
        _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ) *
              (risingCoeff (γ + (j : ℝ)) m * ‖a‖ ^ m) *
              (((m + j : ℕ) : ℝ) ^ γ *
                ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖) := by ring
        _ ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ) *
              (risingCoeff (γ + (j : ℝ)) m * ‖a‖ ^ m) * B := by
            gcongr
            exact hB (m + j)
        _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * B) *
              (risingCoeff (γ + (j : ℝ)) m * ‖a‖ ^ m) := by ring
    have h2 : (2 : ℝ) ^ (γ + (j : ℝ) + 1) = (2 : ℝ) ^ (γ + (j : ℝ)) * 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    calc ‖sumWeightedDiffComp u τ n
            (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖
        ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * B) *
            (1 - ‖a‖) ^ (-(γ + (j : ℝ))) := hnorm_le
      _ = ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (1 - ‖a‖) ^ (-(γ + (j : ℝ)))) *
            (2 * Real.exp γ * B) := by ring
      _ ≤ (2 : ℝ) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * B) := by
          gcongr
          exact one_sub_sq_mul_rpow_le_two_pow ha (by positivity)
      _ = (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * B := by
          rw [h2]
          ring

/-- Pointwise bound for $\gamma > 0$:
$\|S_{\vec{u},\tau}^n(f_a \sigma_a^k)(z)\| \le
|a|^k (1 - |a|^2)^\gamma \|S_{\vec{u},\tau}^n(1)(z)\| +
2^{\gamma + 1} e^\gamma 3^k \sup_{m \in \mathbb{N}} m^\gamma \|S_{\vec{u},\tau}^n(p_m)(z)\|$. -/
theorem norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_pos (u : ℕ → ℂ → ℂ)
    {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : ℕ, (m : ℝ) ^ γ * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ B) :
    ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖ ≤
      ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
        ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
      (2 : ℝ) ^ (γ + 1) * Real.exp γ * (3 : ℝ) ^ k * B := by
  have hdecomp : diskKernelMoebiusPow γ k a =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
          fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j := by
    ext w
    simp [diskKernelMoebiusPow_eq_sum_sub γ k a w]
  have hterm_holo : ∀ j : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j)
        (ball (0 : ℂ) 1) := by
    intro j
    exact (differentiableOn_diskKernelPower γ ha).mul
      ((differentiableOn_const a).sub (differentiableOn_diskMoebius ha) |>.pow j)
  have hS_sum : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
          sumWeightedDiffComp u τ n
            (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z := by
    rw [hdecomp]
    have hlin : ∀ m : ℕ,
        sumWeightedDiffComp u τ n
          (∑ j ∈ Finset.range (m + 1),
            ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
              fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z := by
      intro m
      induction m with
      | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_one]
        exact sumWeightedDiffComp_smul u τ n _ _ z
      | succ d ih =>
        have hsum_holo : DifferentiableOn ℂ
            (∑ j ∈ Finset.range (d + 1),
              ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
                fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j)
            (ball (0 : ℂ) 1) := by
          have h1 : DifferentiableOn ℂ
              (fun w : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
                ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
                  (diskKernelPower γ a w * (a - diskMoebius a w) ^ j))
              (ball (0 : ℂ) 1) :=
            DifferentiableOn.fun_sum fun j _ ↦ (hterm_holo j).const_mul _
          exact h1.congr fun w _ ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1),
          sumWeightedDiffComp_add u hτ n hsum_holo ((hterm_holo (d + 1)).const_smul _) z,
          ih, sumWeightedDiffComp_smul u τ n _ _ z]
    exact hlin k
  rw [hS_sum]
  calc ‖∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ‖((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          ((if j = 0 then
            ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
              ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖
          else 0) +
          ((2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) *
            ((2 : ℝ) ^ (γ + 1) * Real.exp γ * B)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have ha1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.mp ha).le
        have hsub := norm_sumWeightedDiffComp_kernelSubPow_le_of_pos u hτ n hγ j ha hz hB0 hB
        simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one, one_pow, mul_one]
        have h2pow : (2 : ℝ) ^ (γ + (j : ℝ) + 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (γ + 1) := by
          have hadd : γ + (j : ℝ) + 1 = (j : ℝ) + (γ + 1) := by ring
          rw [hadd, Real.rpow_add two_pos, Real.rpow_natCast]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero,
            mul_one, one_mul] at hsub ⊢
          have hsub0 :
              ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ diskKernelPower γ a w) z‖ ≤
                (1 - ‖a‖ ^ 2) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                (2 : ℝ) ^ (γ + 1) * Real.exp γ * B := by
            simpa only [Nat.cast_zero, add_zero] using hsub
          calc ‖a‖ ^ k *
                ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ diskKernelPower γ a w) z‖
              ≤ ‖a‖ ^ k *
                  ((1 - ‖a‖ ^ 2) ^ γ *
                    ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                  (2 : ℝ) ^ (γ + 1) * Real.exp γ * B) := by gcongr
            _ = ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                ‖a‖ ^ k * ((2 : ℝ) ^ (γ + 1) * Real.exp γ * B) := by ring
            _ ≤ ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                1 * ((2 : ℝ) ^ (γ + 1) * Real.exp γ * B) := by
                gcongr
                exact pow_le_one₀ (norm_nonneg a) ha1
            _ = ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                (2 : ℝ) ^ (γ + 1) * Real.exp γ * B := by ring
        · simp only [hj0, ↓reduceIte, zero_add] at hsub ⊢
          calc (Nat.choose k j : ℝ) * ‖a‖ ^ (k - j) *
                ‖sumWeightedDiffComp u τ n
                  (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖
              ≤ (Nat.choose k j : ℝ) * 1 ^ (k - j) *
                  ((2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * B) := by gcongr
            _ = ((2 : ℝ) ^ j * (Nat.choose k j : ℝ)) *
                  ((2 : ℝ) ^ (γ + 1) * Real.exp γ * B) := by
                rw [h2pow]
                ring
    _ = ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
          ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
        (2 : ℝ) ^ (γ + 1) * Real.exp γ * (3 : ℝ) ^ k * B := by
        rw [Finset.sum_add_distrib]
        have hhead :
            ∑ j ∈ Finset.range (k + 1),
              (if j = 0 then
                ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
                  ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖
              else 0) =
            ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ γ *
              ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ := by
          rw [Finset.sum_ite_eq']
          simp
        have htail :
            ∑ j ∈ Finset.range (k + 1),
              ((2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) *
                ((2 : ℝ) ^ (γ + 1) * Real.exp γ * B) =
            (2 : ℝ) ^ (γ + 1) * Real.exp γ * (3 : ℝ) ^ k * B := by
          rw [← Finset.sum_mul]
          have hbin : ∑ j ∈ Finset.range (k + 1),
              (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) = (3 : ℝ) ^ k := by
            calc ∑ j ∈ Finset.range (k + 1),
                    (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)
                = ((2 : ℝ) + 1) ^ k := (add_pow (2 : ℝ) (1 : ℝ) k).symm
              _ = (3 : ℝ) ^ k := by norm_num
          rw [hbin]
          ring
        rw [hhead, htail]

end Papers.arxiv_2211_08845
