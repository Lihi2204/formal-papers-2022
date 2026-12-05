module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Edelman, Avigayil Helman,
   "Asymptotically periodic points, bifurcations, and transition to chaos in fractional
   difference maps", arXiv:2209.15462 (v1), https://arxiv.org/abs/2209.15462. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15462.PeriodEqs
import PaperLib.Analysis.SpecialFunctions.BinomialMultisection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Binomial

/-!
# Bifurcations of the Fractional Difference Logistic Map and the Feigenbaum Conjecture

This module formalizes Sections 4 and 5 of Edelman and Helman (`arXiv:2209.15462v1`):

* the generalized fractional logistic map forcing function $G_K(x) = x - K x (1 - x)$ and its
  reduction at $\alpha = 1$, $h = 1$ to the classical logistic map
  $x_{n+1} = K x_n (1 - x_n)$;
* the period-1 (`l = 1`) fixed-point classification $x_{\lim,1} \in \{0, 1 - 1/K\}$ (including
  $x_{\lim,1} = 1/2$ at $K = 2$);
* exact closed-form evaluation of the period-2 Caputo cycle coefficients
  $S_{1,2} = -\Gamma(\alpha) 2^{-\alpha}$ and $S_{2,2} = \Gamma(\alpha) 2^{-\alpha}$ via
  binomial series multisection;
* the closed-form period-1 to period-2 bifurcation threshold $K_\alpha(1) = 1 + 2^\alpha$
  (with specializations $K_{1/2}(1) = 1 + \sqrt{2} \in (2.4142135, 2.4142137)$ and
  $K_1(1) = 3$), explicit quadratic period-2 branches in $(0, 1)$, and classical $\alpha = 1$
  period-2 equivalence;
* attracting logistic cycles `HasAttractingLogisticCycle`, the period-doubling cascade
  predicate `HasPeriodDoublingCascade` (together with its uniqueness theorem
  `hasPeriodDoublingCascade_unique` and $n = 1$ non-vacuity theorems), the Feigenbaum ratio
  $\delta(n) = (K(n-1) - K(n-2))/(K(n) - K(n-1))$, and the fractional difference logistic map
  Feigenbaum conjecture.

## Main declarations

* `Papers.arxiv_2209_15462.logisticMap`,
  `Papers.arxiv_2209_15462.univAlphaOrbit_logisticMap_one`: generalized fractional logistic map
  and classical $\alpha = 1$ reduction.
* `Papers.arxiv_2209_15462.isAsympPeriodCycleEq_logisticMap_one_iff`,
  `Papers.arxiv_2209_15462.isAsympPeriodCycleEq_logisticMap_one_at_two`: period-1 fixed points.
* `Papers.arxiv_2209_15462.caputoS_two_one`, `Papers.arxiv_2209_15462.caputoS_two_two`,
  `Papers.arxiv_2209_15462.caputoS_one`: period-2 and classical $\alpha = 1$ Caputo
  coefficients.
* `Papers.arxiv_2209_15462.logisticBifurcationK1`,
  `Papers.arxiv_2209_15462.periodTwoBranchPlus`,
  `Papers.arxiv_2209_15462.periodTwoBranchMinus`,
  `Papers.arxiv_2209_15462.exists_nontrivial_periodTwo_logisticMap_iff`,
  `Papers.arxiv_2209_15462.exists_nontrivial_periodTwo_logisticMap_one_iff`,
  `Papers.arxiv_2209_15462.periodTwoBranches_satisfy_cycleEq`,
  `Papers.arxiv_2209_15462.periodTwoBranchMinus_mem_Ioo`,
  `Papers.arxiv_2209_15462.periodTwoBranchPlus_mem_Ioo`: period-2 bifurcation threshold and
  explicit branches in $(0, 1)$.
* `Papers.arxiv_2209_15462.HasAttractingLogisticCycle`,
  `Papers.arxiv_2209_15462.HasPeriodDoublingCascade`,
  `Papers.arxiv_2209_15462.hasPeriodDoublingCascade_unique`,
  `Papers.arxiv_2209_15462.not_hasAttractingLogisticCycle_two_of_le`,
  `Papers.arxiv_2209_15462.hasAttractingLogisticCycle_one_two_witness`,
  `Papers.arxiv_2209_15462.feigenbaumRatio`,
  `Papers.arxiv_2209_15462.FractionalLogisticFeigenbaumConjecture`: attracting cycles, unique
  period-doubling cascade, Feigenbaum ratio, and conjecture tied to $\alpha = 1$.

## Source correspondence

* `PerPointLetCorr.tex` (`arXiv:2209.15462v1`, Sections 4–5):
  - Eq.: `logisticMap`, `univAlphaOrbit_logisticMap_one`.
  - Section 4 (`\label{sec:4}`, Fig. 1a): `isAsympPeriodCycleEq_logisticMap_one_iff`,
    `isAsympPeriodCycleEq_logisticMap_one_at_two`, `caputoS_two_one`, `caputoS_two_two`,
    `caputoS_one`, `logisticBifurcationK1`, `periodTwoBranchPlus`, `periodTwoBranchMinus`,
    `exists_nontrivial_periodTwo_logisticMap_iff`,
    `exists_nontrivial_periodTwo_logisticMap_one_iff`, `periodTwoBranches_satisfy_cycleEq`,
    `periodTwoBranchMinus_mem_Ioo`, `periodTwoBranchPlus_mem_Ioo`.
  - Table 1 & Section 5: `logisticBifurcationK1_half`,
    `logisticBifurcationK1_half_bounds`, `logisticBifurcationK1_one`,
    `HasAttractingLogisticCycle`, `HasPeriodDoublingCascade`, `hasPeriodDoublingCascade_unique`,
    `feigenbaumRatio`, `FractionalLogisticFeigenbaumConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15462

open Filter Finset
open scoped Topology

/-! ### Generalized fractional logistic map -/

/-- Forcing function `G_K(x) = x - K x (1 - x)` of the generalized fractional logistic map. -/
def logisticMap (K x : ℝ) : ℝ := x - K * x * (1 - x)

theorem logisticMap_def (K x : ℝ) : logisticMap K x = x - K * x * (1 - x) := by rfl

@[simp]
theorem logisticMap_apply (K x : ℝ) : logisticMap K x = x - K * x * (1 - x) := by rfl

/-- Continuity of the logistic map forcing function `logisticMap K`. -/
theorem logisticMap_continuous (K : ℝ) : Continuous (logisticMap K) := by
  rw [show logisticMap K = fun x ↦ x - K * x * (1 - x) from funext (logisticMap_apply K)]
  fun_prop

/-- At order `α = 1`, step size `h = 1`, and unit step kernel `U(n) = 1` (`n ≥ 1`), `U(0) = 0`,
the generalized universal `α`-orbit for `logisticMap K` reduces to the classical logistic map
recurrence `x_{n+1} = K x_n (1 - x_n)`. -/
theorem univAlphaOrbit_logisticMap_one (K x₀ : ℝ) (n : ℕ) :
    univAlphaOrbit (logisticMap K) (fun k ↦ if k = 0 then 0 else 1) 1 1 x₀ (n + 1) =
      K * univAlphaOrbit (logisticMap K) (fun k ↦ if k = 0 then 0 else 1) 1 1 x₀ n *
        (1 - univAlphaOrbit (logisticMap K) (fun k ↦ if k = 0 then 0 else 1) 1 1 x₀ n) := by
  let U : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  have hg : ∀ y : ℝ, gZero (logisticMap K) 1 1 y = y - K * y * (1 - y) := fun y ↦ by
    rw [gZero_apply, Real.one_rpow, Real.Gamma_one, logisticMap_apply]
    ring
  have h1 : univAlphaOrbit (logisticMap K) U 1 1 x₀ (n + 1) =
      x₀ - ∑ k ∈ Finset.range (n + 1), gZero (logisticMap K) 1 1
        (univAlphaOrbit (logisticMap K) U 1 1 x₀ k) * U (n + 1 - k) :=
    univAlphaOrbit_apply (logisticMap K) U 1 1 x₀ (n + 1)
  have h0 : univAlphaOrbit (logisticMap K) U 1 1 x₀ n =
      x₀ - ∑ k ∈ Finset.range n, gZero (logisticMap K) 1 1
        (univAlphaOrbit (logisticMap K) U 1 1 x₀ k) * U (n - k) :=
    univAlphaOrbit_apply (logisticMap K) U 1 1 x₀ n
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
        gZero (logisticMap K) 1 1 (univAlphaOrbit (logisticMap K) U 1 1 x₀ k) * U (n + 1 - k) =
      (∑ k ∈ Finset.range n,
        gZero (logisticMap K) 1 1 (univAlphaOrbit (logisticMap K) U 1 1 x₀ k)) +
        gZero (logisticMap K) 1 1 (univAlphaOrbit (logisticMap K) U 1 1 x₀ n) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : n + 1 - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      simp [U, hne]
    · simp [U]
  have hsum0 :
      ∑ k ∈ Finset.range n,
        gZero (logisticMap K) 1 1 (univAlphaOrbit (logisticMap K) U 1 1 x₀ k) * U (n - k) =
      ∑ k ∈ Finset.range n,
        gZero (logisticMap K) 1 1 (univAlphaOrbit (logisticMap K) U 1 1 x₀ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : n - k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    simp [U, hne]
  rw [hsum1] at h1
  rw [hsum0] at h0
  rw [hg] at h1
  dsimp only [U] at h1 h0
  linarith

/-- Caputo kernel reduction at `α = 1, h = 1`: `univAlphaOrbit` with `caputoKernel 1` reduces
to the classical logistic map recurrence `x_{n+1} = K x_n (1 - x_n)`. -/
theorem univAlphaOrbit_caputo_logisticMap_one (K x₀ : ℝ) (n : ℕ) :
    univAlphaOrbit (logisticMap K) (fun k ↦ caputoKernel 1 (k : ℤ)) 1 1 x₀ (n + 1) =
      K * univAlphaOrbit (logisticMap K) (fun k ↦ caputoKernel 1 (k : ℤ)) 1 1 x₀ n *
        (1 - univAlphaOrbit (logisticMap K) (fun k ↦ caputoKernel 1 (k : ℤ)) 1 1 x₀ n) := by
  have hker : (fun k : ℕ ↦ caputoKernel 1 (k : ℤ)) = fun k ↦ if k = 0 then 0 else 1 :=
    funext caputoKernel_one_nat
  rw [hker]
  exact univAlphaOrbit_logisticMap_one K x₀ n

/-! ### Period-1 fixed points -/

/-- For `0 < α` (`h = 1`) and `K ≠ 0`, `xlim 1` satisfies the limiting period-`1` equation
for `logisticMap K` if and only if `xlim 1 = 0` or `xlim 1 = 1 - 1 / K`. -/
theorem isAsympPeriodCycleEq_logisticMap_one_iff {α K : ℝ} (hα0 : 0 < α)
    (hK : K ≠ 0) (xlim : ℕ → ℝ) :
    IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α 1) 1 xlim ↔
      xlim 1 = 0 ∨ xlim 1 = 1 - 1 / K := by
  rw [isAsympPeriodCycleEq_iff]
  have hvac : (∀ m : ℕ, 0 < m → m < 1 →
      xlim (m + 1) - xlim m =
        caputoS α 1 1 * gZero (logisticMap K) 1 α (xlim m) +
          (∑ j ∈ Finset.Ico 1 m, caputoS α 1 (j + 1) * gZero (logisticMap K) 1 α (xlim (m - j))) +
          (∑ j ∈ Finset.Ico m 1,
            caputoS α 1 (j + 1) * gZero (logisticMap K) 1 α (xlim (m + 1 - j)))) ↔ True :=
    iff_true_intro fun m hm0 hm1 ↦ by omega
  rw [hvac, true_and]
  simp only [Finset.Icc_self, Finset.sum_singleton, gZero_apply, Real.one_rpow,
    one_mul, logisticMap_apply]
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  rw [div_eq_zero_iff, or_iff_left hG_ne]
  have hfac : xlim 1 - K * xlim 1 * (1 - xlim 1) = K * (xlim 1 * (xlim 1 - (1 - 1 / K))) := by
    field_simp [hK]
    ring
  rw [hfac, mul_eq_zero, or_iff_right hK, mul_eq_zero, sub_eq_zero]

/-- At `K = 2` (`0 < α`, `h = 1`), the nontrivial period-`1` fixed point of the fractional
logistic map is `xlim 1 = 1 / 2`. -/
theorem isAsympPeriodCycleEq_logisticMap_one_at_two {α : ℝ} (hα0 : 0 < α)
    (xlim : ℕ → ℝ) (hx0 : xlim 1 ≠ 0) :
    IsAsympPeriodCycleEq (gZero (logisticMap 2) 1 α) (caputoS α 1) 1 xlim ↔ xlim 1 = 1 / 2 := by
  rw [isAsympPeriodCycleEq_logisticMap_one_iff hα0 (by norm_num : (2 : ℝ) ≠ 0) xlim,
    or_iff_right hx0]
  norm_num

/-! ### Exact period-2 Caputo cycle coefficients -/

private lemma ringChoose_one_sub_succ {α : ℝ} (hα0 : 0 < α) (m : ℕ) :
    Ring.choose (1 - α) (m + 1) =
      (-1 : ℝ) ^ m * (1 - α) *
        (Real.Gamma ((m : ℝ) + α) / (Real.Gamma α * Real.Gamma ((m : ℝ) + 2))) := by
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  induction m with
  | zero =>
    rw [Ring.choose_one_right, pow_zero, one_mul, Nat.cast_zero, zero_add, zero_add]
    have h2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [h2, mul_one, div_self hG_ne, mul_one]
  | succ m ih =>
    have hstep_choose : Ring.choose (1 - α) (m + 2) =
        (-((m : ℝ) + α) / ((m : ℝ) + 2)) * Ring.choose (1 - α) (m + 1) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 - α) (m + 2)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (1 - α) (m + 1)
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, h2] at h1
      simp only [nsmul_eq_mul, pow_one, pow_zero, mul_one, Nat.cast_add, Nat.cast_one] at h1
      have hm_fac : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hm_fac] at h1
      have hfac : ((m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hm2]
      exact mul_left_cancel₀ hfac (by linear_combination -h1)
    have hstep_Gamma :
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α) / (Real.Gamma α * Real.Gamma (((m + 1 : ℕ) : ℝ) + 2)) =
          (((m : ℝ) + α) / ((m : ℝ) + 2)) *
            (Real.Gamma ((m : ℝ) + α) / (Real.Gamma α * Real.Gamma ((m : ℝ) + 2))) := by
      have hm1 : (m : ℝ) + α ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + α = ((m : ℝ) + α) + 1 by push_cast; ring]
      rw [show ((m + 1 : ℕ) : ℝ) + 2 = ((m : ℝ) + 2) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one hm1, Real.Gamma_add_one hm2]
      field_simp [hG_ne, hm2]
    rw [hstep_choose, ih, hstep_Gamma, pow_succ]
    ring

private lemma caputoKernel_sub_succ_eq {α : ℝ} (hα0 : 0 < α) (n : ℕ) :
    caputoKernel α (n : ℤ) - caputoKernel α ((n + 1 : ℕ) : ℤ) =
      -Real.Gamma α * (-1 : ℝ) ^ n * Ring.choose (1 - α) n := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, caputoKernel_nonpos α le_rfl, zero_add, Nat.cast_one, caputoKernel_one,
      pow_zero, Ring.choose_zero_right]
    ring
  | succ m =>
    rw [caputoKernel_nat_succ, caputoKernel_nat_succ, ringChoose_one_sub_succ hα0 m]
    have hm_a : (m : ℝ) + α ≠ 0 := by positivity
    have hm_1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hG_a : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have hG_m1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show ((m + 1 : ℕ) : ℝ) + α = ((m : ℝ) + α) + 1 by push_cast; ring]
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring]
    rw [show (m : ℝ) + 2 = ((m : ℝ) + 1) + 1 by ring]
    rw [Real.Gamma_add_one hm_a, Real.Gamma_add_one hm_1]
    field_simp [hG_a, hG_m1, hm_1]
    have hsq : (-1 : ℝ) ^ (m * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    rw [pow_succ]
    ring_nf
    rw [hsq]
    ring

private lemma tsum_ringChoose_one_sub_two_mul {α : ℝ} (hα1 : α < 1)
    {t : ℕ} (ht : t < 2) :
    ∑' k : ℕ, Ring.choose (1 - α) (t + k * 2) = (2 : ℝ) ^ (-α) := by
  have h1α : 0 < 1 - α := by linarith
  have hhs := (Real.hasSum_ringChoose_add_mul_of_pos h1α (s := 2) (t := t)
    (by norm_num) ht).tsum_eq
  rw [hhs]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ))
  have hω : ω = -1 := by
    dsimp only [ω]
    rw [show 2 * Real.pi * Complex.I / (2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  change ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
    ω ^ (-((j : ℤ) * (t : ℤ))) * (1 + ω ^ j) ^ ((1 - α : ℝ) : ℂ)).re = (2 : ℝ) ^ (-α)
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one]
  have hterm0 : ω ^ (-((0 : ℤ) * (t : ℤ))) * (1 + ω ^ 0) ^ ((1 - α : ℝ) : ℂ) =
      (((2 : ℝ) ^ (1 - α) : ℝ) : ℂ) := by
    simp only [zero_mul, neg_zero, zpow_zero, pow_zero, one_mul]
    rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm1 : ω ^ (-((1 : ℤ) * (t : ℤ))) * (1 + ω ^ 1) ^ ((1 - α : ℝ) : ℂ) = 0 := by
    have hbase : (1 : ℂ) + ω ^ 1 = 0 := by
      rw [pow_one, hω]
      ring
    rw [hbase, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr h1α.ne'), mul_zero]
  rw [hterm0, hterm1, add_zero]
  have hre : ((2 : ℂ)⁻¹ * (((2 : ℝ) ^ (1 - α) : ℝ) : ℂ)).re = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 - α) := by
    rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hre, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Exact period-`2` Caputo cycle coefficient `S_{1,2} = -\Gamma(\alpha) 2^{-\alpha}`
for `0 < \alpha < 1`. -/
theorem caputoS_two_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    caputoS α 2 1 = -(Real.Gamma α * (2 : ℝ) ^ (-α)) := by
  rw [caputoS_def]
  have hterm : ∀ k : ℕ,
      caputoKernel α ((2 * k + 1 - 1 : ℕ) : ℤ) - caputoKernel α ((2 * k + 1 : ℕ) : ℤ) =
        -(Real.Gamma α) * Ring.choose (1 - α) (0 + k * 2) := by
    intro k
    have hi : 2 * k + 1 - 1 = 0 + k * 2 := by omega
    have hi1 : 2 * k + 1 = (0 + k * 2) + 1 := by omega
    rw [hi, hi1, caputoKernel_sub_succ_eq hα0 (0 + k * 2)]
    have hpow : (-1 : ℝ) ^ (0 + k * 2) = 1 := by
      rw [zero_add, mul_comm, pow_mul]
      norm_num
    rw [hpow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_ringChoose_one_sub_two_mul hα1 (by norm_num : 0 < 2)]
  ring

/-- Exact period-`2` Caputo cycle coefficient `S_{2,2} = \Gamma(\alpha) 2^{-\alpha}`
for `0 < \alpha < 1`. -/
theorem caputoS_two_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    caputoS α 2 2 = Real.Gamma α * (2 : ℝ) ^ (-α) := by
  rw [caputoS_def]
  have hterm : ∀ k : ℕ,
      caputoKernel α ((2 * k + 2 - 1 : ℕ) : ℤ) - caputoKernel α ((2 * k + 2 : ℕ) : ℤ) =
        Real.Gamma α * Ring.choose (1 - α) (1 + k * 2) := by
    intro k
    have hi : 2 * k + 2 - 1 = 1 + k * 2 := by omega
    have hi1 : 2 * k + 2 = (1 + k * 2) + 1 := by omega
    rw [hi, hi1, caputoKernel_sub_succ_eq hα0 (1 + k * 2)]
    have hpow : (-1 : ℝ) ^ (1 + k * 2) = -1 := by
      rw [pow_add, pow_one, mul_comm k 2, pow_mul]
      norm_num
    rw [hpow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_ringChoose_one_sub_two_mul hα1 (by norm_num : 1 < 2)]

/-! ### Period-1 to period-2 bifurcation threshold and explicit branches -/

/-- Closed-form period-`1` to period-`2` bifurcation threshold `K_\alpha(1) = 1 + 2^\alpha`
for the fractional difference logistic map (`h = 1`). -/
noncomputable def logisticBifurcationK1 (α : ℝ) : ℝ := 1 + (2 : ℝ) ^ α

theorem logisticBifurcationK1_def (α : ℝ) : logisticBifurcationK1 α = 1 + (2 : ℝ) ^ α := by rfl

/-- Upper period-`2` limiting branch `x_{\lim,1}` for `K > 1 + 2^\alpha`. -/
noncomputable def periodTwoBranchPlus (α K : ℝ) : ℝ :=
  (K - 1 + (2 : ℝ) ^ α + Real.sqrt ((K - 1 + (2 : ℝ) ^ α) * (K - 1 - (2 : ℝ) ^ α))) / (2 * K)

theorem periodTwoBranchPlus_def (α K : ℝ) :
    periodTwoBranchPlus α K =
      (K - 1 + (2 : ℝ) ^ α + Real.sqrt ((K - 1 + (2 : ℝ) ^ α) * (K - 1 - (2 : ℝ) ^ α))) /
        (2 * K) := by rfl

/-- Lower period-`2` limiting branch `x_{\lim,2}` for `K > 1 + 2^\alpha`. -/
noncomputable def periodTwoBranchMinus (α K : ℝ) : ℝ :=
  (K - 1 + (2 : ℝ) ^ α - Real.sqrt ((K - 1 + (2 : ℝ) ^ α) * (K - 1 - (2 : ℝ) ^ α))) / (2 * K)

theorem periodTwoBranchMinus_def (α K : ℝ) :
    periodTwoBranchMinus α K =
      (K - 1 + (2 : ℝ) ^ α - Real.sqrt ((K - 1 + (2 : ℝ) ^ α) * (K - 1 - (2 : ℝ) ^ α))) /
        (2 * K) := by rfl

private lemma periodTwo_cycleEq_iff {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (xlim : ℕ → ℝ) :
    IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α 2) 2 xlim ↔
      xlim 2 - xlim 1 = (2 : ℝ) ^ (-α) * (logisticMap K (xlim 2) - logisticMap K (xlim 1)) ∧
        logisticMap K (xlim 1) + logisticMap K (xlim 2) = 0 := by
  rw [isAsympPeriodCycleEq_iff]
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hm1 :
      (∀ m : ℕ, 0 < m → m < 2 →
        xlim (m + 1) - xlim m =
          caputoS α 2 1 * gZero (logisticMap K) 1 α (xlim m) +
            (∑ j ∈ Finset.Ico 1 m,
              caputoS α 2 (j + 1) * gZero (logisticMap K) 1 α (xlim (m - j))) +
            (∑ j ∈ Finset.Ico m 2,
              caputoS α 2 (j + 1) * gZero (logisticMap K) 1 α (xlim (m + 2 - j)))) ↔
        xlim 2 - xlim 1 =
          (2 : ℝ) ^ (-α) * (logisticMap K (xlim 2) - logisticMap K (xlim 1)) := by
    constructor
    · intro h
      have h1 := h 1 (by omega) (by omega)
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at h1
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, caputoS_two_one hα0 hα1, caputoS_two_two hα0 hα1,
        gZero_apply, gZero_apply, Real.one_rpow, one_mul, one_mul] at h1
      rw [h1]
      field_simp [hG_ne]
      ring
    · intro h m hm0 hm2
      have hm_eq : m = 1 := by omega
      subst hm_eq
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, caputoS_two_one hα0 hα1, caputoS_two_two hα0 hα1,
        gZero_apply, gZero_apply, Real.one_rpow, one_mul, one_mul, h]
      field_simp [hG_ne]
      ring
  have hIcc : Finset.Icc 1 2 = insert 1 {2} := by decide
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 2, gZero (logisticMap K) 1 α (xlim j) = 0) ↔
        logisticMap K (xlim 1) + logisticMap K (xlim 2) = 0 := by
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton, gZero_apply, gZero_apply,
      Real.one_rpow, one_mul, one_mul]
    constructor
    · intro h
      field_simp [hG_ne] at h
      simpa using h
    · intro h
      field_simp [hG_ne]
      simpa using h
  exact and_congr hm1 hsum2

/-- For `0 < α < 1` and `K > 1 + 2^\alpha`, the explicit quadratic branches
`periodTwoBranchPlus α K` and `periodTwoBranchMinus α K` form a nontrivial period-`2`
limiting cycle solution. -/
theorem periodTwoBranches_satisfy_cycleEq {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : logisticBifurcationK1 α < K) :
    let xlim : ℕ → ℝ := fun j ↦
      if j = 1 then periodTwoBranchPlus α K else periodTwoBranchMinus α K
    xlim 1 ≠ xlim 2 ∧
      IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α 2) 2 xlim := by
  dsimp only
  let p2 : ℝ := (2 : ℝ) ^ α
  have hp2_gt : 1 < p2 := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα0
  have hK_gt : 1 + p2 < K := by simpa [logisticBifurcationK1_def, p2] using hK
  have hK_pos : 0 < K := by linarith
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hA_pos : 0 < K - 1 + p2 := by linarith
  have hB_pos : 0 < K - 1 - p2 := by linarith
  have hD_pos : 0 < (K - 1 + p2) * (K - 1 - p2) := mul_pos hA_pos hB_pos
  let r : ℝ := Real.sqrt ((K - 1 + p2) * (K - 1 - p2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
  have hr_sq : r ^ 2 = (K - 1 + p2) * (K - 1 - p2) := Real.sq_sqrt hD_pos.le
  have hx1 : (if (1 : ℕ) = 1 then periodTwoBranchPlus α K else periodTwoBranchMinus α K) =
      (K - 1 + p2 + r) / (2 * K) := by
    simp [periodTwoBranchPlus_def, p2, r]
  have hx2 : (if (2 : ℕ) = 1 then periodTwoBranchPlus α K else periodTwoBranchMinus α K) =
      (K - 1 + p2 - r) / (2 * K) := by
    simp [periodTwoBranchMinus_def, p2, r]
  constructor
  · rw [hx1, hx2]
    intro heq
    have hdiff : ((K - 1 + p2 + r) / (2 * K)) - ((K - 1 + p2 - r) / (2 * K)) = 0 :=
      sub_eq_zero.mpr heq
    have hr0 : r / K = 0 := by
      have : ((K - 1 + p2 + r) / (2 * K)) - ((K - 1 + p2 - r) / (2 * K)) = r / K := by
        field_simp [hK_ne]
        ring
      linarith
    exact (div_pos hr_pos hK_pos).ne' hr0
  · rw [periodTwo_cycleEq_iff hα0 hα1, hx1, hx2]
    set x₁ : ℝ := (K - 1 + p2 + r) / (2 * K)
    set x₂ : ℝ := (K - 1 + p2 - r) / (2 * K)
    have hsum_x : x₁ + x₂ = (K - 1 + p2) / K := by
      dsimp only [x₁, x₂]
      field_simp [hK_ne]
      ring
    have hprod_x : x₁ * x₂ = p2 * (K - 1 + p2) / (2 * K ^ 2) := by
      dsimp only [x₁, x₂]
      have hnum : (K - 1 + p2 + r) * (K - 1 + p2 - r) = 2 * p2 * (K - 1 + p2) := by
        linear_combination -hr_sq
      calc
        ((K - 1 + p2 + r) / (2 * K)) * ((K - 1 + p2 - r) / (2 * K))
            = ((K - 1 + p2 + r) * (K - 1 + p2 - r)) / (4 * K ^ 2) := by ring
        _ = (2 * p2 * (K - 1 + p2)) / (4 * K ^ 2) := by rw [hnum]
        _ = p2 * (K - 1 + p2) / (2 * K ^ 2) := by ring
    have hlin_sum : logisticMap K x₁ + logisticMap K x₂ = 0 := by
      simp only [logisticMap_apply]
      have hpoly : (x₁ - K * x₁ * (1 - x₁)) + (x₂ - K * x₂ * (1 - x₂)) =
          (1 - K) * (x₁ + x₂) + K * ((x₁ + x₂) ^ 2 - 2 * (x₁ * x₂)) := by ring
      rw [hpoly, hsum_x, hprod_x]
      field_simp [hK_ne]
      ring
    have hlin_diff : x₂ - x₁ = (2 : ℝ) ^ (-α) * (logisticMap K x₂ - logisticMap K x₁) := by
      simp only [logisticMap_apply]
      have hfac : (x₂ - K * x₂ * (1 - x₂)) - (x₁ - K * x₁ * (1 - x₁)) =
          (x₂ - x₁) * (1 - K + K * (x₁ + x₂)) := by ring
      have hcoeff : 1 - K + K * (x₁ + x₂) = p2 := by
        rw [hsum_x]
        field_simp [hK_ne]
        ring
      have hpow_inv : (2 : ℝ) ^ (-α) * p2 = 1 := by
        dsimp only [p2]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      rw [hfac, hcoeff]
      calc
        x₂ - x₁ = 1 * (x₂ - x₁) := by ring
        _ = ((2 : ℝ) ^ (-α) * p2) * (x₂ - x₁) := by rw [hpow_inv]
        _ = (2 : ℝ) ^ (-α) * ((x₂ - x₁) * p2) := by ring
    exact ⟨hlin_diff, hlin_sum⟩

/-- For `0 < α < 1` and `K > 0`, a nontrivial period-`2` limiting cycle (`xlim 1 ≠ xlim 2`)
exists for the fractional difference logistic map (`h = 1`) if and only if
`K > 1 + 2^\alpha`. -/
theorem exists_nontrivial_periodTwo_logisticMap_iff {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK0 : 0 < K) :
    (∃ xlim : ℕ → ℝ, xlim 1 ≠ xlim 2 ∧
      IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α 2) 2 xlim) ↔
      logisticBifurcationK1 α < K := by
  constructor
  · rintro ⟨xlim, hne, hcyc⟩
    rw [periodTwo_cycleEq_iff hα0 hα1] at hcyc
    let p2 : ℝ := (2 : ℝ) ^ α
    have hp2_gt : 1 < p2 := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα0
    have hpow_inv : p2 * (2 : ℝ) ^ (-α) = 1 := by
      dsimp only [p2]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    set x₁ : ℝ := xlim 1
    set x₂ : ℝ := xlim 2
    have hdiff_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hdiff_eq : p2 * (x₂ - x₁) = (x₂ - x₁) * (1 - K + K * (x₁ + x₂)) := by
      have h1 := congrArg (fun z ↦ p2 * z) hcyc.1
      rw [← mul_assoc, hpow_inv, one_mul] at h1
      simp only [logisticMap_apply] at h1
      have hfac : (x₂ - K * x₂ * (1 - x₂)) - (x₁ - K * x₁ * (1 - x₁)) =
          (x₂ - x₁) * (1 - K + K * (x₁ + x₂)) := by ring
      linarith
    have hsum_coeff : K * (x₁ + x₂) = K - 1 + p2 := by
      have hcancel : p2 = 1 - K + K * (x₁ + x₂) := mul_left_cancel₀ hdiff_ne (by linarith)
      linarith
    have hsum0 : (1 - K) * (x₁ + x₂) + K * (x₁ ^ 2 + x₂ ^ 2) = 0 := by
      have h2 := hcyc.2
      simp only [logisticMap_apply] at h2
      linarith
    have hsq_id : K ^ 2 * (x₁ - x₂) ^ 2 = (K - 1 + p2) * (K - 1 - p2) := by
      have hpoly : K ^ 2 * (x₁ - x₂) ^ 2 =
          2 * K * ((1 - K) * (x₁ + x₂) + K * (x₁ ^ 2 + x₂ ^ 2)) +
            2 * (K - 1) * (K * (x₁ + x₂)) - (K * (x₁ + x₂)) ^ 2 := by ring
      rw [hpoly, hsum0, hsum_coeff]
      ring
    have hK_ne : K ≠ 0 := hK0.ne'
    have hsub12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdisc_pos : 0 < (K - 1 + p2) * (K - 1 - p2) := by
      rw [← hsq_id]
      exact mul_pos (sq_pos_of_ne_zero hK_ne) (sq_pos_of_ne_zero hsub12)
    have hA_pos : 0 < K - 1 + p2 := by linarith
    have hB_pos : 0 < K - 1 - p2 := pos_of_mul_pos_right hdisc_pos hA_pos.le
    rw [logisticBifurcationK1_def]
    dsimp only [p2] at hB_pos
    linarith
  · intro hK
    exact ⟨fun j ↦ if j = 1 then periodTwoBranchPlus α K else periodTwoBranchMinus α K,
      periodTwoBranches_satisfy_cycleEq hα0 hα1 hK⟩

/-- Specialization of the period-`1` to period-`2` bifurcation point at `α = 1 / 2`:
`K_{1/2}(1) = 1 + \sqrt{2}`. -/
theorem logisticBifurcationK1_half : logisticBifurcationK1 (1 / 2) = 1 + Real.sqrt 2 := by
  rw [logisticBifurcationK1_def, ← Real.sqrt_eq_rpow]

/-- Numerical bounds `2.4142135 < K_{1/2}(1) < 2.4142137` enclosing `1 + √2 ≈ 2.4142136`. -/
theorem logisticBifurcationK1_half_bounds :
    2.4142135 < logisticBifurcationK1 (1 / 2) ∧ logisticBifurcationK1 (1 / 2) < 2.4142137 := by
  rw [logisticBifurcationK1_half]
  have hlo : (1.4142135 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < (1.4142137 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Classical limit `K_1(1) = 3` at `α = 1`. -/
theorem logisticBifurcationK1_one : logisticBifurcationK1 1 = 3 := by
  rw [logisticBifurcationK1_def, Real.rpow_one]
  norm_num

/-! ### Classical `α = 1` cycle coefficients, period-2 classification, and `[0, 1]` bounds -/

/-- Exact Caputo cycle coefficients at classical order `α = 1` (`l ≥ 1`, `p ≥ 1`):
`S_{1,l}(1) = -1` and `S_{p,l}(1) = 0` for `p ≥ 2`. -/
theorem caputoS_one {l p : ℕ} (hl : 1 ≤ l) (hp : 1 ≤ p) :
    caputoS 1 l p = if p = 1 then -1 else 0 := by
  rw [caputoS_def]
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte]
    have hsingle :
        (∑' k : ℕ,
          (caputoKernel 1 ((l * k + 1 - 1 : ℕ) : ℤ) -
            caputoKernel 1 ((l * k + 1 : ℕ) : ℤ))) =
          caputoKernel 1 ((l * 0 + 1 - 1 : ℕ) : ℤ) -
            caputoKernel 1 ((l * 0 + 1 : ℕ) : ℤ) := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      rw [caputoKernel_one_nat (l * k + 1 - 1), caputoKernel_one_nat (l * k + 1)]
      have hl0 : l ≠ 0 := by omega
      simp [hl0, hk]
    rw [hsingle, mul_zero, zero_add, Nat.sub_self, Nat.cast_zero,
      caputoKernel_nonpos 1 le_rfl, zero_sub, Nat.cast_one, caputoKernel_one, Real.Gamma_one]
  · simp only [hp1, ↓reduceIte]
    have hzero :
        ∀ k : ℕ,
          caputoKernel 1 ((l * k + p - 1 : ℕ) : ℤ) -
            caputoKernel 1 ((l * k + p : ℕ) : ℤ) = 0 := by
      intro k
      have h1 : l * k + p - 1 ≠ 0 := by omega
      have hp0 : p ≠ 0 := by omega
      rw [caputoKernel_one_nat (l * k + p - 1), caputoKernel_one_nat (l * k + p)]
      simp [h1, hp0]
    simp_rw [hzero]
    simp

private lemma periodTwo_cycleEq_one_iff (K : ℝ) (xlim : ℕ → ℝ) :
    IsAsympPeriodCycleEq (gZero (logisticMap K) 1 1) (caputoS 1 2) 2 xlim ↔
      xlim 2 = K * xlim 1 * (1 - xlim 1) ∧ xlim 1 = K * xlim 2 * (1 - xlim 2) := by
  rw [isAsympPeriodCycleEq_iff]
  have hs1 : caputoS 1 2 1 = -1 := by simpa using caputoS_one (l := 2) (p := 1) (by omega) le_rfl
  have hs2 : caputoS 1 2 2 = 0 := by simpa using caputoS_one (l := 2) (p := 2) (by omega) (by omega)
  have hm1 :
      (∀ m : ℕ, 0 < m → m < 2 →
        xlim (m + 1) - xlim m =
          caputoS 1 2 1 * gZero (logisticMap K) 1 1 (xlim m) +
            (∑ j ∈ Finset.Ico 1 m,
              caputoS 1 2 (j + 1) * gZero (logisticMap K) 1 1 (xlim (m - j))) +
            (∑ j ∈ Finset.Ico m 2,
              caputoS 1 2 (j + 1) * gZero (logisticMap K) 1 1 (xlim (m + 2 - j)))) ↔
        xlim 2 = K * xlim 1 * (1 - xlim 1) := by
    have hIco : Finset.Ico 1 2 = {1} := by decide
    constructor
    · intro h
      have h1 := h 1 (by omega) (by omega)
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at h1
      rw [hIco, Finset.sum_singleton, hs1, hs2, gZero_apply, Real.one_rpow, Real.Gamma_one,
        logisticMap_apply] at h1
      linarith
    · intro h m hm0 hm2
      have hm_eq : m = 1 := by omega
      subst hm_eq
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [hIco, Finset.sum_singleton, hs1, hs2, gZero_apply, Real.one_rpow, Real.Gamma_one,
        logisticMap_apply]
      linarith
  have hIcc : Finset.Icc 1 2 = insert 1 {2} := by decide
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 2, gZero (logisticMap K) 1 1 (xlim j) = 0) ↔
        (xlim 1 - K * xlim 1 * (1 - xlim 1)) + (xlim 2 - K * xlim 2 * (1 - xlim 2)) = 0 := by
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton, gZero_apply, gZero_apply,
      Real.one_rpow, Real.Gamma_one, logisticMap_apply, logisticMap_apply]
    simp only [one_mul, div_one]
  rw [hm1, hsum2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

/-- For `K > 0` at classical order `α = 1`, a nontrivial period-`2` limiting cycle
(`xlim 1 ≠ xlim 2`) exists for `logisticMap K` if and only if `K > K_1(1) = 3`. -/
theorem exists_nontrivial_periodTwo_logisticMap_one_iff {K : ℝ} (hK0 : 0 < K) :
    (∃ xlim : ℕ → ℝ, xlim 1 ≠ xlim 2 ∧
      IsAsympPeriodCycleEq (gZero (logisticMap K) 1 1) (caputoS 1 2) 2 xlim) ↔
      logisticBifurcationK1 1 < K := by
  constructor
  · rintro ⟨xlim, hne, hcyc⟩
    rw [periodTwo_cycleEq_one_iff] at hcyc
    set x₁ : ℝ := xlim 1
    set x₂ : ℝ := xlim 2
    have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_eq : x₁ - x₂ = (x₁ - x₂) * (-K * (1 - (x₁ + x₂))) := by
      have : x₁ - x₂ = K * x₂ * (1 - x₂) - K * x₁ * (1 - x₁) := by linarith [hcyc.1, hcyc.2]
      linarith [show K * x₂ * (1 - x₂) - K * x₁ * (1 - x₁) =
        (x₁ - x₂) * (-K * (1 - (x₁ + x₂))) by ring]
    have hsum_coeff : K * (x₁ + x₂) = K + 1 := by
      have h1 : 1 = -K * (1 - (x₁ + x₂)) := mul_left_cancel₀ hdiff_ne (by linarith)
      linarith
    have hsum_eq : (K - 1) * (x₁ + x₂) - K * (x₁ ^ 2 + x₂ ^ 2) = 0 := by
      linarith [hcyc.1, hcyc.2,
        show K * x₁ * (1 - x₁) + K * x₂ * (1 - x₂) - (x₁ + x₂) =
          (K - 1) * (x₁ + x₂) - K * (x₁ ^ 2 + x₂ ^ 2) by ring]
    have hsq_id : K ^ 2 * (x₁ - x₂) ^ 2 = (K + 1) * (K - 3) := by
      have hpoly : K ^ 2 * (x₁ - x₂) ^ 2 =
          -2 * K * ((K - 1) * (x₁ + x₂) - K * (x₁ ^ 2 + x₂ ^ 2)) +
            2 * (K - 1) * (K * (x₁ + x₂)) - (K * (x₁ + x₂)) ^ 2 := by ring
      rw [hpoly, hsum_eq, hsum_coeff]
      ring
    have hdisc_pos : 0 < (K + 1) * (K - 3) := by
      rw [← hsq_id]
      exact mul_pos (sq_pos_of_ne_zero hK0.ne') (sq_pos_of_ne_zero hdiff_ne)
    have hKm3 : 0 < K - 3 := pos_of_mul_pos_right hdisc_pos (by linarith)
    rw [logisticBifurcationK1_one]
    linarith
  · intro hK
    rw [logisticBifurcationK1_one] at hK
    let r : ℝ := Real.sqrt ((K - 1 + (2 : ℝ) ^ (1 : ℝ)) * (K - 1 - (2 : ℝ) ^ (1 : ℝ)))
    have hr_pos : 0 < r := by
      dsimp only [r]
      rw [Real.rpow_one]
      exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    have hr_sq : r ^ 2 = (K + 1) * (K - 3) := by
      dsimp only [r]
      rw [Real.rpow_one, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
      ring
    let xlim : ℕ → ℝ := fun j ↦
      if j = 1 then periodTwoBranchPlus 1 K else periodTwoBranchMinus 1 K
    have hx1 : xlim 1 = (K + 1 + r) / (2 * K) := by
      dsimp only [xlim, r]
      simp only [↓reduceIte, periodTwoBranchPlus_def, Real.rpow_one]
      ring
    have hx2 : xlim 2 = (K + 1 - r) / (2 * K) := by
      dsimp only [xlim, r]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, periodTwoBranchMinus_def, Real.rpow_one]
      ring
    refine ⟨xlim, ?_, ?_⟩
    · rw [hx1, hx2]
      intro heq
      have hK_ne : K ≠ 0 := by linarith
      have : r / K = 0 := by
        have hsub : (K + 1 + r) / (2 * K) - (K + 1 - r) / (2 * K) = r / K := by
          field_simp [hK_ne]
          ring
        linarith
      exact (div_pos hr_pos (by linarith)).ne' this
    · rw [periodTwo_cycleEq_one_iff, hx1, hx2]
      have hK_ne : K ≠ 0 := by linarith
      constructor
      · field_simp [hK_ne]
        linear_combination hr_sq
      · field_simp [hK_ne]
        linear_combination hr_sq

/-- For `0 < α ≤ 1` and `K > 1 + 2^\alpha`, `periodTwoBranchMinus α K` lies strictly in
`(0, 1)`. -/
theorem periodTwoBranchMinus_mem_Ioo {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK : logisticBifurcationK1 α < K) :
    periodTwoBranchMinus α K ∈ Set.Ioo 0 1 := by
  let p2 : ℝ := (2 : ℝ) ^ α
  have hp2_gt : 1 < p2 := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα0
  have hp2_le : p2 ≤ 2 := by
    simpa [p2] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hK_gt : 1 + p2 < K := by simpa [logisticBifurcationK1_def, p2] using hK
  have hK_pos : 0 < K := by linarith
  have hA_pos : 0 < K - 1 + p2 := by linarith
  have hB_pos : 0 < K - 1 - p2 := by linarith
  let r : ℝ := Real.sqrt ((K - 1 + p2) * (K - 1 - p2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
  have hr_sq : r ^ 2 = (K - 1 + p2) * (K - 1 - p2) := Real.sq_sqrt (mul_pos hA_pos hB_pos).le
  have h0_lt : r < K - 1 + p2 := by
    have hsq_lt : r ^ 2 < (K - 1 + p2) ^ 2 := by
      have : (K - 1 + p2) ^ 2 - r ^ 2 = 2 * p2 * (K - 1 + p2) := by linear_combination -hr_sq
      nlinarith
    nlinarith
  have hlt_1 : K - 1 + p2 - r < 2 * K := by linarith
  rw [Set.mem_Ioo, periodTwoBranchMinus_def]
  change 0 < (K - 1 + p2 - r) / (2 * K) ∧ (K - 1 + p2 - r) / (2 * K) < 1
  exact ⟨div_pos (sub_pos.mpr h0_lt) (by positivity), (div_lt_one (by positivity)).mpr hlt_1⟩

/-- For `0 < α ≤ 1` and `K > 1 + 2^\alpha`, `periodTwoBranchPlus α K` lies strictly in
`(0, 1)`. -/
theorem periodTwoBranchPlus_mem_Ioo {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK : logisticBifurcationK1 α < K) :
    periodTwoBranchPlus α K ∈ Set.Ioo 0 1 := by
  let p2 : ℝ := (2 : ℝ) ^ α
  have hp2_gt : 1 < p2 := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα0
  have hp2_le : p2 ≤ 2 := by
    simpa [p2] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hK_gt : 1 + p2 < K := by simpa [logisticBifurcationK1_def, p2] using hK
  have hK_pos : 0 < K := by linarith
  have hA_pos : 0 < K - 1 + p2 := by linarith
  have hB_pos : 0 < K - 1 - p2 := by linarith
  let r : ℝ := Real.sqrt ((K - 1 + p2) * (K - 1 - p2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
  have hr_sq : r ^ 2 = (K - 1 + p2) * (K - 1 - p2) := Real.sq_sqrt (mul_pos hA_pos hB_pos).le
  have hC_pos : 0 < K + 1 - p2 := by linarith
  have hr_lt : r < K + 1 - p2 := by
    have hdiff : (K + 1 - p2) ^ 2 - r ^ 2 = 2 * K * (2 - p2) + 2 * p2 * (p2 - 1) := by
      linear_combination -hr_sq
    have hdiff_pos : 0 < 2 * K * (2 - p2) + 2 * p2 * (p2 - 1) := by nlinarith
    nlinarith
  rw [Set.mem_Ioo, periodTwoBranchPlus_def]
  change 0 < (K - 1 + p2 + r) / (2 * K) ∧ (K - 1 + p2 + r) / (2 * K) < 1
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-! ### Attracting cycles, period-doubling cascade, Feigenbaum ratio, and conjecture -/

/-- Successive bifurcation interval ratio
`\delta(n) = (K(n - 1) - K(n - 2)) / (K(n) - K(n - 1))`. -/
noncomputable def feigenbaumRatio (Kseq : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Kseq (n - 1) - Kseq (n - 2)) / (Kseq n - Kseq (n - 1))

theorem feigenbaumRatio_def (Kseq : ℕ → ℝ) (n : ℕ) :
    feigenbaumRatio Kseq n = (Kseq (n - 1) - Kseq (n - 2)) / (Kseq n - Kseq (n - 1)) := by rfl

@[simp]
theorem feigenbaumRatio_apply (Kseq : ℕ → ℝ) (n : ℕ) :
    feigenbaumRatio Kseq n = (Kseq (n - 1) - Kseq (n - 2)) / (Kseq n - Kseq (n - 1)) := by rfl

/-- Existence of an attracting period-`l` limiting cycle in `[0, 1]` for the order-`α` Caputo
fractional difference logistic map (`h = 1`) at parameter `K`: pairwise distinct cycle points
`xlim 1, ..., xlim l ∈ [0, 1]` satisfy `IsAsympPeriodCycleEq` and attract every Caputo trajectory
started in a non-empty open interval `(a, b) ⊆ [0, 1]` along the residue classes `N * l + r`. -/
def HasAttractingLogisticCycle (α K : ℝ) (l : ℕ) : Prop :=
  ∃ xlim : ℕ → ℝ,
    (∀ r ∈ Finset.Icc 1 l, xlim r ∈ Set.Icc 0 1) ∧
    Function.Injective (fun j : Fin l ↦ xlim (j.1 + 1)) ∧
    IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α l) l xlim ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ x₀ ∈ Set.Ioo a b, ∀ r ∈ Finset.Icc 1 l,
        Tendsto (fun N : ℕ ↦
          univAlphaOrbit (logisticMap K) (fun k : ℕ ↦ caputoKernel α (k : ℤ))
            1 α x₀ (N * l + r))
          atTop (𝓝 (xlim r))

theorem hasAttractingLogisticCycle_iff (α K : ℝ) (l : ℕ) :
    HasAttractingLogisticCycle α K l ↔
      ∃ xlim : ℕ → ℝ,
        (∀ r ∈ Finset.Icc 1 l, xlim r ∈ Set.Icc 0 1) ∧
        Function.Injective (fun j : Fin l ↦ xlim (j.1 + 1)) ∧
        IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α l) l xlim ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
          ∀ x₀ ∈ Set.Ioo a b, ∀ r ∈ Finset.Icc 1 l,
            Tendsto (fun N : ℕ ↦
              univAlphaOrbit (logisticMap K) (fun k : ℕ ↦ caputoKernel α (k : ℤ))
                1 α x₀ (N * l + r))
              atTop (𝓝 (xlim r)) := by rfl

/-- Predicate expressing that `Kseq : ℕ → ℝ` is the period-doubling bifurcation cascade for
the order-`α` Caputo fractional difference logistic map (`h = 1`): `Kseq 1 = 1 + 2^\alpha`,
`Kseq` is strictly increasing on `{1, 2, ...}`, no attracting `2^n`-cycle in `[0, 1]` exists
for `0 < K ≤ Kseq n`, and an attracting `2^n`-cycle in `[0, 1]` exists throughout every
post-bifurcation interval `(Kseq n, Kseq (n + 1))` (`n ≥ 1`). -/
def HasPeriodDoublingCascade (α : ℝ) (Kseq : ℕ → ℝ) : Prop :=
  Kseq 1 = logisticBifurcationK1 α ∧
    StrictMonoOn Kseq (Set.Ici 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, 0 < K → K ≤ Kseq n →
      ¬ HasAttractingLogisticCycle α K (2 ^ n)) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, Kseq n < K → K < Kseq (n + 1) →
      HasAttractingLogisticCycle α K (2 ^ n)

theorem hasPeriodDoublingCascade_iff (α : ℝ) (Kseq : ℕ → ℝ) :
    HasPeriodDoublingCascade α Kseq ↔
      Kseq 1 = logisticBifurcationK1 α ∧
        StrictMonoOn Kseq (Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, 0 < K → K ≤ Kseq n →
          ¬ HasAttractingLogisticCycle α K (2 ^ n)) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, Kseq n < K → K < Kseq (n + 1) →
          HasAttractingLogisticCycle α K (2 ^ n) := by rfl

/-- **Uniqueness of the period-doubling cascade**: any two cascades `Kseq₁`, `Kseq₂` for the same
order `α` agree at every bifurcation index `n ≥ 1`. -/
theorem hasPeriodDoublingCascade_unique {α : ℝ} {Kseq₁ Kseq₂ : ℕ → ℝ}
    (h₁ : HasPeriodDoublingCascade α Kseq₁) (h₂ : HasPeriodDoublingCascade α Kseq₂)
    {n : ℕ} (hn : 1 ≤ n) :
    Kseq₁ n = Kseq₂ n := by
  have hle : ∀ {A B : ℕ → ℝ}, HasPeriodDoublingCascade α A → HasPeriodDoublingCascade α B →
      A n ≤ B n := by
    intro A B hA hB
    by_contra hlt
    rw [not_le] at hlt
    have hB_next : B n < B (n + 1) :=
      hB.2.1 (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hB1_pos : 0 < B 1 := by
      rw [hB.1, logisticBifurcationK1_def]
      have hpow : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
      linarith
    have hBn_pos : 0 < B n := by
      rcases eq_or_lt_of_le hn with rfl | h1n
      · exact hB1_pos
      · exact hB1_pos.trans (hB.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) h1n)
    let K : ℝ := (B n + min (B (n + 1)) (A n)) / 2
    have hKB_gt : B n < K := by
      dsimp only [K]
      have : B n < min (B (n + 1)) (A n) := lt_min hB_next hlt
      linarith
    have hKB_lt : K < B (n + 1) := by
      dsimp only [K]
      have : min (B (n + 1)) (A n) ≤ B (n + 1) := min_le_left _ _
      have : B n < min (B (n + 1)) (A n) := lt_min hB_next hlt
      linarith
    have hKA_le : K ≤ A n := by
      dsimp only [K]
      have : min (B (n + 1)) (A n) ≤ A n := min_le_right _ _
      have : B n < min (B (n + 1)) (A n) := lt_min hB_next hlt
      linarith
    have hK_pos : 0 < K := hBn_pos.trans hKB_gt
    exact hA.2.2.1 n hn K hK_pos hKA_le (hB.2.2.2 n hn K hKB_gt hKB_lt)
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- Any two cascades `Kseq₁`, `Kseq₂` for the same order `α` have identical Feigenbaum ratios
for all `n ≥ 3`. -/
theorem feigenbaumRatio_eq_of_cascade {α : ℝ} {Kseq₁ Kseq₂ : ℕ → ℝ}
    (h₁ : HasPeriodDoublingCascade α Kseq₁) (h₂ : HasPeriodDoublingCascade α Kseq₂)
    {n : ℕ} (hn : 3 ≤ n) :
    feigenbaumRatio Kseq₁ n = feigenbaumRatio Kseq₂ n := by
  rw [feigenbaumRatio_apply, feigenbaumRatio_apply,
    hasPeriodDoublingCascade_unique h₁ h₂ (by omega : 1 ≤ n),
    hasPeriodDoublingCascade_unique h₁ h₂ (by omega : 1 ≤ n - 1),
    hasPeriodDoublingCascade_unique h₁ h₂ (by omega : 1 ≤ n - 2)]

/-- Non-vacuity witness for algebraic `2^1`-cycle solutions at `0 < α < 1` and every
`K > 1 + 2^\alpha`: there exists a pairwise-distinct `2^1`-point limiting cycle solution in
`(0, 1)`. -/
theorem exists_nontrivial_periodTwo_in_cascade_interval {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K : ℝ} (hK : logisticBifurcationK1 α < K) :
    ∃ xlim : ℕ → ℝ,
      (∀ r ∈ Finset.Icc 1 (2 ^ 1), xlim r ∈ Set.Ioo 0 1) ∧
      Function.Injective (fun j : Fin (2 ^ 1) ↦ xlim (j.1 + 1)) ∧
      IsAsympPeriodCycleEq (gZero (logisticMap K) 1 α) (caputoS α (2 ^ 1)) (2 ^ 1) xlim := by
  let xlim : ℕ → ℝ := fun j ↦
    if j = 1 then periodTwoBranchPlus α K else periodTwoBranchMinus α K
  obtain ⟨hne, hcyc⟩ := periodTwoBranches_satisfy_cycleEq hα0 hα1 hK
  refine ⟨xlim, ?_, ?_, by simpa using hcyc⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · simpa [xlim] using periodTwoBranchPlus_mem_Ioo hα0 hα1.le hK
    · simpa [xlim] using periodTwoBranchMinus_mem_Ioo hα0 hα1.le hK
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl

/-- Non-vacuity check for the `n = 1` non-existence threshold of `HasPeriodDoublingCascade`:
for every `0 < α ≤ 1` and `0 < K ≤ 1 + 2^\alpha`, no attracting period-`2` logistic cycle
exists. -/
theorem not_hasAttractingLogisticCycle_two_of_le {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK0 : 0 < K) (hK : K ≤ logisticBifurcationK1 α) :
    ¬ HasAttractingLogisticCycle α K (2 ^ 1) := by
  rintro ⟨xlim, _, hinj, hcyc, _⟩
  have hne : xlim 1 ≠ xlim 2 := by
    intro heq
    have h01 : (0 : Fin (2 ^ 1)) = (1 : Fin (2 ^ 1)) := hinj (by simpa using heq)
    exact absurd h01 (by decide)
  rcases lt_or_eq_of_le hα1 with hlt | rfl
  · have hgt : logisticBifurcationK1 α < K :=
      (exists_nontrivial_periodTwo_logisticMap_iff hα0 hlt hK0).mp
        ⟨xlim, hne, by simpa using hcyc⟩
    linarith
  · have hgt : logisticBifurcationK1 1 < K :=
      (exists_nontrivial_periodTwo_logisticMap_one_iff hK0).mp
        ⟨xlim, hne, by simpa using hcyc⟩
    linarith

/-- Non-vacuity witness for the `n = 1` attracting post-bifurcation interval: at `α = 1` and
`K = 16 / 5` (`> K_1(1) = 3`), the open interval `(39 / 50, 41 / 50) ⊆ [0, 1]` converges
asymptotically to the attracting period-`2` cycle `(x_-, x_+)` in `[0, 1]`. -/
theorem hasAttractingLogisticCycle_one_two_witness :
    HasAttractingLogisticCycle 1 (16 / 5 : ℝ) (2 ^ 1) := by
  let K : ℝ := 16 / 5
  have hK_gt : logisticBifurcationK1 1 < K := by
    rw [logisticBifurcationK1_one]
    norm_num [K]
  let r : ℝ := Real.sqrt ((K - 1 + (2 : ℝ) ^ (1 : ℝ)) * (K - 1 - (2 : ℝ) ^ (1 : ℝ)))
  have hr_sq : r ^ 2 = 21 / 25 := by
    dsimp only [r, K]
    rw [Real.rpow_one, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by dsimp only [K]; rw [Real.rpow_one]; norm_num)
  have hr_gt : (9 / 10 : ℝ) < r := by
    nlinarith [sq_nonneg (r - 9 / 10)]
  have hr_lt : r < (23 / 25 : ℝ) := by
    nlinarith [sq_nonneg (r - 23 / 25)]
  let x₁ : ℝ := periodTwoBranchPlus 1 K
  let x₂ : ℝ := periodTwoBranchMinus 1 K
  have hx1_eq : x₁ = (21 / 5 + r) / (32 / 5) := by
    dsimp only [x₁, r, K]
    rw [periodTwoBranchPlus_def, Real.rpow_one]
    norm_num
  have hx2_eq : x₂ = (21 / 5 - r) / (32 / 5) := by
    dsimp only [x₂, r, K]
    rw [periodTwoBranchMinus_def, Real.rpow_one]
    norm_num
  have hx1_lo : (51 / 64 : ℝ) < x₁ := by rw [hx1_eq]; linarith
  have hx1_hi : x₁ < (4 / 5 : ℝ) := by rw [hx1_eq]; linarith
  have hx1_mem : x₁ ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (periodTwoBranchPlus_mem_Ioo zero_lt_one le_rfl hK_gt)
  have hx2_mem : x₂ ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (periodTwoBranchMinus_mem_Ioo zero_lt_one le_rfl hK_gt)
  let xlim : ℕ → ℝ := fun j ↦ if j = 1 then x₂ else x₁
  have hne : x₂ ≠ x₁ := by
    rw [hx1_eq, hx2_eq]
    intro h
    linarith
  let f : ℝ → ℝ := fun u ↦ K * u * (1 - u)
  have hf_x1 : f x₁ = x₂ := by
    have hring : f x₁ - x₂ = (21 / 25 - r ^ 2) * (5 / 64) := by
      dsimp only [f, K]
      rw [hx1_eq, hx2_eq]
      ring
    rw [hr_sq, sub_self, zero_mul] at hring
    linarith
  have hf_x2 : f x₂ = x₁ := by
    have hring : f x₂ - x₁ = (21 / 25 - r ^ 2) * (5 / 64) := by
      dsimp only [f, K]
      rw [hx1_eq, hx2_eq]
      ring
    rw [hr_sq, sub_self, zero_mul] at hring
    linarith
  have hf_lip : ∀ u v : ℝ, |f u - f v| = K * |u - v| * |1 - (u + v)| := by
    intro u v
    have hfac : f u - f v = K * (u - v) * (1 - (u + v)) := by
      dsimp only [f]
      ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num [K] : 0 < K)]
  have hf2_step : ∀ u ∈ Set.Icc (39 / 50 : ℝ) (41 / 50 : ℝ),
      |f (f u) - x₁| ≤ (7 / 10 : ℝ) * |u - x₁| ∧
        f (f u) ∈ Set.Icc (39 / 50 : ℝ) (41 / 50 : ℝ) := by
    intro u hu
    rw [Set.mem_Icc] at hu
    have hfu_lo : (47 / 100 : ℝ) ≤ f u := by
      dsimp only [f, K]
      nlinarith [hu.1, hu.2]
    have hfu_hi : f u ≤ (55 / 100 : ℝ) := by
      dsimp only [f, K]
      nlinarith [hu.1, hu.2]
    have hfx1_lo : (47 / 100 : ℝ) ≤ f x₁ := by
      dsimp only [f, K]
      nlinarith [hx1_lo, hx1_hi]
    have hfx1_hi : f x₁ ≤ (55 / 100 : ℝ) := by
      dsimp only [f, K]
      nlinarith [hx1_lo, hx1_hi]
    have h1_u_abs : |1 - (u + x₁)| ≤ (16 / 25 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have h1_fu_abs : |1 - (f u + f x₁)| ≤ (1 / 10 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hlip1 : |f u - f x₁| ≤ (256 / 125 : ℝ) * |u - x₁| := by
      rw [hf_lip u x₁]
      have hK_eq : K * |u - x₁| * |1 - (u + x₁)| ≤ K * |u - x₁| * (16 / 25) := by
        gcongr
      have hval : K * |u - x₁| * (16 / 25) = (256 / 125 : ℝ) * |u - x₁| := by
        dsimp only [K]; ring
      linarith
    have hlip2 : |f (f u) - x₁| ≤ (7 / 10 : ℝ) * |u - x₁| := by
      have heq : f (f x₁) = x₁ := by rw [hf_x1, hf_x2]
      conv_lhs => rw [← heq, hf_lip (f u) (f x₁)]
      have hstep1 : K * |f u - f x₁| * |1 - (f u + f x₁)| ≤ K * |f u - f x₁| * (1 / 10) := by
        gcongr
      have hstep2 : K * |f u - f x₁| * (1 / 10) = (8 / 25 : ℝ) * |f u - f x₁| := by
        dsimp only [K]; ring
      have hstep3 : (8 / 25 : ℝ) * |f u - f x₁| ≤ (8 / 25) * ((256 / 125) * |u - x₁|) := by
        gcongr
      have hstep4 : (8 / 25 : ℝ) * ((256 / 125) * |u - x₁|) ≤ (7 / 10 : ℝ) * |u - x₁| := by
        have : 0 ≤ |u - x₁| := abs_nonneg _
        nlinarith
      linarith
    have hu_dist : |u - x₁| ≤ (37 / 1600 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hx1_dist : |x₁ - 4 / 5| ≤ (1 / 320 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hff_dist : |f (f u) - 4 / 5| ≤ (1 / 50 : ℝ) := by
      calc
        |f (f u) - 4 / 5| = |(f (f u) - x₁) + (x₁ - 4 / 5)| := by ring_nf
        _ ≤ |f (f u) - x₁| + |x₁ - 4 / 5| := abs_add_le _ _
        _ ≤ (7 / 10) * (37 / 1600) + 1 / 320 := by nlinarith
        _ ≤ 1 / 50 := by norm_num
    rw [abs_le] at hff_dist
    exact ⟨hlip2, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨xlim, ?_, ?_, ?_, 39 / 50, 41 / 50, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · simpa [xlim] using hx2_mem
    · simpa [xlim] using hx1_mem
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  · rw [show (2 ^ 1 : ℕ) = 2 by rfl, periodTwo_cycleEq_one_iff]
    exact ⟨by simpa [xlim] using hf_x2.symm, by simpa [xlim] using hf_x1.symm⟩
  · intro x₀ hx₀ r hr
    rw [Finset.mem_Icc] at hr
    have horb : ∀ n : ℕ,
        univAlphaOrbit (logisticMap K) (fun k : ℕ ↦ caputoKernel 1 (k : ℤ)) 1 1 x₀ n =
          f^[n] x₀ := by
      intro n
      induction n with
      | zero => simp [univAlphaOrbit_zero]
      | succ m ih =>
        rw [univAlphaOrbit_caputo_logisticMap_one, ih, Function.iterate_succ_apply']
    have hiter : ∀ N : ℕ,
        f^[2 * N] x₀ ∈ Set.Icc (39 / 50 : ℝ) (41 / 50 : ℝ) ∧
          |f^[2 * N] x₀ - x₁| ≤ (7 / 10 : ℝ) ^ N * |x₀ - x₁| := by
      intro N
      induction N with
      | zero =>
        rw [Nat.mul_zero, Function.iterate_zero_apply, pow_zero, one_mul]
        exact ⟨Set.Ioo_subset_Icc_self hx₀, le_rfl⟩
      | succ m ih =>
        rw [Nat.mul_succ, add_comm (2 * m) 2, Function.iterate_add_apply,
          show (f^[2]) (f^[2 * m] x₀) = f (f (f^[2 * m] x₀)) by rfl]
        obtain ⟨hstep, hmem⟩ := hf2_step (f^[2 * m] x₀) ih.1
        refine ⟨hmem, hstep.trans ?_⟩
        rw [pow_succ']
        nlinarith [ih.2]
    have hpow_lim : Tendsto (fun N : ℕ ↦ (7 / 10 : ℝ) ^ N * |x₀ - x₁|) atTop (𝓝 0) := by
      have h7 : Tendsto (fun N : ℕ ↦ (7 / 10 : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h7.mul_const |x₀ - x₁|
    have heven_lim : Tendsto (fun N : ℕ ↦ f^[2 * N] x₀) atTop (𝓝 x₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hpow_lim
      rw [Real.norm_eq_abs]
      exact (hiter N).2
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · have hf_cont : Continuous f := by
        dsimp only [f]
        fun_prop
      have hodd_lim : Tendsto (fun N : ℕ ↦ f (f^[2 * N] x₀)) atTop (𝓝 (f x₁)) :=
        (hf_cont.continuousAt).tendsto.comp heven_lim
      rw [hf_x1] at hodd_lim
      refine hodd_lim.congr fun N ↦ ?_
      rw [horb, show N * (2 ^ 1) + 1 = 1 + 2 * N by omega, Function.iterate_add_apply,
        Function.iterate_one]
    · have heven_shift : Tendsto (fun N : ℕ ↦ f^[2 * (N + 1)] x₀) atTop (𝓝 x₁) :=
        heven_lim.comp (tendsto_add_atTop_nat 1)
      refine heven_shift.congr fun N ↦ ?_
      rw [horb, show N * (2 ^ 1) + 2 = 2 * (N + 1) by omega]

/-- Positivity of the Feigenbaum ratio `feigenbaumRatio Kseq n` for `n ≥ 3` along any
period-doubling cascade. -/
theorem feigenbaumRatio_pos_of_cascade {α : ℝ} {Kseq : ℕ → ℝ}
    (hK : HasPeriodDoublingCascade α Kseq) {n : ℕ} (hn : 3 ≤ n) :
    0 < feigenbaumRatio Kseq n := by
  rw [feigenbaumRatio_apply]
  have h1 : Kseq (n - 2) < Kseq (n - 1) :=
    hK.2.1 (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have h2 : Kseq (n - 1) < Kseq n :=
    hK.2.1 (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  exact div_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

/-- **Fractional Difference Logistic Map Feigenbaum Conjecture**: the classical (`α = 1`) logistic
map Feigenbaum constant `δ_F` exists as the limit of `feigenbaumRatio K₁`, and for every
fractional order `0 < α < 1`, the Caputo fractional difference logistic map admits a
period-doubling cascade `Kseq` whose successive interval ratios converge to `δ_F`. -/
def FractionalLogisticFeigenbaumConjecture : Prop :=
  ∃ δ_F : ℝ,
    (∃ K₁ : ℕ → ℝ, HasPeriodDoublingCascade 1 K₁ ∧
      Tendsto (feigenbaumRatio K₁) atTop (𝓝 δ_F)) ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ Kseq : ℕ → ℝ, HasPeriodDoublingCascade α Kseq ∧
        Tendsto (feigenbaumRatio Kseq) atTop (𝓝 δ_F)

theorem fractionalLogisticFeigenbaumConjecture_iff :
    FractionalLogisticFeigenbaumConjecture ↔
      ∃ δ_F : ℝ,
        (∃ K₁ : ℕ → ℝ, HasPeriodDoublingCascade 1 K₁ ∧
          Tendsto (feigenbaumRatio K₁) atTop (𝓝 δ_F)) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          ∃ Kseq : ℕ → ℝ, HasPeriodDoublingCascade α Kseq ∧
            Tendsto (feigenbaumRatio Kseq) atTop (𝓝 δ_F) := by rfl

/-- Because `HasPeriodDoublingCascade α` determines the sequence `Kseq` uniquely on `n ≥ 1`,
`FractionalLogisticFeigenbaumConjecture` is equivalent to asserting cascade existence together
with universal convergence of every cascade to the classical `α = 1` Feigenbaum constant `δ_F`. -/
theorem fractionalLogisticFeigenbaumConjecture_iff_forall :
    FractionalLogisticFeigenbaumConjecture ↔
      ∃ δ_F : ℝ,
        (∃ K₁ : ℕ → ℝ, HasPeriodDoublingCascade 1 K₁) ∧
        (∀ K₁ : ℕ → ℝ, HasPeriodDoublingCascade 1 K₁ →
          Tendsto (feigenbaumRatio K₁) atTop (𝓝 δ_F)) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          (∃ Kseq : ℕ → ℝ, HasPeriodDoublingCascade α Kseq) ∧
          ∀ Kseq : ℕ → ℝ, HasPeriodDoublingCascade α Kseq →
            Tendsto (feigenbaumRatio Kseq) atTop (𝓝 δ_F) := by
  constructor
  · rintro ⟨δ_F, ⟨K₁, hK₁, hlim₁⟩, hfrac⟩
    refine ⟨δ_F, ⟨K₁, hK₁⟩, ?_, ?_⟩
    · intro K₁' hK₁'
      refine hlim₁.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact feigenbaumRatio_eq_of_cascade hK₁ hK₁' hn
    · intro α hα0 hα1
      obtain ⟨Kseq, hKseq, hlim⟩ := hfrac α hα0 hα1
      refine ⟨⟨Kseq, hKseq⟩, fun Kseq' hKseq' ↦ ?_⟩
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact feigenbaumRatio_eq_of_cascade hKseq hKseq' hn
  · rintro ⟨δ_F, ⟨K₁, hK₁⟩, hlim₁, hfrac⟩
    refine ⟨δ_F, ⟨K₁, hK₁, hlim₁ K₁ hK₁⟩, ?_⟩
    intro α hα0 hα1
    obtain ⟨⟨Kseq, hKseq⟩, hlim⟩ := hfrac α hα0 hα1
    exact ⟨Kseq, hKseq, hlim Kseq hKseq⟩

end Papers.arxiv_2209_15462
