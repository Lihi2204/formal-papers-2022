module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camosso Simone, "The half-form
   $\sqrt{dx}$", arXiv:2205.15017 (v1), https://arxiv.org/abs/2205.15017. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# The Corrected Half-Form Integral $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx}$

Formalizes the partition sums, divergence of the unnormalized square-root Riemann sum, leading
asymptotics of Ramanujan's square-root series motivating the normalization $\gamma(n) = 1/\sqrt{n}$,
the corrected integral $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx}$, polynomial evaluations
for $f(x) \in \{1, x, x^2\}$, and interchange/non-interchange results from Sections I, II, IV, V,
and VII of S. Camosso, *The half-form $\sqrt{dx}$* (`arXiv:2205.15017v1`).

## Main declarations

- `Papers.«arxiv-2205.15017».uniformPartitionPoint`, `Papers.«arxiv-2205.15017».uniformStep`:
  uniform $n$-subinterval partition nodes $x_i = a + i\frac{b-a}{n}$ and step size $\frac{b-a}{n}$.
- `Papers.«arxiv-2205.15017».uncorrectedHalfSum`,
  `Papers.«arxiv-2205.15017».tendsto_uncorrectedHalfSum_one_atTop`: unnormalized square-root sum and
  its divergence to $+\infty$ on non-degenerate intervals $[a, b]$ ($a < b$).
- `Papers.«arxiv-2205.15017».tendsto_sum_sqrt_div`,
  `Papers.«arxiv-2205.15017».tendsto_sum_inv_sqrt_div`: leading asymptotic growth
  $\frac{2}{3}n\sqrt{n}$ of $\sum_{k=1}^n \sqrt{k}$ and $2\sqrt{n}$ of
  $\sum_{k=1}^n \frac{1}{\sqrt{k}}$.
- `Papers.«arxiv-2205.15017».gammaFactor`, `Papers.«arxiv-2205.15017».correctedHalfSum`,
  `Papers.«arxiv-2205.15017».HasCorrectedHalfIntegral`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral`: normalization $\gamma(n) = 1/\sqrt{n}$ and the
  corrected half-form integral.
- `Papers.«arxiv-2205.15017».hasCorrectedHalfIntegral_of_continuousOn`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_eq_div_sqrt`: Riemann-sum limit theorem showing
  $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx} = \frac{1}{\sqrt{b-a}} \int_a^b f(x)\,dx$
  for continuous $f$ on $[a, b]$ with $a < b$.
- `Papers.«arxiv-2205.15017».tendsto_uncorrectedHalfSum_id_atTop`,
  `Papers.«arxiv-2205.15017».tendsto_uncorrectedHalfSum_id_atBot`,
  `Papers.«arxiv-2205.15017».tendsto_uncorrectedHalfSum_id_zero`,
  `Papers.«arxiv-2205.15017».errata_uncorrected_id_counterexample`: divergence and
  symmetric-interval convergence analysis for the unnormalized sum of $x\,\sqrt{dx}$.
- `Papers.«arxiv-2205.15017».correctedHalfIntegral_one`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_one_mul_self`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_id`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_sq`,
  `Papers.«arxiv-2205.15017».errata_sq_counterexample`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_one_eq_sqrt_integral`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_ne_sqrt_integral_id`,
  `Papers.«arxiv-2205.15017».correctedHalfIntegral_zero_right`: exact evaluations, square-root
  norm identity, counterexample to the missing factor $a$ in the quadratic formula, and interchange
  identities.

## Source correspondence

* `main.tex` (`arXiv:2205.15017v1`):
  - Eqs. (1)–(3) (`\label{sqrt{dx}1}`, `\label{sqrt{dx}2}`, `\label{sqrt{dx}3}`, lines 76–96):
    `uncorrectedHalfSum`, `uncorrectedHalfSum_one`, `tendsto_uncorrectedHalfSum_one_atTop`.
  - Eqs. (4)–(5) (`\label{Ramanujan1}`, `\label{Ramanujan2}`, lines 104–118):
    `tendsto_sum_sqrt_div`, `tendsto_sum_inv_sqrt_div`.
  - Eqs. (6)–(7) (`\label{solution_sqrt{dx}3}`, lines 120–139): `gammaFactor`, `correctedHalfSum`,
    `correctedHalfIntegral`, `correctedHalfSum_one`, `correctedHalfIntegral_one`.
  - Eqs. (12)–(13) (`\label{solution_problem}`, `\label{solution_problem_2}`, lines 184–200):
    `correctedHalfIntegral_one_mul_self`, `hasCorrectedHalfIntegral_of_continuousOn`,
    `correctedHalfIntegral_eq_div_sqrt`.
  - Eqs. (14)–(16) (`\label{sqrt{dx}2x}`, `\label{sqrt{dx}2xcorr}`, `\label{sqrt{dx}2xcorr3}`,
    lines 206–227): `tendsto_uncorrectedHalfSum_id_atTop`, `tendsto_uncorrectedHalfSum_id_atBot`,
    `tendsto_uncorrectedHalfSum_id_zero`, `errata_uncorrected_id_counterexample`,
    `correctedHalfSum_id_step`, `correctedHalfSum_id`, `correctedHalfIntegral_id`.
  - Eq. (17) (`\label{sqrt{dx}2xquadrato}`, lines 231–238): `correctedHalfSum_sq`,
    `correctedHalfIntegral_sq`, `errata_sq_counterexample`.
  - Eqs. (22)–(23) (`\label{intercange}`, lines 275–286):
    `correctedHalfIntegral_one_eq_sqrt_integral`,
    `correctedHalfIntegral_ne_sqrt_integral_id`, `correctedHalfIntegral_zero_right`.

## Formalization notes

* Following Eq. (14) (`main.tex` line 211, `\label{sqrt{dx}2x}`), it is stated that without the
  $\gamma$-correction $\int_{[a,b]} x\,\sqrt{dx}$ diverges; under the uniform right-endpoint
  partition rule, this diverges to $\pm\infty$ when $a < b$ and $a + b \ne 0$, but converges to
  $0$ when $a + b = 0$ (counterexample at $[a, b] = [-1, 1]$ by
  `errata_uncorrected_id_counterexample`).
* In Eq. (17) (`main.tex` line 234, `\label{sqrt{dx}2xquadrato}`), the middle term of
  $\prescript{}{\gamma}{\int_{[a,b]}} x^2\,\sqrt{dx}$ is written $(b-a)\sqrt{b-a}$, omitting the
  factor $a$; the true limit is $a^2\sqrt{b-a} + a(b-a)\sqrt{b-a} + \frac{1}{3}(b-a)^2\sqrt{b-a}$
  (disproved at $[a, b] = [2, 3]$ by `errata_sq_counterexample`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_15017

/-! ### Uniform Partitions and Uncorrected Square-Root Sums -/

/-- Step size $h = \frac{b - a}{n}$ of a uniform $n$-subinterval partition of $[a, b]$. -/
noncomputable def uniformStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / (n : ℝ)

/-- Definitional unfolding of `uniformStep`. -/
lemma uniformStep_def (a b : ℝ) (n : ℕ) :
    uniformStep a b n = (b - a) / (n : ℝ) := (rfl)

/-- The $i$-th node $x_i = a + i \frac{b - a}{n}$ of a uniform $n$-subinterval partition of
$[a, b]$. -/
noncomputable def uniformPartitionPoint (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * uniformStep a b n

/-- Definitional unfolding of `uniformPartitionPoint`. -/
lemma uniformPartitionPoint_def (a b : ℝ) (n i : ℕ) :
    uniformPartitionPoint a b n i = a + (i : ℝ) * uniformStep a b n := (rfl)

@[simp]
theorem uniformPartitionPoint_zero (a b : ℝ) (n : ℕ) :
    uniformPartitionPoint a b n 0 = a := by
  simp [uniformPartitionPoint_def]

@[simp]
theorem uniformPartitionPoint_self (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    uniformPartitionPoint a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [uniformPartitionPoint_def, uniformStep_def, mul_div_cancel₀ _ hn']

theorem uniformPartitionPoint_succ_sub (a b : ℝ) (n i : ℕ) :
    uniformPartitionPoint a b n (i + 1) - uniformPartitionPoint a b n i = uniformStep a b n := by
  simp only [uniformPartitionPoint_def, Nat.cast_add, Nat.cast_one]
  ring

theorem uniformPartitionPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) {n i : ℕ} (hi : i ≤ n) :
    uniformPartitionPoint a b n i ∈ Icc a b := by
  rw [uniformPartitionPoint_def, uniformStep_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (div_nonneg hba hn)]
  · by_cases hn0 : n = 0
    · subst hn0
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simp [hab]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hi_le : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
      have hmul : (i : ℝ) * ((b - a) / (n : ℝ)) ≤ (n : ℝ) * ((b - a) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hi_le (div_nonneg hba hn)
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
      linarith

/-- Unnormalized right-endpoint Riemann-type sum $\sum_{i=1}^n f(x_i)\sqrt{\Delta x_i}$ on a
uniform $n$-subinterval partition of $[a, b]$. -/
noncomputable def uncorrectedHalfSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1)) * Real.sqrt (uniformStep a b n)

/-- Definitional unfolding of `uncorrectedHalfSum`. -/
lemma uncorrectedHalfSum_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    uncorrectedHalfSum f a b n =
      ∑ i ∈ Finset.range n,
        f (uniformPartitionPoint a b n (i + 1)) * Real.sqrt (uniformStep a b n) :=
  (rfl)

/-- Exact formula $\sum_{i=1}^n \sqrt{\frac{b-a}{n}} = \sqrt{(b-a)n}$ for $a \le b$. -/
theorem uncorrectedHalfSum_one {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    uncorrectedHalfSum (fun _ ↦ 1) a b n = Real.sqrt ((b - a) * (n : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [uncorrectedHalfSum_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  rw [uncorrectedHalfSum_def, uniformStep_def]
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Real.sqrt_div hba, Real.sqrt_mul hba]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc
    (n : ℝ) * (Real.sqrt (b - a) / Real.sqrt (n : ℝ))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (b - a) / Real.sqrt (n : ℝ)) := by
          rw [hsq]
    _ = Real.sqrt (b - a) * Real.sqrt (n : ℝ) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos)]

/-- Divergence of the unnormalized integral $\lim_{n \to +\infty} \sum_{i=1}^n \sqrt{\Delta x_i} =
+\infty$ on any non-degenerate interval $[a, b]$ ($a < b$). -/
theorem tendsto_uncorrectedHalfSum_one_atTop {a b : ℝ} (hab : a < b) :
    Tendsto (uncorrectedHalfSum (fun _ ↦ 1) a b) atTop atTop := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_eq : uncorrectedHalfSum (fun _ ↦ 1) a b = fun n : ℕ ↦ Real.sqrt ((b - a) * (n : ℝ)) :=
    funext (uncorrectedHalfSum_one hab.le)
  rw [h_eq]
  refine Real.tendsto_sqrt_atTop.comp ?_
  exact Tendsto.const_mul_atTop hba tendsto_natCast_atTop_atTop

/-! ### Leading Asymptotics of Ramanujan's Square-Root Sums -/

private lemma sqrt_step_bounds {k : ℕ} (hk : 1 ≤ k) :
    (2 / 3 : ℝ) * (((k : ℝ)) ^ ((3 : ℝ) / 2) - ((k : ℝ) - 1) ^ ((3 : ℝ) / 2)) ≤ Real.sqrt k ∧
      Real.sqrt k ≤
        (2 / 3 : ℝ) * (((k : ℝ) + 1) ^ ((3 : ℝ) / 2) - ((k : ℝ)) ^ ((3 : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have h_lo :
      ((k : ℝ) - 1) ^ ((3 : ℝ) / 2) ≥ (k : ℝ) ^ ((3 : ℝ) / 2) - (3 / 2 : ℝ) * Real.sqrt k := by
    have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2))
      (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ ((1 : ℝ) / 2)) (by linarith : (k : ℝ) - 1 < k)
      (Real.continuous_rpow_const (by norm_num)).continuousOn
      (fun x hx ↦ by
        have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt hk1_nonneg hx.1)
        simpa only [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] using
          Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hx0))
    rcases hmvt with ⟨c, hc, hslope⟩
    have hc_nonneg : 0 ≤ c := le_trans hk1_nonneg hc.1.le
    have hmono : (3 / 2 : ℝ) * c ^ ((1 : ℝ) / 2) ≤ (3 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      gcongr
      exact hc.2.le
    have hden : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
    rw [hden, div_one] at hslope
    simp_rw [← Real.sqrt_eq_rpow] at hmono hslope
    linarith
  have h_hi :
      ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≥ (k : ℝ) ^ ((3 : ℝ) / 2) + (3 / 2 : ℝ) * Real.sqrt k := by
    have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2))
      (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ ((1 : ℝ) / 2)) (by linarith : (k : ℝ) < (k : ℝ) + 1)
      (Real.continuous_rpow_const (by norm_num)).continuousOn
      (fun x hx ↦ by
        have hx0 : x ≠ 0 := ne_of_gt (lt_trans hk_pos hx.1)
        simpa only [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] using
          Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hx0))
    rcases hmvt with ⟨c, hc, hslope⟩
    have hmono : (3 / 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (3 / 2 : ℝ) * c ^ ((1 : ℝ) / 2) := by
      gcongr
      exact hc.1.le
    have hden : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
    rw [hden, div_one] at hslope
    simp_rw [← Real.sqrt_eq_rpow] at hmono hslope
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Explicit two-sided integral-comparison bounds for $\sum_{k=1}^n \sqrt{k}$. -/
theorem sum_sqrt_bounds (n : ℕ) :
    (2 / 3 : ℝ) * ((n : ℝ) * Real.sqrt n) ≤ ∑ k ∈ Finset.Icc 1 n, Real.sqrt k ∧
      ∑ k ∈ Finset.Icc 1 n, Real.sqrt k ≤
        (2 / 3 : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hstep := sqrt_step_bounds hn1
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hr1 : (((n + 1 : ℕ) : ℝ) - 1) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      push_cast
      have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [hsub]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hnp, Real.rpow_one,
          Real.sqrt_eq_rpow]
    have hr2 :
        (((n + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) = ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
      push_cast
      rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hn1_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hr3 : (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) =
        ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) := by
      push_cast
      have hadd : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [hadd, show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hn2_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr1, hr2, hr3] at hstep
    push_cast at hstep ⊢
    have hadd : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [hadd]
    exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2, hstep.2]⟩

private lemma tendsto_natCast_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h_eq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [tendsto_congr' h_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Leading asymptotic
$\lim_{n \to +\infty} \frac{1}{n\sqrt{n}} \sum_{k=1}^n \sqrt{k} = \frac{2}{3}$ of Ramanujan's
first square-root expansion. -/
theorem tendsto_sum_sqrt_div :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.sqrt k) / ((n : ℝ) * Real.sqrt n))
      atTop (𝓝 (2 / 3)) := by
  have h_lo_lim : Tendsto (fun _ : ℕ ↦ (2 / 3 : ℝ)) atTop (𝓝 (2 / 3)) := tendsto_const_nhds
  have h_hi_lim :
      Tendsto (fun n : ℕ ↦
        (2 / 3 : ℝ) * (((n : ℝ) + 1) / (n : ℝ)) * Real.sqrt (((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 (2 / 3)) := by
    have h1 := tendsto_natCast_add_one_div_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    simpa using ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul h1).mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) * Real.sqrt n :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    rw [le_div_iff₀ hn_pos]
    exact (sum_sqrt_bounds n).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnsq0 : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hn_pos : (0 : ℝ) < (n : ℝ) * Real.sqrt n :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    rw [div_le_iff₀ hn_pos]
    have hup := (sum_sqrt_bounds n).2
    have hsub : (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) - 1) ≤
        ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by linarith
    have hsqrt_div : Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) =
        Real.sqrt ((n : ℝ) + 1) / Real.sqrt n :=
      Real.sqrt_div (by positivity) (n : ℝ)
    calc
      ∑ k ∈ Finset.Icc 1 n, Real.sqrt k
          ≤ (2 / 3 : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by linarith
      _ = (2 / 3 : ℝ) * (((n : ℝ) + 1) / (n : ℝ)) *
            (Real.sqrt ((n : ℝ) + 1) / Real.sqrt n) * ((n : ℝ) * Real.sqrt n) := by
          field_simp [hn0, hnsq0]
      _ = (2 / 3 : ℝ) * (((n : ℝ) + 1) / (n : ℝ)) *
            Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) * Real.sqrt n) := by
          rw [hsqrt_div]

private lemma inv_sqrt_step_bounds {k : ℕ} (hk : 1 ≤ k) :
    2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) ≤ (Real.sqrt k)⁻¹ ∧
      (Real.sqrt k)⁻¹ ≤ 2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_sub_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hsq_k : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
  have hsq_k1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt hk1_pos.le
  have hsq_km1 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) - 1) = (k : ℝ) - 1 :=
    Real.mul_self_sqrt hk_sub_nonneg
  have hsq_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have h_lo : 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) ≤ (Real.sqrt k)⁻¹ := by
    have h_diff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) = 1 := by nlinarith
    have h_sqrt_le : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [← one_div, le_div_iff₀ hsq_pos]
    nlinarith
  have h_hi : (Real.sqrt k)⁻¹ ≤ 2 * (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) := by
    have h_diff : (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) *
        (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) = 1 := by nlinarith
    have h_sqrt_le : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
    rw [← one_div, div_le_iff₀ hsq_pos]
    nlinarith
  exact ⟨h_lo, h_hi⟩

/-- Explicit two-sided bounds $2(\sqrt{n+1} - 1) \le \sum_{k=1}^n \frac{1}{\sqrt{k}} \le 2\sqrt{n}$
for Ramanujan's reciprocal square-root sum. -/
theorem sum_inv_sqrt_bounds (n : ℕ) :
    2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ ∧
      ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hstep := inv_sqrt_step_bounds (Nat.le_add_left 1 n)
    push_cast at hstep ⊢
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    have hadd : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [hsub, hadd] at hstep
    rw [hadd]
    exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2, hstep.2]⟩

/-- Leading asymptotic $\lim_{n \to +\infty} \frac{1}{\sqrt{n}} \sum_{k=1}^n \frac{1}{\sqrt{k}} = 2$
of Ramanujan's reciprocal square-root expansion. -/
theorem tendsto_sum_inv_sqrt_div :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹) / Real.sqrt n)
      atTop (𝓝 2) := by
  have h_lo_lim :
      Tendsto (fun n : ℕ ↦ 2 * (Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) - 1 / Real.sqrt n))
        atTop (𝓝 2) := by
    have h1 := tendsto_natCast_add_one_div_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp h1
    have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h2.sub h3)
  have h_hi_lim : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [le_div_iff₀ hnsq_pos]
    have hlo := (sum_inv_sqrt_bounds n).1
    have hsqrt_div : Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) =
        Real.sqrt ((n : ℝ) + 1) / Real.sqrt n :=
      Real.sqrt_div (by positivity) (n : ℝ)
    calc
      2 * (Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) - 1 / Real.sqrt n) * Real.sqrt n
          = 2 * (Real.sqrt ((n : ℝ) + 1) - 1) := by
          rw [hsqrt_div]; field_simp [hnsq_pos.ne']
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt k)⁻¹ := hlo
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [div_le_iff₀ hnsq_pos]
    exact (sum_inv_sqrt_bounds n).2

/-! ### The Corrected Half-Form Integral -/

/-- Normalization factor $\gamma(n) = \frac{1}{\sqrt{n}}$ introduced to renormalize the divergent
half-form Riemann sum. -/
noncomputable def gammaFactor (n : ℕ) : ℝ :=
  1 / Real.sqrt (n : ℝ)

/-- Definitional unfolding of `gammaFactor`. -/
lemma gammaFactor_def (n : ℕ) :
    gammaFactor n = 1 / Real.sqrt (n : ℝ) := (rfl)

/-- The $\gamma$-corrected Riemann-type sum
$\prescript{}{\gamma}{\sum}_{i=1}^n f(x_i)\sqrt{\Delta x_i} =
\frac{1}{\sqrt{n}} \sum_{i=1}^n f(x_i)\sqrt{\frac{b-a}{n}}$. -/
noncomputable def correctedHalfSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  gammaFactor n * uncorrectedHalfSum f a b n

/-- Definitional unfolding of `correctedHalfSum`. -/
lemma correctedHalfSum_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    correctedHalfSum f a b n = gammaFactor n * uncorrectedHalfSum f a b n := (rfl)

/-- Predicate asserting that the corrected half-form sums of `f` on `[a, b]` converge to `v`. -/
def HasCorrectedHalfIntegral (f : ℝ → ℝ) (a b v : ℝ) : Prop :=
  Tendsto (correctedHalfSum f a b) atTop (𝓝 v)

/-- Unfolding equivalence for `HasCorrectedHalfIntegral`. -/
@[simp, grind =]
theorem hasCorrectedHalfIntegral_iff {f : ℝ → ℝ} {a b v : ℝ} :
    HasCorrectedHalfIntegral f a b v ↔ Tendsto (correctedHalfSum f a b) atTop (𝓝 v) := Iff.rfl

/-- The corrected integral $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx}$ defined as the
limit as $n \to +\infty$ of `correctedHalfSum f a b n`. -/
noncomputable def correctedHalfIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limUnder atTop (correctedHalfSum f a b)

/-- Definitional unfolding of `correctedHalfIntegral`. -/
lemma correctedHalfIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    correctedHalfIntegral f a b = limUnder atTop (correctedHalfSum f a b) := (rfl)

theorem HasCorrectedHalfIntegral.correctedHalfIntegral_eq {f : ℝ → ℝ} {a b v : ℝ}
    (h : HasCorrectedHalfIntegral f a b v) :
    correctedHalfIntegral f a b = v :=
  h.limUnder_eq

/-- For $a \le b$ and $n \ge 1$, the corrected sum of $1 \cdot \sqrt{dx}$ is identically
$\sqrt{b - a}$. -/
theorem correctedHalfSum_one {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    correctedHalfSum (fun _ ↦ 1) a b n = Real.sqrt (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [correctedHalfSum_def, gammaFactor_def, uncorrectedHalfSum_one hab n, Real.sqrt_mul hba]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos)]

/-- $\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx} = \sqrt{b - a}$ for all $a \le b$. -/
theorem hasCorrectedHalfIntegral_one {a b : ℝ} (hab : a ≤ b) :
    HasCorrectedHalfIntegral (fun _ ↦ 1) a b (Real.sqrt (b - a)) := by
  rw [hasCorrectedHalfIntegral_iff]
  have h_eq : ∀ᶠ n : ℕ in atTop, correctedHalfSum (fun _ ↦ 1) a b n = Real.sqrt (b - a) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact correctedHalfSum_one hab hn
  exact tendsto_const_nhds.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- $\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx} = \sqrt{b - a}$ for all $a \le b$. -/
@[simp]
theorem correctedHalfIntegral_one {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun _ ↦ 1) a b = Real.sqrt (b - a) :=
  (hasCorrectedHalfIntegral_one hab).correctedHalfIntegral_eq

/-- Square-root norm identity $\left(\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx}\right)^2 = b - a$
for $a \le b$. -/
theorem correctedHalfIntegral_one_mul_self {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun _ ↦ 1) a b * correctedHalfIntegral (fun _ ↦ 1) a b = b - a := by
  rw [correctedHalfIntegral_one hab, Real.mul_self_sqrt (sub_nonneg.mpr hab)]

/-! ### General Riemann-Integral Representation on Non-Degenerate Intervals -/

/-- Exact factorization $\prescript{}{\gamma}{\sum}_{i=1}^n f(x_i)\sqrt{\Delta x_i} =
\frac{1}{\sqrt{b-a}} \left(\frac{b-a}{n} \sum_{i=1}^n f(x_i)\right)$ for $a < b$ and $n \ge 1$. -/
theorem correctedHalfSum_eq_riemannSum_div_sqrt (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 1 ≤ n) :
    correctedHalfSum f a b n =
      (uniformStep a b n * ∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) /
        Real.sqrt (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [correctedHalfSum_def, gammaFactor_def, uncorrectedHalfSum_def, ← Finset.sum_mul,
    uniformStep_def, Real.sqrt_div hba.le]
  have hsq_ba : Real.sqrt (b - a) * Real.sqrt (b - a) = b - a := Real.mul_self_sqrt hba.le
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have h1 : Real.sqrt (b - a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hba)
  have h3 : (n : ℝ) ≠ 0 := hn_pos.ne'
  calc
    1 / Real.sqrt (n : ℝ) *
        ((∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) *
          (Real.sqrt (b - a) / Real.sqrt (n : ℝ)))
        = (∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) *
            Real.sqrt (b - a) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ = (∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) *
          (Real.sqrt (b - a) * Real.sqrt (b - a)) /
          ((n : ℝ) * Real.sqrt (b - a)) := by
          rw [hsq_n]; field_simp [h1, h3]
    _ = ((b - a) / (n : ℝ) *
          ∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) /
          Real.sqrt (b - a) := by
          rw [hsq_ba]; ring

private lemma tendsto_uniformRiemannSum_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto
      (fun n : ℕ ↦
        uniformStep a b n * ∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1)))
      atTop (𝓝 (∫ x in a..b, f x)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have huc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a))) (by positivity) with
    ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hN_lt : (b - a) / δ < n :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
  have hh_pos : 0 < uniformStep a b n := div_pos hba hn_pos
  have hh_lt_δ : uniformStep a b n < δ := by
    rw [uniformStep_def, div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hδ] at hN_lt
    linarith
  have h_sum_int :
      ∑ i ∈ Finset.range n,
          ∫ x in uniformPartitionPoint a b n i..uniformPartitionPoint a b n (i + 1), f x =
        ∫ x in a..b, f x := by
    have h_adj := intervalIntegral.sum_integral_adjacent_intervals
      (f := f) (μ := volume) (a := uniformPartitionPoint a b n) (n := n)
      (fun i hi ↦ by
        have hlo := uniformPartitionPoint_mem_Icc hab.le (Nat.le_of_lt hi)
        have hhi := uniformPartitionPoint_mem_Icc hab.le (Nat.succ_le_of_lt hi)
        have hle : uniformPartitionPoint a b n i ≤ uniformPartitionPoint a b n (i + 1) := by
          linarith [uniformPartitionPoint_succ_sub a b n i]
        exact (hf.mono (Icc_subset_Icc hlo.1 hhi.2)).intervalIntegrable_of_Icc hle)
    simpa [uniformPartitionPoint_zero, uniformPartitionPoint_self a b (Nat.pos_iff_ne_zero.mp
      (lt_of_lt_of_le Nat.zero_lt_one hn1))] using h_adj
  have h_term : ∀ i ∈ Finset.range n,
      ‖uniformStep a b n * f (uniformPartitionPoint a b n (i + 1)) -
        ∫ x in uniformPartitionPoint a b n i..uniformPartitionPoint a b n (i + 1), f x‖ ≤
        uniformStep a b n * (ε / (2 * (b - a))) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    set x₀ := uniformPartitionPoint a b n i
    set x₁ := uniformPartitionPoint a b n (i + 1)
    have hx_sub : x₁ - x₀ = uniformStep a b n := uniformPartitionPoint_succ_sub a b n i
    have hx_le : x₀ ≤ x₁ := by linarith
    have hx₀_mem : x₀ ∈ Icc a b := uniformPartitionPoint_mem_Icc hab.le (Nat.le_of_lt hi_lt)
    have hx₁_mem : x₁ ∈ Icc a b := uniformPartitionPoint_mem_Icc hab.le (Nat.succ_le_of_lt hi_lt)
    have h_const : ∫ _ in x₀..x₁, f x₁ = uniformStep a b n * f x₁ := by
      rw [intervalIntegral.integral_const, hx_sub, smul_eq_mul]
    have h_int_sub :
        uniformStep a b n * f x₁ - ∫ x in x₀..x₁, f x = ∫ x in x₀..x₁, (f x₁ - f x) := by
      rw [← h_const, ← intervalIntegral.integral_sub intervalIntegrable_const
        ((hf.mono (Icc_subset_Icc hx₀_mem.1 hx₁_mem.2)).intervalIntegrable_of_Icc hx_le)]
    rw [h_int_sub]
    have h_bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x₁)
      (C := ε / (2 * (b - a))) (f := fun x ↦ f x₁ - f x) (fun x hx ↦ by
        rw [uIoc_of_le hx_le] at hx
        have hx_mem : x ∈ Icc a b := ⟨le_trans hx₀_mem.1 hx.1.le, le_trans hx.2 hx₁_mem.2⟩
        have hdist : dist x₁ x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
          linarith [hx.1]
        exact le_of_lt (hδ_prop x₁ hx₁_mem x hx_mem hdist))
    simpa [hx_sub, abs_of_pos hh_pos, mul_comm] using h_bound
  rw [Real.dist_eq, ← h_sum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h_sum_le :
      ‖∑ i ∈ Finset.range n,
          (uniformStep a b n * f (uniformPartitionPoint a b n (i + 1)) -
            ∫ x in uniformPartitionPoint a b n i..uniformPartitionPoint a b n (i + 1), f x)‖ ≤
        ∑ _i ∈ Finset.range n, uniformStep a b n * (ε / (2 * (b - a))) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum h_term)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, uniformStep_def] at h_sum_le
  have h_cancel : (n : ℝ) * ((b - a) / (n : ℝ) * (ε / (2 * (b - a)))) = ε / 2 := by
    field_simp [hn_pos.ne', hba.ne']
  rw [Real.norm_eq_abs] at h_sum_le
  calc
    |∑ i ∈ Finset.range n,
        (uniformStep a b n * f (uniformPartitionPoint a b n (i + 1)) -
          ∫ x in uniformPartitionPoint a b n i..uniformPartitionPoint a b n (i + 1), f x)|
        ≤ (n : ℝ) * ((b - a) / (n : ℝ) * (ε / (2 * (b - a)))) := h_sum_le
    _ = ε / 2 := h_cancel
    _ < ε := half_lt_self hε

/-- For any continuous function `f` on `[a, b]` with `a < b`, the corrected half-form sums converge
to $\frac{1}{\sqrt{b - a}} \int_a^b f(x)\,dx$. -/
theorem hasCorrectedHalfIntegral_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    HasCorrectedHalfIntegral f a b ((∫ x in a..b, f x) / Real.sqrt (b - a)) := by
  rw [hasCorrectedHalfIntegral_iff]
  have h_eq : ∀ᶠ n : ℕ in atTop,
      correctedHalfSum f a b n =
        (uniformStep a b n * ∑ i ∈ Finset.range n, f (uniformPartitionPoint a b n (i + 1))) /
          Real.sqrt (b - a) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact correctedHalfSum_eq_riemannSum_div_sqrt f hab hn
  rw [tendsto_congr' h_eq]
  exact (tendsto_uniformRiemannSum_of_continuousOn hab hf).div_const _

/-- For any continuous function `f` on `[a, b]` with `a < b`,
$\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx} = \frac{1}{\sqrt{b - a}} \int_a^b f(x)\,dx$. -/
theorem correctedHalfIntegral_eq_div_sqrt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    correctedHalfIntegral f a b = (∫ x in a..b, f x) / Real.sqrt (b - a) :=
  (hasCorrectedHalfIntegral_of_continuousOn hab hf).correctedHalfIntegral_eq

/-- $\mathbb{R}$-linearity (additivity) of the corrected integral on continuous functions on
$[a, b]$ ($a < b$). -/
theorem correctedHalfIntegral_add {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    correctedHalfIntegral (fun x ↦ f x + g x) a b =
      correctedHalfIntegral f a b + correctedHalfIntegral g a b := by
  have hfg : ContinuousOn (fun x ↦ f x + g x) (Icc a b) := hf.add hg
  rw [correctedHalfIntegral_eq_div_sqrt hab hfg,
    correctedHalfIntegral_eq_div_sqrt hab hf,
    correctedHalfIntegral_eq_div_sqrt hab hg,
    intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc hab.le)
      (hg.intervalIntegrable_of_Icc hab.le),
    add_div]

/-- $\mathbb{R}$-linearity (scalar homogeneity) of the corrected integral on continuous functions on
$[a, b]$ ($a < b$). -/
theorem correctedHalfIntegral_smul (c : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    correctedHalfIntegral (fun x ↦ c * f x) a b = c * correctedHalfIntegral f a b := by
  have hcf : ContinuousOn (fun x ↦ c * f x) (Icc a b) := continuousOn_const.mul hf
  rw [correctedHalfIntegral_eq_div_sqrt hab hcf,
    correctedHalfIntegral_eq_div_sqrt hab hf,
    intervalIntegral.integral_const_mul, mul_div_assoc]

/-! ### Explicit Polynomial Evaluations, Errata Counterexamples, and Interchange Laws -/

private lemma sum_range_succ_nat_cast (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h : 2 * (∑ i ∈ Finset.range n, (i + 1)) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hcast : (2 : ℝ) * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast h
  linarith

private lemma sum_range_succ_sq_nat_cast (n : ℕ) :
    (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) ^ 2)) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  have h : 6 * (∑ i ∈ Finset.range n, (i + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hcast : (6 : ℝ) * (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) ^ 2)) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    exact_mod_cast h
  linarith

/-- Intermediate finite-$n$ step in `main.tex` line 223 (`\label{sqrt{dx}2xcorr3}`):
$\prescript{}{\gamma}{\sum}_{i=1}^n x_i\sqrt{\Delta x_i} =
a\sqrt{b - a} + \frac{\sqrt{(b - a)^3}}{n^2} \sum_{i=1}^n i$ for $a \le b$ and $n \ge 1$. -/
theorem correctedHalfSum_id_step {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    correctedHalfSum id a b n =
      a * Real.sqrt (b - a) +
        Real.sqrt ((b - a) ^ 3) / (n : ℝ) ^ 2 * ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsq_ba3 : Real.sqrt ((b - a) ^ 3) = (b - a) * Real.sqrt (b - a) := by
    rw [show (b - a) ^ 3 = (b - a) ^ 2 * (b - a) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hba]
  rw [correctedHalfSum_def, gammaFactor_def, uncorrectedHalfSum_def, ← Finset.sum_mul]
  simp only [id_eq, uniformPartitionPoint_def, uniformStep_def, add_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    Real.sqrt_div hba, hsq_ba3]
  calc
    1 / Real.sqrt (n : ℝ) *
        ((n : ℝ) * a * (Real.sqrt (b - a) / Real.sqrt (n : ℝ)) +
          (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) * ((b - a) / (n : ℝ)) *
            (Real.sqrt (b - a) / Real.sqrt (n : ℝ)))
        = (n : ℝ) / Real.sqrt (n : ℝ) ^ 2 * (a * Real.sqrt (b - a)) +
            ((b - a) * Real.sqrt (b - a)) / ((n : ℝ) * Real.sqrt (n : ℝ) ^ 2) *
              ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) := by
          field_simp [hnsq_pos.ne', hn_pos.ne']
    _ = a * Real.sqrt (b - a) +
          (b - a) * Real.sqrt (b - a) / (n : ℝ) ^ 2 *
            ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) := by
          rw [hsq_n, div_self hn_pos.ne', one_mul, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]

/-- Finite-$n$ algebraic evaluation of $\prescript{}{\gamma}{\sum}_{i=1}^n x_i\sqrt{\Delta x_i}$
for $a \le b$ and $n \ge 1$. -/
theorem correctedHalfSum_id {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    correctedHalfSum id a b n =
      a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [correctedHalfSum_id_step hab hn, sum_range_succ_nat_cast]
  field_simp [hn_pos.ne']

/-- Exact formula for the unnormalized sum $\sum_{i=1}^n x_i\sqrt{\Delta x_i}$ for $a \le b$ and
$n \ge 1$. -/
theorem uncorrectedHalfSum_id {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    uncorrectedHalfSum id a b n =
      Real.sqrt (n : ℝ) *
        (a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h := correctedHalfSum_id hab hn
  rw [correctedHalfSum_def, gammaFactor_def, one_div] at h
  calc
    uncorrectedHalfSum id a b n
        = Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * uncorrectedHalfSum id a b n) := by
          field_simp [hnsq_pos.ne']
    _ = Real.sqrt (n : ℝ) *
          (a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ))) := by
          rw [h]

/-- $\prescript{}{\gamma}{\int_{[a,b]}} x\,\sqrt{dx} = a\sqrt{b - a} + \frac{\sqrt{(b - a)^3}}{2}$
for all $a \le b$. -/
theorem correctedHalfIntegral_id {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral id a b = a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 := by
  rw [correctedHalfIntegral_def]
  apply Filter.Tendsto.limUnder_eq
  have h_eq : ∀ᶠ n : ℕ in atTop,
      correctedHalfSum id a b n =
        a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact correctedHalfSum_id hab hn
  rw [tendsto_congr' h_eq]
  have h_lim := tendsto_natCast_add_one_div_atTop
  have h_const1 : Tendsto (fun _ : ℕ ↦ a * Real.sqrt (b - a)) atTop (𝓝 (a * Real.sqrt (b - a))) :=
    tendsto_const_nhds
  have h_const2 : Tendsto (fun _ : ℕ ↦ Real.sqrt ((b - a) ^ 3) / 2) atTop
      (𝓝 (Real.sqrt ((b - a) ^ 3) / 2)) := tendsto_const_nhds
  simpa using h_const1.add (h_const2.mul h_lim)

/-- When $a < b$ and $a + b > 0$, the unnormalized sum for $x\,\sqrt{dx}$ diverges to $+\infty$. -/
theorem tendsto_uncorrectedHalfSum_id_atTop {a b : ℝ} (hab : a < b) (hsum : 0 < a + b) :
    Tendsto (uncorrectedHalfSum id a b) atTop atTop := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsq_ba3 : Real.sqrt ((b - a) ^ 3) = (b - a) * Real.sqrt (b - a) := by
    rw [show (b - a) ^ 3 = (b - a) ^ 2 * (b - a) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hba.le]
  have h_lim :
      Tendsto (fun n : ℕ ↦
        a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 (Real.sqrt (b - a) * ((a + b) / 2))) := by
    have h_l := tendsto_natCast_add_one_div_atTop
    have h_eq : a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * 1 =
        Real.sqrt (b - a) * ((a + b) / 2) := by
      rw [hsq_ba3]; ring
    rw [← h_eq]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul h_l)
  have h_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_pos_lim : 0 < Real.sqrt (b - a) * ((a + b) / 2) :=
    mul_pos (Real.sqrt_pos.mpr hba) (by linarith)
  have h_eq : ∀ᶠ n : ℕ in atTop,
      uncorrectedHalfSum id a b n =
        Real.sqrt (n : ℝ) *
          (a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact uncorrectedHalfSum_id hab.le hn
  rw [tendsto_congr' h_eq]
  exact h_sqrt.atTop_mul_pos h_pos_lim h_lim

/-- When $a < b$ and $a + b < 0$, the unnormalized sum for $x\,\sqrt{dx}$ diverges to $-\infty$. -/
theorem tendsto_uncorrectedHalfSum_id_atBot {a b : ℝ} (hab : a < b) (hsum : a + b < 0) :
    Tendsto (uncorrectedHalfSum id a b) atTop atBot := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsq_ba3 : Real.sqrt ((b - a) ^ 3) = (b - a) * Real.sqrt (b - a) := by
    rw [show (b - a) ^ 3 = (b - a) ^ 2 * (b - a) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hba.le]
  have h_lim :
      Tendsto (fun n : ℕ ↦
        a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 (Real.sqrt (b - a) * ((a + b) / 2))) := by
    have h_l := tendsto_natCast_add_one_div_atTop
    have h_eq : a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * 1 =
        Real.sqrt (b - a) * ((a + b) / 2) := by
      rw [hsq_ba3]; ring
    rw [← h_eq]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul h_l)
  have h_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_neg_lim : Real.sqrt (b - a) * ((a + b) / 2) < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hba) (by linarith)
  have h_eq : ∀ᶠ n : ℕ in atTop,
      uncorrectedHalfSum id a b n =
        Real.sqrt (n : ℝ) *
          (a * Real.sqrt (b - a) + Real.sqrt ((b - a) ^ 3) / 2 * (((n : ℝ) + 1) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact uncorrectedHalfSum_id hab.le hn
  rw [tendsto_congr' h_eq]
  exact h_sqrt.atTop_mul_neg h_neg_lim h_lim

/-- On symmetric intervals ($a + b = 0$, $a \le b$), the unnormalized right-endpoint sum for
$x\,\sqrt{dx}$ converges to $0$ rather than diverging. -/
theorem tendsto_uncorrectedHalfSum_id_zero {a b : ℝ} (hab : a ≤ b) (hsum : a + b = 0) :
    Tendsto (uncorrectedHalfSum id a b) atTop (𝓝 0) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsq_ba3 : Real.sqrt ((b - a) ^ 3) = (b - a) * Real.sqrt (b - a) := by
    rw [show (b - a) ^ 3 = (b - a) ^ 2 * (b - a) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hba]
  have ha : a = -b := by linarith
  have h_eq : ∀ᶠ n : ℕ in atTop,
      uncorrectedHalfSum id a b n = b * Real.sqrt (b - a) / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hnsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    rw [uncorrectedHalfSum_id hab hn, hsq_ba3, ha]
    have hba' : b - -b = 2 * b := by ring
    calc
      Real.sqrt (n : ℝ) *
          ((-b) * Real.sqrt (b - -b) +
            (b - -b) * Real.sqrt (b - -b) / 2 * (((n : ℝ) + 1) / (n : ℝ)))
          = Real.sqrt (n : ℝ) * (b * Real.sqrt (b - -b) * (1 / (n : ℝ))) := by
            rw [hba']; ring_nf; field_simp [hn_pos.ne']; ring
      _ = b * Real.sqrt (b - -b) * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [hsq_n]; ring
      _ = b * Real.sqrt (b - -b) / Real.sqrt (n : ℝ) := by
            field_simp [hnsq_pos.ne']
  rw [tendsto_congr' h_eq]
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Counterexample on $[a, b] = [-1, 1]$ showing that the unnormalized sum for $x\,\sqrt{dx}$
converges to $0$ (rather than diverging, as stated in `main.tex` line 211) when $a + b = 0$. -/
theorem errata_uncorrected_id_counterexample :
    Tendsto (uncorrectedHalfSum id (-1) 1) atTop (𝓝 0) :=
  tendsto_uncorrectedHalfSum_id_zero (by norm_num) (by norm_num)

/-- Finite-$n$ algebraic evaluation of $\prescript{}{\gamma}{\sum}_{i=1}^n x_i^2\sqrt{\Delta x_i}$
for $a \le b$ and $n \ge 1$. -/
theorem correctedHalfSum_sq {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    correctedHalfSum (fun x ↦ x ^ 2) a b n =
      a ^ 2 * Real.sqrt (b - a) +
        a * (b - a) * Real.sqrt (b - a) * (((n : ℝ) + 1) / (n : ℝ)) +
        (1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a) *
          ((((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2)) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [correctedHalfSum_def, gammaFactor_def, uncorrectedHalfSum_def]
  have h_expand :
      (∑ i ∈ Finset.range n,
          (uniformPartitionPoint a b n (i + 1)) ^ 2 * Real.sqrt (uniformStep a b n)) =
        ((n : ℝ) * a ^ 2 +
          2 * a * uniformStep a b n * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) +
          (uniformStep a b n) ^ 2 * (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) ^ 2))) *
          Real.sqrt (uniformStep a b n) := by
    rw [← Finset.sum_mul]
    congr 1
    simp only [uniformPartitionPoint_def]
    calc
      ∑ i ∈ Finset.range n, (a + ((i + 1 : ℕ) : ℝ) * uniformStep a b n) ^ 2
          = ∑ i ∈ Finset.range n,
              (a ^ 2 + 2 * a * uniformStep a b n * ((i + 1 : ℕ) : ℝ) +
                (uniformStep a b n) ^ 2 * (((i + 1 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (n : ℝ) * a ^ 2 +
            2 * a * uniformStep a b n * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)) +
            (uniformStep a b n) ^ 2 * (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) ^ 2)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
  rw [h_expand, sum_range_succ_nat_cast, sum_range_succ_sq_nat_cast, uniformStep_def,
    Real.sqrt_div hba]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnsq0 : Real.sqrt (n : ℝ) ≠ 0 := hnsq_pos.ne'
  calc
    1 / Real.sqrt (n : ℝ) *
        (((n : ℝ) * a ^ 2 +
          2 * a * ((b - a) / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1) / 2) +
          ((b - a) / (n : ℝ)) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6)) *
          (Real.sqrt (b - a) / Real.sqrt (n : ℝ)))
        = (((n : ℝ) * a ^ 2 +
            a * (b - a) * ((n : ℝ) + 1) +
            (1 / 3 : ℝ) * (b - a) ^ 2 *
              (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) *
            Real.sqrt (b - a)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          field_simp [hn0, hnsq0]
          ring
    _ = a ^ 2 * Real.sqrt (b - a) +
          a * (b - a) * Real.sqrt (b - a) * (((n : ℝ) + 1) / (n : ℝ)) +
          (1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a) *
            ((((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2)) := by
          rw [hsq_n]
          field_simp [hn0]

/-- Corrected evaluation $\prescript{}{\gamma}{\int_{[a,b]}} x^2\,\sqrt{dx} =
a^2\sqrt{b - a} + a(b - a)\sqrt{b - a} + \frac{1}{3}(b - a)^2\sqrt{b - a}$ for all $a \le b$
(restoring the missing factor $a$ in the middle term of `main.tex` line 234). -/
theorem correctedHalfIntegral_sq {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun x ↦ x ^ 2) a b =
      a ^ 2 * Real.sqrt (b - a) +
        a * (b - a) * Real.sqrt (b - a) +
        (1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a) := by
  rw [correctedHalfIntegral_def]
  apply Filter.Tendsto.limUnder_eq
  have h_eq : ∀ᶠ n : ℕ in atTop,
      correctedHalfSum (fun x ↦ x ^ 2) a b n =
        a ^ 2 * Real.sqrt (b - a) +
          a * (b - a) * Real.sqrt (b - a) * (((n : ℝ) + 1) / (n : ℝ)) +
          (1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a) *
            ((((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact correctedHalfSum_sq hab hn
  rw [tendsto_congr' h_eq]
  have h_lim1 := tendsto_natCast_add_one_div_atTop
  have h_lim2 :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2))
        atTop (𝓝 1) := by
    have h_split : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2) =
          1 + (3 / 2 : ℝ) * (1 / (n : ℝ)) + (1 / 2 : ℝ) * (1 / (n : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    rw [tendsto_congr' h_split]
    have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h_c1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h_c2 : Tendsto (fun _ : ℕ ↦ (3 / 2 : ℝ)) atTop (𝓝 (3 / 2)) := tendsto_const_nhds
    have h_c3 : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
    simpa using (h_c1.add (h_c2.mul h0)).add (h_c3.mul (h0.pow 2))
  have h_ca : Tendsto (fun _ : ℕ ↦ a ^ 2 * Real.sqrt (b - a)) atTop
      (𝓝 (a ^ 2 * Real.sqrt (b - a))) := tendsto_const_nhds
  have h_cb : Tendsto (fun _ : ℕ ↦ a * (b - a) * Real.sqrt (b - a)) atTop
      (𝓝 (a * (b - a) * Real.sqrt (b - a))) := tendsto_const_nhds
  have h_cc : Tendsto (fun _ : ℕ ↦ (1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a)) atTop
      (𝓝 ((1 / 3 : ℝ) * (b - a) ^ 2 * Real.sqrt (b - a))) := tendsto_const_nhds
  simpa using (h_ca.add (h_cb.mul h_lim1)).add (h_cc.mul h_lim2)

/-- Counterexample on $[a, b] = [2, 3]$ disproving the unfactored middle term $(b - a)\sqrt{b - a}$
printed in `main.tex` line 234: the true integral is $19/3$, whereas the printed formula gives
$16/3$. -/
theorem errata_sq_counterexample :
    correctedHalfIntegral (fun x ↦ x ^ 2) 2 3 = 19 / 3 ∧
      correctedHalfIntegral (fun x ↦ x ^ 2) 2 3 ≠
        (2 : ℝ) ^ 2 * Real.sqrt (3 - 2) + (3 - 2) * Real.sqrt (3 - 2) +
          (1 / 3 : ℝ) * (3 - 2) ^ 2 * Real.sqrt (3 - 2) := by
  rw [correctedHalfIntegral_sq (by norm_num : (2 : ℝ) ≤ 3)]
  norm_num

/-- Interchange relation $\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx} = \sqrt{\int_a^b 1\,dx}$
for all $a \le b$. -/
theorem correctedHalfIntegral_one_eq_sqrt_integral {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun _ ↦ 1) a b = Real.sqrt (∫ _ in a..b, (1 : ℝ)) := by
  rw [correctedHalfIntegral_one hab, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Counterexample $f(x) = x$ on $[0, 1]$ showing that
$\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx} \ne \sqrt{\int_a^b f(x)\,dx}$ in general
($1/2 \ne 1/\sqrt{2}$). -/
theorem correctedHalfIntegral_ne_sqrt_integral_id :
    correctedHalfIntegral id 0 1 ≠ Real.sqrt (∫ x in (0 : ℝ)..1, x) := by
  rw [correctedHalfIntegral_id (by norm_num : (0 : ℝ) ≤ 1), integral_id]
  norm_num
  intro h
  have hsq : ((1 / 2 : ℝ)) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := congrArg (fun t ↦ t ^ 2) h
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- Integral function $F(x) = \prescript{}{\gamma}{\int_{[0,x]}} 1\,\sqrt{ds} = \sqrt{x}$ for all
$x \ge 0$. -/
theorem correctedHalfIntegral_zero_right {x : ℝ} (hx : 0 ≤ x) :
    correctedHalfIntegral (fun _ ↦ 1) 0 x = Real.sqrt x := by
  rw [correctedHalfIntegral_one hx, sub_zero]

end Papers.arxiv_2205_15017
