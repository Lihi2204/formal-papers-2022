module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Athanasiou, "On the boundedness of
   certain generalized Hilbert operators in $\ell^p$", arXiv:2206.05469 (v1),
   https://arxiv.org/abs/2206.05469. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preliminary Series, Exponential, Gamma, and Kernel Estimates

This module formalizes the analytic preliminaries and pointwise kernel estimates for generalized
Hilbert operators on $\ell^p$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_05469.bernsteinKernel`: the Bernstein-type kernel
  $g_{n, k}(t) = \binom{n + k}{k} (1 - t)^n t^k$ on $[0, 1]$, together with nonnegativity
  (`bernsteinKernel_nonneg`), binomial partition of unity (`sum_bernsteinKernel_antidiagonal`),
  uniform bound by $1$ (`bernsteinKernel_le_one`), continuity (`continuous_bernsteinKernel`),
  measurability (`measurable_bernsteinKernel`), and endpoint evaluations (`bernsteinKernel_zero`,
  `bernsteinKernel_one`).
* `Papers.arxiv_2206_05469.summable_choose_mul_pow`,
  `Papers.arxiv_2206_05469.hasSum_choose_mul_pow`,
  `Papers.arxiv_2206_05469.tsum_choose_mul_pow`,
  `Papers.arxiv_2206_05469.hasSum_choose_mul_pow_inv_pow`,
  `Papers.arxiv_2206_05469.tsum_choose_mul_pow_inv_pow`,
  `Papers.arxiv_2206_05469.hasSum_bernsteinKernel_right`,
  `Papers.arxiv_2206_05469.hasSum_bernsteinKernel_left`: negative-binomial power series
  identities and row/column generating sums for `bernsteinKernel`.
* `Papers.arxiv_2206_05469.exp_neg_mul_div_le_one_sub_div`: the exponential-rational inequality
  $\mathrm{e}^{-(t / (1 - t)) x} \le (1 - t) / (1 - t \mathrm{e}^{-x})$ for $t \in [0, 1)$ and
  $x \ge 0$.
* `Papers.arxiv_2206_05469.integrableOn_exp_neg_mul_rpow`,
  `Papers.arxiv_2206_05469.integral_exp_neg_mul_rpow_eq`,
  `Papers.arxiv_2206_05469.one_div_gamma_mul_integral_exp_neg_mul_rpow`: convergence and Laplace
  evaluation $\Gamma(w)^{-1} \int_0^\infty \mathrm{e}^{-a x} x^{w - 1}\,\mathrm{d}x = a^{-w}$ for
  $a > 0$ and $w > 0$.
* `Papers.arxiv_2206_05469.hilbertRowEval`: the row series
  $e_n(t) = \sum_{m=0}^\infty \binom{n + m}{m} (1 - t)^n t^m a_m$, together with summability on
  $\ell^p$ (`summable_abs_bernsteinKernel_mul_of_memℓp`, `summable_bernsteinKernel_mul_of_memℓp`,
  `summable_bernsteinKernel_mul_of_memℓp_one`, `summable_bernsteinKernel_mul_of_memℓp_of_pos`),
  pointwise $\ell^p$ upper bounds (`abs_hilbertRowEval_rpow_le`,
  `summable_abs_hilbertRowEval_rpow`, `tsum_abs_hilbertRowEval_rpow_le`,
  `tsum_hilbertRowEval_rpow_le_of_nonneg`), and power-sequence lower bounds
  (`one_div_one_sub_mul_rpow_le_hilbertRowEval`, `rpow_mul_le_hilbertRowEval_of_div_le`).
* `Papers.arxiv_2206_05469.lintegral_tsum_rpow_le`: countable Minkowski integral inequality for
  nonnegative extended-real functions.

## Source correspondence

* Section 1.1 (`g_{n, k}(t)`): `bernsteinKernel`, `bernsteinKernel_le_one`.
* Lemma 1.3: `summable_choose_mul_pow`, `hasSum_choose_mul_pow`,
  `tsum_choose_mul_pow`, `hasSum_choose_mul_pow_inv_pow`, `hasSum_bernsteinKernel_right`,
  `hasSum_bernsteinKernel_left`.
* Lemma 1.4: `exp_neg_mul_div_le_one_sub_div`.
* Lemma 1.5: `integrableOn_exp_neg_mul_rpow`,
  `one_div_gamma_mul_integral_exp_neg_mul_rpow`.
* Section 2: `hilbertRowEval`,
  `summable_bernsteinKernel_rpow_right`, `summable_bernsteinKernel_mul_of_memℓp`,
  `tsum_abs_hilbertRowEval_rpow_le`, `lintegral_tsum_rpow_le`,
  `one_div_one_sub_mul_rpow_le_hilbertRowEval`, `rpow_mul_le_hilbertRowEval_of_div_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05469

/-! ### Bernstein-type kernel on the unit interval -/

/-- The Bernstein-type kernel $g_{n, k}(t) = \binom{n + k}{k} (1 - t)^n t^k$ on $[0, 1]$ appearing
in the integral representation of generalized Hilbert matrices. -/
def bernsteinKernel (n k : ℕ) (t : unitInterval) : ℝ :=
  ((n + k).choose k : ℝ) * (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k

theorem bernsteinKernel_def :
    bernsteinKernel = fun n k (t : unitInterval) ↦
      ((n + k).choose k : ℝ) * (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k := by
  rfl

@[simp low, grind =]
theorem bernsteinKernel_apply (n k : ℕ) (t : unitInterval) :
    bernsteinKernel n k t = ((n + k).choose k : ℝ) * (1 - (t : ℝ)) ^ n * (t : ℝ) ^ k := by
  rfl

/-- Symmetry of `bernsteinKernel` under the involution $t \mapsto 1 - t$ on $[0, 1]$. -/
@[simp, grind =]
theorem bernsteinKernel_symm (n k : ℕ) (t : unitInterval) :
    bernsteinKernel n k (unitInterval.symm t) = bernsteinKernel k n t := by
  simp only [bernsteinKernel_apply, unitInterval.coe_symm_eq, sub_sub_cancel]
  have hchoose : (n + k).choose k = (k + n).choose n := by
    rw [add_comm]
    exact Nat.choose_symm_add
  rw [hchoose]
  ring

/-- The Bernstein kernel is everywhere nonnegative on $[0, 1]$. -/
theorem bernsteinKernel_nonneg (n k : ℕ) (t : unitInterval) :
    0 ≤ bernsteinKernel n k t := by
  rw [bernsteinKernel_apply]
  have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
  positivity

/-- Because `bernsteinKernel` is nonnegative on $[0, 1]$, its absolute value equals itself. -/
theorem abs_bernsteinKernel (n k : ℕ) (t : unitInterval) :
    |bernsteinKernel n k t| = bernsteinKernel n k t :=
  abs_of_nonneg (bernsteinKernel_nonneg n k t)

/-- Along each antidiagonal $n + k = N$, the Bernstein kernels form a binomial partition of unity
on $[0, 1]$. -/
theorem sum_bernsteinKernel_antidiagonal (N : ℕ) (t : unitInterval) :
    (∑ p ∈ Finset.antidiagonal N, bernsteinKernel p.1 p.2 t) = 1 := by
  rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
  calc
    (∑ k ∈ Finset.range (N + 1), bernsteinKernel (N - k) k t)
      = ∑ k ∈ Finset.range (N + 1), (t : ℝ) ^ k * (1 - (t : ℝ)) ^ (N - k) * (N.choose k : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          simp only [bernsteinKernel_apply, Nat.sub_add_cancel hkN]
          ring
    _ = ((t : ℝ) + (1 - (t : ℝ))) ^ N := (add_pow (t : ℝ) (1 - (t : ℝ)) N).symm
    _ = 1 := by simp

/-- Every entry of the Bernstein kernel on $[0, 1]$ is bounded above by $1$. -/
theorem bernsteinKernel_le_one (n k : ℕ) (t : unitInterval) :
    bernsteinKernel n k t ≤ 1 := by
  rw [← sum_bernsteinKernel_antidiagonal (n + k) t]
  have hmem : (n, k) ∈ Finset.antidiagonal (n + k) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ bernsteinKernel p.1 p.2 t)
    (fun p _ ↦ bernsteinKernel_nonneg p.1 p.2 t) hmem

/-- Continuity of `bernsteinKernel n k` on $[0, 1]$. -/
@[continuity, fun_prop]
theorem continuous_bernsteinKernel (n k : ℕ) :
    Continuous (bernsteinKernel n k) := by
  unfold bernsteinKernel
  fun_prop

/-- Measurability of `bernsteinKernel n k` on $[0, 1]$. -/
@[fun_prop]
theorem measurable_bernsteinKernel (n k : ℕ) :
    Measurable (bernsteinKernel n k) :=
  (continuous_bernsteinKernel n k).measurable

/-- Evaluation of `bernsteinKernel n k` at the left endpoint $0 \in [0, 1]$. -/
@[simp, grind =]
theorem bernsteinKernel_zero (n k : ℕ) :
    bernsteinKernel n k 0 = if k = 0 then 1 else 0 := by
  rw [bernsteinKernel_apply]
  split_ifs with hk
  · subst hk
    simp
  · simp [zero_pow hk]

/-- Evaluation of `bernsteinKernel n k` at the right endpoint $1 \in [0, 1]$. -/
@[simp, grind =]
theorem bernsteinKernel_one (n k : ℕ) :
    bernsteinKernel n k 1 = if n = 0 then 1 else 0 := by
  rw [bernsteinKernel_apply]
  split_ifs with hn
  · subst hn
    simp
  · simp [zero_pow hn]

/-! ### Negative-binomial power series and Bernstein generating sums -/

/-- For $s \in [0, 1)$ and $m \in \mathbb{N}$, the negative-binomial power series
$\sum_{n=0}^\infty \binom{n + m}{m} s^n$ is summable. -/
theorem summable_choose_mul_pow (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun n : ℕ ↦ ((n + m).choose m : ℝ) * s ^ n) := by
  have hnorm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  exact summable_choose_mul_geometric_of_norm_lt_one m hnorm

/-- For $s \in [0, 1)$ and $m \in \mathbb{N}$, the series $\sum_{n=0}^\infty \binom{n + m}{m} s^n$
sums to $((1 - s)^{m + 1})^{-1}$. -/
theorem hasSum_choose_mul_pow_inv_pow (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun n : ℕ ↦ ((n + m).choose m : ℝ) * s ^ n) (((1 - s) ^ (m + 1))⁻¹) := by
  have hnorm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  simpa only [one_div] using hasSum_choose_mul_geometric_of_norm_lt_one m hnorm

/-- Closed form of $\sum_{n=0}^\infty \binom{n + m}{m} s^n$ on $[0, 1)$ in terms of natural-power
inversion. -/
theorem tsum_choose_mul_pow_inv_pow (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∑' n : ℕ, ((n + m).choose m : ℝ) * s ^ n) = ((1 - s) ^ (m + 1))⁻¹ :=
  (hasSum_choose_mul_pow_inv_pow m hs0 hs1).tsum_eq

/-- For $s \in (0, 1)$ and $m \in \mathbb{N}$, the series $\sum_{n=0}^\infty \binom{n + m}{m} s^n$
sums to $(1 - s)^{-m - 1}$. -/
theorem hasSum_choose_mul_pow (m : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((n + m).choose m : ℝ) * s ^ n) ((1 - s) ^ (-(m : ℝ) - 1)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hexp : (1 - s) ^ (-(m : ℝ) - 1) = ((1 - s) ^ (m + 1))⁻¹ := by
    have hneg : -(m : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hneg, Real.rpow_neg h1s.le, Real.rpow_natCast]
  rw [hexp]
  exact hasSum_choose_mul_pow_inv_pow m hs.1.le hs.2

/-- For $s \in (0, 1)$ and $m \in \mathbb{N}$,
$\sum_{n=0}^\infty \binom{n + m}{m} s^n = (1 - s)^{-m - 1}$. -/
theorem tsum_choose_mul_pow (m : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, ((n + m).choose m : ℝ) * s ^ n) = (1 - s) ^ (-(m : ℝ) - 1) :=
  (hasSum_choose_mul_pow m hs).tsum_eq

/-- Summing `bernsteinKernel n m t` over $m \in \mathbb{N}$ for fixed $n$ and $t < 1$ yields
$(1 - t)^{-1}$. -/
theorem hasSum_bernsteinKernel_right (n : ℕ) {t : unitInterval} (ht : (t : ℝ) < 1) :
    HasSum (fun m : ℕ ↦ bernsteinKernel n m t) ((1 - (t : ℝ))⁻¹) := by
  have h1t : 1 - (t : ℝ) ≠ 0 := (sub_pos.mpr ht).ne'
  have hbase := (hasSum_choose_mul_pow_inv_pow n (unitInterval.nonneg t) ht).mul_left
    ((1 - (t : ℝ)) ^ n)
  convert hbase using 1
  · ext m
    rw [bernsteinKernel_apply]
    have hchoose : (n + m).choose m = (m + n).choose n := by
      rw [add_comm]
      exact Nat.choose_symm_add
    rw [hchoose]
    ring
  · rw [pow_succ]
    field_simp [h1t]

/-- Summability of `m ↦ bernsteinKernel n m t` when $t < 1$. -/
theorem summable_bernsteinKernel_right (n : ℕ) {t : unitInterval} (ht : (t : ℝ) < 1) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t) :=
  (hasSum_bernsteinKernel_right n ht).summable

/-- Closed-form sum $\sum_{m=0}^\infty g_{n, m}(t) = (1 - t)^{-1}$ for $t < 1$. -/
theorem tsum_bernsteinKernel_right (n : ℕ) {t : unitInterval} (ht : (t : ℝ) < 1) :
    (∑' m : ℕ, bernsteinKernel n m t) = (1 - (t : ℝ))⁻¹ :=
  (hasSum_bernsteinKernel_right n ht).tsum_eq

/-- Summing `bernsteinKernel n m t` over $n \in \mathbb{N}$ for fixed $m$ and $t > 0$ yields
$t^{-1}$. -/
theorem hasSum_bernsteinKernel_left (m : ℕ) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    HasSum (fun n : ℕ ↦ bernsteinKernel n m t) ((t : ℝ)⁻¹) := by
  have hsymm : (unitInterval.symm t : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have h := hasSum_bernsteinKernel_right m hsymm
  simpa only [bernsteinKernel_symm, unitInterval.coe_symm_eq, sub_sub_cancel] using h

/-- Summability of `n ↦ bernsteinKernel n m t` when $t > 0$. -/
theorem summable_bernsteinKernel_left (m : ℕ) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    Summable (fun n : ℕ ↦ bernsteinKernel n m t) :=
  (hasSum_bernsteinKernel_left m ht).summable

/-- Closed-form sum $\sum_{n=0}^\infty g_{n, m}(t) = t^{-1}$ for $t > 0$. -/
theorem tsum_bernsteinKernel_left (m : ℕ) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    (∑' n : ℕ, bernsteinKernel n m t) = (t : ℝ)⁻¹ :=
  (hasSum_bernsteinKernel_left m ht).tsum_eq

/-! ### Exponential-rational inequality -/

/-- For $t \in [0, 1)$ and $x \ge 0$,
$\mathrm{e}^{-(t / (1 - t)) x} \le (1 - t) / (1 - t \mathrm{e}^{-x})$. -/
theorem exp_neg_mul_div_le_one_sub_div {t x : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hx : 0 ≤ x) :
    Real.exp (-(t / (1 - t)) * x) ≤ (1 - t) / (1 - t * Real.exp (-x)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < 1 - t * Real.exp (-x) := by
    have hmul : t * Real.exp (-x) ≤ t := by
      nlinarith [ht.1]
    linarith [ht.2]
  have h1_sub_exp : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.add_one_le_exp (-x)]
  set u : ℝ := t / (1 - t)
  have hu : 0 ≤ u := div_nonneg ht.1 h1t.le
  have hlin : 1 + u * (1 - Real.exp (-x)) ≤ Real.exp (u * x) := by
    have hux : u * (1 - Real.exp (-x)) ≤ u * x :=
      mul_le_mul_of_nonneg_left h1_sub_exp hu
    linarith [Real.add_one_le_exp (u * x)]
  have hprod : 1 - t * Real.exp (-x) ≤ (1 - t) * Real.exp (u * x) := by
    have hmul := mul_le_mul_of_nonneg_left hlin h1t.le
    have hlhs : (1 - t) * (1 + u * (1 - Real.exp (-x))) = 1 - t * Real.exp (-x) := by
      dsimp only [u]
      field_simp [h1t.ne']
      ring
    rwa [hlhs] at hmul
  rw [le_div_iff₀ hden]
  have hscale := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-u * x))
  calc
    Real.exp (-u * x) * (1 - t * Real.exp (-x))
      ≤ Real.exp (-u * x) * ((1 - t) * Real.exp (u * x)) := hscale
    _ = (1 - t) * (Real.exp (-u * x) * Real.exp (u * x)) := by ring
    _ = 1 - t := by
      have hcancel : -u * x + u * x = 0 := by ring
      rw [← Real.exp_add, hcancel, Real.exp_zero, mul_one]

/-! ### Laplace-Gamma integral identity -/

/-- For $a > 0$ and $w > 0$, the function $x \mapsto \mathrm{e}^{-a x} x^{w - 1}$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_rpow {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * x ^ (w - 1)) (Set.Ioi 0) := by
  have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x)) * (a * x) ^ (w - 1)) (Ioi 0) := by
    have hgamma := Real.GammaIntegral_convergent hw
    rw [← mul_zero a] at hgamma
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (w - 1)) 0 ha).mpr hgamma
  have haw : 0 < a ^ (w - 1) := Real.rpow_pos_of_pos ha (w - 1)
  have hscaled :
      IntegrableOn (fun x : ℝ ↦ (a ^ (w - 1))⁻¹ * (Real.exp (-(a * x)) * (a * x) ^ (w - 1)))
        (Ioi 0) :=
    Integrable.const_mul hcomp ((a ^ (w - 1))⁻¹)
  refine hscaled.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mem_Ioi] at hx
  rw [Real.mul_rpow ha.le hx.le]
  have hne : a ^ (w - 1) ≠ 0 := haw.ne'
  have hneg : -(a * x) = -a * x := by ring
  rw [hneg]
  field_simp [hne]

/-- For $a > 0$ and $w > 0$,
$\int_0^\infty \mathrm{e}^{-a x} x^{w - 1}\,\mathrm{d}x = \Gamma(w) a^{-w}$. -/
theorem integral_exp_neg_mul_rpow_eq {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * x ^ (w - 1)) = Real.Gamma w * a ^ (-w) := by
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * x ^ (w - 1)) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (w - 1) * Real.exp (-(a * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hneg : -a * x = -(a * x) := by ring
    rw [hneg, mul_comm]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hw ha]
  rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, mul_comm]

/-- For $a > 0$ and $w > 0$,
$\frac{1}{\Gamma(w)} \int_0^\infty \mathrm{e}^{-a x} x^{w - 1}\,\mathrm{d}x = a^{-w}$. -/
theorem one_div_gamma_mul_integral_exp_neg_mul_rpow {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (1 / Real.Gamma w) * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * x ^ (w - 1)) = a ^ (-w) := by
  rw [integral_exp_neg_mul_rpow_eq ha hw]
  have hgamma : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
  field_simp [hgamma]

/-! ### Row-kernel series `hilbertRowEval`, $\ell^p$ point bounds, and test-sequence bounds -/

/-- For a real sequence $a : \mathbb{N} \to \mathbb{R}$ and row index $n \in \mathbb{N}$,
`hilbertRowEval a n t` is the row series
$e_n(t) = \sum_{m=0}^\infty \binom{n + m}{m} (1 - t)^n t^m a_m$ on $[0, 1]$. -/
noncomputable def hilbertRowEval (a : ℕ → ℝ) (n : ℕ) (t : unitInterval) : ℝ :=
  ∑' m : ℕ, bernsteinKernel n m t * a m

theorem hilbertRowEval_def :
    hilbertRowEval = fun a n t ↦ ∑' m : ℕ, bernsteinKernel n m t * a m := by
  rfl

@[simp, grind =]
theorem hilbertRowEval_apply (a : ℕ → ℝ) (n : ℕ) (t : unitInterval) :
    hilbertRowEval a n t = ∑' m : ℕ, bernsteinKernel n m t * a m := by
  rfl

/-- Measurability of `hilbertRowEval a n` on $[0, 1]$. -/
@[fun_prop]
theorem measurable_hilbertRowEval (a : ℕ → ℝ) (n : ℕ) :
    Measurable (hilbertRowEval a n) := by
  unfold hilbertRowEval
  fun_prop

/-- Nonnegativity of `hilbertRowEval a n t` when the input sequence is nonnegative. -/
theorem hilbertRowEval_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (n : ℕ) (t : unitInterval) :
    0 ≤ hilbertRowEval a n t :=
  tsum_nonneg fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (ha m)

/-- For any $q > 0$ and $t \in [0, 1)$, the $q$-th power series $\sum_{m=0}^\infty g_{n, m}(t)^q$
is summable. -/
theorem summable_bernsteinKernel_rpow_right (n : ℕ) {q : ℝ} (hq : 0 < q) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t ^ q) := by
  let K : ℕ := ⌈q⌉₊
  have htq0 : 0 ≤ (t : ℝ) ^ q := Real.rpow_nonneg (unitInterval.nonneg t) q
  have htq1 : (t : ℝ) ^ q < 1 := Real.rpow_lt_one (unitInterval.nonneg t) ht hq
  have hnorm : ‖(t : ℝ) ^ q‖ < 1 := by rwa [Real.norm_of_nonneg htq0]
  have hdom : Summable (fun m : ℕ ↦
      (2 ^ (n * K) : ℝ) * ‖(m : ℝ) ^ (n * K) * ((t : ℝ) ^ q) ^ m‖) :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one (n * K) hnorm).mul_left _
  rw [← summable_nat_add_iff (max n 1)] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (bernsteinKernel_nonneg n _ t) q)
    (fun m ↦ ?_) hdom
  set j := m + max n 1
  have hnj : n ≤ j := le_trans (le_max_left n 1) (Nat.le_add_left _ _)
  have hchoose_pos : 1 ≤ ((n + j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left j n)
  have hchoose_le : ((n + j).choose j : ℝ) ≤ ((2 * j) ^ n : ℝ) := by
    have h1 : (n + j).choose j = (n + j).choose n := Nat.choose_symm_add.symm
    have h2 : (n + j).choose n ≤ (n + j) ^ n := Nat.choose_le_pow (n + j) n
    have h3 : (n + j) ^ n ≤ (2 * j) ^ n := Nat.pow_le_pow_left (by lia) n
    exact_mod_cast h1.trans_le (h2.trans h3)
  have h1t_le : (1 - (t : ℝ)) ^ n ≤ 1 :=
    pow_le_one₀ (unitInterval.one_sub_nonneg t) (unitInterval.one_sub_le_one t)
  have htq_pow : 0 ≤ ((t : ℝ) ^ q) ^ j := pow_nonneg htq0 j
  calc
    bernsteinKernel n j t ^ q
      = (((n + j).choose j : ℝ) * (1 - (t : ℝ)) ^ n) ^ q * ((t : ℝ) ^ j) ^ q := by
          rw [bernsteinKernel_apply,
            Real.mul_rpow (by positivity [unitInterval.one_sub_nonneg t])
              (pow_nonneg (unitInterval.nonneg t) j)]
    _ ≤ ((n + j).choose j : ℝ) ^ q * ((t : ℝ) ^ q) ^ j := by
          have hright : ((t : ℝ) ^ j) ^ q = ((t : ℝ) ^ q) ^ j := by
            rw [← Real.rpow_natCast_mul (unitInterval.nonneg t), mul_comm,
              Real.rpow_mul (unitInterval.nonneg t), Real.rpow_natCast]
          rw [hright]
          refine mul_le_mul_of_nonneg_right ?_ htq_pow
          exact Real.rpow_le_rpow (by positivity [unitInterval.one_sub_nonneg t])
            (mul_le_of_le_one_right (by positivity) h1t_le) hq.le
    _ ≤ ((n + j).choose j : ℝ) ^ (K : ℝ) * ((t : ℝ) ^ q) ^ j :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hchoose_pos (Nat.le_ceil q)) htq_pow
    _ ≤ (((2 * j) ^ n : ℝ) ^ K) * ((t : ℝ) ^ q) ^ j := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hchoose_le K) htq_pow
    _ = (2 ^ (n * K) : ℝ) * ((j : ℝ) ^ (n * K) * ((t : ℝ) ^ q) ^ j) := by
          rw [← pow_mul]
          ring
    _ ≤ (2 ^ (n * K) : ℝ) * ‖(j : ℝ) ^ (n * K) * ((t : ℝ) ^ q) ^ j‖ :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

/-- For every $a \in \ell^p$ ($0 \le p \le \infty$), row index $n \in \mathbb{N}$, and
$t \in [0, 1)$, the series $\sum_{m=0}^\infty |g_{n, m}(t) a_m|$ is summable. -/
theorem summable_abs_bernsteinKernel_mul_of_memℓp {a : ℕ → ℝ} {p : ℝ≥0∞} (ha : Memℓp a p)
    (n : ℕ) {t : unitInterval} (ht : (t : ℝ) < 1) :
    Summable (fun m : ℕ ↦ |bernsteinKernel n m t * a m|) := by
  obtain ⟨C, hC⟩ := (ha.of_exponent_ge le_top).bddAbove
  let B : ℝ := max C 0
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    ((summable_bernsteinKernel_right n ht).mul_right B)
  rw [abs_mul, abs_bernsteinKernel]
  refine mul_le_mul_of_nonneg_left ?_ (bernsteinKernel_nonneg n m t)
  have hm : ‖a m‖ ≤ C := hC ⟨m, rfl⟩
  rw [Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left C 0)

/-- For every $a \in \ell^p$ ($0 \le p \le \infty$), row index $n \in \mathbb{N}$, and
$t \in [0, 1)$, the series $\sum_{m=0}^\infty g_{n, m}(t) a_m$ defining `hilbertRowEval a n t` is
summable. -/
theorem summable_bernsteinKernel_mul_of_memℓp {a : ℕ → ℝ} {p : ℝ≥0∞} (ha : Memℓp a p)
    (n : ℕ) {t : unitInterval} (ht : (t : ℝ) < 1) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t * a m) :=
  Summable.of_abs (summable_abs_bernsteinKernel_mul_of_memℓp ha n ht)

/-- When $a \in \ell^1$, the series $\sum_{m=0}^\infty |g_{n, m}(t) a_m|$ is summable at every
point $t \in [0, 1]$, including $t = 1$. -/
theorem summable_abs_bernsteinKernel_mul_of_memℓp_one {a : ℕ → ℝ} (ha : Memℓp a 1)
    (n : ℕ) (t : unitInterval) :
    Summable (fun m : ℕ ↦ |bernsteinKernel n m t * a m|) := by
  have ha1 : Summable (fun m : ℕ ↦ |a m|) := by
    simpa [Real.norm_eq_abs] using ha.summable zero_lt_one
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) ha1
  rw [abs_mul, abs_bernsteinKernel]
  exact mul_le_of_le_one_left (abs_nonneg (a m)) (bernsteinKernel_le_one n m t)

/-- When $a \in \ell^1$, the series $\sum_{m=0}^\infty g_{n, m}(t) a_m$ is summable for all
$n \in \mathbb{N}$ and all $t \in [0, 1]$. -/
theorem summable_bernsteinKernel_mul_of_memℓp_one {a : ℕ → ℝ} (ha : Memℓp a 1)
    (n : ℕ) (t : unitInterval) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t * a m) :=
  Summable.of_abs (summable_abs_bernsteinKernel_mul_of_memℓp_one ha n t)

/-- For $n \ge 1$ and $a \in \ell^p$, the series $\sum_{m=0}^\infty g_{n, m}(t) a_m$ is summable
for every $t \in [0, 1]$ (vanishing identically at $t = 1$). -/
theorem summable_bernsteinKernel_mul_of_memℓp_of_pos {a : ℕ → ℝ} {p : ℝ≥0∞} (ha : Memℓp a p)
    {n : ℕ} (hn : 1 ≤ n) (t : unitInterval) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t * a m) := by
  rcases lt_or_eq_of_le (unitInterval.le_one t) with ht | ht
  · exact summable_bernsteinKernel_mul_of_memℓp ha n ht
  · have ht1 : t = 1 := Subtype.ext ht
    subst ht1
    have hn0 : n ≠ 0 := by lia
    simp only [bernsteinKernel_one, hn0, ↓reduceIte, zero_mul, summable_zero]

private theorem summable_bernsteinKernel_mul_abs_rpow {a : ℕ → ℝ} {p : ℝ}
    (ha : Summable (fun m : ℕ ↦ |a m| ^ p)) (n : ℕ) (t : unitInterval) :
    Summable (fun m : ℕ ↦ bernsteinKernel n m t * |a m| ^ p) :=
  Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (Real.rpow_nonneg (abs_nonneg _) p))
    (fun m ↦ mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) p)
      (bernsteinKernel_le_one n m t))
    ha

/-- Hölder row bound on $[0, 1)$: for $p \ge 1$ and $\sum_{m=0}^\infty |a_m|^p < \infty$,
$|e_n(t)|^p \le (1 - t)^{-(p - 1)} \sum_{m=0}^\infty g_{n, m}(t) |a_m|^p$. -/
theorem abs_hilbertRowEval_rpow_le {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Summable (fun m : ℕ ↦ |a m| ^ p)) (n : ℕ) {t : unitInterval} (ht1 : (t : ℝ) < 1) :
    |hilbertRowEval a n t| ^ p ≤
      (1 / (1 - (t : ℝ)) ^ (p - 1)) * ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p := by
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hrow_sum : Summable (fun m : ℕ ↦ bernsteinKernel n m t * |a m| ^ p) :=
    summable_bernsteinKernel_mul_abs_rpow ha n t
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have ha1 : Summable (fun m : ℕ ↦ |a m|) := by simpa using ha
    have hmul_norm : Summable (fun m : ℕ ↦ ‖bernsteinKernel n m t * a m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ha1
      rw [Real.norm_eq_abs, abs_mul, abs_bernsteinKernel]
      exact mul_le_of_le_one_left (abs_nonneg _) (bernsteinKernel_le_one n m t)
    have htsum_norm := norm_tsum_le_tsum_norm hmul_norm
    simp only [Real.norm_eq_abs] at htsum_norm
    calc
      |hilbertRowEval a n t| ^ (1 : ℝ)
        = |∑' m : ℕ, bernsteinKernel n m t * a m| := by
            simp only [hilbertRowEval_apply, Real.rpow_one]
      _ ≤ ∑' m : ℕ, |bernsteinKernel n m t * a m| := htsum_norm
      _ = (1 / (1 - (t : ℝ)) ^ ((1 : ℝ) - 1)) *
            ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ (1 : ℝ) := by
            simp only [sub_self, Real.rpow_zero, div_one, one_mul, Real.rpow_one, abs_mul,
              abs_bernsteinKernel]
  · have hp0 : 0 < p := by linarith
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp_gt
    set q : ℝ := p / (p - 1)
    have hq0 : 0 < q := hpq.symm.pos
    let f : ℕ → ℝ := fun m ↦ bernsteinKernel n m t ^ (1 / p) * |a m|
    let g : ℕ → ℝ := fun m ↦ bernsteinKernel n m t ^ (1 / q)
    have hf0 : ∀ m, 0 ≤ f m := fun m ↦
      mul_nonneg (Real.rpow_nonneg (bernsteinKernel_nonneg n m t) _) (abs_nonneg _)
    have hg0 : ∀ m, 0 ≤ g m := fun m ↦
      Real.rpow_nonneg (bernsteinKernel_nonneg n m t) _
    have hfg_eq : ∀ m, f m * g m = bernsteinKernel n m t * |a m| := fun m ↦ by
      dsimp only [f, g]
      have hmul :
          bernsteinKernel n m t ^ (1 / p) * bernsteinKernel n m t ^ (1 / q) =
            bernsteinKernel n m t := by
        rcases eq_or_lt_of_le (bernsteinKernel_nonneg n m t) with h0 | hpos
        · rw [← h0, Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_mul]
        · simp only [one_div]
          rw [← Real.rpow_add hpos, hpq.inv_add_inv_eq_one, Real.rpow_one]
      calc
        bernsteinKernel n m t ^ (1 / p) * |a m| * bernsteinKernel n m t ^ (1 / q)
          = (bernsteinKernel n m t ^ (1 / p) * bernsteinKernel n m t ^ (1 / q)) * |a m| := by ring
        _ = bernsteinKernel n m t * |a m| := by rw [hmul]
    have hfp_eq : ∀ m, f m ^ p = bernsteinKernel n m t * |a m| ^ p := fun m ↦ by
      dsimp only [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (bernsteinKernel_nonneg n m t) _) (abs_nonneg _),
        ← Real.rpow_mul (bernsteinKernel_nonneg n m t), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hgq_eq : ∀ m, g m ^ q = bernsteinKernel n m t := fun m ↦ by
      dsimp only [g]
      rw [← Real.rpow_mul (bernsteinKernel_nonneg n m t), one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hf_sum : Summable (fun m ↦ f m ^ p) := by
      simpa only [hfp_eq] using hrow_sum
    have hg_sum : Summable (fun m ↦ g m ^ q) := by
      simpa only [hgq_eq] using summable_bernsteinKernel_right n ht1
    obtain ⟨hfg_sum, hholder⟩ :=
      Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf0 hg0 hf_sum hg_sum
    have habs_norm : Summable (fun m ↦ ‖bernsteinKernel n m t * a m‖) := by
      convert hfg_sum using 1
      ext m
      rw [hfg_eq, Real.norm_eq_abs, abs_mul, abs_bernsteinKernel]
    have habs_le : |hilbertRowEval a n t| ≤ ∑' m : ℕ, f m * g m := by
      have htsum_norm := norm_tsum_le_tsum_norm habs_norm
      simp only [Real.norm_eq_abs] at htsum_norm
      calc
        |hilbertRowEval a n t|
          ≤ ∑' m : ℕ, |bernsteinKernel n m t * a m| := by
              simpa only [hilbertRowEval_apply] using htsum_norm
        _ = ∑' m : ℕ, f m * g m := by
              refine tsum_congr fun m ↦ ?_
              rw [hfg_eq, abs_mul, abs_bernsteinKernel]
    have hS0 : 0 ≤ ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p :=
      tsum_nonneg fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t)
        (Real.rpow_nonneg (abs_nonneg _) p)
    calc
      |hilbertRowEval a n t| ^ p
        ≤ ((∑' m : ℕ, f m ^ p) ^ (1 / p) * (∑' m : ℕ, g m ^ q) ^ (1 / q)) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) (habs_le.trans hholder) hp0.le
      _ = ((∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p) ^ (1 / p)) ^ p *
            (((1 - (t : ℝ))⁻¹) ^ (1 / q)) ^ p := by
            simp_rw [hfp_eq, hgq_eq, tsum_bernsteinKernel_right n ht1]
            exact Real.mul_rpow (Real.rpow_nonneg hS0 _) (by positivity)
      _ = (∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p) * ((1 - (t : ℝ))⁻¹) ^ (p - 1) := by
            rw [← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul (inv_nonneg.mpr h1t.le)]
            have hpq_exp : 1 / q * p = p - 1 := by
              dsimp only [q]
              have hp1_ne : p - 1 ≠ 0 := by linarith
              field_simp [hp0.ne', hp1_ne]
            rw [hpq_exp]
      _ = (1 / (1 - (t : ℝ)) ^ (p - 1)) * ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p := by
            rw [Real.inv_rpow h1t.le, one_div, mul_comm]

private theorem sum_range_abs_hilbertRowEval_rpow_le {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Summable (fun m : ℕ ↦ |a m| ^ p)) {t : unitInterval} (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, |hilbertRowEval a n t| ^ p) ≤
      (1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ))) * ∑' m : ℕ, |a m| ^ p := by
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hcoef : 0 ≤ 1 / (1 - (t : ℝ)) ^ (p - 1) := by positivity
  calc
    (∑ n ∈ Finset.range N, |hilbertRowEval a n t| ^ p)
      ≤ ∑ n ∈ Finset.range N,
          (1 / (1 - (t : ℝ)) ^ (p - 1)) * ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p :=
          Finset.sum_le_sum fun n _ ↦ abs_hilbertRowEval_rpow_le hp ha n ht1
    _ = (1 / (1 - (t : ℝ)) ^ (p - 1)) *
          ∑ n ∈ Finset.range N, ∑' m : ℕ, bernsteinKernel n m t * |a m| ^ p := by
          rw [← Finset.mul_sum]
    _ = (1 / (1 - (t : ℝ)) ^ (p - 1)) *
          ∑' m : ℕ, ∑ n ∈ Finset.range N, bernsteinKernel n m t * |a m| ^ p := by
          rw [(Summable.tsum_finsetSum fun n _ ↦ summable_bernsteinKernel_mul_abs_rpow ha n t).symm]
    _ = (1 / (1 - (t : ℝ)) ^ (p - 1)) *
          ∑' m : ℕ, (∑ n ∈ Finset.range N, bernsteinKernel n m t) * |a m| ^ p := by
          simp_rw [Finset.sum_mul]
    _ ≤ (1 / (1 - (t : ℝ)) ^ (p - 1)) * ∑' m : ℕ, (t : ℝ)⁻¹ * |a m| ^ p := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef
          have hfin_sum : Summable (fun m : ℕ ↦
              (∑ n ∈ Finset.range N, bernsteinKernel n m t) * |a m| ^ p) := by
            simpa only [Finset.sum_mul] using
              (summable_sum (s := Finset.range N) fun n _ ↦
                summable_bernsteinKernel_mul_abs_rpow ha n t)
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hfin_sum (ha.mul_left (t : ℝ)⁻¹)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) p)
          rw [← tsum_bernsteinKernel_left m ht0]
          exact (summable_bernsteinKernel_left m ht0).sum_le_tsum (Finset.range N)
            fun n _ ↦ bernsteinKernel_nonneg n m t
    _ = (1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ))) * ∑' m : ℕ, |a m| ^ p := by
          rw [tsum_mul_left, ← mul_assoc]
          congr 1
          field_simp [ht0.ne', (Real.rpow_pos_of_pos h1t (p - 1)).ne']

/-- For $p \ge 1$, $\sum_{m=0}^\infty |a_m|^p < \infty$, and $t \in (0, 1)$, the sequence
$n \mapsto |e_n(t)|^p$ is summable. -/
theorem summable_abs_hilbertRowEval_rpow {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Summable (fun m : ℕ ↦ |a m| ^ p)) {t : unitInterval} (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    Summable (fun n : ℕ ↦ |hilbertRowEval a n t| ^ p) :=
  summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (sum_range_abs_hilbertRowEval_rpow_le hp ha ht0 ht1)

/-- Pointwise $\ell^p$ kernel bound on $(0, 1)$: for $p \ge 1$ and
$\sum_{m=0}^\infty |a_m|^p < \infty$,
$\sum_{n=0}^\infty |e_n(t)|^p \le \frac{1}{(1 - t)^{p - 1} t} \sum_{m=0}^\infty |a_m|^p$. -/
theorem tsum_abs_hilbertRowEval_rpow_le {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Summable (fun m : ℕ ↦ |a m| ^ p)) {t : unitInterval} (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    (∑' n : ℕ, |hilbertRowEval a n t| ^ p) ≤
      (1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ))) * ∑' m : ℕ, |a m| ^ p :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (sum_range_abs_hilbertRowEval_rpow_le hp ha ht0 ht1)

/-- Nonnegative specialization of `tsum_abs_hilbertRowEval_rpow_le` for sequences $a_m \ge 0$. -/
theorem tsum_hilbertRowEval_rpow_le_of_nonneg {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha0 : ∀ m, 0 ≤ a m) (ha : Summable (fun m : ℕ ↦ a m ^ p)) {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (∑' n : ℕ, hilbertRowEval a n t ^ p) ≤
      (1 / ((1 - (t : ℝ)) ^ (p - 1) * (t : ℝ))) * ∑' m : ℕ, a m ^ p := by
  have ha_abs : Summable (fun m : ℕ ↦ |a m| ^ p) := by
    simpa only [abs_of_nonneg (ha0 _)] using ha
  have h := tsum_abs_hilbertRowEval_rpow_le hp ha_abs ht0 ht1
  simpa only [abs_of_nonneg (hilbertRowEval_nonneg ha0 _ t), abs_of_nonneg (ha0 _)] using h

/-- `Memℓp` formulation of `summable_abs_hilbertRowEval_rpow` for $1 \le p < \infty$. -/
theorem memℓp_hilbertRowEval {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) {t : unitInterval} (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    Memℓp (fun n : ℕ ↦ hilbertRowEval a n t) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  have ha_sum : Summable (fun m : ℕ ↦ |a m| ^ p) := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      ha.summable (by simp [ENNReal.toReal_ofReal hp0.le, hp0])
  refine memℓp_gen ?_
  simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
    summable_abs_hilbertRowEval_rpow hp ha_sum ht0 ht1

private theorem hilbertRowEval_rpow_eq_integral {w : ℝ} (hw : 0 < w) (n : ℕ)
    {t : unitInterval} (ht1 : (t : ℝ) < 1) :
    hilbertRowEval (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-w)) n t =
      (1 / Real.Gamma w) * ∫ x in Ioi (0 : ℝ),
        (1 / (1 - (t : ℝ))) *
          (Real.exp (-x) * x ^ (w - 1) *
            ((1 - (t : ℝ)) / (1 - (t : ℝ) * Real.exp (-x))) ^ (n + 1)) := by
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hgamma_pos : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw
  let F : ℕ → ℝ → ℝ := fun m x ↦
    bernsteinKernel n m t * (Real.exp (-(((m : ℝ) + 1) * x)) * x ^ (w - 1))
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Ioi 0) := fun m ↦ by
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have heq : F m = fun x : ℝ ↦
        bernsteinKernel n m t * (Real.exp (-((m : ℝ) + 1) * x) * x ^ (w - 1)) := by
      ext x
      dsimp only [F]
      have hlin : -(((m : ℝ) + 1) * x) = -((m : ℝ) + 1) * x := by ring
      rw [hlin]
    rw [heq]
    exact Integrable.const_mul (integrableOn_exp_neg_mul_rpow hm1 hw) (bernsteinKernel n m t)
  have hF_eval : ∀ m : ℕ,
      (∫ x in Ioi (0 : ℝ), F m x) =
        Real.Gamma w * (bernsteinKernel n m t * ((m : ℝ) + 1) ^ (-w)) := fun m ↦ by
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    dsimp only [F]
    rw [integral_const_mul]
    have heq :
        (∫ x in Ioi (0 : ℝ), Real.exp (-(((m : ℝ) + 1) * x)) * x ^ (w - 1)) =
          Real.Gamma w * ((m : ℝ) + 1) ^ (-w) := by
      simpa only [neg_mul] using integral_exp_neg_mul_rpow_eq hm1 hw
    rw [heq]
    ring
  have hF_norm_sum : Summable (fun m : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F m x‖) := by
    have hnorm_eq : ∀ m : ℕ,
        (∫ x in Ioi (0 : ℝ), ‖F m x‖) =
          Real.Gamma w * (bernsteinKernel n m t * ((m : ℝ) + 1) ^ (-w)) := fun m ↦ by
      rw [← hF_eval m]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [mem_Ioi] at hx
      rw [Real.norm_of_nonneg]
      exact mul_nonneg (bernsteinKernel_nonneg n m t)
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.le _))
    simp_rw [hnorm_eq]
    refine Summable.mul_left (Real.Gamma w) ?_
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (by positivity))
      (fun m ↦ ?_) (summable_bernsteinKernel_right n ht1)
    refine mul_le_of_le_one_right (bernsteinKernel_nonneg n m t) ?_
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow_ge : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ w := Real.one_le_rpow hm_ge hw.le
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ hpow_ge
  have hrow_int :
      hilbertRowEval (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-w)) n t =
        (1 / Real.Gamma w) * ∫ x in Ioi (0 : ℝ), ∑' m : ℕ, F m x := by
    rw [hilbertRowEval_apply,
      ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [hF_eval m]
    field_simp [hgamma_pos.ne']
  rw [hrow_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [mem_Ioi] at hx
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs0 : 0 ≤ (t : ℝ) * Real.exp (-x) :=
    mul_nonneg (unitInterval.nonneg t) (Real.exp_nonneg _)
  have hs1 : (t : ℝ) * Real.exp (-x) < 1 := by
    have hle : (t : ℝ) * Real.exp (-x) ≤ (t : ℝ) :=
      mul_le_of_le_one_right (unitInterval.nonneg t) hexp_le
    exact hle.trans_lt ht1
  have hden : 0 < 1 - (t : ℝ) * Real.exp (-x) := sub_pos.mpr hs1
  have hterm : ∀ m : ℕ,
      F m x =
        (Real.exp (-x) * x ^ (w - 1) * (1 - (t : ℝ)) ^ n) *
          (((m + n).choose n : ℝ) * ((t : ℝ) * Real.exp (-x)) ^ m) := fun m ↦ by
    dsimp only [F]
    rw [bernsteinKernel_apply]
    have hchoose : (n + m).choose m = (m + n).choose n := by
      rw [add_comm]
      exact Nat.choose_symm_add
    have hexp_split : Real.exp (-(((m : ℝ) + 1) * x)) = Real.exp (-x) * Real.exp (-x) ^ m := by
      have hlin : -(((m : ℝ) + 1) * x) = -x + (m : ℝ) * (-x) := by ring
      rw [hlin, Real.exp_add, Real.exp_nat_mul]
    rw [hchoose, hexp_split, mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_choose_mul_pow_inv_pow n hs0 hs1, div_pow]
  field_simp [h1t.ne', hden.ne']
  ring

/-- Lower bound on `hilbertRowEval` at the power test sequence $a_m = (m + 1)^{-w}$ ($w > 0$) for
$t \in [0, 1)$:
$e_n(t) \ge \frac{1}{1 - t} \left(\frac{1 + n t}{1 - t}\right)^{-w}$. -/
theorem one_div_one_sub_mul_rpow_le_hilbertRowEval {w : ℝ} (hw : 0 < w) (n : ℕ)
    {t : unitInterval} (ht1 : (t : ℝ) < 1) :
    (1 / (1 - (t : ℝ))) * ((1 + (n : ℝ) * (t : ℝ)) / (1 - (t : ℝ))) ^ (-w) ≤
      hilbertRowEval (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-w)) n t := by
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hgamma_pos : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw
  let G : ℝ → ℝ := fun x ↦
    (1 / (1 - (t : ℝ))) *
      (Real.exp (-x) * x ^ (w - 1) * ((1 - (t : ℝ)) / (1 - (t : ℝ) * Real.exp (-x))) ^ (n + 1))
  let a_rate : ℝ := (1 + (n : ℝ) * (t : ℝ)) / (1 - (t : ℝ))
  have ha_rate : 0 < a_rate := by
    have hnum : 0 < 1 + (n : ℝ) * (t : ℝ) := by positivity [unitInterval.nonneg t]
    exact div_pos hnum h1t
  let H : ℝ → ℝ := fun x ↦ (1 / (1 - (t : ℝ))) * (Real.exp (-a_rate * x) * x ^ (w - 1))
  have hH_int : IntegrableOn H (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_mul_rpow ha_rate hw) (1 / (1 - (t : ℝ)))
  have hG_int : IntegrableOn G (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (1 / (1 - (t : ℝ))) * (Real.exp (-x) * x ^ (w - 1)))
        (Ioi 0) :=
      Integrable.const_mul (Real.GammaIntegral_convergent hw) (1 / (1 - (t : ℝ)))
    have hG_cont : ContinuousOn G (Ioi 0) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) ?_
      · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
      · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const (by fun_prop) ?_) (n + 1)
        intro x hx
        rw [mem_Ioi] at hx
        have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hle : (t : ℝ) * Real.exp (-x) ≤ (t : ℝ) :=
          mul_le_of_le_one_right (unitInterval.nonneg t) hexp_le
        linarith
    refine hdom.mono' (hG_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_ge : 1 - (t : ℝ) ≤ 1 - (t : ℝ) * Real.exp (-x) := by
      nlinarith [unitInterval.nonneg t]
    have hfrac_nonneg : 0 ≤ (1 - (t : ℝ)) / (1 - (t : ℝ) * Real.exp (-x)) :=
      div_nonneg h1t.le (h1t.trans_le hden_ge).le
    have hfrac_le : (1 - (t : ℝ)) / (1 - (t : ℝ) * Real.exp (-x)) ≤ 1 :=
      (div_le_one (h1t.trans_le hden_ge)).mpr hden_ge
    have hG_nonneg : 0 ≤ G x := by
      dsimp only [G]
      positivity [Real.rpow_nonneg hx.le (w - 1)]
    rw [Real.norm_of_nonneg hG_nonneg]
    dsimp only [G]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.le _))
      (pow_le_one₀ hfrac_nonneg hfrac_le)
  have hHG_le : ∀ x ∈ Ioi (0 : ℝ), H x ≤ G x := fun x hx ↦ by
    rw [mem_Ioi] at hx
    have hlem := exp_neg_mul_div_le_one_sub_div ⟨unitInterval.nonneg t, ht1⟩ hx.le
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hlem (n + 1)
    have hexp_eq :
        Real.exp (-x) * Real.exp (-((t : ℝ) / (1 - (t : ℝ))) * x) ^ (n + 1) =
          Real.exp (-a_rate * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp only [a_rate]
      push_cast
      field_simp [h1t.ne']
      ring
    dsimp only [H, G]
    have hxr : 0 ≤ x ^ (w - 1) := Real.rpow_nonneg hx.le (w - 1)
    calc
      (1 / (1 - (t : ℝ))) * (Real.exp (-a_rate * x) * x ^ (w - 1))
        = (1 / (1 - (t : ℝ))) *
            ((Real.exp (-x) * x ^ (w - 1)) *
              Real.exp (-((t : ℝ) / (1 - (t : ℝ))) * x) ^ (n + 1)) := by
            rw [← hexp_eq]
            ring
      _ ≤ (1 / (1 - (t : ℝ))) *
            ((Real.exp (-x) * x ^ (w - 1)) *
              ((1 - (t : ℝ)) / (1 - (t : ℝ) * Real.exp (-x))) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_nonneg _) hxr))
              (by positivity)
  rw [hilbertRowEval_rpow_eq_integral hw n ht1]
  have hint_mono : (∫ x in Ioi (0 : ℝ), H x) ≤ ∫ x in Ioi (0 : ℝ), G x :=
    setIntegral_mono_on hH_int hG_int measurableSet_Ioi hHG_le
  have hH_eval :
      (1 / Real.Gamma w) * (∫ x in Ioi (0 : ℝ), H x) =
        (1 / (1 - (t : ℝ))) * a_rate ^ (-w) := by
    dsimp only [H]
    rw [integral_const_mul, ← mul_assoc, mul_comm (1 / Real.Gamma w), mul_assoc,
      one_div_gamma_mul_integral_exp_neg_mul_rpow ha_rate hw]
  rw [← hH_eval]
  exact mul_le_mul_of_nonneg_left hint_mono (by positivity)

/-- Localized test-sequence lower bound: when $w > 0$, $c > 0$, $n \ge 1$, and
$c / n \le t < 1$,
$e_n(t) \ge (1 - t)^{w - 1} t^{-w} (1 + 1 / c)^{-w} (n + 1)^{-w}$ for $a_m = (m + 1)^{-w}$. -/
theorem rpow_mul_le_hilbertRowEval_of_div_le {w c : ℝ} (hw : 0 < w) (hc : 0 < c)
    {n : ℕ} (hn : 0 < n) {t : unitInterval} (htc : c / (n : ℝ) ≤ (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    (1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w) * (1 + 1 / c) ^ (-w) * ((n : ℝ) + 1) ^ (-w) ≤
      hilbertRowEval (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-w)) n t := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (div_pos hc hn_pos) htc
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have h1c : 0 < 1 + 1 / c := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have h1nt : 0 < 1 + (n : ℝ) * (t : ℝ) := by positivity
  have hcnt : c ≤ (n : ℝ) * (t : ℝ) := by
    have h := (div_le_iff₀ hn_pos).mp htc
    linarith
  have h1_le : 1 ≤ (n : ℝ) * (t : ℝ) * (1 / c) := by
    have h := (div_le_div_iff_of_pos_right hc).mpr hcnt
    simpa [div_self hc.ne', div_eq_mul_inv] using h
  have hupper : 1 + (n : ℝ) * (t : ℝ) ≤ (t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1) := by
    calc
      1 + (n : ℝ) * (t : ℝ)
        ≤ (n : ℝ) * (t : ℝ) * (1 / c) + (n : ℝ) * (t : ℝ) := by linarith
      _ = (n : ℝ) * ((t : ℝ) * (1 + 1 / c)) := by ring
      _ ≤ ((n : ℝ) + 1) * ((t : ℝ) * (1 + 1 / c)) := by
          gcongr
          linarith
      _ = (t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1) := by ring
  have hrpow_anti :
      ((t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1)) ^ (-w) ≤ (1 + (n : ℝ) * (t : ℝ)) ^ (-w) := by
    have hprod_pos : 0 < (t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1) := by positivity
    rw [Real.rpow_neg hprod_pos.le, Real.rpow_neg h1nt.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1nt w)
      (Real.rpow_le_rpow h1nt.le hupper hw.le)
  have hsplit_prod :
      ((t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1)) ^ (-w) =
        (t : ℝ) ^ (-w) * (1 + 1 / c) ^ (-w) * ((n : ℝ) + 1) ^ (-w) := by
    rw [Real.mul_rpow (mul_nonneg ht0.le h1c.le) hn1.le, Real.mul_rpow ht0.le h1c.le]
  have hrewrite :
      (1 / (1 - (t : ℝ))) * ((1 + (n : ℝ) * (t : ℝ)) / (1 - (t : ℝ))) ^ (-w) =
        (1 - (t : ℝ)) ^ (w - 1) * (1 + (n : ℝ) * (t : ℝ)) ^ (-w) := by
    rw [Real.div_rpow h1nt.le h1t.le,
      div_eq_mul_inv ((1 + (n : ℝ) * (t : ℝ)) ^ (-w)) ((1 - (t : ℝ)) ^ (-w)),
      ← Real.rpow_neg h1t.le, neg_neg, one_div, ← Real.rpow_neg_one]
    calc
      (1 - (t : ℝ)) ^ (-1 : ℝ) * ((1 + (n : ℝ) * (t : ℝ)) ^ (-w) * (1 - (t : ℝ)) ^ w)
        = ((1 - (t : ℝ)) ^ (-1 : ℝ) * (1 - (t : ℝ)) ^ w) *
            (1 + (n : ℝ) * (t : ℝ)) ^ (-w) := by ring
      _ = (1 - (t : ℝ)) ^ (w - 1) * (1 + (n : ℝ) * (t : ℝ)) ^ (-w) := by
            rw [← Real.rpow_add h1t]
            have hexp : (-1 : ℝ) + w = w - 1 := by ring
            rw [hexp]
  refine le_trans ?_ (one_div_one_sub_mul_rpow_le_hilbertRowEval hw n ht1)
  rw [hrewrite]
  calc
    (1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w) * (1 + 1 / c) ^ (-w) * ((n : ℝ) + 1) ^ (-w)
      = (1 - (t : ℝ)) ^ (w - 1) *
          ((t : ℝ) ^ (-w) * (1 + 1 / c) ^ (-w) * ((n : ℝ) + 1) ^ (-w)) := by ring
    _ = (1 - (t : ℝ)) ^ (w - 1) * ((t : ℝ) * (1 + 1 / c) * ((n : ℝ) + 1)) ^ (-w) := by
          rw [hsplit_prod]
    _ ≤ (1 - (t : ℝ)) ^ (w - 1) * (1 + (n : ℝ) * (t : ℝ)) ^ (-w) :=
          mul_le_mul_of_nonneg_left hrpow_anti (Real.rpow_nonneg h1t.le (w - 1))

/-! ### Countable Minkowski integral inequality -/

private theorem lintegral_finset_sum_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (∫⁻ t, F n t ∂μ) ^ p) ^ (1 / p) ≤
      ∫⁻ t, (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [one_div_one, ENNReal.rpow_one]
    exact (lintegral_finsetSum' (Finset.range N) fun n _ ↦ hF n).symm.le
  · let I : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t, F n t ∂μ
    by_cases htop : ∃ n ∈ Finset.range N, I n = ∞
    · obtain ⟨n₀, hn₀, hIn₀⟩ := htop
      have hrhs_top : ∫⁻ t, (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) ∂μ = ∞ := by
        rw [← top_le_iff, ← hIn₀]
        refine lintegral_mono fun t ↦ ?_
        have hsingle : (F n₀ t) ^ p ≤ ∑ n ∈ Finset.range N, (F n t) ^ p :=
          Finset.single_le_sum (f := fun n ↦ (F n t) ^ p) (fun _ _ ↦ zero_le) hn₀
        calc
          F n₀ t = ((F n₀ t) ^ p) ^ (1 / p) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
          _ ≤ (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) :=
              ENNReal.rpow_le_rpow hsingle (by positivity)
      rw [hrhs_top]
      exact le_top
    · push Not at htop
      set S : ℝ≥0∞ := (∑ n ∈ Finset.range N, (I n) ^ p) ^ (1 / p)
      by_cases hS0 : S = 0
      · rw [hS0]
        exact zero_le
      have hSp_ne_top : ∑ n ∈ Finset.range N, (I n) ^ p ≠ ∞ := by
        rw [ne_eq, ENNReal.sum_eq_top]
        push Not
        intro n hn
        exact ENNReal.rpow_ne_top_of_nonneg hp0.le (htop n hn)
      have hS_ne_top : S ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hSp_ne_top
      have hSp : S ^ p = ∑ n ∈ Finset.range N, (I n) ^ p := by
        dsimp only [S]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp_gt
      set q : ℝ := p / (p - 1)
      have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
      have hSp_int :
          S ^ p = ∫⁻ t, ∑ n ∈ Finset.range N, (I n) ^ (p - 1) * F n t ∂μ := by
        rw [hSp, lintegral_finsetSum' (Finset.range N)
          (fun n _ ↦ (hF n).const_mul ((I n) ^ (p - 1)))]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [lintegral_const_mul'' ((I n) ^ (p - 1)) (hF n)]
        change (I n) ^ p = (I n) ^ (p - 1) * I n
        rcases eq_or_ne (I n) 0 with hIn0 | hIn0
        · rw [hIn0, ENNReal.zero_rpow_of_pos hp0, mul_zero]
        · calc
            (I n) ^ p = (I n) ^ ((p - 1) + 1) := by
                congr 1
                ring
            _ = (I n) ^ (p - 1) * I n := by
                rw [ENNReal.rpow_add (p - 1) 1 hIn0 (htop n hn), ENNReal.rpow_one]
      have hptwise : ∀ t : α,
          ∑ n ∈ Finset.range N, (I n) ^ (p - 1) * F n t ≤
            S ^ (p - 1) * (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) := fun t ↦ by
        have hhold :=
          ENNReal.inner_le_Lp_mul_Lq (s := Finset.range N)
            (fun n ↦ (I n) ^ (p - 1)) (fun n ↦ F n t) hpq.symm
        refine hhold.trans_eq ?_
        congr 1
        have hsum_eq :
            (∑ n ∈ Finset.range N, ((I n) ^ (p - 1)) ^ q) = S ^ p := by
          rw [hSp]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← ENNReal.rpow_mul]
          congr 1
          dsimp only [q]
          field_simp [hp1_pos.ne']
        rw [hsum_eq, ← ENNReal.rpow_mul]
        congr 1
        dsimp only [q]
        field_simp [hp0.ne', hp1_pos.ne']
      have hint_le :
          S ^ p ≤ S ^ (p - 1) * ∫⁻ t, (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) ∂μ := by
        rw [hSp_int, ← lintegral_const_mul' (S ^ (p - 1)) _
          (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hS_ne_top)]
        exact lintegral_mono hptwise
      have hSp_split : S ^ p = S ^ (p - 1) * S := by
        calc
          S ^ p = S ^ ((p - 1) + 1) := by
              congr 1
              ring
          _ = S ^ (p - 1) * S := by
              rw [ENNReal.rpow_add (p - 1) 1 hS0 hS_ne_top, ENNReal.rpow_one]
      rw [hSp_split] at hint_le
      have hS_factor_ne0 : S ^ (p - 1) ≠ 0 := by
        intro h0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨hSeq, _⟩ | ⟨_, hneg⟩
        · exact hS0 hSeq
        · linarith
      have hS_factor_netop : S ^ (p - 1) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hS_ne_top
      exact (ENNReal.mul_le_mul_iff_right hS_factor_ne0 hS_factor_netop).mp hint_le

/-- Countable Minkowski integral inequality for nonnegative extended-real functions: for $p \ge 1$
and `μ`-a.e. measurable functions $F_n : \alpha \to \mathbb{R}_{\ge 0}^\infty$,
$\left(\sum_{n=0}^\infty \left(\int^- F_n\,\mathrm{d}\mu\right)^p\right)^{1 / p}
\le \int^- \left(\sum_{n=0}^\infty F_n^p\right)^{1 / p}\,\mathrm{d}\mu$. -/
theorem lintegral_tsum_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ) :
    (∑' n : ℕ, (∫⁻ t, F n t ∂μ) ^ p) ^ (1 / p) ≤
      ∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hinv_pos : 0 < 1 / p := by positivity
  suffices htsum :
      (∑' n : ℕ, (∫⁻ t, F n t ∂μ) ^ p) ≤
        (∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ) ^ p by
    calc
      (∑' n : ℕ, (∫⁻ t, F n t ∂μ) ^ p) ^ (1 / p)
        ≤ ((∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow htsum hinv_pos.le
      _ = ∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hfin := lintegral_finset_sum_rpow_le hp hF N
  have hmono :
      ∫⁻ t, (∑ n ∈ Finset.range N, (F n t) ^ p) ^ (1 / p) ∂μ ≤
        ∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ :=
    lintegral_mono fun t ↦
      ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range N)) hinv_pos.le
  calc
    (∑ n ∈ Finset.range N, (∫⁻ t, F n t ∂μ) ^ p)
      = ((∑ n ∈ Finset.range N, (∫⁻ t, F n t ∂μ) ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∫⁻ t, (∑' n : ℕ, (F n t) ^ p) ^ (1 / p) ∂μ) ^ p :=
          ENNReal.rpow_le_rpow (hfin.trans hmono) hp0.le

end Papers.arxiv_2206_05469
